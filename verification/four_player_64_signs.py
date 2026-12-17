#!/usr/bin/env python3
"""Exact independent-date quitting-game verifier (Python 3.9+, stdlib only).

RECONSTRUCTION, 2026-12-09. This is new code, not recovered historical code.
The original four-player payoff table and four 64-ticket lists are missing.
--history prints recovered metadata, not a reproduced result.
--demo uses an explicitly NEW fixture; --input loads actual recovered data.
--self-test checks exact counting, compression, best responses and quantization.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import random

F = Fraction
INF = None  # JSON null, meaning never quit; not a floating-point infinity
HISTORICAL_GAP = F(124640, 16777216)
HISTORICAL_SUPPORT = tuple(range(1, 27)) + (31, 32, 33, 34)
HISTORICAL_BEST_DATES = (1, 4, 7, 6)
HISTORICAL_REPORTED_GAINS = ("0.00407636", "0.00190288", "0.00742912", "0.00528282")
HISTORICAL_REPORTED_Q = ("0.2539025418", "0.2539025418", "0.2654747088", "0.2654747088")


def rational(x):
    """Accept exact integer or rational/decimal string; reject JSON floats."""
    if type(x) is int or isinstance(x, str):
        return F(x)
    raise ValueError("Payoffs must be JSON integers or exact rational strings, not floats")


def valid_date(d):
    return d is None or (type(d) is int and d >= 1)


def date_key(d):
    return (1, 0) if d is None else (0, d)


def label(d):
    return "infinity" if d is None else str(d)


def normalize_payoffs(payoffs, n):
    if len(payoffs) != 2 ** n or any(len(row) != n for row in payoffs):
        raise ValueError(f"Expected {2 ** n} payoff rows of length {n}")
    return tuple(tuple(x if isinstance(x, F) else rational(x) for x in row) for row in payoffs)


def validate_tickets(tickets, n=None, m=None):
    if n is not None and len(tickets) != n:
        raise ValueError(f"Expected exactly {n} players")
    if not tickets or any(not row for row in tickets):
        raise ValueError("Each player must have at least one ticket")
    if m is not None and any(len(row) != m for row in tickets):
        raise ValueError(f"Each player must have exactly {m} tickets")
    if any(not valid_date(d) for row in tickets for d in row):
        raise ValueError("A date must be a positive integer or null (never quit)")
    return tuple(tuple(row) for row in tickets)


def mask_of_first_exit(dates):
    finite = [d for d in dates if d is not None]
    if not finite:
        return 0
    first = min(finite)
    return sum(1 << i for i, d in enumerate(dates) if d == first)


def support(tickets):
    return sorted({d for row in tickets for d in row if d is not None})


def outcome_counts(tickets):
    """Count exact first-exit masks without iterating over all joint tickets.

    Each ticket occurrence is a distinct equally likely choice, even when
    multiple tickets encode the same date. The denominator is the product
    of the per-player ticket counts.
    """
    n = len(tickets)
    freq = [Counter(row) for row in tickets]
    totals = [len(row) for row in tickets]
    den = 1
    never = 1
    for j in range(n):
        den *= totals[j]
        never *= freq[j][None]
    counts = [0] * (1 << n)
    counts[0] = never
    for t in support(tickets):
        equal = [f[t] for f in freq]
        later = [sum(c for d, c in f.items() if d is None or d > t) for f in freq]
        for mask in range(1, 1 << n):
            w = 1
            for j in range(n):
                w *= equal[j] if mask & (1 << j) else later[j]
                if w == 0:
                    break
            counts[mask] += w
    if sum(counts) != den:
        raise AssertionError("First-exit counts do not partition the joint ticket space")
    return tuple(counts), den


def brute_counts(tickets):
    """Independent enumeration, only intended for small self-test fixtures."""
    counts = [0] * (1 << len(tickets))
    den = 0
    for dates in product(*tickets):
        counts[mask_of_first_exit(dates)] += 1
        den += 1
    return tuple(counts), den


def payoff_vector(tickets, payoffs):
    counts, den = outcome_counts(tickets)
    return tuple(sum((F(c, den) * payoffs[mask][i] for mask, c in enumerate(counts)), F(0))
                 for i in range(len(tickets)))


def representative_dates(dates):
    """One representative per existing finite-order class, plus infinity."""
    dates = sorted(set(dates))
    if not dates:
        return (1, None)
    reps = []
    if dates[0] > 1:
        reps.append(1)
    for k, d in enumerate(dates):
        reps.append(d)
        if k + 1 < len(dates) and dates[k + 1] > d + 1:
            reps.append(d + 1)
    reps.append(dates[-1] + 1)
    reps.append(None)
    return tuple(reps)


def pure_deviation(tickets, payoffs, player, date):
    """Replace only the deviator's lottery by a deterministic date."""
    modified = list(tickets)
    modified[player] = (date,)
    return payoff_vector(tuple(modified), payoffs)[player]


def best_response(tickets, payoffs, player):
    opponents = [row for j, row in enumerate(tickets) if j != player]
    candidates = representative_dates(support(opponents))
    values = tuple((t, pure_deviation(tickets, payoffs, player, t)) for t in candidates)
    best = max(v for t, v in values)
    winners = tuple(t for t, v in values if v == best)
    return best, winners, values


def evaluate(tickets, payoffs):
    n = len(tickets)
    payoffs = normalize_payoffs(payoffs, n)
    tickets = validate_tickets(tickets)
    u = payoff_vector(tickets, payoffs)
    response = [best_response(tickets, payoffs, i) for i in range(n)]
    gains = tuple(response[i][0] - u[i] for i in range(n))
    if min(gains) < 0:
        raise AssertionError("A best response cannot be worse than compliance")
    return {"payoff": u, "best": tuple(x[0] for x in response),
            "best_dates": tuple(x[1] for x in response),
            "deviation_values": tuple(x[2] for x in response),
            "gains": gains, "gap": max(gains)}


def compress(tickets):
    """Compress the union of finite supports, preserving every nonempty gap."""
    old = support(tickets)
    mapping = {None: None}
    if old:
        s = 1 if old[0] == 1 else 2
        mapping[old[0]] = s
        for a, b in zip(old, old[1:]):
            s += 1 if b == a + 1 else 2
            mapping[b] = s
    compressed = tuple(tuple(mapping[d] for d in row) for row in tickets)
    if old:
        assert max(support(compressed)) <= 2 * len(old)
    return compressed, mapping


def midpoint_tickets(distribution, m):
    """Exact midpoint quantization of a FINITE input probability distribution.

    distribution is a mapping date -> Fraction (including None if needed).
    Infinite-support distributions require an external certified CDF/inverse;
    the mathematical theorem covers them, this routine does not accept them.
    """
    if type(m) is not int or m < 1:
        raise ValueError("m must be a positive integer")
    if not distribution or any(not valid_date(d) for d in distribution):
        raise ValueError("Invalid distribution dates")
    if any(not isinstance(p, F) or p < 0 for p in distribution.values()):
        raise ValueError("Use nonnegative Fraction probabilities")
    if sum(distribution.values(), F(0)) != 1:
        raise ValueError("Probabilities must sum to one")
    ordered = sorted(distribution, key=date_key)
    result = []
    for l in range(1, m + 1):
        u = F(2 * l - 1, 2 * m)
        cdf = F(0)
        for d in ordered:
            cdf += distribution[d]
            if cdf >= u:
                result.append(d)
                break
    assert len(result) == m
    return tuple(result)


def gap_counterexample():
    """New two-player example: deleting the gap destroys a best response."""
    r = ((0, 0), (1, 0), (0, 0), (-1, 0))
    orig = ((None, None), (1, 3))
    dense = ((None, None), (1, 2))
    safe, _ = compress(orig)
    assert evaluate(orig, r)["gap"] == F(1, 2)
    assert evaluate(dense, r)["gap"] == 0
    assert evaluate(safe, r)["gap"] == F(1, 2)
    return True


# Entirely new fixture, NOT the historical payoff table.
# Mask bit 0 is player 1, bit 1 player 2, bit 2 player 3, bit 3 player 4.
# This explicit table deliberately includes negative, positive, and tied payoffs.
DEMO_PAYOFFS = (
    (0, 0, 0, 0),      # 0: no one
    (1, 2, -1, 0),     # 1: {1}
    (0, 1, 2, -1),     # 2: {2}
    (-1, 1, 0, 2),     # 3: {1,2}
    (2, -1, 1, 0),     # 4: {3}
    (1, 0, -1, 2),     # 5: {1,3}
    (2, -1, 0, 1),     # 6: {2,3}
    (0, 1, 0, -1),     # 7: {1,2,3}
    (-1, 0, 2, 1),     # 8: {4}
    (0, 2, 1, -1),     # 9: {1,4}
    (1, 0, -1, 2),     # 10: {2,4}
    (-1, 0, 1, 0),     # 11: {1,2,4}
    (0, 1, 2, -1),     # 12: {3,4}
    (1, -1, 0, 0),     # 13: {1,3,4}
    (0, 0, -1, 1),     # 14: {2,3,4}
    (0, 0, 0, 0),      # 15: {1,2,3,4}
)
DEMO_TICKETS = (
    (1,) * 20 + (3,) * 12 + (7,) * 16 + (None,) * 16,
    (2,) * 16 + (5,) * 24 + (9,) * 8 + (None,) * 16,
    (1,) * 8 + (4,) * 24 + (8,) * 24 + (None,) * 8,
    (3,) * 24 + (6,) * 16 + (9,) * 8 + (None,) * 16,
)


def load_input(path):
    obj = json.loads(Path(path).read_text(encoding="utf-8"))
    if not isinstance(obj, dict) or "payoffs" not in obj or "tickets" not in obj:
        raise ValueError("JSON object must contain 'payoffs' and 'tickets'")
    return normalize_payoffs(obj["payoffs"], 4), validate_tickets(obj["tickets"], 4, 64)


def print_result(tickets, payoffs, name):
    validate_tickets(tickets, 4, 64)
    result = evaluate(tickets, payoffs)
    counts, den = outcome_counts(tickets)
    print("DATASET:", name)
    print("tickets per player:", [len(row) for row in tickets])
    print("finite support:", support(tickets))
    print("joint ticket denominator:", den)
    print("first-exit mask counts (mask 0 = no exit):", counts)
    for i in range(4):
        print(f"player {i+1}: compliance={result['payoff'][i]}, best={result['best'][i]}, "
              f"gain={result['gains'][i]}, best representative dates="
              + ",".join(label(d) for d in result["best_dates"][i]))
        print("  all representative pure-date payoffs:",
              ", ".join(f"{label(t)}:{v}" for t, v in result['deviation_values'][i]))
    print("maximum unilateral limiting gain:", result["gap"])
    raw = result["gap"] * den
    if raw.denominator == 1:
        print(f"common-denominator representation: {raw.numerator}/{den}")
    else:
        print("Payoffs need an additional rational denominator; gap times ticket denominator:", raw)
    print("comparison with historical scalar:", "equal" if result["gap"] == HISTORICAL_GAP else "different")
    comp, mapping = compress(tickets)
    check = evaluate(comp, payoffs)
    assert (check["payoff"], check["best"], check["gains"]) == (
        result["payoff"], result["best"], result["gains"])
    print("gap-preserving compression verified; mapping:", mapping)
    return result


def report_history():
    print("HISTORICAL METADATA ONLY; NO ORIGINAL INPUT TABLE OR TICKET LISTS AVAILABLE")
    print("source dates: 2026-12-03 and 2026-12-08 conversation summaries")
    print("source locator: https://chatgpt.com/c/6b10e52b-97b4-83e9-b615-921159b4ffe6?messageId=f1e4feb2-7b4e-4525-8b63-56ba8c1b4171")
    print("64 equally weighted tickets per player; finite support:", HISTORICAL_SUPPORT)
    print("reported best deviation dates:", HISTORICAL_BEST_DATES)
    print("reported approximate individual gains:", HISTORICAL_REPORTED_GAINS)
    print("reported q values (definition not recovered):", HISTORICAL_REPORTED_Q)
    print("reported candidate gap: 124640/16777216 =", HISTORICAL_GAP)
    print("exact terminating decimal: 0.0074291229248046875")
    print("64^4 =", 64 ** 4)
    print("This is arithmetic on a recovered scalar, not a reproduction of the historical game.")


def self_test():
    rng = random.Random(20261209)
    assert 64 ** 4 == 16777216
    assert HISTORICAL_GAP == F(3895, 524288)
    gap_counterexample()
    ncases = 120
    date_universe = (1, 2, 3, 6, 9, None)
    for _ in range(ncases):
        n = rng.randint(1, 4)
        m = rng.randint(1, 5)
        tickets = tuple(tuple(rng.choice(date_universe) for _ in range(m)) for _ in range(n))
        payoffs = tuple(tuple(F(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(n))
                        for _ in range(1 << n))
        assert outcome_counts(tickets) == brute_counts(tickets)
        result = evaluate(tickets, payoffs)
        comp, _ = compress(tickets)
        result_c = evaluate(comp, payoffs)
        assert outcome_counts(tickets) == outcome_counts(comp)
        assert (result["payoff"], result["best"], result["gains"]) == (
            result_c["payoff"], result_c["best"], result_c["gains"])
        for i in range(n):
            # A direct brute enumeration of every finite date through 10,
            # including all gap dates, and infinity, without representative classes.
            candidates = tuple(range(1, 11)) + (None,)
            direct = []
            for t in candidates:
                modified = list(tickets)
                modified[i] = (t,)
                c, den = brute_counts(tuple(modified))
                direct.append(sum((F(w, den) * payoffs[k][i] for k, w in enumerate(c)), F(0)))
            assert max(direct) == result["best"][i]
        # Test the CDF quantization and regret bound against exact larger lotteries.
        orig = tuple(tuple(rng.choice(date_universe) for _ in range(13)) for _ in range(n))
        q = []
        for row in orig:
            dist = {d: F(c, len(row)) for d, c in Counter(row).items()}
            qq = midpoint_tickets(dist, m)
            for t in range(0, 11):
                fo = F(sum(d is not None and d <= t for d in row), len(row))
                fq = F(sum(d is not None and d <= t for d in qq), len(qq))
                assert abs(fo - fq) <= F(1, 2*m)
            q.append(qq)
        old_result = evaluate(orig, payoffs)
        new_result = evaluate(tuple(q), payoffs)
        R = max(max(row[i] for row in payoffs) - min(row[i] for row in payoffs) for i in range(n))
        assert abs(old_result["gap"] - new_result["gap"]) <= F((2*n-1), m) * R
    print(f"SELF-TEST PASS: {ncases} exact random cases, all count/response/compression/CDF/bound checks passed")
    print("Gap-deletion counterexample: original 1/2, dense compression 0, safe compression 1/2")
    print("Historical scalar arithmetic checked, not historical model reproduction.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--history", action="store_true", help="report recovered historical metadata only")
    group.add_argument("--demo", action="store_true", help="evaluate the NEW four-player fixture")
    group.add_argument("--input", metavar="JSON", help="evaluate a supplied four-player 64-ticket input")
    group.add_argument("--self-test", action="store_true", help="run independent exact checks")
    group.add_argument("--write-demo", metavar="JSON", help="write the NEW fixture to a JSON file")
    parser.add_argument("--expect-historical", action="store_true",
                        help="with --input only: compare recovered support and scalar, not authenticate provenance")
    args = parser.parse_args()
    if args.expect_historical and not args.input:
        parser.error("--expect-historical is permitted only with --input")
    if args.history:
        report_history()
    elif args.self_test:
        self_test()
    elif args.write_demo:
        obj = {"provenance": "NEW DEMONSTRATION FIXTURE; NOT HISTORICAL", "payoffs": DEMO_PAYOFFS,
               "tickets": DEMO_TICKETS}
        Path(args.write_demo).write_text(json.dumps(obj, indent=2) + "\n", encoding="utf-8")
        print("Wrote NEW demonstration fixture to", args.write_demo)
    elif args.demo:
        print_result(DEMO_TICKETS, normalize_payoffs(DEMO_PAYOFFS, 4), "NEW DEMO, NOT HISTORICAL")
    else:
        r, t = load_input(args.input)
        result = print_result(t, r, "USER-SUPPLIED INPUT; PROVENANCE NOT AUTHENTICATED")
        if args.expect_historical:
            if tuple(support(t)) != HISTORICAL_SUPPORT:
                raise SystemExit("MISMATCH: finite support differs from recovered history")
            if result["gap"] != HISTORICAL_GAP:
                raise SystemExit("MISMATCH: exact candidate gap differs from recovered history")
            # A reported date may be inside a gap; test its exact payoff directly.
            for i, d in enumerate(HISTORICAL_BEST_DATES):
                if pure_deviation(t, r, i, d) != result["best"][i]:
                    raise SystemExit(f"MISMATCH: player {i+1} reported date is not a best response")
            print("Recovered support, scalar and four best dates match this input exactly.")
            print("This does not authenticate the input as the lost historical table.")


if __name__ == "__main__":
    main()
