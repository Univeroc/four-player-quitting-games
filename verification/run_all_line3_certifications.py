"""Master Reproducible Verification Runner for Four-Player and General Quitting Games.
Runs all 49 Tier 1 (Lean 4.14.0), Tier 2 (Exact Rational / SymPy / Bernstein), and
Tier 3 (Z3 SMT / Outward-Rounded Interval Arithmetic) certification scripts in sequence.
"""
import os
import subprocess
import sys
import time
from pathlib import Path

PY = sys.executable
DIR = Path(__file__).resolve().parent

CHECKS = [
    ("1. ChatGPT R2 Analytic Theorems (Core4 minors, V-dot=-1-V, L_i(d))", "verify_chatgpt_r2_theorems.py"),
    ("2. Farkas Cone-Cutting (M1 {1,3,4} step 13) & Dual Barrier Checks",   "verify_farkas_and_dual_barrier.py"),
    ("3. Codex Round-4 Lemma 5.1 Certificates (7/7: Thm 1-3, Sec 7.2 K=3)", "verify_lemma51.py"),
    ("4. SM13_ND_HF1_3111_AllExp Exact Fraction(0,1) H=1 K=1 Proof",        "certify_sm13_exact_zero.py"),
    ("5. Theorem 3.1' Symbolic Proof (theta*=0 => E_1=0) & 6-Core Audit",   "verify_theorem31_prime_and_6cores.py"),
    ("6. Monster_2 Rigorous Interval Proof d_*(Monster_2) = 0 (mpmath.iv)", "interval_certify_monster2_zero.py"),
    ("7. Monster_1 Rigorous Interval Proof d_*(Monster_1) = 0 (TM31 iv)",   "interval_certify_monster1_zero.py"),
    ("8. Theorems 6.1-6.7 SymPy & Exact-Rational Verification (all n>=2)",  "verify_theorems6_exterior_invariance.py"),
    ("9. Theorems 7.0, 7A, 7B, 7C (Z3 unsat + SymPy, all n>=2)",            "verify_positive_bonus_extension.py"),
    ("10. Theorem 8A (Acyclic / Tournament Bonus, Corner-Brouwer Z3)",      "verify_theorem8a_acyclic_bonus.py"),
    ("11. Theorem 8.1 (General Period-3 Cycle & Gamma_trap Exact 0-eq)",    "verify_theorem8_period3_pincer.py"),
    ("12. Theorems 8B-8G (Forced-Nash, Tight-Row, Subsidy, Jensen, Z3)",    "verify_theorems8_b_to_g_and_traps.py"),
    ("13. Sub-Coalition Decoupling (Thm 9A), n=3 Pure H1 & Core4_PureH1",   "verify_frontier_theorems8.py"),
    ("14. Core4_PureH1 (Monster_6) Rigorous Interval Proof d_* = 0 (iv)",   "interval_certify_core4_pureh1_zero.py"),
    ("15. Theorems 9B & 9C (Pure-Analytic Saddle Loop & Clique Subsidy)",   "verify_theorem9b_9c.py"),
    ("16. Condition (A) / Pure-H1 All-n Strip & 9B Counterexample (Z3)",    "verify_forced_quit_review.py"),
    ("17. Positive-Index Criterion (P) Elimination & Z3 Audit (all n>=2)",  "verify_positive_index.py"),
    ("18. Polynomial Dual Equivalence & 11/15 SC Graph Audit (Z3)",         "verify_lemma51_polynomial.py"),
    ("19. 10 Archived deg0_true_hard Exact Stationary 0-eq Witnesses",      "verify_deg0_stationary.py"),
    ("20. Core4 Return & Repaired Theorem 9B Odds-Ratio Bounds (Z3)",       "verify_core4_return.py"),
    ("21. Core4 Period-3 Bridge [14],[3],[2] & a=6 Obstruction (5x Z3)",    "verify_core4_period3_bridge.py"),
    ("22. HF5 6-Core Triple-Face Classification & #7 Rational Bounds",      "verify_hf5_faces.py"),
    ("23. SP1 Full 218-Digraph Reduction (197/218 Closed, 24x Z3 unsat)",   "verify_sp1_full_graph_reduction.py"),
    ("24. Wave 2: HF5 #7 71D Interval Return (8/8) & Unbounded-a Bridge",   "verify_sp3_sp4_switching.py"),
    ("25. Wave 3: SP3.3 Multi-Down-Player (U) & 12 Non-SC Exact Audit",     "verify_sp33_down_player_and_nonsc.py"),
    ("26. Wave 4B: SP7.1 Multistate Cycle SP3.3 Lift (22 supports + Z3)",   "verify_sp7_multistate_cycle_sp33.py"),
    ("27. Lean 4.14.0 Kernel Formalization (34/34 Core Theorems, 0 sorry)", "verify_lean4_quitting_4p.py"),
    ("28. Wave 4A: Dynamic-Floor SP3.3, Quadratic Dual & Word Bound (Z3)",  "verify_wave4a_dynamic_floor_and_dual.py"),
    ("29. Wave 5: SC Residual Obstructions (20/21) & Graph 694 Dichotomy",  "verify_wave5_sc8_and_694_dichotomy.py"),
    ("30. Wave 5: 4D Cubic Dual, Strict-Kink Sunspot & Subgame Lifting",    "verify_wave5_cubic_kink_and_lift.py"),
    ("31. Wave 6B-1: Singleton-Chord Curvature, Diag-Cubic & Core4 Witness","verify_wave6b1_cubic_exclusion.py"),
    ("32. Wave 6B-2: Upper-Set Floor Separation & 21/21 Graph 694 Sharpness","verify_wave6b2_upperset_and_694.py"),
    ("33. Wave 7A: All-35 Interior-Min Mixed Cubic Exclusion & Collision Dual","verify_wave7a_interior_cubic.py"),
    ("34. Wave 7B: Multistate Upper-Set Lift & 60D Open Graph 595 Family",  "verify_wave7b_multistate_upperset.py"),
    ("35. Wave 8B: Polyhedral Half-Space Criterion & 60D Open Core4 Ball",  "verify_wave8b_polyhedral_and_core4.py"),
    ("36. Wave 9A: Multistate Polyhedral Lift & 60D Open Graph 694 Ball",   "verify_wave9a_graph694_and_multistate_polyhedral.py"),
    ("37. Wave 9B: Bare Degree-4 on SC 670 (12D/60D Ball) & SC 755 Jump",   "verify_wave9b_sc670_sc755_deg4.py"),
    ("38. Wave 10A: Return-Equation Corner Theorem & Code 660 Separation",  "verify_wave10a_nonsc_closure.py"),
    ("39. Wave 10B: Unnormalized NO-(U) Core4 Cubic Exclusion (50 Cells)",  "verify_wave10b_unnormalized_cubic.py"),
    ("40. Kal'tsit Theorems I-II (Wave 11: Rounding, 2D Obstruction, 13-Class)", "verify_wave11_task3.py"),
    ("41. Kal'tsit Theorems III-V (Wave 12: Hybrid 625 Open & Neg-Cut 625/660)", "verify_wave12_hybrid_jump_drift.py"),
    ("42. Kal'tsit Theorems VI-VII (Wave 13: All-21 Ray C^4 & 60D Neg-Cut)",    "verify_wave13_kaltsit6_7.py"),
    ("43. Kal'tsit Theorems VIII & X (Wave 14: NC Selection, (BE) & LCP)",      "verify_wave14_kaltsit8_10.py"),
    ("44. Kal'tsit Theorem IX (Wave 14: 60D TRUE_SUPER660 & Period-6 Cycle)",   "verify_wave14_kaltsit9_code660.py"),
    ("45. Kal'tsit Theorems XI-XII (Wave 15: Core4 Deg-4 Sharpness & Escapes)", "verify_wave15_kaltsit11_12.py"),
    ("46. Kal'tsit Theorem XIII (Wave 16: 660 Cone Index & Krawczyk Cycle)",    "verify_wave16_kaltsit13_cone_index.py"),
    ("47. Kal'tsit Theorem XIV (Wave 16: Core4 3-Cycle & Comp-660 Index)",      "verify_wave16_kaltsit14_core4_and_660.py"),
    ("48. Kal'tsit Theorem XV (Wave 17: 660 Subcases IIa-IIb & 60D Ball)",      "verify_wave17_kaltsit15_subcase_II.py"),
    ("49. Kal'tsit Theorem XVI (Wave 18: Sym 660 Closure & Asym Obstructions)", "verify_wave18_kaltsit16_zero_outsider_660.py"),
]

def main():
    start_idx = 0
    if len(sys.argv) >= 3 and sys.argv[1] == "--from":
        start_idx = max(0, int(sys.argv[2]) - 1)
    selected = CHECKS[start_idx:]
    env = os.environ.copy()
    t_all = time.time()
    passed = 0
    print("=" * 88)
    print("FOUR-PLAYER & GENERAL QUITTING GAMES — MASTER CERTIFICATION SUITE (49 CHECKS)")
    print("=" * 88)
    for label, script in selected:
        path = DIR / script
        if not path.exists():
            print(f"[SKIP] {label}: missing {script}")
            continue
        t0 = time.time()
        res = subprocess.run([PY, "-u", "-B", str(path)], cwd=str(DIR), env=env, capture_output=True, text=True)
        dt = time.time() - t0
        ok = (res.returncode == 0)
        status = "PASS" if ok else "FAIL"
        if ok:
            passed += 1
        print(f"[{status}] ({dt:5.1f}s) {label}")
        if not ok:
            print("  --- STDERR ---")
            print(res.stderr[-800:])
    print("=" * 88)
    print(f"TOTAL PASSED: {passed}/{len(selected)} in {time.time()-t_all:.1f}s")
    print("=" * 88)
    sys.exit(0 if passed == len(selected) else 1)


if __name__ == "__main__":
    main()
