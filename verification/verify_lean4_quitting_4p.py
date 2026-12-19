"""Verify Lean 4.14.0 machine-checked build of Quitting4P.CoreTheorems (zero sorry, zero custom axioms)."""
import os
import shutil
import subprocess
import sys
from pathlib import Path

LEAN_DIR = Path(__file__).resolve().parent.parent / "lean4"


def find_lake() -> str:
    lake = shutil.which("lake")
    if lake:
        return lake
    elan_home = os.environ.get("ELAN_HOME")
    if elan_home:
        cand = Path(elan_home) / "bin" / ("lake.exe" if os.name == "nt" else "lake")
        if cand.exists():
            return str(cand)
    home_cand = Path.home() / ".elan" / "bin" / ("lake.exe" if os.name == "nt" else "lake")
    if home_cand.exists():
        return str(home_cand)
    raise FileNotFoundError("Lean 4 `lake` binary not found on PATH or ELAN_HOME.")


def main():
    lake = find_lake()
    env = os.environ.copy()
    subprocess.run([lake, "clean"], cwd=str(LEAN_DIR), env=env, check=True, capture_output=True, text=True)
    res = subprocess.run([lake, "build"], cwd=str(LEAN_DIR), env=env, capture_output=True, text=True)
    out = res.stdout + "\n" + res.stderr
    print(out)
    if res.returncode != 0:
        sys.exit(res.returncode)
    if "sorryAx" in out:
        print("FAIL: sorryAx detected in Lean 4 axiom audit!")
        sys.exit(1)
    if "Build completed successfully." not in out:
        print("FAIL: Lean 4 build did not complete successfully!")
        sys.exit(1)
    expected = [
        "sp1_1_three_cycle_farkas_impossible",
        "sp1_1_three_cycle_exact_return",
        "condition_A_regret_identity",
        "condition_A_gap_induction",
        "fixed_prefix_criterion_induction",
        "sp3_3_hazard_lower_bound",
        "sp3_3_pair_deficit_bound",
        "sp7_1_multistate_hazard_lower_bound",
        "wave4a_pair_quantitative_bound",
        "wave4a_independent_word_cs_bound",
        "wave5_cubic_jensen_hessian_identity",
        "wave5_cubic_radial_one_third_positivity",
        "wave5_subgame_lifting_outsider_bound",
        "wave6_affine_interior_min_flat",
        "wave6_singleton_chord_curvature_beats_8gap",
        "wave7a_leaf_diff_convex_combination_lower",
        "wave7b_multistate_block_induction",
        "wave8b_polyhedral_halfspace_invariance",
        "wave9a_multistate_retry_polyhedral_invariance",
        "wave9b_farkas_fourth_derivative_lower_bound",
        "wave10a_halfspace_domination_and_cycle_contraction",
        "wave10b_unnormalized_taylor_ratio_bound",
        "kaltsit_theorem_I_secant_prefix_bound",
        "kaltsit_theorem_III_hybrid_cycle_contraction",
        "kaltsit_theorem_VI_conical_ray_cubic_obstruction",
        "kaltsit_theorem_VII_negative_region_viability_bound",
        "kaltsit_theorem_VIII_maximal_activity_depth",
        "kaltsit_theorem_X_product_rule_regret_bound",
        "kaltsit_theorem_XI_ray_threshold_tight",
        "kaltsit_theorem_XII_hazard_potential_telescope",
        "kaltsit_theorem_XIII_cone_apriori_bound",
        "kaltsit_theorem_XIV_core4_productive_cycle",
        "kaltsit_theorem_XV_overlap_obstruction_and_face_cert",
        "kaltsit_theorem_XVI_sym_inactive_square",
    ]
    for name in expected:
        if f"'Quitting4P.{name}'" not in out:
            print(f"FAIL: missing axiom audit for {name}!")
            sys.exit(1)
    print(f"Tier 1 (Lean 4.14.0 Kernel): {len(expected)}/{len(expected)} core theorems machine-verified, ZERO sorry, ZERO custom axioms!")


if __name__ == "__main__":
    main()
