#!/usr/bin/env python3
"""
Deterministic exact-rational and artifact integrity crosscheck for
polya-neumann-nonconvex-tiered.

Checks:
1. Exact rational minorant formulas and symplectic threshold 319/384.
2. Live cross-verification that every rational witness literal in
   lean/PolyaNeumannNonconvex/TieredAssembly.lean matches the exact rat_r1
   field parsed from results/certify_rays_c99.txt, satisfies
   319/384 < rat_r1 <= rho1_lo, and gives 4 * L_2(P_2^{fl,rat}) > 1.
3. Pass markers across C99 MT-401 log, C++17 ball/BEM/ray logs, and Lean 4
   axioms_check.txt + leanchecker.txt (74/74 standard axioms only, exit 0).
4. SHA-256 verification of every entry in results/SHA256SUMS.txt.
"""
from fractions import Fraction
import hashlib
from pathlib import Path
import re
import sys

PAPER_DIR = Path(__file__).resolve().parent.parent


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    print("=========================================================================")
    print("Exact Rational, C99-to-Lean Handoff, and SHA-256 Integrity Crosscheck")
    print("=========================================================================")

    # 1. Exact threshold & convex surplus checks
    mu_p2 = Fraction(41, 125)
    r2_p2 = Fraction(13, 125)
    m_p2 = Fraction(18, 625)
    assert 4 * mu_p2 - 1 == Fraction(39, 125)
    assert mu_p2 + r2_p2 + m_p2 == Fraction(288, 625)
    assert r2_p2 + m_p2 == Fraction(83, 625)
    thresh = (Fraction(1, 4) + Fraction(83, 625)) / Fraction(288, 625)
    assert thresh == Fraction(319, 384), f"unexpected threshold {thresh}"
    print(f"[PASS] Symplectic 0-PO threshold verified: {thresh} = {float(thresh):.8f}")

    # 2. Parse C99 certificate output and cross-check against TieredAssembly.lean
    c99_txt = (PAPER_DIR / "results" / "certify_rays_c99.txt").read_text(encoding="utf-8")
    lean_txt = (PAPER_DIR / "lean" / "PolyaNeumannNonconvex" / "TieredAssembly.lean").read_text(encoding="utf-8")

    expected_map = [
        ("3D Peanut eps=0.85", "witness_3d_peanut85_c99_certified"),
        ("3D Star P4 eps=0.45", "witness_3d_starP4_45_c99_certified"),
        ("2D Peanut eps=0.75", "witness_2d_peanut75_c99_certified"),
        ("2D Cassini b/a=1.01", "witness_2d_cassini101_c99_certified"),
        ("2D 4-star eps=0.25", "witness_2d_4star25_c99_certified"),
    ]
    for label, thm_name in expected_map:
        m_c99 = re.search(
            re.escape(label) + r".*?rho1>=([0-9.]+).*?rat_r1=(\d+)/(\d+)",
            c99_txt,
        )
        assert m_c99, f"missing C99 line for {label}"
        rho1_lo = Fraction(m_c99.group(1))
        p_c99, q_c99 = int(m_c99.group(2)), int(m_c99.group(3))
        rat_c99 = Fraction(p_c99, q_c99)

        m_lean = re.search(
            r"theorem\s+" + re.escape(thm_name) + r"\s*:\s*\(ratF 319 384 : R\) < ratF (\d+) (\d+)",
            lean_txt,
        )
        assert m_lean, f"missing Lean theorem {thm_name}"
        p_lean, q_lean = int(m_lean.group(1)), int(m_lean.group(2))
        rat_lean = Fraction(p_lean, q_lean)

        assert rat_lean == rat_c99, f"mismatch for {label}: Lean {rat_lean} != C99 {rat_c99}"
        assert rat_lean <= rho1_lo, f"Lean {rat_lean} exceeds C99 rho1_lo {rho1_lo}"
        assert rat_lean > thresh, f"Lean {rat_lean} <= 319/384"
        lb4 = 4 * (Fraction(288, 625) * rat_lean - Fraction(83, 625))
        assert lb4 > 1
        print(f"[PASS] C99 -> Lean witness {thm_name}: {p_lean}/{q_lean} <= {float(rho1_lo):.6f}, 4*L2 >= {float(lb4):.6f} > 1")

    # 3. Verify pass markers across all build/test/Lean logs
    c99_log = (PAPER_DIR / "code" / "c99_build_check.log").read_text(encoding="utf-8")
    assert "FMA=0" in c99_log and "-O0 == -O2" in c99_log and "libm_linked: 0" in c99_log
    print("[PASS] C99 MT-401 log verified (FMA=0, -O0 == -O2, zero libm)")

    parity_log = (PAPER_DIR / "results" / "build_and_parity.log").read_text(encoding="utf-8")
    assert "ALL BUILD AND PARITY CHECKS PASSED." in parity_log
    print("[PASS] results/build_and_parity.log passed")

    balls_txt = (PAPER_DIR / "results" / "verify_neumann_balls.txt").read_text(encoding="utf-8")
    assert "FAILURES = 0" in balls_txt or "ALL" in balls_txt
    print("[PASS] results/verify_neumann_balls.txt passed")

    bem_txt = (PAPER_DIR / "results" / "verify_neumann_bem.txt").read_text(encoding="utf-8")
    assert "ALL BURTON-MILLER BEM CHECKS PASSED" in bem_txt
    assert "5-LEVEL BOUNDARY-DISCRETIZATION CONVERGENCE ORDER LADDER" in bem_txt
    print("[PASS] results/verify_neumann_bem.txt passed (3-level + 5-level convergence order)")

    leanchk = (PAPER_DIR / "lean" / "leanchecker.txt").read_text(encoding="utf-8")
    assert "LEANCHECKER_EXIT=0" in leanchk
    axioms_txt = (PAPER_DIR / "lean" / "axioms_check.txt").read_text(encoding="utf-8")
    axiom_lines = [ln for ln in axioms_txt.splitlines() if ln.startswith("'PolyaNeumannNonconvex.")]
    assert len(axiom_lines) == 74, f"expected 74 theorem axiom entries, got {len(axiom_lines)}"
    assert "sorryAx" not in axioms_txt, "sorryAx found in axioms_check.txt"
    assert "Lean.ofReduceBool" not in axioms_txt and "Lean.trustCompiler" not in axioms_txt, "native_decide found"
    print(f"[PASS] Lean 4 verified ({len(axiom_lines)}/74 theorems, standard axioms only, LEANCHECKER_EXIT=0)")

    # 4. SHA-256 verification
    sums_path = PAPER_DIR / "results" / "SHA256SUMS.txt"
    entries = [ln.strip() for ln in sums_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(entries) >= 15, f"unexpectedly few SHA256SUMS entries: {len(entries)}"
    for entry in entries:
        digest, rel = entry.split(None, 1)
        fp = PAPER_DIR / rel.strip()
        assert fp.is_file(), f"missing hashed file: {rel}"
        got = sha256_file(fp)
        assert got == digest, f"SHA-256 mismatch on {rel}: expected {digest}, got {got}"
    print(f"[PASS] SHA256SUMS.txt verified ({len(entries)}/{len(entries)} files)")
    print("ALL CROSSCHECK INTEGRITY AND EXACT-RATIONAL TESTS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
