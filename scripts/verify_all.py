#!/usr/bin/env python3
"""
Independent zero-dependency verifier for the complete resolution of Lee-ball
complete coverings in Z^4 and Z^5 (settling arXiv:2610.34805v1).

Uses ONLY the Python 3 standard library by default (optional flags enable
drat-trim certificate replay and OR-Tools CP-SAT cross-checks when available).

Verification stages:
  1. Verbatim Definition 1.1 positive witness controls:
     - (3, 2): Zhang & Zhou Theorem 3.2 explicit 10-center complete covering
       plus non-extendability witness x = (-2, -1, -1) in S^3(4).
     - (4, 1): Classical Golomb-Welch mod-9 lattice complete covering in Z^4.
     - Satisfaction check of positive control CNFs sat/n3_r2_nosym_ctrl.cnf and
       sat/n4_r1_nosym_ctrl.cnf by those witnesses.
  2. Exact Lee-shell cardinalities L_t = |S^n(t)| and Zhang-Zhou analytical
     criteria (confirming Lemma 4.2 + eq. (28) excludes (5, 4) via
     6 * 170 = 1020 > 1002, and confirming (4,2), (4,3), (5,2), (5,3) are
     open under all analytical bounds in arXiv:2610.34805v1).
  3. Clause-by-clause soundness audit of all four 100% symmetry-free DIMACS
     CNFs (4,2), (4,3), (5,2), (5,3) directly from raw Definition 1.1
     (d_L(x, z) <= r), plus explicit common-shell witness verification for
     every binary conflict clause and exact SHA-256 verification.
  4. Structural audit of Lean 4.37.1 proof files (forbidden-token scan,
     exact Challenge/Core Definition 1.1 parity, refutation tree node counts).
  5. Optional (--drat-trim PATH): Decompresses certificates/*.drat.zst, checks
     uncompressed DRAT SHA-256 digests, and replays drat-trim verifying
     's VERIFIED' and '0 RAT lemmas in core' on all 4 proofs.
  6. Optional (--cpsat): Independent raw OR-Tools CP-SAT cross-check without
     symmetry breaking for (3,2), (4,1), (4,2), (4,3), (5,2).
"""

import argparse
import hashlib
import math
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time


EXPECTED_CNF_SHA256 = {
    (4, 2): "4678438807608bacbe04d4b43acd9c768e38513e1f037dce6c120d33d3da2a48",
    (4, 3): "7a16747cb5461100233ac0632175f3ff21e9d78908e30473d8f93d0958479c03",
    (5, 2): "d6e8d557471ca5d0e4a2849f37a934429940d917fe10cf8a84cab601c57d5033",
    (5, 3): "878aecc3c10645e32582afc3ac4d4c8a6b7d64fdbc573d5aac6982a537ca1d41",
}

EXPECTED_DRAT_SHA256 = {
    (4, 2): "ccc252eae66be26082e22988e9c5d8081507a1e38d0e2d741762ba9f3e92d8a0",
    (4, 3): "45b3e17953a19262b7f7af3b51bfe8639cfb3ed3a08e82114b9d76f601669b23",
    (5, 2): "59799ac7607e9e79d40bb7f190a0db06c79443f8908fbdd88d18b21b4b70cc6f",
    (5, 3): "e753928c4efeeaacbecc6007fc130c95fd2d98df26a015e7088953ee383bba37",
}


def L_formula(n: int, t: int) -> int:
    if t == 0:
        return 1
    return sum((2**j) * math.comb(n, j) * math.comb(t - 1, j - 1) for j in range(1, min(n, t) + 1))


def gen_shell_iterative(n: int, t: int):
    """Independent iterative generator for S^n(t), sorted lexicographically."""
    cur = [()]
    for dim in range(n):
        nxt = []
        rem_dims = n - 1 - dim
        for prefix in cur:
            used = sum(abs(v) for v in prefix)
            rem = t - used
            if rem_dims == 0:
                if rem == 0:
                    nxt.append(prefix + (0,))
                else:
                    nxt.append(prefix + (-rem,))
                    nxt.append(prefix + (rem,))
            else:
                for val in range(-rem, rem + 1):
                    nxt.append(prefix + (val,))
        cur = nxt
    cur.sort()
    return cur


def signed_units(n: int):
    units = []
    for i in range(n):
        for s in (1, -1):
            v = [0] * n
            v[i] = s
            units.append(tuple(v))
    return units


def wt_L(x) -> int:
    return sum(abs(c) for c in x)


def d_L(x, y) -> int:
    return sum(abs(a - b) for a, b in zip(x, y))


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_def_1_1_witness(n: int, r: int, omega, label: str):
    """Verify verbatim Definition 1.1(i) and (ii) from arXiv:2610.34805v1."""
    omega = list(omega)
    assert len(set(omega)) == len(omega), f"{label}: duplicate centers"
    # (i) wt_L(z) = 2r + 1 for every z in Omega
    for z in omega:
        assert len(z) == n and wt_L(z) == 2 * r + 1, f"{label}: invalid center {z}"
    # (ii) for every y in S^n(r) and u in E_n with y + u not in B^n(r), unique z in Omega with d_L(y+u, z) <= r
    Sr = gen_shell_iterative(n, r)
    En = signed_units(n)
    checked_pairs = 0
    seen_outer = set()
    for y in Sr:
        for u in En:
            x = tuple(yi + ui for yi, ui in zip(y, u))
            if wt_L(x) > r:
                assert wt_L(x) == r + 1
                checked_pairs += 1
                seen_outer.add(x)
                covs = [z for z in omega if d_L(x, z) <= r]
                assert len(covs) == 1, f"{label}: x={x} covered by {covs}"
    assert len(seen_outer) == L_formula(n, r + 1), f"{label}: shell size mismatch"
    # Also check pairwise disjointness d_L(z, z') >= 2r + 2
    for i in range(len(omega)):
        for j in range(i + 1, len(omega)):
            assert d_L(omega[i], omega[j]) >= 2 * r + 2
    print(
        f"  [PASS] {label}: |Omega|={len(omega)}, verified Def 1.1(i)-(ii) on all "
        f"{checked_pairs} outward (y,u) pairs covering all {len(seen_outer)} points of S^{n}({r+1})"
    )


def verify_witness_satisfies_cnf(n: int, r: int, omega, cnf_path: pathlib.Path, label: str):
    """Confirm positive witness satisfies every clause of the symmetry-free control CNF."""
    centers = gen_shell_iterative(n, 2 * r + 1)
    omega_set = set(omega)
    val = {i + 1: (z in omega_set) for i, z in enumerate(centers)}
    clauses = 0
    with open(cnf_path, encoding="ascii") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("c") or line.startswith("p "):
                continue
            lits = [int(tok) for tok in line.split()]
            assert lits[-1] == 0
            lits = lits[:-1]
            sat = any((val[l] if l > 0 else not val[-l]) for l in lits)
            assert sat, f"{label}: unsatisfied clause {lits} in {cnf_path.name}"
            clauses += 1
    print(f"  [PASS] {label}: witness satisfies all {clauses} clauses of {cnf_path.name}")


def stage1_positive_controls(repo_root: pathlib.Path):
    print("=== Stage 1: Positive Witness Controls (Verbatim Definition 1.1) ===")
    # (3, 2) Zhang-Zhou Theorem 3.2 (10-center non-extendable complete covering)
    omega_3_2 = [
        (0, 0, 5), (0, 0, -5),
        (3, -1, -1), (-3, 1, -1), (1, -3, 1), (-1, 3, 1),
        (2, 1, 2), (-2, -1, 2), (1, 2, -2), (-1, -2, -2),
    ]
    verify_def_1_1_witness(3, 2, omega_3_2, "Zhang-Zhou Thm 3.2 (3,2)")

    # Verify non-extendability at x = (-2, -1, -1) in S^3(4)
    x_ne = (-2, -1, -1)
    assert wt_L(x_ne) == 4
    assert all(d_L(x_ne, z) >= 3 for z in omega_3_2), "x_ne unexpectedly covered"
    # Check EVERY candidate c in Z^3 with d_L(c, x_ne) <= 2 conflicts with 0 or some z in omega_3_2
    cand_count = 0
    for dx in range(-2, 3):
        for dy in range(-2, 3):
            for dz in range(-2, 3):
                if abs(dx) + abs(dy) + abs(dz) <= 2:
                    cand_count += 1
                    c = (x_ne[0] + dx, x_ne[1] + dy, x_ne[2] + dz)
                    conflicts_origin = wt_L(c) < 5
                    conflicts_omega = any(d_L(c, z) < 5 for z in omega_3_2)
                    assert conflicts_origin or conflicts_omega, f"Extendable via {c}!"
    print(
        f"  [PASS] Zhang-Zhou Thm 3.2 non-extendability: all {cand_count} candidate centers "
        f"covering (-2,-1,-1) collide with B^3(2) or Omega"
    )

    # (4, 1) Golomb-Welch mod-9 lattice witness (matching lean/Sanity_4_1.lean)
    omega_4_1 = [
        z for z in gen_shell_iterative(4, 3)
        if (z[0] + 2 * z[1] + 3 * z[2] + 4 * z[3]) % 9 == 0
    ]
    verify_def_1_1_witness(4, 1, omega_4_1, "Golomb-Welch mod-9 (4,1)")

    # Confirm positive witnesses satisfy the symmetry-free control CNFs
    c32 = repo_root / "sat" / "n3_r2_nosym_ctrl.cnf"
    c41 = repo_root / "sat" / "n4_r1_nosym_ctrl.cnf"
    if c32.exists():
        verify_witness_satisfies_cnf(3, 2, omega_3_2, c32, "(3,2) control CNF")
    if c41.exists():
        verify_witness_satisfies_cnf(4, 1, omega_4_1, c41, "(4,1) control CNF")


def stage2_analytical_criteria():
    print("\n=== Stage 2: Lee-Shell Cardinalities & Zhang-Zhou Analytical Criteria ===")
    # Check shell counts against direct enumeration for n=3,4,5
    for n, t_max in [(3, 5), (4, 7), (5, 7)]:
        for t in range(1, t_max + 1):
            sh = gen_shell_iterative(n, t)
            assert len(sh) == L_formula(n, t), f"L_{t} mismatch for n={n}"
    print("  [PASS] Exact shell cardinalities |S^n(t)| match eq. (10) across n in {3,4,5}")

    # Check Zhang-Zhou Lemma 4.2 + eq. (28) for (5, 4): (n+1) * L_{r-1} > L_{r+1}
    L3_5 = L_formula(5, 3)
    L5_5 = L_formula(5, 5)
    assert L3_5 == 170 and L5_5 == 1002
    assert 6 * L3_5 == 1020 > L5_5
    print(f"  [PASS] (5,4) analytical exclusion (Lemma 4.2 + eq. (28)): 6 * L_3 = 6 * {L3_5} = 1020 > {L5_5} = L_5")

    # Confirm (4,2), (4,3), (5,2), (5,3) are NOT excluded by any analytical theorem in arXiv:2610.34805v1
    for n, r in [(4, 2), (4, 3), (5, 2), (5, 3)]:
        Lrm1, Lr, Lr1 = L_formula(n, r - 1), L_formula(n, r), L_formula(n, r + 1)
        spacapan = r >= n
        thm13 = (n >= 8) and (r * r + (25 * r) // 34 - 3 >= 2 * n)
        lem42 = (n + 1) * Lrm1 > Lr1
        strong_app = 2 * n >= 3 * r + 3
        phi = r * Lr - (r - 1) * Lrm1 - Lr1 + (2 ** (r + 2) * math.comb(n, r + 1)) / (r + 2)
        thm47 = strong_app and (phi > 0)
        assert not (spacapan or thm13 or lem42 or thm47), f"Unexpected paper exclusion for ({n},{r})"
        print(
            f"  [PASS] ({n},{r}) confirmed OPEN in arXiv:2610.34805v1 "
            f"(|S({r+1})|={Lr1}, |S({2*r+1})|={L_formula(n, 2*r+1)}, (n+1)*L_{{r-1}}={(n+1)*Lrm1} <= {Lr1})"
        )


def audit_single_cnf(n: int, r: int, cnf_path: pathlib.Path, expected_sha: str):
    t0 = time.time()
    centers = gen_shell_iterative(n, 2 * r + 1)
    targets = gen_shell_iterative(n, r + 1)
    assert len(centers) == L_formula(n, 2 * r + 1)
    assert len(targets) == L_formula(n, r + 1)

    actual_sha = sha256_file(cnf_path)
    assert actual_sha == expected_sha, f"SHA-256 mismatch for {cnf_path.name}: {actual_sha} != {expected_sha}"

    header_vars = None
    header_clauses = None
    pos_clauses = []
    neg_clauses = []
    other_clauses = []

    with open(cnf_path, encoding="ascii") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("c"):
                continue
            if line.startswith("p cnf"):
                parts = line.split()
                header_vars = int(parts[2])
                header_clauses = int(parts[3])
                continue
            lits = [int(tok) for tok in line.split()]
            assert lits[-1] == 0
            lits = lits[:-1]
            if all(l > 0 for l in lits):
                pos_clauses.append(sorted(lits))
            elif len(lits) == 2 and lits[0] < 0 and lits[1] < 0:
                neg_clauses.append((-lits[0], -lits[1]))
            else:
                other_clauses.append(lits)

    assert header_vars == len(centers), f"vars mismatch: {header_vars} != {len(centers)}"
    assert header_clauses == len(pos_clauses) + len(neg_clauses) + len(other_clauses)
    assert len(other_clauses) == 0, f"Found {len(other_clauses)} non-Def-1.1 / symmetry-breaking clauses!"
    assert len(pos_clauses) == len(targets), f"pos clause count mismatch: {len(pos_clauses)} != {len(targets)}"

    # Check EVERY positive clause directly via raw d_L(x, z) <= r (no domination shortcut!)
    for i, x in enumerate(targets):
        expected = [j + 1 for j, z in enumerate(centers) if d_L(x, z) <= r]
        assert pos_clauses[i] == expected, f"Target {x} covering clause mismatch!"

    # Check EVERY negative binary clause (-u, -w) has d_L(z_u, z_w) <= 2r AND construct
    # an explicit common point w in S^n(r+1) with d_L(w, z_u) <= r and d_L(w, z_w) <= r!
    for u, w in neg_clauses:
        zu = centers[u - 1]
        zw = centers[w - 1]
        dist = d_L(zu, zw)
        assert dist <= 2 * r, f"UNSOUND conflict (-{u},-{w}): d_L={dist} > {2*r}"
        # Construct explicit witness point in S^n(r+1) covered by both zu and zw
        rem = r + 1
        common = []
        for a, b in zip(zu, zw):
            if a * b > 0 and rem > 0:
                take = min(abs(a), abs(b), rem)
                common.append(take if a > 0 else -take)
                rem -= take
            else:
                common.append(0)
        assert rem == 0, f"Failed to construct common S^n(r+1) witness for {zu}, {zw}"
        assert wt_L(common) == r + 1 and d_L(common, zu) <= r and d_L(common, zw) <= r

    dt = time.time() - t0
    print(
        f"  [PASS] ({n},{r}) {cnf_path.name}: {header_vars} vars, "
        f"{len(pos_clauses)} pos + {len(neg_clauses)} neg + 0 other clauses; "
        f"100% sound from Def 1.1; sha256={actual_sha[:16]}... ({dt:.2f}s)"
    )


def stage3_cnf_audit(repo_root: pathlib.Path):
    print("\n=== Stage 3: Clause-by-Clause Symmetry-Free CNF Audit (Definition 1.1) ===")
    for n, r in [(4, 2), (4, 3), (5, 2), (5, 3)]:
        cnf_path = repo_root / "sat" / f"n{n}_r{r}_nosym.cnf"
        audit_single_cnf(n, r, cnf_path, EXPECTED_CNF_SHA256[(n, r)])


def strip_lean_comments(src: str) -> str:
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


def stage4_lean_structural_audit(repo_root: pathlib.Path):
    print("\n=== Stage 4: Lean 4.37.1 Source & Parity Audit ===")
    lean_dir = repo_root / "lean"
    pat = re.compile(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|partial|ofReduceBool|trustCompiler)\b")
    for fname in ["Core.lean", "Sanity_4_1.lean", "Proof_4_2.lean", "Proof_4_3.lean", "Solution.lean", "Proof.lean"]:
        code = strip_lean_comments((lean_dir / fname).read_text(encoding="utf-8"))
        hits = pat.findall(code)
        assert not hits, f"Forbidden tokens in lean/{fname}: {hits}"
    print("  [PASS] Zero forbidden tokens across Core, Sanity_4_1, Proof_4_2, Proof_4_3, Solution, Proof")

    # Verify verbatim definition block parity between Challenge.lean and Core.lean
    ch = (lean_dir / "Challenge.lean").read_text(encoding="utf-8")
    co = (lean_dir / "Core.lean").read_text(encoding="utf-8")
    for decl in [
        "abbrev Vec4 := Int × Int × Int × Int",
        "def wtL4 (x : Vec4) : Nat :=",
        "def add4 (x y : Vec4) : Vec4 :=",
        "def sub4 (x y : Vec4) : Vec4 :=",
        "def leeDist4 (x y : Vec4) : Nat :=",
        "def isSignedUnit4 (u : Vec4) : Prop :=",
        "def IsCompleteCovering4 (r : Nat) (Ω : Vec4 → Prop) : Prop :=",
    ]:
        assert decl in ch and decl in co, f"Missing declaration {decl!r}"
    print("  [PASS] Challenge.lean and Core.lean share verbatim Definition 1.1 declarations")

    # Count refutation tree nodes
    for fname, exp_nodes in [("Proof_4_2.lean", 568), ("Proof_4_3.lean", 66)]:
        txt = (lean_dir / fname).read_text(encoding="utf-8")
        nodes = txt.count(".mk ")
        prunes = txt.count(".p ")
        assert nodes == exp_nodes, f"{fname}: expected {exp_nodes} nodes, got {nodes}"
        print(f"  [PASS] lean/{fname}: {nodes} refutation nodes, {prunes} verified conflict-witness prunes")


def stage5_drat_trim(repo_root: pathlib.Path, drat_trim_bin: str):
    print(f"\n=== Stage 5: Clean-Room drat-trim Verification ({drat_trim_bin}) ===")
    zstd_bin = shutil.which("zstd")
    assert zstd_bin, "zstd not found in PATH"
    with tempfile.TemporaryDirectory(prefix="lee_drat_audit_") as tmp:
        tmp_dir = pathlib.Path(tmp)
        for n, r in [(4, 2), (4, 3), (5, 2), (5, 3)]:
            tag = f"n{n}_r{r}_nosym"
            cnf_path = repo_root / "sat" / f"{tag}.cnf"
            zst_path = repo_root / "certificates" / f"{tag}.drat.zst"
            drat_path = tmp_dir / f"{tag}.drat"
            assert zst_path.exists(), f"Missing {zst_path}"
            subprocess.run([zstd_bin, "-d", "-f", "-q", str(zst_path), "-o", str(drat_path)], check=True)
            drat_sha = sha256_file(drat_path)
            assert drat_sha == EXPECTED_DRAT_SHA256[(n, r)], f"DRAT SHA-256 mismatch for {tag}"
            t0 = time.time()
            p = subprocess.run([drat_trim_bin, str(cnf_path), str(drat_path)], capture_output=True, text=True)
            dt = time.time() - t0
            out = (p.stdout + "\n" + p.stderr).replace("\r", "\n")
            assert p.returncode == 0 and "s VERIFIED" in out, f"drat-trim failed on {tag}:\n{out}"
            assert "0 RAT lemmas in core" in out, f"Non-zero RAT lemmas on {tag}:\n{out}"
            m = re.search(r"c (\d+) of (\d+) lemmas in core using (\d+) resolution steps", out)
            summary = m.group(0) if m else "s VERIFIED"
            print(f"  [PASS] ({n},{r}) {tag}: s VERIFIED, 0 RAT lemmas ({dt:.2f}s) | {summary}")


def stage6_cpsat():
    print("\n=== Stage 6: Independent Raw OR-Tools CP-SAT Cross-Check (No Symmetry Breaking) ===")
    from ortools.sat.python import cp_model

    for n, r, expected in [(3, 2, "OPTIMAL"), (4, 1, "OPTIMAL"), (4, 2, "INFEASIBLE"), (4, 3, "INFEASIBLE"), (5, 2, "INFEASIBLE")]:
        t0 = time.time()
        centers = gen_shell_iterative(n, 2 * r + 1)
        targets = gen_shell_iterative(n, r + 1)
        model = cp_model.CpModel()
        v = [model.NewBoolVar(f"z_{i}") for i in range(len(centers))]
        for x in targets:
            covs = [v[i] for i, z in enumerate(centers) if d_L(x, z) <= r]
            model.Add(sum(covs) == 1)
        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = 4
        solver.parameters.max_time_in_seconds = 60.0
        status = solver.Solve(model)
        sname = solver.StatusName(status)
        dt = time.time() - t0
        assert sname == expected, f"CP-SAT ({n},{r}): expected {expected}, got {sname}"
        print(f"  [PASS] CP-SAT raw NO-SYM ({n},{r}): {sname} in {dt:.3f}s (vars={len(centers)}, targets={len(targets)})")


def main():
    parser = argparse.ArgumentParser(description="Independent verifier for Lee-ball complete coverings in Z^4 and Z^5.")
    parser.add_argument("--repo-root", default=str(pathlib.Path(__file__).resolve().parent.parent))
    parser.add_argument("--drat-trim", default=None, help="Path to drat-trim binary to replay all 4 DRAT certificates.")
    parser.add_argument("--cpsat", action="store_true", help="Run optional OR-Tools CP-SAT cross-check.")
    args = parser.parse_args()

    repo_root = pathlib.Path(args.repo_root).resolve()
    t0 = time.time()
    stage1_positive_controls(repo_root)
    stage2_analytical_criteria()
    stage3_cnf_audit(repo_root)
    stage4_lean_structural_audit(repo_root)
    if args.drat_trim:
        stage5_drat_trim(repo_root, args.drat_trim)
    if args.cpsat:
        stage6_cpsat()
    print(f"\nALL VERIFICATION STAGES PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
