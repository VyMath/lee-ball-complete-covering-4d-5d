#!/usr/bin/env python3
"""
Deterministic, 100% symmetry-free DIMACS CNF generator for Complete Coverings
of Lee Balls B^n(r) in Z^n (Definition 1.1 of Jing Zhang & Yue Zhou,
arXiv:2610.34805v1, Oct 26, 2026).

Encoding (zero symmetry breaking, zero auxiliary variables):
  - Variables 1..|S^n(2r+1)| correspond bijectively to the lexicographically
    sorted lattice points z in S^n(2r+1) = {z in Z^n : wt_L(z) = 2r+1}.
  - Covering clauses (all positive literals): for each x in sorted S^n(r+1),
    the disjunction over all z in S^n(2r+1) with d_L(x, z) <= r (equivalently
    x <=_sgn z, Lemma 2.1).
  - Uniqueness / disjointness clauses (binary all-negative literals): for every
    unordered pair {z_u, z_w} sharing at least one x in S^n(r+1) (equivalently
    d_L(z_u, z_w) <= 2r, Lemma 2.3), the clause (-u, -w).
"""

import argparse
import hashlib
import os
import time


def gen_shell(n: int, t: int):
    """Generate all vectors in S^n(t) = {x in Z^n : sum |x_i| = t}, sorted."""
    res = []

    def rec(idx: int, rem: int, cur: list):
        if idx == n - 1:
            if rem == 0:
                res.append(tuple(cur + [0]))
            else:
                res.append(tuple(cur + [rem]))
                res.append(tuple(cur + [-rem]))
            return
        rec(idx + 1, rem, cur + [0])
        for v in range(1, rem + 1):
            rec(idx + 1, rem - v, cur + [v])
            rec(idx + 1, rem - v, cur + [-v])

    rec(0, t, [])
    res.sort()
    return res


def gen_shadow(z, r: int):
    """Generate D(z) = {x in S^n(r+1) : x <=_sgn z} directly."""
    n = len(z)
    res = []
    nz = [(i, abs(v), 1 if v > 0 else -1) for i, v in enumerate(z) if v != 0]
    m = len(nz)
    suf = [0] * (m + 1)
    for k in range(m - 1, -1, -1):
        suf[k] = suf[k + 1] + nz[k][1]
    vec = [0] * n

    def rec(k: int, rem: int):
        if rem == 0:
            res.append(tuple(vec))
            return
        if k == m or rem > suf[k]:
            return
        idx, cap, sgn = nz[k]
        lo = max(0, rem - suf[k + 1])
        hi = min(cap, rem)
        for val in range(lo, hi + 1):
            vec[idx] = sgn * val
            rec(k + 1, rem - val)
        vec[idx] = 0

    rec(0, r + 1)
    return res


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def build_and_write_cnf(n: int, r: int, cnf_path: str):
    """Build and write a 100% symmetry-free DIMACS CNF for (n, r)."""
    t0 = time.time()
    centers = gen_shell(n, 2 * r + 1)
    targets = gen_shell(n, r + 1)
    c_idx = {z: i + 1 for i, z in enumerate(centers)}

    cover_lists = {x: [] for x in targets}
    for z in centers:
        v = c_idx[z]
        for x in gen_shadow(z, r):
            cover_lists[x].append(v)

    clauses = []
    # 1. Exact covering lower bound: each x in S^n(r+1) is covered by >= 1 center
    for x in targets:
        clauses.append(sorted(cover_lists[x]))

    # 2. Disjointness (at-most-one): if two centers cover a common x in S^n(r+1), forbid both
    seen = set()
    for x in targets:
        lst = cover_lists[x]
        L = len(lst)
        for i in range(L):
            u = lst[i]
            for j in range(i + 1, L):
                w = lst[j]
                p = (u, w) if u < w else (w, u)
                if p not in seen:
                    seen.add(p)
                    clauses.append([-p[0], -p[1]])

    os.makedirs(os.path.dirname(os.path.abspath(cnf_path)), exist_ok=True)
    with open(cnf_path, "w", encoding="ascii", newline="\n") as f:
        f.write(f"c Complete covering of Lee ball B^{n}({r}) in Z^{n} (sym_break=False)\n")
        f.write(f"c Variables 1..{len(centers)} = sorted S^{n}({2*r+1})\n")
        f.write(f"p cnf {len(centers)} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")

    dt = time.time() - t0
    digest = sha256_file(cnf_path)
    return {
        "n": n,
        "r": r,
        "path": cnf_path,
        "vars": len(centers),
        "pos_clauses": len(targets),
        "neg_clauses": len(seen),
        "total_clauses": len(clauses),
        "bytes": os.path.getsize(cnf_path),
        "sha256": digest,
        "time_s": round(dt, 3),
    }


DEFAULT_TARGETS = [
    (3, 2, "n3_r2_nosym_ctrl.cnf"),
    (4, 1, "n4_r1_nosym_ctrl.cnf"),
    (4, 2, "n4_r2_nosym.cnf"),
    (4, 3, "n4_r3_nosym.cnf"),
    (5, 2, "n5_r2_nosym.cnf"),
    (5, 3, "n5_r3_nosym.cnf"),
]


def main():
    parser = argparse.ArgumentParser(description="Generate symmetry-free Lee-ball complete-covering CNFs.")
    parser.add_argument("--out-dir", default="sat", help="Output directory for generated DIMACS CNF files.")
    args = parser.parse_args()

    os.makedirs(args.out_dir, exist_ok=True)
    for n, r, fname in DEFAULT_TARGETS:
        out_path = os.path.join(args.out_dir, fname)
        info = build_and_write_cnf(n, r, out_path)
        print(
            f"Generated {fname:22s}: vars={info['vars']:5d}, "
            f"clauses={info['total_clauses']:7d} ({info['pos_clauses']} pos + {info['neg_clauses']} neg), "
            f"bytes={info['bytes']:8d}, sha256={info['sha256']} ({info['time_s']:.2f}s)",
            flush=True,
        )


if __name__ == "__main__":
    main()
