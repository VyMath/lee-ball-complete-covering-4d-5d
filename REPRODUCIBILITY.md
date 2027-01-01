# Reproducibility Guide

All verification steps in this archive are fully automated, deterministic, and reproduce in under 3 minutes on a standard Linux or macOS machine (and run automatically on GitHub Actions in `.github/workflows/verify.yml`).

---

## 1. Prerequisites

- **Python 3.10+** (standard library only; zero `pip` packages required for `sat/build_cnf.py` and `scripts/verify_all.py`).
- **zstd** and **gcc** (for decompressing `certificates/*.drat.zst` and compiling `drat-trim`).
- **elan / Lean 4.37.1** (installed automatically via `lean/lean-toolchain` when running `lake build`).
- *(Optional)* **OR-Tools (`ortools`)** if you wish to run the independent `--cpsat` cross-check.
- *(Optional)* **CaDiCaL 2.1.3** if you wish to regenerate the DRAT proofs from scratch rather than replaying the bundled certificates.

---

## 2. Cryptographic Integrity Check

Verify every file in the repository against `SHA256SUMS`:

```bash
sha256sum -c SHA256SUMS
# On macOS if sha256sum is not installed:
shasum -a 256 -c SHA256SUMS
```

---

## 3. Clean-Room Lean 4.37.1 & Multi-Kernel Palomar Comparator Replay

```bash
cd lean
lake clean
lake build
lake env lean Proof.lean
lake env leanchecker Solution
```

Expected output of `lake env lean Proof.lean`:
```text
LeeCompleteCovering4.exists_complete_covering_4_1 : ∃ Ω, LeeCompleteCovering4.IsCompleteCovering4 1 Ω
LeeCompleteCovering4.no_complete_covering_4_2 : ¬∃ Ω, LeeCompleteCovering4.IsCompleteCovering4 2 Ω
LeeCompleteCovering4.no_complete_covering_4_3 : ¬∃ Ω, LeeCompleteCovering4.IsCompleteCovering4 3 Ω
'LeeCompleteCovering4.exists_complete_covering_4_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeeCompleteCovering4.no_complete_covering_4_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeeCompleteCovering4.no_complete_covering_4_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

To run the full sandboxed 6-kernel Palomar Comparator check (`Lean default`, `Lean paranoid`, `nanoda`, `lean4lean`, `con-ron`, `con-leche`) on Lean 4.37.1:

```bash
lake comparator --config comparator.json --paranoid --json
```

Expected final field: `"judgement": "accepted"` with exit code `0`.

---

## 4. Byte-for-Byte Symmetry-Free CNF Regeneration & Independent Audit

Regenerate all 6 CNFs (4 UNSAT targets + 2 SAT positive controls) from Definition 1.1 and verify exact byte-for-byte identity with `sat/`:

```bash
python3 sat/build_cnf.py --out-dir /tmp/regen_cnfs
for f in n3_r2_nosym_ctrl.cnf n4_r1_nosym_ctrl.cnf n4_r2_nosym.cnf n4_r3_nosym.cnf n5_r2_nosym.cnf n5_r3_nosym.cnf; do
  cmp -s "sat/$f" "/tmp/regen_cnfs/$f" && echo "EXACT MATCH: $f"
done
```

Run the standalone zero-dependency verifier (Stages 1–4: positive controls, analytical Lemma 4.2 check, clause-by-clause CNF soundness with explicit common-shell witnesses, and Lean source parity audit):

```bash
python3 scripts/verify_all.py
```

---

## 5. Clean-Room `drat-trim` Verification of All 4 DRAT Certificates

Build `drat-trim` from source (note `-std=gnu99` for compatibility with GCC 15+ / Ubuntu 26.04 default C23 mode) and replay all 4 compressed certificates:

```bash
git clone --depth 1 https://github.com/marijnheule/drat-trim.git /tmp/drat-trim-src
gcc /tmp/drat-trim-src/drat-trim.c -std=gnu99 -O2 -o /tmp/drat-trim-src/drat-trim
python3 scripts/verify_all.py --drat-trim /tmp/drat-trim-src/drat-trim
```

Every certificate (`(4, 2)`, `(4, 3)`, `(5, 2)`, `(5, 3)`) is verified to match its exact uncompressed SHA-256 digest, emit `s VERIFIED`, and use **`0 RAT lemmas in core`** (~33 seconds total across all four proofs).

---

## 6. Optional Raw CP-SAT Cross-Check & Full DRAT Regeneration

If OR-Tools is installed (`pip install ortools`):
```bash
python3 scripts/verify_all.py --cpsat
```

If CaDiCaL 2.1.3 is installed, fresh DRAT proofs can also be generated directly from any `sat/n*_nosym.cnf` file (solving takes `< 0.1s` for 4D and `~15–17s` each for `(5, 2)` and `(5, 3)`):
```bash
cadical --no-binary sat/n5_r2_nosym.cnf /tmp/fresh_n5_r2.drat
/tmp/drat-trim-src/drat-trim sat/n5_r2_nosym.cnf /tmp/fresh_n5_r2.drat
```
