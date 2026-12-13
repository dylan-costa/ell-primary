# ℓ-primary torsion subgroups of elliptic curves over ℚ

Code, data and formal proofs for the paper *ℓ-primary torsion subgroups of elliptic curves over ℚ*
by D. T. Costa, E. González-Jiménez and Á. Lozano-Robledo.

| folder | content |
|---|---|
| `nonCM_results/` | Magma code and data for the non-CM results (Sections 1–3) |
| `CM_results/` | Magma code and data for the CM results (Sections 4–5) |
| `verification/` | two Magma files that check every computational claim of the paper |
| `formalization/` | Lean 4 + Mathlib proofs of the algebraic and arithmetic lemmas |

Each folder has its own README that explains how to run it.

**Requirements.** You need Magma and the
[ℓ-adic images code](https://github.com/AndrewVSutherland/ell-adic-galois-images) of Rouse, Sutherland and
Zureick-Brown. Pass its `groups` folder to the scripts as `GL2DIR:="..."`. The Lean part needs
[elan](https://github.com/leanprover/elan); run `lake exe cache get` and then `lake build` in `formalization/`.

**Quick check.** In `verification/`, run:

```
magma -b QUIT:=1 GL2DIR:="/path/to/groups" verify_noncm.m
magma -b QUIT:=1 verify_cm.m
```

A correct run ends with "0 failed". The two files take about 15 seconds and about 3 minutes.
