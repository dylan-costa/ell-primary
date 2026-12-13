# Lean 4 formalization (`EllPrimary`)

Machine-checked proofs of the algebraic and arithmetic content of `main_v14.tex`, mostly from the CM part
(Sections 4–5). Built against Mathlib (`lean-toolchain`: `leanprover/lean4:v4.37.0-rc1`; Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, pinned in `lake-manifest.json`).

```
lake exe cache get      # once: download the compiled Mathlib
lake build              # builds every file; must finish with "Build completed successfully"
lake env lean Audit.lean   # prints the axioms each theorem uses
```

What you need: elan (the Lean installer, https://github.com/leanprover/elan). It installs the right Lean version
by itself from `lean-toolchain`. Run times on the desktop of 2026-12-10 (Windows, 6 threads, with other jobs running):

| step | time |
|---|---|
| `lake exe cache get` (downloads the compiled Mathlib, about 9000 files, once) | about 9 minutes |
| `lake build` (first build after the download) | about 4 minutes |
| `lake build` (after a change to one file) | under 30 seconds |
| `lake env lean Audit.lean` | under 10 seconds |

There is no `sorry`, `admit`, `native_decide` or new `axiom` anywhere. `Audit.lean` shows that every theorem
depends only on Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. The finite examples use
`decide`, so the kernel checks them.

## What is formalized

| Paper | Lean (file : theorem) | Content |
|---|---|---|
| Notation (`J`, `γ`, Cartan matrices `a + bJ`), Thm `thm-cmrep-intro` | `Cartan`: `cartan_eq_smul`, `J_sq`, `det_cartan`, `cartan_mul`, `cartan_comm`, `γ_sq`, `γ_conj_cartan`, `γ_mul_cartan`, `trace_noncartan`, `det_noncartan` | `a + bJ = (a+bφ b; δb a)`, `J² = φJ + δ`, `det = a² + abφ − δb²`, closure under products, `γ` normalizes the Cartan group, non-Cartan matrices are `γ·Cartan`, have trace 0 and determinant `−N(a,b)` |
| `Δ` invariance (used in Lemma `lem-cmlift`, Def `def-cmM`) | `Cartan`: `Δ_cartan_mulVec`, `Δ_γ_mulVec` | `Δ((a+bJ)v) = N(a,b) Δ(v)`, `Δ(γv) = Δ(v)` |
| Lemma `lem-cmlift` (proof) | `Cartan`: `det_Amat`, `cartan_mulVec`, `Amat_factor` | `det(v | Jv) = −Δ(v)`, `(x + yJ)v = A_v(x,y)ᵗ`, `A_v = U(1 λ; 0 μ)` with `μ = −Δ(v)/α` |
| Lemma `lem-cartanstabilizer` (1), (2) | `Stabilizer`: `cartan_fixes_iff_of_unit_β`, `cartan_fixes_iff_of_unit_α`, `det_cartan_fixing_β` | `(a+bJ)v = v` iff `a = 1 − δbα/β` (resp. `1 − b(αφ+β)/α`) and `bΔ(v) = 0`; the determinant formula deciding invertibility. Over any commutative ring |
| Lemma `lem-cartanstabilizer`, "Moreover" | `Stabilizer`: `cartan_fixes_nontrivial` | over a domain, a fixing `a + bJ` with `b ≠ 0` forces `Δ(v) = 0` |
| Lemma `lem-noncartanstabilizer` (1), (2) | `Stabilizer`: `noncartan_fixes_iff_of_unit_β`, `noncartan_fixes_iff_of_unit_α` | `b = (a+1)α/β`, `aΔ = β² + δα²` (resp. `a = −1 + bβ/α`, `bΔ = α(2β + φα)`) |
| Lemma `lem-noncartanstabilizer`, last statement (main_v14: the unit condition follows) | `Stabilizer`: `noncartan_sq`, `noncartan_fix_det`, `noncartan_fix_det_unit` | `h² = −det(h)·1` for a non-Cartan `h`; if `hv = v` then `−det(h)·v = v`; if moreover a coordinate of `v` is a unit, `det h = −1` |
| Lemma `lem-kernelstabilizer` (count) | `Stabilizer`: `kernel_stabilizer_card` | `#{b < ℓ^N : ℓ^k ∣ b, ℓ^{N−ν} ∣ b} = ℓ^{min(ν, N−k)}` |
| Lemma `lem-kernelcm` | `Kernel`: `kernel_trace_ne_zero`, `one_add_smul_mul`, `one_add_smul_pow`, `sq_pow_eq_zero`, `kernel_pow_ell`, `kernel_hom`, `kernel_coordinate_card` | the trace argument (`ℓ^n ≥ 3` ⇒ no non-Cartan element in the kernel), `(x,y) ↦ 1 + ℓ^n(x + yJ)` is a homomorphism, kernel elements have order dividing `ℓ`, `ℓ` choices per coordinate (order `ℓ²`) |
| Thm `thm-cmbounds` (`|G_N| = |G_d| ℓ^{2(N−d)}`), Cor `cor-cmcutoff` (induction) | `Kernel`: `growth_of_step` | one-step growth `ℓ²` for `n ≥ d` gives the closed form |
| Lemma `lem-maxelladicvaluation` (1), (2), (3) | `MaxValuation`: `M_odd`, `M_odd_attained`, `M_even_nonsquare`, `M_two_37`, `M_two_37_attained`, `M_two_5`, `M_two_5_attained`, `M_two_attained` | the upper bounds `ν(Δ) ≤ t`, `t`, `t+1`, `t+2` for primitive `v` with `α` a unit, at every finite level (statements over `ℤ`), and the vectors attaining them |
| Lemma `lem-maxelladicvaluation2` (1), (2) first step | `MaxValuation`: `M_two_odd_disc`, `M_two_even_disc_roots` | `δ, φ` odd ⇒ `Δ` odd on primitive vectors (`M = 0`); for `δ` even the two simple roots mod 2 for Hensel |
| Proof of Thm `thm-cmmain` (`ℓ ≥ 5`) | `Arithmetic`: `gcd_mul_pow`, `gcd_generic`, `gcd_ramified_s0`, `gcd_ramified_s1` | `gcd(2(ℓ−1)²ℓ^a, 2(ℓ²−1)ℓ^b) = 4(ℓ−1)ℓ^{min(a,b)}`, `gcd(hℓ^{2N−2}, 4hℓ^{N−1}) = hℓ^{N−1}`, `gcd((ℓ−1)ℓ^a, 2(ℓ−1)²ℓ^b) = (ℓ−1)ℓ^{min(a,b)}` |
| Proof of Thm `thm-cmmain` (`ℓ = 2`, `ℓ = 3`) | `Arithmetic`: `cm2_exponent_bound`, `cm3_gcd` | the row inequality `e ≥ min(2N−2−min(1,N−s), N+s−1)` for the rows of Table `tab-cmimages`; `gcd(2³·3^{N+s−2}, 2·3^{2N−2−min(1,N−s)}) = 2·3^{N+s−2}` |
| Cor `cor-cmfield` (5.29) and Cor `cor-noncmfield` (3.4) | `Arithmetic`: `cmfield_bound`, `noncm_field_bound` | divisibility `g ℓ^{N−n} ∣ D` (resp. `g ℓ^{2N−2n}`) ⇒ the stated bound on `N` (`ν_ℓ` = Mathlib's `multiplicity`). For Cor `cor-cmfield`: `cmfield_bound` with `n = 0` (ℓ = 2) or `n = 1` (`N ≤ ν(D)+1`), `noncm_field_bound` with `n = 1` for the all-inert primes |
| Thm `thm-cmbounds`(ii), the second divisibility (main_v14) | `Arithmetic`: `cmbounds_ii_exponent`, `cmbounds_ii_dvd` | `N − d ≤ 2(N − d) − min(ν, N − d)`, so `ℓ^{N−d}` divides `ℓ^{2(N−d)−min(ν,N−d)}` |
| Notation, trace of a Cartan matrix | `Cartan`: `trace_cartan` | `tr(a + bJ) = 2a + bφ` |
| Example `ex-cmkernel2` | `Examples`: `ex_cmkernel2_G1`, `ex_cmkernel2_gamma_mod2`, `ex_cmkernel2_C4`, `ex_cmkernel2_gamma_not_cartan`, `ex_cmkernel2_trace` | `|C(2)| = 2`, `γ ≡ 1 mod 2`, `|C(4)| = 8`, `γ ∉ C(4)`; the reason of main_v14: Cartan matrices `≡ 1 mod 2` have trace `2 mod 4`, `γ` has trace `0` |
| Prop `prop-cmsplit2`, `N = 1` (main_v14) | `Examples`: `prop_cmsplit2_N1_m7`, `prop_cmsplit2_N1_m28` | `𝒩(ℤ/2) = {1, γ}`, `γ` fixes `(0,1)ᵗ` for `Δ = −7`; `𝒩(ℤ/2) = {1, J}`, `J` fixes `(1,1)ᵗ` for `Δ = −28` |
| Thm `thm-cmmainp2`, `Δ = −16`, `s = N = 1` (main_v14) | `Examples`: `thm_cmmainp2_m16_N1` | `𝒩(ℤ/2) = {1, 1 + J}` has order 2 |
| Example `ex-cmavalues` | `Examples`: `ex_cmavalues`, `ex_cmavalues'` | `|K_{3,1} ∩ S_P| = 3` (directly, and from Lemma `lem-kernelstabilizer`) |
| Examples `ex-cmavalues2`, `ex-cmstrict` | `Examples`: `ex_cmavalues2`, `ex_cmstrict_kappa`, `ex_cmstrict_table` | `324`; `κ = 1, 2, 5`; the degree table from the example's closed formula |

## What is not formalized, and why

- **Everything that depends on Galois representations of elliptic curves**: Theorem `thm-cmrep-intro` and the
  classification Theorem `thm-cmclass` (CM theory, [LR], [GJLRY]), the non-CM classification (Theorem `thm-rzb`,
  Conjecture `ellconj`, [RZB], [RSZB], …), and the identification `[F(T):F] = |G_N|/|H_T|`. Mathlib has no
  `ℓ`-adic Galois representations of elliptic curves, CM theory or modular curves.
- **The tables** (Tables `ex2`–`exge7`, `ex3new`, `ex5new`, `tab-gstar11`, `ex5-unknown`, `ex9-72-0-5`,
  `tab-cmimages`, `tab-cm2`, `tab-cm3`, `tab-cm9-6-1`, `tab-cmp2witness`) and the theorems that read their values
  off them (Theorems `ell3intro`, `newmain2`, `thm-mainp2`, `thm-cmmain`, `thm-cmmainp2`, Corollaries
  `thm-main1`, `cor-cmpoints`). They are finite group computations over hundreds of groups given by Magma
  generators (orders up to `2·2^{20}`); they are checked by the Magma files in `../verification`,
  not in Lean.
- **The group-level statements** of Lemma `lem-kernelcm`, Theorem `thm-cmbounds`, Lemma `lem-cmlift` and Theorem
  `thm-cmstab` (subgroups `G ⊆ N_{δ,φ}(ℤ_ℓ)`, orbits and stabilizers). Their algebraic cores are formalized above;
  assembling them into statements about subgroups of `GL₂(ℤ/ℓ^N)` would need a sizeable library of profinite
  matrix groups. They are brute-force checked for small levels by `../verification/verify_cm.m` (Part A).
- **Hensel's lemma steps** in Lemmas `lem-maxelladicvaluation`(2),(3) and `lem-maxelladicvaluation2`(2) (`M = ∞`
  when `δ` is a square in `ℤ_ℓ`): these are standard and only the finite-level parts are formalized.
