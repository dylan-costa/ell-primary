# Verification report for `main_v14.tex`

Every result of the paper with computational or checkable content, the Magma file that checks it, and the outcome.
See `README.md` in this folder for how to run the two files.

| File | What it reads | Checks |
|---|---|---|
| `verify_noncm.m` | `../nonCM_results/ellprimary_Ss.txt`, `tables_noncm_OUTPUT.txt`, Sutherland's code | Sections 1 to 3 and the Appendix |
| `verify_cm.m` | `../CM_results/ellprimaryCM_Ss_ell*.txt`, `ellprimaryCM_Sslong_ell*.txt`, `tables_cm_OUTPUT.txt` (Part B), nothing else (Parts A and C) | Sections 4 and 5 |
| `../formalization` (`lake build`) | nothing | Lean 4 proofs, see its README |

Outputs of the last run: `verify_noncm_OUTPUT.txt` and `verify_cm_OUTPUT.txt`.

## Re-run of the CM data (2026-12-10, Magma V2.25-3)

The CM script was restructured as `CM_results/ellprimaryCM.m` (functions `aux_IdCM`, `aux_DegCM`, `DegNCM`, `nCM`,
`DegsCM` that mirror `nonCM_results/ellprimary.m`) and now writes its data in the format of
`nonCM_results/ellprimary_Ss.txt`. All ten primes were recomputed with it.

| Output | Compared with the previous data (`ellprimaryCM_gsN_ell<p>.txt` of the earlier script, in the git history) |
|---|---|
| `CM_results/ellprimaryCM_Ss_ell<p>.txt`, `p = 2, 3, 5, 7, 11, 13, 17, 19, 23, 43` | every degree set equal to the old one, image by image (matched on label, D and twist): 3977 degree sets in all, the same levels for every image |
| `CM_results/tables_cm_OUTPUT.txt` | identical, apart from the names of the data files in its first lines |

Every run of `ellprimaryCM.m` also checks the fast orbit method `DegNCM` against `aux_DegCM` (the definition, over
all vectors) at the first levels, and the formulas of Theorem 5.11 for every image.

Run times (Windows desktop, 6 threads, up to three runs at the same time): l = 2 about 35 min, l = 3 about 23 min,
l = 7 about 10 min, the other primes 30 s to 5 min. The runs of the earlier script on 2026-11-24 took 2.8 h for l = 2 and 1.6 h for l = 3. The non-CM tables `tables_noncm_OUTPUT.txt` and
`tables_noncm_UNKNOWN_OUTPUT.txt` were regenerated with the updated `tables_noncm.m` and are byte-identical.

The non-CM data were computed on 2026-11-24 (about 4.5 h in 12 parallel sessions) and are unchanged.

## Results

**Totals (v12, 2026-12-10):** `verify_noncm.m` 56 PASS, 0 FAIL (about 15 s). `verify_cm.m` 84 PASS, 0 FAIL (about 3 min). Lean: builds, no `sorry`, and all 41 audited theorems use only
`propext`, `Classical.choice`, `Quot.sound`.

### Sections 1–3 (non-CM)

| paper | check | status |
|---|---|---|
| Example 1.1 (54.b2, 54.b3) | `verify_noncm.m` (torsion, images 9.72.0.5 / 9.72.0.1, degree 9, `ℚ(∛2)`, `E[3]` over `ℚ(√−3)`) | PASS |
| Thm 1.2 `ell3intro` (bounds, exceptions `9.27.0.1/2` via `j_1, j_2`, attained by `9.72.0.5`, `9.72.0.1`) | `verify_noncm.m` | PASS |
| Example 1.3 `example1` (chart of minimal degrees ≤ 54) | `verify_noncm.m` | PASS |
| Thm 2.2 `thm-rzb`, Conj 2.3 `ellconj` (`a(ℚ,ℓ)` = 1208, 47, 25, 17, 8, 12, 3, 3) | `verify_noncm.m` | PASS |
| Thm 2.1 `oldmain1` (surjective formula) | `verify_noncm.m` | PASS |
| Remark 2.4 `rem-preprints` (the open cases at levels 49 and 121 do not change Table 4) | `verify_noncm.m` | PASS |
| Thm 3.1 `newmain2`, Tables 1–4 | `verify_noncm.m` | PASS |
| Remark 3.2 `rem-noncmdata`, Table 5 (`S_ℓ` = exactly the images violating the general bound) | `verify_noncm.m` | PASS |
| Cor 3.3 `thm-main1` (`b(ℓ,N)`, witness images, `ℓ = 13`) | `verify_noncm.m` | PASS |
| Cor 3.4 `cor-noncmfield` (`b(ℓ,N)` and its valuation) | `verify_noncm.m`; Lean `noncm_field_bound` | PASS; PROVED |
| Thm 3.5 `thm-mainp2` (all bounds; Tables 6–9; the exceptional images and their exact degrees given in the proof, `|G_1|` = 96, 72, 36, 18 for ℓ = 7, 240 for ℓ = 11, 288 for ℓ = 13; best possible for the generic bounds; witnesses; ℓ = 13 bound = gcd of `13.42.0.1`, `13.56.0.1`) | `verify_noncm.m` | PASS |
| Thms 1.2, 3.5: the known images inside an exceptional group (`7.56.1.2`, `7.112.1.2` < `7.28.0.1`, nothing inside `9.27.0.x`) | `verify_noncm.m` | PASS |
| Thm 3.5 exceptional `j`-invariants (`16.64.2.1`, `25.75.2.1`/`25.50.2.1`, `7.56.1.2`, `13.91.3.2`; `j`-maps of `7.21.0.1`, `7.28.0.1`; `X_ns^+(11)` rank 1) | `verify_noncm.m` | PASS |
| Remark 3.6 `rem-noncmopen` (open cases; Table 10; ℓ = 7, 11 unchanged) | `verify_noncm.m` | PASS |
| Remark 5.27 `rem-mindeg`, non-CM tables (`m_{s,N}(ℚ,2)`, `m_{s,N}(ℚ,3)`, starred entries) | `verify_noncm.m` | PASS |
| Appendix Tables 17, 19 (families have the stated generic image), the `11.a3` example, Table 18 (models `11.a3`, `17.a4`, genus, rank; `37.114.4.1` is the right label) | `verify_noncm.m` | PASS |

### Sections 4–5 (CM)

| paper | check | status |
|---|---|---|
| Thm 4.1 `thm-cmrep-intro` (matrix identities) | Lean `Cartan` | PROVED |
| Thm 4.2 `thm-cmclass` (34 / 28 images), the 13 class-number-one orders | `verify_cm.m` | PASS |
| Lemma 5.1 `lem-cartanstabilizer` (incl. "Moreover") | `verify_cm.m` (Part A); Lean `Stabilizer` | PASS; PROVED |
| Lemma 5.2 `lem-noncartanstabilizer` ("if and only if" over all `a, b`; last statement `a²+abφ−δb² ≡ 1`, `det h ≡ −1`) | `verify_cm.m` (Part A); Lean `noncartan_sq`, `noncartan_fix_det`, `noncartan_fix_det_unit` | PASS; PROVED |
| Lemma 5.4 `lem-kernelcm`, Example 5.5 `ex-cmkernel2` (with the trace argument) | `verify_cm.m` (Part A); Lean `Kernel`, `Examples` (`ex_cmkernel2_trace`) | PASS; PROVED |
| Lemma 5.6 `lem-kernelstabilizer`, Example 5.7 `ex-cmavalues` | `verify_cm.m` (Part A); Lean `kernel_stabilizer_card`, `ex_cmavalues` | PASS; PROVED |
| Def 5.8, Lemmas 5.9, 5.10 (the value of M, and the M stored with every image of the data) | `verify_cm.m` (Parts A and B); Lean `MaxValuation` | PASS; PROVED (finite level) |
| Thm 5.11 `thm-cmbounds` (including the divisibilities of (ii)), Lemma 5.12, Examples 5.13, 5.14 | `verify_cm.m` (Part A); Lean `Amat_factor`, `growth_of_step`, `cmbounds_ii_dvd`, examples | PASS; PROVED (algebraic core) |
| Cor 5.16 `cor-cmrows` (including M = 0: one degree), Thm 5.17, Cor 5.18 | `verify_cm.m` (every computed degree set, ℓ = 2, 3) | PASS |
| Table 11, Remark 5.20, Def 5.19 (`n^CM` = 5, 4, 2, 1) | `verify_cm.m` | PASS |
| Prop 5.21 `prop-cmsplit2` (`N = 1` from `𝒩(ℤ/2)`, the degree sets for all `N`) | `verify_cm.m`; Lean `prop_cmsplit2_N1_m7`, `prop_cmsplit2_N1_m28` | PASS; PROVED (N = 1) |
| Prop 5.22 `prop-cmellodd` | `verify_cm.m` (all data ℓ ≤ 23 and 43, and Part A) | PASS |
| Thm 5.24 `thm-cmmain` / Thm 1.5: the closed forms; Tables 12–14; the lower bound (5); the row check for ℓ = 2; the gcds of the proof | `verify_cm.m` (ℓ = 2, 3: `N ≤ 30`; ℓ ≥ 5: primes `< 20000`, `N ≤ 5`); Lean `Arithmetic` | PASS; PROVED |
| Remark 5.25 `rem-cmgrowth` | `verify_cm.m` | PASS |
| Remark 5.26 `rem-cmdata`, Table 15; `y^2 = x^3 + 16` | `verify_cm.m` | PASS |
| Remark 5.27 `rem-mindeg`, CM tables (`m^CM_{s,N}(ℚ,2)`, `m^CM_{s,N}(ℚ,3)`, starred entries) | `verify_cm.m` | PASS |
| Cor 5.28 `cor-cmpoints` | `verify_cm.m` | PASS |
| Cor 5.29 `cor-cmfield` (`ν_ℓ(g^CM_{0,N})` = `N`, `2N−2` or `N−1`) | `verify_cm.m`; Lean `cmfield_bound` | PASS; PROVED |
| Thm 5.30 `thm-cmmainp2`, Table 16 (bounds, `Δ = −16` with value 2 at `s = N = 1`, one degree when `(Δ/ℓ) = −1`, `j`-invariants, witness curves and images) | `verify_cm.m`; Lean `thm_cmmainp2_m16_N1` | PASS; PROVED (Δ = −16, N = 1) |
| The tables printed by `CM_results/tables_cm.m` (`tables_cm_OUTPUT.txt`), and the curve of every (order, twist) in the CM data | `verify_cm.m` | PASS |

### Other observations (not failures of a check)

* `ℓ = 3`: `m^CM_{s,N}(ℚ,3) ≠ g^CM_{s,N}(ℚ,3)` at `(s,N) = (0,4), (1,3), (1,4), (2,4)` (Remark 5.27).
* `ℓ = 13` (Thm 3.5): the minimum over the non-exceptional images is not the bound at `(s,N) = (1,1), (1,2), (2,2)`,
  as the paper says ("when `ℓ ≠ 13`").
