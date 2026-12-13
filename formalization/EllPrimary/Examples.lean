import EllPrimary.Cartan
import EllPrimary.Stabilizer

/-!
# Finite checks of the worked examples (by `decide`)

* Example `ex-cmkernel2` (`ℓ = 2`, `Δ_K f² = -12`, `δ = -3`, `φ = 0`): the Cartan group mod 2 has 2 elements and
  `γ ≡ 1 mod 2`, so `|G_1| = 2`; mod 4 there are 8 Cartan matrices and `γ` is not one of them, so `|G_2| = 16`
  and the kernel of `G_2 → G_1` has order 8.
* Example `ex-cmavalues` (`ℓ = 3`, `Δ_K f² = -12`, `v = (1, 0)`): `|K_{3,1} ∩ S_P| = 3`.
* Example `ex-cmavalues2`: `[ℚ(T):ℚ] = 12 · 3^{4 - 1} = 324`.
* Example `ex-cmstrict` (`ℓ = 3`, `δ = -2`): `κ = ν_3(β² + 2) = 1, 2, 5` for `β = 1, 4, 22`, and the degree
  table `4·3^{N-1}` (`N ≤ κ`), `8·3^{2N-2-κ}` (`N > κ`).
-/

namespace EllPrimary

/-- Cartan matrices mod 2 for `δ = -3`, `φ = 0`: exactly 2 invertible ones. -/
theorem ex_cmkernel2_G1 :
    (Finset.univ.filter (fun p : ZMod 2 × ZMod 2 => p.1 ^ 2 + p.1 * p.2 * 0 - (-3) * p.2 ^ 2 ≠ 0)).card = 2 := by
  decide

/-- `γ ≡ 1 mod 2` (for `φ = 0`). -/
theorem ex_cmkernel2_gamma_mod2 : γ (0 : ZMod 2) = 1 := by decide

/-- Cartan matrices mod 4 for `δ = -3`, `φ = 0`: exactly 8 invertible ones (determinant odd, i.e. a unit). -/
theorem ex_cmkernel2_C4 :
    (Finset.univ.filter (fun p : ZMod 4 × ZMod 4 => (p.1 ^ 2 + p.1 * p.2 * 0 - (-3) * p.2 ^ 2).val % 2 = 1)).card = 8 := by
  decide

/-- `γ` is not a Cartan matrix mod 4 (so `|G_2| = 2 · 8 = 16`). -/
theorem ex_cmkernel2_gamma_not_cartan : ∀ a b : ZMod 4, cartan (-3) 0 a b ≠ γ 0 := by
  decide

/-- Example `ex-cmkernel2`, the reason given in main_v14: a Cartan matrix mod 4 that is `≡ 1 mod 2` (`a` odd,
`b` even) has trace `2`, while `γ ≡ 1 mod 2` has trace `0`. -/
theorem ex_cmkernel2_trace :
    (∀ a b : ZMod 4, a.val % 2 = 1 → b.val % 2 = 0 →
        cartan (-3) 0 a b 0 0 + cartan (-3) 0 a b 1 1 = 2) ∧
      γ (0 : ZMod 4) 0 0 + γ (0 : ZMod 4) 1 1 = 0 := by
  decide

/-- Proposition `prop-cmsplit2`, `N = 1`, `Δ_K f² = -7` (`δ = -2`, `φ = 1`): modulo 2 the only invertible Cartan
matrix is `1`, so `𝒩(ℤ/2) = {1, γ}` with `γ = (1 0; 1 1) ≠ 1`, and `γ` fixes `(0, 1)ᵗ`. -/
theorem prop_cmsplit2_N1_m7 :
    (∀ a b : ZMod 2, a ^ 2 + a * b * 1 - (-2) * b ^ 2 ≠ 0 ↔ (a = 1 ∧ b = 0)) ∧ cartan (-2) 1 (1 : ZMod 2) 0 = 1 ∧
      γ (1 : ZMod 2) = !![1, 0; 1, 1] ∧ γ (1 : ZMod 2) ≠ 1 ∧
      Matrix.mulVec (γ (1 : ZMod 2)) ![0, 1] = ![0, 1] := by
  decide

/-- Proposition `prop-cmsplit2`, `N = 1`, `Δ_K f² = -28` (`δ = -7`, `φ = 0`): modulo 2 the invertible Cartan
matrices are `1` and `J = (0 1; 1 0)`, `γ ≡ 1`, so `𝒩(ℤ/2) = {1, J}`, and `J` fixes `(1, 1)ᵗ`. -/
theorem prop_cmsplit2_N1_m28 :
    (∀ a b : ZMod 2, a ^ 2 + a * b * 0 - (-7) * b ^ 2 ≠ 0 ↔ ((a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1))) ∧
      cartan (-7) 0 (0 : ZMod 2) 1 = J (-7) 0 ∧ J (-7 : ZMod 2) 0 ≠ 1 ∧ γ (0 : ZMod 2) = 1 ∧
      Matrix.mulVec (J (-7 : ZMod 2) 0) ![1, 1] = ![1, 1] := by
  decide

/-- Theorem `thm-cmmainp2`, `Δ_K f² = -16` (`δ = -4`, `φ = 0`), `s = N = 1` (main_v14): modulo 2 the invertible
Cartan matrices are `1` and `1 + J`, the non-Cartan matrices are the same matrices, and `γ ≡ 1`. So `𝒩(ℤ/2)` has
order 2, and the bound `2` is attained. -/
theorem thm_cmmainp2_m16_N1 :
    (∀ a b : ZMod 2, a ^ 2 + a * b * 0 - (-4) * b ^ 2 ≠ 0 ↔ a = 1) ∧
      cartan (-4) 0 (1 : ZMod 2) 0 = 1 ∧ cartan (-4) 0 (1 : ZMod 2) 1 = 1 + J (-4) 0 ∧
      J (-4 : ZMod 2) 0 ≠ 0 ∧
      (∀ a b : ZMod 2, noncartan (-4) 0 a b = cartan (-4) 0 a b) ∧ γ (0 : ZMod 2) = 1 := by
  decide

/-- Example `ex-cmavalues`: with `v = (1,0)`, `Jv = (0, -3)`, the matrix `1 + 3(x + yJ)` (`x, y mod 9`) fixes
`v mod 27` iff `3x ≡ 0` and `-9y ≡ 0 mod 27`; there are exactly 3 such pairs. -/
theorem ex_cmavalues :
    (Finset.univ.filter (fun p : Fin 9 × Fin 9 =>
        (3 * (p.1 : ZMod 27) = 0) ∧ (3 * (p.2 : ZMod 27) * (-3) = 0))).card = 3 := by
  decide

/-- Example `ex-cmavalues`, via Lemma `lem-kernelstabilizer`: `ℓ^{min(ν, N-k)} = 3^{min(1, 2)} = 3`. -/
theorem ex_cmavalues' :
    ((Finset.range (3 ^ 3)).filter (fun b => 3 ^ 1 ∣ b ∧ 3 ^ (3 - 1) ∣ b)).card = 3 := by
  rw [kernel_stabilizer_card 3 3 1 1 (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Example `ex-cmavalues2`. -/
theorem ex_cmavalues2 : 12 * 3 ^ (2 * 2 - min 1 2) = 324 := by norm_num

/-- Example `ex-cmstrict`: the valuations `κ = ν_3(β² + 2)` for `β = 1, 4, 22`. -/
theorem ex_cmstrict_kappa :
    (3 ∣ 1 ^ 2 + 2 ∧ ¬ 9 ∣ 1 ^ 2 + 2) ∧ (9 ∣ 4 ^ 2 + 2 ∧ ¬ 27 ∣ 4 ^ 2 + 2) ∧
      (3 ^ 5 ∣ 22 ^ 2 + 2 ∧ ¬ 3 ^ 6 ∣ 22 ^ 2 + 2) := by
  decide

/-- Example `ex-cmstrict`: the degree table from the closed formula. -/
def cmstrictDeg (κ N : ℕ) : ℕ := if N ≤ κ then 4 * 3 ^ (N - 1) else 8 * 3 ^ (2 * N - 2 - κ)

theorem ex_cmstrict_table :
    [cmstrictDeg 1 1, cmstrictDeg 1 2, cmstrictDeg 1 3, cmstrictDeg 1 4] = [4, 24, 216, 1944] ∧
    [cmstrictDeg 2 1, cmstrictDeg 2 2, cmstrictDeg 2 3, cmstrictDeg 2 4] = [4, 12, 72, 648] ∧
    [cmstrictDeg 5 1, cmstrictDeg 5 2, cmstrictDeg 5 3, cmstrictDeg 5 4] = [4, 12, 36, 108] := by
  decide

end EllPrimary
