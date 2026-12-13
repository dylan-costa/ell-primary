import Mathlib

/-!
# The invariant `M` (Lemmas `lem-maxelladicvaluation`, `lem-maxelladicvaluation2`)

For `φ = 0` the norm form is `Δ(α, β) = β² - δα²`. Only vectors with `α` a unit matter (if `α` is not a unit,
`β` is, and `Δ` is a unit). We prove, for integers (i.e. for every finite level `ℓ^n`), the upper bounds on
`ν_ℓ(Δ(α, β))` for `α` prime to `ℓ`, and that they are attained:

* (1) `t = ν_ℓ(δ)` odd: `ℓ^{t+1} ∤ Δ`, and `Δ(1, 0) = -δ` has valuation `t`;
* (2) `t` even, `ℓ` odd, `u = δ/ℓ^t` a non-square mod `ℓ`: `ℓ^{t+1} ∤ Δ`;
* (3) `ℓ = 2`, `t` even, `u ≡ 3, 7 mod 8`: `2^{t+2} ∤ Δ` and `2^{t+1} ∣ Δ(1, 2^{t/2})`;
  `u ≡ 5 mod 8`: `2^{t+3} ∤ Δ` and `2^{t+2} ∣ Δ(1, 2^{t/2})`.
* Lemma `lem-maxelladicvaluation2` (1): `ℓ = 2`, `φ` and `δ` odd: `Δ(α, β)` is odd for every primitive `v`.
-/

namespace EllPrimary

/-- If `p` is prime and `p^(2k) ∣ β²`, then `p^k ∣ β`. -/
theorem pow_dvd_of_sq_dvd (p : ℕ) (k : ℕ) (β : ℤ) (h : (p : ℤ) ^ (2 * k) ∣ β ^ 2) : (p : ℤ) ^ k ∣ β := by
  have : ((p : ℤ) ^ k) ^ 2 ∣ β ^ 2 := by rwa [← pow_mul, mul_comm]
  exact (Int.pow_dvd_pow_iff (by norm_num)).1 this

/-- Lemma `lem-maxelladicvaluation` (1): `t = 2k + 1` odd, `α`, `u` prime to `p`:
`p^{t+1} ∤ β² - p^t u α²`. -/
theorem M_odd (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (u α β : ℤ) (hu : ¬ (p : ℤ) ∣ u) (hα : ¬ (p : ℤ) ∣ α) :
    ¬ (p : ℤ) ^ (2 * k + 2) ∣ β ^ 2 - (p : ℤ) ^ (2 * k + 1) * u * α ^ 2 := by
  intro h
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  -- p^(2k+1) ∣ β²
  have h1 : (p : ℤ) ^ (2 * k + 1) ∣ β ^ 2 := by
    have : (p : ℤ) ^ (2 * k + 1) ∣ β ^ 2 - (p : ℤ) ^ (2 * k + 1) * u * α ^ 2 :=
      (pow_dvd_pow _ (by omega)).trans h
    have h2 : (p : ℤ) ^ (2 * k + 1) ∣ (p : ℤ) ^ (2 * k + 1) * u * α ^ 2 := by
      rw [mul_assoc]; exact dvd_mul_right _ _
    simpa using dvd_add this h2
  -- hence p^k ∣ β, β = p^k e, and p ∣ e² so p ∣ e
  obtain ⟨e, rfl⟩ := pow_dvd_of_sq_dvd p k β ((pow_dvd_pow _ (by omega)).trans h1)
  have he : (p : ℤ) ∣ e := by
    have : (p : ℤ) ^ (2 * k) * p ∣ (p : ℤ) ^ (2 * k) * e ^ 2 := by
      have := h1; rw [mul_pow, ← pow_mul, mul_comm k 2, pow_succ] at this; exact this
    exact hpz.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero _ hpz.ne_zero)).1 this)
  obtain ⟨f, rfl⟩ := he
  -- now p^(2k+2) ∣ β², so p^(2k+2) ∣ p^(2k+1) u α², so p ∣ u α²
  have h3 : (p : ℤ) ^ (2 * k + 2) ∣ ((p : ℤ) ^ k * (p * f)) ^ 2 := ⟨f ^ 2, by ring⟩
  have h4 : (p : ℤ) ^ (2 * k + 1) * p ∣ (p : ℤ) ^ (2 * k + 1) * (u * α ^ 2) := by
    have := (dvd_sub h3 h)
    rw [sub_sub_cancel] at this
    rw [← pow_succ]; rw [← mul_assoc]; exact this
  have h5 := (mul_dvd_mul_iff_left (pow_ne_zero _ hpz.ne_zero)).1 h4
  rcases hpz.dvd_or_dvd h5 with h6 | h6
  · exact hu h6
  · exact hα (hpz.dvd_of_dvd_pow h6)

/-- Lemma `lem-maxelladicvaluation` (1), attained: `Δ(1, 0) = -δ`. -/
theorem M_odd_attained (p : ℕ) (k : ℕ) (u : ℤ) :
    (p : ℤ) ^ (2 * k + 1) ∣ (0 : ℤ) ^ 2 - (p : ℤ) ^ (2 * k + 1) * u * 1 ^ 2 := ⟨-u, by ring⟩

/-- Lemma `lem-maxelladicvaluation` (2): `t = 2k` even, `p` odd prime, `u` a non-square modulo `p`, `α` prime
to `p`: `p^{2k+1} ∤ β² - p^{2k} u α²`. -/
theorem M_even_nonsquare (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (u α β : ℤ)
    (hu : ¬ IsSquare (u : ZMod p)) (hα : ¬ (p : ℤ) ∣ α) :
    ¬ (p : ℤ) ^ (2 * k + 1) ∣ β ^ 2 - (p : ℤ) ^ (2 * k) * u * α ^ 2 := by
  intro h
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have h1 : (p : ℤ) ^ (2 * k) ∣ β ^ 2 := by
    have : (p : ℤ) ^ (2 * k) ∣ β ^ 2 - (p : ℤ) ^ (2 * k) * u * α ^ 2 := (pow_dvd_pow _ (by omega)).trans h
    have h2 : (p : ℤ) ^ (2 * k) ∣ (p : ℤ) ^ (2 * k) * u * α ^ 2 := by rw [mul_assoc]; exact dvd_mul_right _ _
    simpa using dvd_add this h2
  obtain ⟨e, rfl⟩ := pow_dvd_of_sq_dvd p k β h1
  have h3 : (p : ℤ) ^ (2 * k) * p ∣ (p : ℤ) ^ (2 * k) * (e ^ 2 - u * α ^ 2) := by
    rw [← pow_succ]; convert h using 1; ring
  have h4 := (mul_dvd_mul_iff_left (pow_ne_zero _ hpz.ne_zero)).1 h3
  -- in ZMod p: e² = u α², α ≠ 0, so u = (e/α)²
  have h5 : ((e ^ 2 - u * α ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h4
  have hα' : (α : ZMod p) ≠ 0 := by
    intro h0; exact hα ((ZMod.intCast_zmod_eq_zero_iff_dvd α p).1 h0)
  apply hu
  refine ⟨(e : ZMod p) / α, ?_⟩
  push_cast at h5
  field_simp
  linear_combination -h5

/-- Lemma `lem-maxelladicvaluation` (3), `u ≡ 3, 7 mod 8`: `2^{t+2} ∤ β² - 2^t u α²` for `α` odd, `t = 2k`. -/
theorem M_two_37 (k : ℕ) (u α β : ℤ) (hu : u % 8 = 3 ∨ u % 8 = 7) (hα : α % 2 = 1) :
    ¬ (2 : ℤ) ^ (2 * k + 2) ∣ β ^ 2 - (2 : ℤ) ^ (2 * k) * u * α ^ 2 := by
  intro h
  have h1 : (2 : ℤ) ^ (2 * k) ∣ β ^ 2 := by
    have : (2 : ℤ) ^ (2 * k) ∣ β ^ 2 - (2 : ℤ) ^ (2 * k) * u * α ^ 2 := (pow_dvd_pow _ (by omega)).trans h
    have h2 : (2 : ℤ) ^ (2 * k) ∣ (2 : ℤ) ^ (2 * k) * u * α ^ 2 := by rw [mul_assoc]; exact dvd_mul_right _ _
    simpa using dvd_add this h2
  obtain ⟨e, rfl⟩ := pow_dvd_of_sq_dvd 2 k β (by exact_mod_cast h1)
  have h3 : (2 : ℤ) ^ (2 * k) * 4 ∣ (2 : ℤ) ^ (2 * k) * (e ^ 2 - u * α ^ 2) := by
    have : (2 : ℤ) ^ (2 * k + 2) = 2 ^ (2 * k) * 4 := by rw [pow_add]; norm_num
    rw [← this]; convert h using 1; push_cast; ring
  have h4 := (mul_dvd_mul_iff_left (pow_ne_zero (2 * k) (two_ne_zero : (2 : ℤ) ≠ 0))).1 h3
  -- e² - u α² ≡ 0 mod 4 is impossible: work modulo 8
  have hα8 : α % 8 = 1 ∨ α % 8 = 3 ∨ α % 8 = 5 ∨ α % 8 = 7 := by omega
  have he8 : e % 8 = 0 ∨ e % 8 = 1 ∨ e % 8 = 2 ∨ e % 8 = 3 ∨ e % 8 = 4 ∨ e % 8 = 5 ∨ e % 8 = 6 ∨ e % 8 = 7 := by
    omega
  have h8 : (e ^ 2 - u * α ^ 2) % 8 = 0 ∨ (e ^ 2 - u * α ^ 2) % 8 = 4 := by
    generalize e ^ 2 - u * α ^ 2 = X at h4 ⊢; omega
  have : (e ^ 2 - u * α ^ 2) % 8 = ((e % 8) ^ 2 - (u % 8) * (α % 8) ^ 2) % 8 := by
    simp [Int.sub_emod, Int.mul_emod, pow_two]
  rw [this] at h8
  rcases hu with hu | hu <;> rcases hα8 with ha | ha | ha | ha <;>
    rcases he8 with he | he | he | he | he | he | he | he <;> simp [hu, ha, he] at h8

/-- Lemma `lem-maxelladicvaluation` (3), `u ≡ 5 mod 8`: `2^{t+3} ∤ β² - 2^t u α²` for `α` odd, `t = 2k`. -/
theorem M_two_5 (k : ℕ) (u α β : ℤ) (hu : u % 8 = 5) (hα : α % 2 = 1) :
    ¬ (2 : ℤ) ^ (2 * k + 3) ∣ β ^ 2 - (2 : ℤ) ^ (2 * k) * u * α ^ 2 := by
  intro h
  have h1 : (2 : ℤ) ^ (2 * k) ∣ β ^ 2 := by
    have : (2 : ℤ) ^ (2 * k) ∣ β ^ 2 - (2 : ℤ) ^ (2 * k) * u * α ^ 2 := (pow_dvd_pow _ (by omega)).trans h
    have h2 : (2 : ℤ) ^ (2 * k) ∣ (2 : ℤ) ^ (2 * k) * u * α ^ 2 := by rw [mul_assoc]; exact dvd_mul_right _ _
    simpa using dvd_add this h2
  obtain ⟨e, rfl⟩ := pow_dvd_of_sq_dvd 2 k β (by exact_mod_cast h1)
  have h3 : (2 : ℤ) ^ (2 * k) * 8 ∣ (2 : ℤ) ^ (2 * k) * (e ^ 2 - u * α ^ 2) := by
    have : (2 : ℤ) ^ (2 * k + 3) = 2 ^ (2 * k) * 8 := by rw [pow_add]; norm_num
    rw [← this]; convert h using 1; push_cast; ring
  have h4 := (mul_dvd_mul_iff_left (pow_ne_zero (2 * k) (two_ne_zero : (2 : ℤ) ≠ 0))).1 h3
  have hα8 : α % 8 = 1 ∨ α % 8 = 3 ∨ α % 8 = 5 ∨ α % 8 = 7 := by omega
  have he8 : e % 8 = 0 ∨ e % 8 = 1 ∨ e % 8 = 2 ∨ e % 8 = 3 ∨ e % 8 = 4 ∨ e % 8 = 5 ∨ e % 8 = 6 ∨ e % 8 = 7 := by
    omega
  have h8 : (e ^ 2 - u * α ^ 2) % 8 = 0 := Int.emod_eq_zero_of_dvd h4
  have : (e ^ 2 - u * α ^ 2) % 8 = ((e % 8) ^ 2 - (u % 8) * (α % 8) ^ 2) % 8 := by
    simp [Int.sub_emod, Int.mul_emod, pow_two]
  rw [this] at h8
  rcases hα8 with ha | ha | ha | ha <;>
    rcases he8 with he | he | he | he | he | he | he | he <;> simp [hu, ha, he] at h8

/-- Lemma `lem-maxelladicvaluation` (3), attained: `Δ(1, 2^k) = 2^{2k}(1 - u)`. -/
theorem M_two_attained (k : ℕ) (u : ℤ) :
    ((2 : ℤ) ^ k) ^ 2 - (2 : ℤ) ^ (2 * k) * u * 1 ^ 2 = 2 ^ (2 * k) * (1 - u) := by ring

theorem M_two_37_attained (k : ℕ) (u : ℤ) (hu : u % 8 = 3 ∨ u % 8 = 7) :
    (2 : ℤ) ^ (2 * k + 1) ∣ ((2 : ℤ) ^ k) ^ 2 - (2 : ℤ) ^ (2 * k) * u * 1 ^ 2 := by
  rw [M_two_attained, pow_succ]
  exact mul_dvd_mul_left _ (by omega)

theorem M_two_5_attained (k : ℕ) (u : ℤ) (hu : u % 8 = 5) :
    (2 : ℤ) ^ (2 * k + 2) ∣ ((2 : ℤ) ^ k) ^ 2 - (2 : ℤ) ^ (2 * k) * u * 1 ^ 2 := by
  rw [M_two_attained, pow_add]
  exact mul_dvd_mul_left _ (by norm_num; omega)

/-- Lemma `lem-maxelladicvaluation2` (1): `ℓ = 2`, `φ`, `δ` odd: `Δ(α, β) = β² + φαβ - δα²` is odd for every
`(α, β) ≢ (0, 0) mod 2`, i.e. `M = 0`. -/
theorem M_two_odd_disc : ∀ α β : ZMod 2, (α, β) ≠ (0, 0) → β ^ 2 + 1 * α * β - 1 * α ^ 2 ≠ 0 := by
  decide

/-- Lemma `lem-maxelladicvaluation2` (2), first step: for `δ` even, `x² + φx - δ ≡ x(x + 1) mod 2` has the simple
roots `0, 1` (Hensel's lemma then gives `M = ∞`). -/
theorem M_two_even_disc_roots : ∀ x : ZMod 2, x ^ 2 + 1 * x - 0 = x * (x + 1) ∧ (2 * x + 1 ≠ 0) := by
  decide

end EllPrimary
