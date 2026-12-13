import Mathlib

/-!
# Arithmetic used in the main theorems

Here `ν_ℓ` is `multiplicity ℓ` (Mathlib's `padicValNat` on `ℕ`).

* Corollaries `cor-cmfield` (5.29) and `cor-noncmfield` (3.4) of main_v14: the divisibility
  `g ℓ^{N-n} ∣ D` (resp. `g ℓ^{2N-2n} ∣ D`) gives the bound on `N`.
* The gcd computations in the proof of Theorem `thm-cmmain` for `ℓ ≥ 5`.
* The exponent step of Theorem `thm-cmbounds`(ii): `ℓ^{N-d}` divides `ℓ^{2(N-d) - min(ν, N-d)}`.
-/

namespace EllPrimary

/-- Theorem `thm-cmbounds`(ii) (main_v14): `N - d ≤ 2(N - d) - min(ν, N - d)`, so the divisibility by
`[F(T_d):F] ℓ^{2(N-d) - min(ν_N, N-d)}` gives the divisibility by `[F(T_d):F] ℓ^{N-d}`. -/
theorem cmbounds_ii_exponent (N d ν : ℕ) : N - d ≤ 2 * (N - d) - min ν (N - d) := by
  have := min_le_right ν (N - d); omega

theorem cmbounds_ii_dvd (ℓ N d ν : ℕ) : ℓ ^ (N - d) ∣ ℓ ^ (2 * (N - d) - min ν (N - d)) :=
  pow_dvd_pow ℓ (cmbounds_ii_exponent N d ν)

/-- If `p` does not divide `x` or `y`, then `gcd(x p^a, y p^b) = gcd(x, y) p^{min(a,b)}`. -/
theorem gcd_mul_pow (p x y a b : ℕ) (hp : p.Prime) (hx : ¬ p ∣ x) (hy : ¬ p ∣ y) :
    Nat.gcd (x * p ^ a) (y * p ^ b) = Nat.gcd x y * p ^ min a b := by
  have hcx : Nat.Coprime (p ^ (b - min a b)) x := (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hx))
  have hcy : Nat.Coprime (p ^ (a - min a b)) y := (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hy))
  have ha : x * p ^ a = (x * p ^ (a - min a b)) * p ^ min a b := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  have hb : y * p ^ b = (y * p ^ (b - min a b)) * p ^ min a b := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  rw [ha, hb, Nat.gcd_mul_right]
  congr 1
  rcases le_total a b with h | h
  · rw [min_eq_left h, Nat.sub_self, pow_zero, mul_one]
    rw [Nat.Coprime.gcd_mul_right_cancel_right]
    exact (min_eq_left h ▸ hcx)
  · rw [min_eq_right h, Nat.sub_self, pow_zero, mul_one]
    rw [Nat.Coprime.gcd_mul_right_cancel]
    exact (min_eq_right h ▸ hcy)

/-- Theorem `thm-cmmain`, generic `ℓ`, `s ≥ 1`:
`gcd(2(ℓ-1)² ℓ^a, 2(ℓ²-1) ℓ^b) = 4(ℓ-1) ℓ^{min(a,b)}` for an odd prime `ℓ`. -/
theorem gcd_generic (ℓ a b : ℕ) (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    Nat.gcd (2 * (ℓ - 1) ^ 2 * ℓ ^ a) (2 * (ℓ ^ 2 - 1) * ℓ ^ b) = 4 * (ℓ - 1) * ℓ ^ min a b := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hsq : (m + 1) ^ 2 - 1 = m * (m + 2) := by
    rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
  rw [hsq]
  have heven : 2 ∣ m := by
    rcases hℓ.eq_two_or_odd' with h | ⟨j, hj⟩
    · omega
    · exact ⟨j, by omega⟩
  have hnd2 : ¬ (m + 1) ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hndm : ¬ (m + 1) ∣ m := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hndm2 : ¬ (m + 1) ∣ m + 2 := fun h => by
    have : (m + 1) ∣ 1 := (Nat.dvd_add_right (dvd_refl (m + 1))).1 (by simpa [add_assoc] using h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  have hx : ¬ (m + 1) ∣ 2 * m ^ 2 := by
    intro h
    rcases (Nat.Prime.dvd_mul hℓ).1 h with h | h
    · exact hnd2 h
    · exact hndm (hℓ.dvd_of_dvd_pow h)
  have hy : ¬ (m + 1) ∣ 2 * (m * (m + 2)) := by
    intro h
    rcases (Nat.Prime.dvd_mul hℓ).1 h with h | h
    · exact hnd2 h
    · rcases (Nat.Prime.dvd_mul hℓ).1 h with h | h
      · exact hndm h
      · exact hndm2 h
  rw [gcd_mul_pow (m + 1) _ _ a b hℓ hx hy]
  congr 1
  rw [show 2 * m ^ 2 = (2 * m) * m by ring, show 2 * (m * (m + 2)) = (2 * m) * (m + 2) by ring,
    Nat.gcd_mul_left, Nat.gcd_self_add_right, Nat.gcd_eq_right heven]
  ring

/-- Theorem `thm-cmmain`, `ℓ ∣ Δ_K f²`, `s = 0`: `gcd(h ℓ^{2N-2}, 4h ℓ^{N-1}) = h ℓ^{N-1}` with
`h = (ℓ-1)/2` (values of `N_r^(2)` and `N_s`). -/
theorem gcd_ramified_s0 (ℓ h N : ℕ) (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (hh : ¬ ℓ ∣ h) (hN : 1 ≤ N) :
    Nat.gcd (h * ℓ ^ (2 * N - 2)) (4 * h * ℓ ^ (N - 1)) = h * ℓ ^ (N - 1) := by
  have h4 : ¬ ℓ ∣ 4 * h := by
    intro hd
    rcases (Nat.Prime.dvd_mul hℓ).1 hd with h' | h'
    · have : ℓ ∣ 2 ^ 2 := by norm_num; exact h'
      have := Nat.le_of_dvd (by norm_num) (hℓ.dvd_of_dvd_pow this); omega
    · exact hh h'
  rw [gcd_mul_pow ℓ _ _ _ _ hℓ hh h4, Nat.gcd_mul_left_right, min_eq_right (by omega)]

/-- Theorem `thm-cmmain`, `ℓ ∣ Δ_K f²`, `s ≥ 1`: `gcd((ℓ-1) ℓ^a, 2(ℓ-1)² ℓ^b) = (ℓ-1) ℓ^{min(a,b)}`. -/
theorem gcd_ramified_s1 (ℓ a b : ℕ) (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    Nat.gcd ((ℓ - 1) * ℓ ^ a) (2 * (ℓ - 1) ^ 2 * ℓ ^ b) = (ℓ - 1) * ℓ ^ min a b := by
  have hnd : ¬ ℓ ∣ ℓ - 1 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hnd2 : ¬ ℓ ∣ 2 * (ℓ - 1) ^ 2 := by
    intro h
    rcases (Nat.Prime.dvd_mul hℓ).1 h with h | h
    · have := Nat.le_of_dvd (by norm_num) h; omega
    · exact hnd (hℓ.dvd_of_dvd_pow h)
  rw [gcd_mul_pow ℓ _ _ a b hℓ hnd hnd2]
  congr 1
  rw [show 2 * (ℓ - 1) ^ 2 = (ℓ - 1) * (2 * (ℓ - 1)) by ring, Nat.gcd_mul_right_right]

/-- Corollary `cor-cmfield` (5.29): if `g ℓ^{N-n} ∣ D` with `D ≠ 0`, then `N ≤ ν_ℓ(D) - ν_ℓ(g) + n`
(and `ν_ℓ(g) ≤ ν_ℓ(D)`). -/
theorem cmfield_bound (ℓ g D N n : ℕ) [hℓ : Fact ℓ.Prime] (hD : D ≠ 0) (hnN : n ≤ N)
    (h : g * ℓ ^ (N - n) ∣ D) :
    multiplicity ℓ g ≤ multiplicity ℓ D ∧ N ≤ multiplicity ℓ D - multiplicity ℓ g + n := by
  have hg : g ≠ 0 := by rintro rfl; simp at h; exact hD h
  have h1 : ℓ ^ (multiplicity ℓ g + (N - n)) ∣ D := by
    rw [pow_add]; exact (mul_dvd_mul (pow_multiplicity_dvd ..) (dvd_refl _)).trans h
  have h2 := (multiplicity_dvd_iff_le hD).1 h1
  omega

/-- Corollary `cor-noncmfield` (3.4): if `g ℓ^{2N-2n} ∣ D` with `D ≠ 0` and `N > n`,
then `N ≤ ⌊(ν_ℓ(D) - ν_ℓ(g) + 2n)/2⌋`. -/
theorem noncm_field_bound (ℓ g D N n : ℕ) [hℓ : Fact ℓ.Prime] (hD : D ≠ 0) (hnN : n ≤ N)
    (h : g * ℓ ^ (2 * N - 2 * n) ∣ D) :
    multiplicity ℓ g ≤ multiplicity ℓ D ∧ N ≤ (multiplicity ℓ D - multiplicity ℓ g + 2 * n) / 2 := by
  have hg : g ≠ 0 := by rintro rfl; simp at h; exact hD h
  have h1 : ℓ ^ (multiplicity ℓ g + (2 * N - 2 * n)) ∣ D := by
    rw [pow_add]; exact (mul_dvd_mul (pow_multiplicity_dvd ..) (dvd_refl _)).trans h
  have h2 := (multiplicity_dvd_iff_le hD).1 h1
  omega

/-- Proof of Theorem `thm-cmmain`, `ℓ = 2`, `s ≥ 3`: for a row of Table `tab-cmimages` with `d ≤ s ≤ N`, `2`-part
`2^a` of `|G_d|` and invariant `M`, if `a ≥ 2d - 1`, or `a = 2d - 2` and `M = 1`, then the exponent
`e = a + 2N - 2d - min(M, N - s)` of `g_{s,N}(G)` is at least `f(s,N) = min(2N - 2 - min(1, N - s), N + s - 1)`.
(A split row, `M = ∞`, is covered by taking any `M ≥ N - s`.) -/
theorem cm2_exponent_bound (a d M s N : ℤ) (hds : d ≤ s) (hs : s ≤ N) (hM : 0 ≤ M)
    (hrow : 2 * d - 1 ≤ a ∨ (a = 2 * d - 2 ∧ M = 1)) :
    min (2 * N - 2 - min 1 (N - s)) (N + s - 1) ≤ a + 2 * N - 2 * d - min M (N - s) := by
  rcases hrow with h | ⟨h1, h2⟩
  · simp only [min_def]; split_ifs <;> omega
  · subst h2; simp only [min_def]; split_ifs <;> omega

/-- Proof of Theorem `thm-cmmain`, `ℓ = 3`: `gcd(2³·3^{N+s-2}, 2·3^{2N-2-min(1,N-s)}) = 2·3^{N+s-2}` for
`1 ≤ s ≤ N` (the values of `3.0.s-1.1.1` and `3.1.ns-9.6.*`). -/
theorem cm3_gcd (s N : ℕ) (hs : 1 ≤ s) (hsN : s ≤ N) :
    Nat.gcd (8 * 3 ^ (N + s - 2)) (2 * 3 ^ (2 * N - 2 - min 1 (N - s))) = 2 * 3 ^ (N + s - 2) := by
  rw [gcd_mul_pow 3 8 2 _ _ Nat.prime_three (by decide) (by decide)]
  have hmin : min (N + s - 2) (2 * N - 2 - min 1 (N - s)) = N + s - 2 := by
    simp only [min_def]; split_ifs <;> omega
  rw [hmin]
  norm_num

end EllPrimary
