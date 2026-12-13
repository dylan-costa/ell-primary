import EllPrimary.Cartan

/-!
# Stabilizers (Lemmas `lem-cartanstabilizer`, `lem-noncartanstabilizer`) and kernel stabilizers
(Lemma `lem-kernelstabilizer`)

Over any commutative ring `R` (in the paper `R = ℤ/ℓⁿ` or `ℤ_ℓ`) we prove the characterizations of the Cartan
and non-Cartan matrices fixing a vector `v = (α, β)ᵗ` in which one coordinate is a unit, and the determinant
identity that decides when the fixing Cartan matrix is invertible. The counting statement of Lemma
`lem-kernelstabilizer` is proved in `ℕ`.
-/

namespace EllPrimary

open Matrix

variable {R : Type*} [CommRing R] (δ φ : R)

theorem vec2_eq_iff (x y α β : R) : (![x, y] : Fin 2 → R) = ![α, β] ↔ x = α ∧ y = β := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem cartan_mulVec' (a b α β : R) :
    cartan δ φ a b *ᵥ ![α, β] = ![(a + b * φ) * α + b * β, δ * b * α + a * β] := by
  ext i; fin_cases i <;> simp [cartan, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem noncartan_mulVec' (a b α β : R) :
    noncartan δ φ a b *ᵥ ![α, β] = ![-a * α + b * β, (a * φ - δ * b) * α + a * β] := by
  ext i; fin_cases i <;> simp [noncartan, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Lemma `lem-cartanstabilizer` (1): if `β` is a unit then `(a + bJ) v = v` iff
`a = 1 - δ b α / β` and `b Δ(α, β) = 0`. -/
theorem cartan_fixes_iff_of_unit_β (a b α : R) (β : Rˣ) :
    cartan δ φ a b *ᵥ ![α, (β : R)] = ![α, (β : R)] ↔
      a = 1 - δ * b * α * ↑β⁻¹ ∧ b * Δ δ φ α β = 0 := by
  rw [cartan_mulVec', vec2_eq_iff]
  have h : (β : R) * ↑β⁻¹ = 1 := by simp
  set w : R := ↑β⁻¹
  simp only [Δ]
  constructor
  · rintro ⟨h1, h2⟩
    have ha : a = 1 - δ * b * α * w := by linear_combination w * h2 + (1 - a) * h
    refine ⟨ha, ?_⟩
    rw [ha] at h1
    linear_combination (β : R) * h1 + δ * b * α ^ 2 * h
  · rintro ⟨ha, hb⟩
    rw [ha]
    constructor
    · linear_combination w * hb - (b * φ * α + b * β) * h
    · linear_combination (-(δ * b * α)) * h

/-- Lemma `lem-cartanstabilizer` (1), determinant: with `a = 1 - δbα/β`,
`det(a + bJ) = 1 + (b/β)(βφ - 2δα) - (δb²/β²) Δ(α, β)`. -/
theorem det_cartan_fixing_β (b α : R) (β : Rˣ) :
    (cartan δ φ (1 - δ * b * α * ↑β⁻¹) b).det =
      1 + b * ↑β⁻¹ * (β * φ - 2 * δ * α) - δ * b ^ 2 * ↑β⁻¹ ^ 2 * Δ δ φ α β := by
  rw [det_cartan]
  have h : (β : R) * ↑β⁻¹ = 1 := by simp
  set w : R := ↑β⁻¹
  simp only [Δ]
  linear_combination (-(b * φ - δ * b ^ 2 * α * φ * w - δ * b ^ 2 * (1 + β * w))) * h

/-- Lemma `lem-cartanstabilizer` (2): if `α` is a unit then `(a + bJ) v = v` iff
`a = 1 - b (αφ + β)/α` and `b Δ(α, β) = 0`. -/
theorem cartan_fixes_iff_of_unit_α (a b β : R) (α : Rˣ) :
    cartan δ φ a b *ᵥ ![(α : R), β] = ![(α : R), β] ↔
      a = 1 - b * (α * φ + β) * ↑α⁻¹ ∧ b * Δ δ φ α β = 0 := by
  rw [cartan_mulVec', vec2_eq_iff]
  have h : (α : R) * ↑α⁻¹ = 1 := by simp
  set w : R := ↑α⁻¹
  simp only [Δ]
  constructor
  · rintro ⟨h1, h2⟩
    have ha : a = 1 - b * (α * φ + β) * w := by linear_combination w * h1 + (1 - a) * h
    refine ⟨ha, ?_⟩
    rw [ha] at h2
    linear_combination (-(α : R)) * h2 - b * (α * φ + β) * β * h
  · rintro ⟨ha, hb⟩
    rw [ha]
    constructor
    · linear_combination (-(b * (α * φ + β))) * h
    · linear_combination (-w) * hb - δ * b * α * h

/-- Lemma `lem-noncartanstabilizer` (1): if `β` is a unit, the non-Cartan matrix `(-a b; aφ - δb a)` fixes
`v` iff `b = (a + 1) α / β` and `a Δ(α, β) = β² + δα²`. -/
theorem noncartan_fixes_iff_of_unit_β (a b α : R) (β : Rˣ) :
    noncartan δ φ a b *ᵥ ![α, (β : R)] = ![α, (β : R)] ↔
      b = (a + 1) * α * ↑β⁻¹ ∧ a * Δ δ φ α β = β ^ 2 + δ * α ^ 2 := by
  rw [noncartan_mulVec', vec2_eq_iff]
  have h : (β : R) * ↑β⁻¹ = 1 := by simp
  set w : R := ↑β⁻¹
  simp only [Δ]
  constructor
  · rintro ⟨h1, h2⟩
    have hb : b = (a + 1) * α * w := by linear_combination w * h1 - b * h
    refine ⟨hb, ?_⟩
    rw [hb] at h2
    linear_combination (β : R) * h2 + δ * (a + 1) * α ^ 2 * h
  · rintro ⟨hb, ha⟩
    rw [hb]
    constructor
    · linear_combination ((a + 1) * α) * h
    · linear_combination w * ha - (a * φ * α + a * β - β) * h

/-- Lemma `lem-noncartanstabilizer` (2): if `α` is a unit, the non-Cartan matrix fixes `v` iff
`a = -1 + bβ/α` and `b Δ(α, β) = α (2β + φα)`. -/
theorem noncartan_fixes_iff_of_unit_α (a b β : R) (α : Rˣ) :
    noncartan δ φ a b *ᵥ ![(α : R), β] = ![(α : R), β] ↔
      a = -1 + b * β * ↑α⁻¹ ∧ b * Δ δ φ α β = α * (2 * β + φ * α) := by
  rw [noncartan_mulVec', vec2_eq_iff]
  have h : (α : R) * ↑α⁻¹ = 1 := by simp
  set w : R := ↑α⁻¹
  simp only [Δ]
  constructor
  · rintro ⟨h1, h2⟩
    have ha : a = -1 + b * β * w := by linear_combination (-w) * h1 - (a + 1) * h
    refine ⟨ha, ?_⟩
    rw [ha] at h2
    linear_combination (α : R) * h2 - (b * β ^ 2 + b * α * β * φ) * h
  · rintro ⟨ha, hb⟩
    rw [ha]
    constructor
    · linear_combination (-(b * β)) * h
    · linear_combination w * hb + (φ * α + δ * b * α + 2 * β) * h

/-- Lemma `lem-cartanstabilizer`, "Moreover": a Cartan matrix `a + bJ ≠ 1` fixing `v` (over a domain) exists
only if `Δ(v) = 0`; namely, if `β` is a unit and `b ≠ 0`, `(a + bJ) v = v` forces `Δ(α, β) = 0`. -/
theorem cartan_fixes_nontrivial {S : Type*} [CommRing S] [IsDomain S] (δ φ a b α : S) (β : Sˣ) (hb : b ≠ 0)
    (hfix : cartan δ φ a b *ᵥ ![α, (β : S)] = ![α, (β : S)]) : Δ δ φ α β = 0 := by
  have := ((cartan_fixes_iff_of_unit_β δ φ a b α β).1 hfix).2
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hb
  · exact h

/-! ### Counting in Lemma `lem-kernelstabilizer`

`K_{N,k} ∩ S_P` is in bijection with the `b ∈ ℤ/ℓ^N` with `ℓ^k ∣ b` and `b Δ(v) ≡ 0 mod ℓ^N`, i.e.
`ℓ^{N-ν} ∣ b` where `ν = ν_N(v)`. -/

/-- The number of multiples of `m` in `[0, m * q)` is `q`. -/
theorem card_multiples_range (m q : ℕ) (hm : 0 < m) :
    ((Finset.range (m * q)).filter (fun b => m ∣ b)).card = q := by
  have : (Finset.range (m * q)).filter (fun b => m ∣ b) =
      (Finset.range q).map ⟨(m * ·), mul_right_injective₀ hm.ne'⟩ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hb, c, rfl⟩
      exact ⟨c, Nat.lt_of_mul_lt_mul_left hb, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hc hm, dvd_mul_right _ _⟩
  rw [this, Finset.card_map, Finset.card_range]

/-- Lemma `lem-kernelstabilizer`, counting: for `k ≤ N` and `ν ≤ N`,
`#{b < ℓ^N : ℓ^k ∣ b, ℓ^{N-ν} ∣ b} = ℓ^{min(ν, N-k)}`. -/
theorem kernel_stabilizer_card (ℓ N k ν : ℕ) (hℓ : 1 < ℓ) (hk : k ≤ N) (hν : ν ≤ N) :
    ((Finset.range (ℓ ^ N)).filter (fun b => ℓ ^ k ∣ b ∧ ℓ ^ (N - ν) ∣ b)).card = ℓ ^ min ν (N - k) := by
  have hℓ0 : 0 < ℓ := by omega
  have key : ∀ b, (ℓ ^ k ∣ b ∧ ℓ ^ (N - ν) ∣ b) ↔ ℓ ^ max k (N - ν) ∣ b := by
    intro b
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_total k (N - ν) with h | h
      · rw [max_eq_right h]; exact h2
      · rw [max_eq_left h]; exact h1
    · intro h
      exact ⟨(Nat.pow_dvd_pow ℓ (le_max_left _ _)).trans h, (Nat.pow_dvd_pow ℓ (le_max_right _ _)).trans h⟩
  have hsplit : ℓ ^ N = ℓ ^ max k (N - ν) * ℓ ^ (N - max k (N - ν)) := by
    rw [← pow_add]; congr 1; omega
  have hmin : N - max k (N - ν) = min ν (N - k) := by omega
  simp_rw [key]
  rw [hsplit, card_multiples_range _ _ (pow_pos hℓ0 _), hmin]

/-- Proof of Lemma `lem-noncartanstabilizer`: a non-Cartan matrix has trace `0`, so `h² = -det(h) • 1`
(Cayley–Hamilton). -/
theorem noncartan_sq (a b : R) :
    noncartan δ φ a b * noncartan δ φ a b = (-(noncartan δ φ a b).det) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [det_noncartan]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [noncartan, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Proof of Lemma `lem-noncartanstabilizer`: if a non-Cartan `h` fixes `v`, then `-det(h) • v = v`. Over
`ℤ/ℓⁿ` with `v` primitive this gives `det h ≡ -1 (mod ℓ)`, the last statement of the lemma in main_v14
(see `noncartan_fix_det_unit`). -/
theorem noncartan_fix_det (a b : R) (v : Fin 2 → R) (hv : noncartan δ φ a b *ᵥ v = v) :
    (-(noncartan δ φ a b).det) • v = v := by
  calc (-(noncartan δ φ a b).det) • v
      = ((-(noncartan δ φ a b).det) • (1 : Matrix (Fin 2) (Fin 2) R)) *ᵥ v := by
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    _ = (noncartan δ φ a b * noncartan δ φ a b) *ᵥ v := by rw [noncartan_sq]
    _ = noncartan δ φ a b *ᵥ (noncartan δ φ a b *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = v := by rw [hv, hv]

/-- The last statement of Lemma `lem-noncartanstabilizer` (main_v14): if a non-Cartan matrix `h` fixes `v`
and one coordinate of `v` is a unit, then `det h = -1`, so `a² + abφ - δb² = 1`. Over `ℤ/ℓⁿ` with `v`
primitive this is even an equality modulo `ℓⁿ` (the paper only needs it modulo `ℓ`). -/
theorem noncartan_fix_det_unit (a b : R) (v : Fin 2 → R) (hu : IsUnit (v 0) ∨ IsUnit (v 1))
    (hv : noncartan δ φ a b *ᵥ v = v) : (noncartan δ φ a b).det = -1 := by
  have h := noncartan_fix_det δ φ a b v hv
  have key : ∀ i, (-(noncartan δ φ a b).det - 1) * v i = 0 := fun i => by
    have hi := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    rw [sub_mul, hi, one_mul, sub_self]
  rcases hu with hu | hu
  · have := (hu.mul_left_eq_zero).mp (key 0)
    linear_combination -this
  · have := (hu.mul_left_eq_zero).mp (key 1)
    linear_combination -this

end EllPrimary
