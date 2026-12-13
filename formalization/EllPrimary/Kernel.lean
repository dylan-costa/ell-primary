import EllPrimary.Cartan

/-!
# Kernels of reduction (Lemma `lem-kernelcm`, Lemma `lem-kernelstabilizer`, Theorem `thm-cmbounds`)

* The trace argument: an element of `N_{δ,φ}(ℤ/ℓ^{n+1})` that is `≡ 1 mod ℓ^n` cannot be non-Cartan when
  `ℓ^n ≥ 3` (non-Cartan matrices have trace `0`, the kernel elements have trace `≡ 2 mod ℓ^n`).
* With `ε = ℓ^n` and `ε² = 0` in `ℤ/ℓ^{n+1}` (`n ≥ 1`), `(1 + εX)(1 + εY) = 1 + ε(X + Y)`, so
  `(x, y) ↦ 1 + ε(x + yJ)` is a homomorphism from `(ℤ/ℓ)²`, and every kernel element has order dividing `ℓ`.
* The kernel has `ℓ²` elements: `ℓ` choices for each of `a ≡ 1`, `b ≡ 0 mod ℓ^n` in `ℤ/ℓ^{n+1}`.
* `|G_{n+1}| = ℓ²|G_n|` for `n ≥ d` gives `|G_N| = |G_d| ℓ^{2(N-d)}`; the same induction proves
  Corollary `cor-cmcutoff` from Theorem `thm-cmstab`.
-/

namespace EllPrimary

open Matrix

/-- Trace argument of Lemma `lem-kernelcm`: if `ℓ^n = m ≥ 3`, a matrix `≡ 1 mod m` (diagonal entries
`a ≡ d ≡ 1`) has trace `≢ 0 mod M` for any multiple `M` of `m`; so it is not a non-Cartan matrix. -/
theorem kernel_trace_ne_zero (m M : ℕ) (hm : 3 ≤ m) (hmM : m ∣ M) (a d : ℤ)
    (ha : (m : ℤ) ∣ a - 1) (hd : (m : ℤ) ∣ d - 1) : ¬ (M : ℤ) ∣ a + d := by
  intro htr
  have h1 : (m : ℤ) ∣ a + d := (Int.natCast_dvd_natCast.2 hmM).trans htr
  have h2 : (m : ℤ) ∣ (a + d) - (a - 1) - (d - 1) := dvd_sub (dvd_sub h1 ha) hd
  have h3 : (m : ℤ) ∣ 2 := by convert h2 using 1; ring
  have := Int.le_of_dvd (by norm_num) h3
  omega

variable {R : Type*} [CommRing R]

/-- `(1 + εX)(1 + εY) = 1 + ε(X + Y)` when `ε² = 0`. -/
theorem one_add_smul_mul {n : Type*} [Fintype n] [DecidableEq n] (ε : R) (hε : ε * ε = 0)
    (X Y : Matrix n n R) : (1 + ε • X) * (1 + ε • Y) = 1 + ε • (X + Y) := by
  have : (ε • X) * (ε • Y) = 0 := by
    rw [smul_mul_smul_comm, hε, zero_smul]
  rw [add_mul, one_mul, mul_add, mul_one, this, smul_add]
  abel

/-- `(1 + εX)^k = 1 + (k ε) X` when `ε² = 0`; with `k = ℓ` and `ℓ ε = ℓ^{n+1} = 0` every kernel element has
order dividing `ℓ`, so the kernel is `≅ (ℤ/ℓ)²`. -/
theorem one_add_smul_pow {n : Type*} [Fintype n] [DecidableEq n] (ε : R) (hε : ε * ε = 0)
    (X : Matrix n n R) (k : ℕ) : (1 + ε • X) ^ k = 1 + ((k : R) * ε) • X := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    have : (1 + ((k : R) * ε) • X) * (1 + ε • X) = 1 + ((k : R) * ε) • X + ε • X := by
      rw [add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm]
      rw [show (k : R) * ε * ε = (k : R) * (ε * ε) by ring, hε, mul_zero, zero_smul, add_zero]
      abel
    rw [this, add_assoc, ← add_smul]; push_cast; ring_nf

/-- In `ℤ/ℓ^{n+1}`, `ε = ℓ^n` satisfies `ε² = 0` for `n ≥ 1`. -/
theorem sq_pow_eq_zero (ℓ n : ℕ) (hn : 1 ≤ n) :
    ((ℓ : ZMod (ℓ ^ (n + 1))) ^ n) * ((ℓ : ZMod (ℓ ^ (n + 1))) ^ n) = 0 := by
  rw [← pow_add]
  have : ℓ ^ (n + 1) ∣ ℓ ^ (n + n) := Nat.pow_dvd_pow ℓ (by omega)
  exact_mod_cast (ZMod.natCast_eq_zero_iff (ℓ ^ (n + n)) (ℓ ^ (n + 1))).2 this

/-- `ℓ · ℓ^n = 0` in `ℤ/ℓ^{n+1}`. -/
theorem mul_pow_eq_zero (ℓ n : ℕ) : (ℓ : ZMod (ℓ ^ (n + 1))) * (ℓ : ZMod (ℓ ^ (n + 1))) ^ n = 0 := by
  rw [← pow_succ']
  exact_mod_cast ZMod.natCast_self (ℓ ^ (n + 1))

/-- Every element `1 + ℓ^n X` of the kernel of reduction modulo `ℓ^n` in `GL₂(ℤ/ℓ^{n+1})` satisfies
`g^ℓ = 1` (`n ≥ 1`). -/
theorem kernel_pow_ell (ℓ n : ℕ) (hn : 1 ≤ n) (X : Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (n + 1)))) :
    (1 + ((ℓ : ZMod (ℓ ^ (n + 1))) ^ n) • X) ^ ℓ = 1 := by
  rw [one_add_smul_pow _ (sq_pow_eq_zero ℓ n hn), mul_pow_eq_zero, zero_smul, add_zero]

/-- The map `(x, y) ↦ 1 + ℓ^n (x + yJ)` turns addition into multiplication (Lemma `lem-kernelcm`). -/
theorem kernel_hom (ℓ n : ℕ) (hn : 1 ≤ n) (δ φ x y x' y' : ZMod (ℓ ^ (n + 1))) :
    (1 + ((ℓ : ZMod (ℓ ^ (n + 1))) ^ n) • (x • (1 : Matrix (Fin 2) (Fin 2) _) + y • J δ φ)) *
      (1 + ((ℓ : ZMod (ℓ ^ (n + 1))) ^ n) • (x' • (1 : Matrix (Fin 2) (Fin 2) _) + y' • J δ φ)) =
    1 + ((ℓ : ZMod (ℓ ^ (n + 1))) ^ n) • ((x + x') • (1 : Matrix (Fin 2) (Fin 2) _) + (y + y') • J δ φ) := by
  rw [one_add_smul_mul _ (sq_pow_eq_zero ℓ n hn)]
  congr 2
  rw [add_smul, add_smul]; abel

/-- Lemma `lem-kernelcm`, counting: in `ℤ/ℓ^{n+1}` (represented by `[0, ℓ^{n+1})`) there are exactly `ℓ`
residues `≡ 0 mod ℓ^n`, hence `ℓ` choices for `a ≡ 1` and `ℓ` for `b ≡ 0`: the kernel has order `ℓ²`. -/
theorem kernel_coordinate_card (ℓ n : ℕ) (hℓ : 0 < ℓ) :
    ((Finset.range (ℓ ^ (n + 1))).filter (fun b => ℓ ^ n ∣ b)).card = ℓ := by
  have : ℓ ^ (n + 1) = ℓ ^ n * ℓ := pow_succ ℓ n
  rw [this]
  have hm : 0 < ℓ ^ n := pow_pos hℓ n
  have key : (Finset.range (ℓ ^ n * ℓ)).filter (fun b => ℓ ^ n ∣ b) =
      (Finset.range ℓ).map ⟨(ℓ ^ n * ·), mul_right_injective₀ hm.ne'⟩ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hb, c, rfl⟩
      exact ⟨c, Nat.lt_of_mul_lt_mul_left hb, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hc hm, dvd_mul_right _ _⟩
  rw [key, Finset.card_map, Finset.card_range]

/-- `|G_{n+1}| = ℓ² |G_n|` for all `n ≥ d` implies `|G_N| = |G_d| ℓ^{2(N-d)}` (proof of
Theorem `thm-cmbounds`), and likewise the degrees of Corollary `cor-cmcutoff`. -/
theorem growth_of_step (ℓ d : ℕ) (f : ℕ → ℕ) (h : ∀ n, d ≤ n → f (n + 1) = ℓ ^ 2 * f n) :
    ∀ N, d ≤ N → f N = f d * ℓ ^ (2 * (N - d)) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [h N hN, ih, show 2 * (N + 1 - d) = 2 * (N - d) + 2 by omega, pow_add]; ring

end EllPrimary
