import Mathlib

/-!
# Cartan matrices, the matrices `J`, `γ`, and the norm form `Δ`

Theorem `thm-cmrep-intro` and Section 5.1 (Notation, `sec-cmnotation`) of `main_v14.tex`. Over any commutative
ring `R` we fix `δ φ : R` and put

* `J = (φ 1; δ 0)`, `γ = (-1 0; φ 1)`,
* the Cartan matrices `a • 1 + b • J = (a + bφ  b; δb  a)`,
* the norm form `Δ(α, β) = β² + αβφ - δα²`,
* for `v = (α, β)ᵗ` the matrix `A_v = (v | Jv)` used in Lemma `lem-cmlift`.

We prove the ring identities used throughout the CM section.
-/

namespace EllPrimary

open Matrix

variable {R : Type*} [CommRing R]

/-- `J = (φ 1; δ 0)`. -/
def J (δ φ : R) : Matrix (Fin 2) (Fin 2) R := !![φ, 1; δ, 0]

/-- The normalizer generator `γ = (-1 0; φ 1)`. -/
def γ (φ : R) : Matrix (Fin 2) (Fin 2) R := !![-1, 0; φ, 1]

/-- The Cartan matrix `(a + bφ  b; δb  a)`. -/
def cartan (δ φ a b : R) : Matrix (Fin 2) (Fin 2) R := !![a + b * φ, b; δ * b, a]

/-- The norm form `Δ(α, β) = β² + αβφ - δα²`. -/
def Δ (δ φ α β : R) : R := β ^ 2 + α * β * φ - δ * α ^ 2

/-- The non-Cartan matrix `(-a  b; aφ - δb  a)` of the Notation section and Lemma `lem-noncartanstabilizer`. -/
def noncartan (δ φ a b : R) : Matrix (Fin 2) (Fin 2) R := !![-a, b; a * φ - δ * b, a]

/-- `A_v = (v | Jv)` for `v = (α, β)ᵗ`; `Jv = (φα + β, δα)ᵗ`. -/
def Amat (δ φ α β : R) : Matrix (Fin 2) (Fin 2) R := !![α, φ * α + β; β, δ * α]

variable (δ φ : R)

/-- Cartan matrices are the matrices `a • 1 + b • J`. -/
theorem cartan_eq_smul (a b : R) : cartan δ φ a b = a • (1 : Matrix (Fin 2) (Fin 2) R) + b • J δ φ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cartan, J] <;> ring

/-- `J² = φ J + δ`: `J` is a root of `x² - φx - δ` (the CM order is `ℤ[J]`). -/
theorem J_sq : J δ φ * J δ φ = φ • J δ φ + δ • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The determinant of a Cartan matrix is the norm `a² + abφ - δb²` (Theorem `thm-cmrep-intro`). -/
theorem det_cartan (a b : R) : (cartan δ φ a b).det = a ^ 2 + a * b * φ - δ * b ^ 2 := by
  simp [cartan, Matrix.det_fin_two]; ring

/-- Cartan matrices are closed under multiplication. -/
theorem cartan_mul (a b c d : R) :
    cartan δ φ a b * cartan δ φ c d = cartan δ φ (a * c + δ * b * d) (a * d + b * c + φ * b * d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cartan, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Cartan matrices commute. -/
theorem cartan_comm (a b c d : R) :
    cartan δ φ a b * cartan δ φ c d = cartan δ φ c d * cartan δ φ a b := by
  rw [cartan_mul, cartan_mul]; congr 1 <;> ring

/-- `γ² = 1`. -/
theorem γ_sq : γ φ * γ φ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [γ, Matrix.mul_apply, Fin.sum_univ_two]

/-- `γ` normalizes the Cartan subgroup: `γ (a + bJ) γ⁻¹ = (a + bφ) - bJ` (the conjugate). -/
theorem γ_conj_cartan (a b : R) :
    γ φ * cartan δ φ a b * γ φ = cartan δ φ (a + b * φ) (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [γ, cartan, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The non-Cartan matrices are `γ` times Cartan matrices. -/
theorem γ_mul_cartan (a b : R) : γ φ * cartan δ φ a b = noncartan δ φ (a + b * φ) (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [γ, cartan, noncartan, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Non-Cartan matrices have trace `0` (used in Lemmas `lem-kernelcm`, `lem-kernelstabilizer`). -/
theorem trace_noncartan (a b : R) : (noncartan δ φ a b).trace = 0 := by
  simp [noncartan, Matrix.trace_fin_two]

/-- Cartan matrices have trace `2a + bφ` (the trace argument of Example `ex-cmkernel2`). -/
theorem trace_cartan (a b : R) : (cartan δ φ a b).trace = 2 * a + b * φ := by
  simp [cartan, Matrix.trace_fin_two]; ring

/-- The determinant of a non-Cartan matrix is minus the norm. -/
theorem det_noncartan (a b : R) : (noncartan δ φ a b).det = -(a ^ 2 + a * b * φ - δ * b ^ 2) := by
  simp [noncartan, Matrix.det_fin_two]; ring

/-- `det A_v = -Δ(v)` (proof of Lemma `lem-cmlift`). -/
theorem det_Amat (α β : R) : (Amat δ φ α β).det = -Δ δ φ α β := by
  simp [Amat, Δ, Matrix.det_fin_two]; ring

/-- `(x + yJ) v = A_v (x, y)ᵗ` (proof of Lemma `lem-cmlift`). -/
theorem cartan_mulVec (x y α β : R) :
    (x • (1 : Matrix (Fin 2) (Fin 2) R) + y • J δ φ) *ᵥ ![α, β] = Amat δ φ α β *ᵥ ![x, y] := by
  ext i; fin_cases i <;> simp [J, Amat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The factorization `A_v = U (1 λ; 0 μ)` of the proof of Lemma `lem-cmlift`, when `α` is a unit
(`U = (v | (0,1)ᵗ)`, `λ = (φα + β)/α`, `μ = -Δ(v)/α`). -/
theorem Amat_factor (α : Rˣ) (β : R) :
    Amat δ φ α β = !![(α : R), 0; β, 1] *
      !![1, (φ * α + β) * ↑α⁻¹; 0, -Δ δ φ α β * ↑α⁻¹] := by
  have h : (α : R) * ↑α⁻¹ = 1 := by simp
  ext i j; fin_cases i <;> fin_cases j <;> simp [Amat, Δ, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(φ * (α : R) + β)) * h
  · linear_combination (-(δ * (α : R))) * h

/-- `Δ` is multiplicative: `Δ((a + bJ) v) = N(a + bJ) Δ(v)` (so `ν(Δ)` is invariant under Cartan units). -/
theorem Δ_cartan_mulVec (a b α β : R) :
    let w := cartan δ φ a b *ᵥ ![α, β]
    Δ δ φ (w 0) (w 1) = (a ^ 2 + a * b * φ - δ * b ^ 2) * Δ δ φ α β := by
  simp [cartan, Δ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- `Δ(γ v) = Δ(v)`. -/
theorem Δ_γ_mulVec (α β : R) :
    let w := γ φ *ᵥ ![α, β]
    Δ δ φ (w 0) (w 1) = Δ δ φ α β := by
  simp [γ, Δ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

end EllPrimary
