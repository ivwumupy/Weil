module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The exponential sums of Zhang's note

This file contains the definitions shared by Lemma 2.6 and by the proof of Proposition 1.5 in
D. Zhang, *On an elementary proof of Weil II*:

* `ZhangWeilII.pathForm`: the quadratic form `x₁x₂ + x₂x₃ + ⋯ + x_{n-1}xₙ` of Construction 2.5;
* `ZhangWeilII.sectionFn`: the polynomial function
  `P(x) = x₁x₂ + ⋯ + x_{n-1}xₙ + a₁x₁ + ⋯ + aₙxₙ + c` of Construction 2.5;
* `ZhangWeilII.expSum`: the sum
  `S(t₁, …, tₙ) = ∑_{x ∈ 𝔽_qⁿ} t₁(x₁) ⋯ tₙ(xₙ) ψ(x₁x₂ + ⋯ + x_{n-1}xₙ)` of Lemma 2.6.

Indices are `0`-based: the paper's `x₁, …, xₙ` are `x 0, …, x (n - 1)`.
-/

@[expose] public section

namespace ZhangWeilII

open Finset

/-- The quadratic form `x₁x₂ + x₂x₃ + ⋯ + x_{n-1}xₙ` of Construction 2.5 and Lemma 2.6. -/
def pathForm {R : Type*} [CommSemiring R] {n : ℕ} (x : Fin n → R) : R :=
  ∑ i : Fin n, if h : (i : ℕ) + 1 < n then x i * x ⟨i + 1, h⟩ else 0

/-- For `n = m + 1` variables the quadratic form is `∑_{i < m} xᵢ x_{i+1}`. -/
theorem pathForm_succ {R : Type*} [CommSemiring R] {m : ℕ} (x : Fin (m + 1) → R) :
    pathForm x = ∑ i : Fin m, x i.castSucc * x i.succ := by
  unfold pathForm
  rw [Fin.sum_univ_castSucc]
  simp [Fin.succ]

/-- The polynomial function `P(x) = x₁x₂ + ⋯ + x_{n-1}xₙ + a₁x₁ + ⋯ + aₙxₙ + c` of
Construction 2.5 (the equation of the hyperplane section, normalized so that the coefficient
of the last coordinate of `𝔸ⁿ⁺¹` is `1`). -/
def sectionFn {R : Type*} [CommSemiring R] {n : ℕ} (a : Fin n → R) (c : R) (x : Fin n → R) : R :=
  pathForm x + ∑ i, a i * x i + c

variable {F : Type*} [Field F] [Fintype F]

/-- The exponential sum of Lemma 2.6:
`S(t₁, …, tₙ) = ∑_{x ∈ Fⁿ} t₁(x₁) ⋯ tₙ(xₙ) · ψ(x₁x₂ + ⋯ + x_{n-1}xₙ)`. -/
noncomputable def expSum (ψ : AddChar F ℂ) {n : ℕ} (t : Fin n → F → ℂ) : ℂ :=
  ∑ x : Fin n → F, (∏ i, t i (x i)) * ψ (pathForm x)

end ZhangWeilII
