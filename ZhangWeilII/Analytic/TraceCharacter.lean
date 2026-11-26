module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Nontrivial additive characters for finite-field Fourier sums -/

@[expose] public section

namespace ZhangWeilII

/-- A finite field has a nontrivial additive character `ψ : k → ℂˣ`. -/
theorem exists_addChar_ne_one (k : Type*) [Field k] [Finite k] : ∃ ψ : AddChar k ℂ, ψ ≠ 1 := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1 : k) ≠ 0)
  exact ⟨ψ, fun h => hψ (by simp [h])⟩

end ZhangWeilII
