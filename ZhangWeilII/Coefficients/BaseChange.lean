module

public import ZhangWeilII.LinearAlgebra.Weights

/-! # Weights after extending the coefficient field

The complex embedding is fixed throughout. This allows pointwise hypotheses as
well as cohomological conclusions to be transported along a coefficient model.
-/

@[expose] public noncomputable section

namespace ZhangWeilII

variable {E L : Type*} [Field E] [Field L] [Algebra E L]
  {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]

/-- Scalar extension of the operator preserves the weight bound for compatible embeddings. -/
theorem hasWeightsLE_baseChange_iff (φ : Module.End E V) (ι : L →+* ℂ) (q w : ℝ) :
    HasWeightsLE ι q w (φ.baseChange L) ↔ HasWeightsLE (ι.comp (algebraMap E L)) q w φ := by
  simp only [HasWeightsLE, LinearMap.charpoly_baseChange, Polynomial.map_map]

/-- Over an algebraically closed coefficient field the complex-root formulation
is equivalent to the bound on the images of the actual Frobenius eigenvalues. -/
theorem hasWeightsLE_iff_forall_eigenvalue [IsAlgClosed E] (φ : Module.End E V)
    (ι : E →+* ℂ) (q w : ℝ) :
    HasWeightsLE ι q w φ ↔ ∀ α : E, φ.HasEigenvalue α → ‖ι α‖ ≤ q ^ (w / 2) := by
  constructor
  · intro h α hα
    exact h _ (((φ.hasEigenvalue_iff_isRoot_charpoly α).mp hα).map)
  · intro h z hz
    obtain ⟨α, rfl⟩ := (IsAlgClosed.splits φ.charpoly).mem_range_of_isRoot φ.charpoly_monic.ne_zero hz
    exact h α ((φ.hasEigenvalue_iff_isRoot_charpoly α).mpr (hz.of_map ι.injective))

end ZhangWeilII
