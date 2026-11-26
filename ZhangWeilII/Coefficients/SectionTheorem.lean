module

public import ZhangWeilII.Coefficients.SectionAssemblyChoice
public import ZhangWeilII.Coefficients.KunnethPowers

/-! # Theorem 1.1 over the algebraic closure from the coefficient-linear Künneth powers -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius TensorProduct

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify

variable {B : BigEtaleSite.{u}} {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : Type) [Field E] [Algebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
  [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]
  (F : LisseCoefficientModel B (affineLine B k) ℓ E)
  (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar]
  (p e : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ e)
  (j : CompactificationOf (Over.mk (affineLineMap k)))

local notation "φ" => F.frobenius (affineLineMap k) j kbar p e hcard 1

set_option maxHeartbeats 1200000 in
/-- Theorem 1.1 for one fixed embedding of the algebraic closure and an arbitrary
finite coefficient model, given its Künneth powers. The section and all its trace
and vanishing identities are supplied by Construction 2.5 and Proposition 1.5. -/
theorem weil_II_of_kunnethPowers (hℓ : ℓ ≠ p)
    (L : Type) [Field L] [Algebra E L] [IsAlgClosed L] (ι : L →+* ℂ) (w : ℝ)
    (hw : ∀ (K : Type u) [Field K] [Finite K] (y : Spec (.of K) ⟶ (affineLine B k).1),
      letI := F.sheaf.rationalStalkModule (geometricPointAt _ (pointOf y)) E
      ∀ γ : L, Module.End.HasEigenvalue ((frobeniusAt E F.sheaf y).baseChange L) γ →
        ‖ι γ‖ ≤ (Nat.card K : ℝ) ^ (w / 2))
    (hK : HasKunnethPowers E F kbar p e hcard j) :
    ∀ α : L, Module.End.HasEigenvalue ((φ).baseChange L) α →
      ‖ι α‖ ≤ (Fintype.card k : ℝ) ^ ((w + 1) / 2) := by
  apply weil_II_of_sectionData L F.sheaf F.isLisse kbar p e hcard hℓ j ι w hw
  intro n hn
  obtain ⟨jₙ⟩ : Nonempty (CompactificationOf (Over.mk (affineSpaceMap k n))) := IsCofiltered.nonempty
  obtain ⟨G, ht, hκ⟩ := hK n hn jₙ
  refine exists_sectionData_of_externalPower E kbar p e hcard hℓ G.sheaf G.isLisse jₙ φ
    (fun K _ _ _ x => F.traceAt (affineLinePoint k x)) hn ?_ hκ
  intro K _ _ _ x
  refine (ht K (affineSpacePoint k x)).trans (Finset.prod_congr rfl fun i _ => ?_)
  exact congrArg (fun y => F.traceAt y) (affineSpacePoint_comp_proj B k x i)

end ZhangWeilII.Coefficients
