module

public import ZhangWeilII.Coefficients.BalancedTensorGeometric
public import ZhangWeilII.Coefficients.KunnethModelTransport
public import ZhangWeilII.Coefficients.KunnethProductTrace

/-! # The two-factor Künneth injection over a finite coefficient extension -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius TensorProduct

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify

variable {B : BigEtaleSite.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E]
  [Algebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]
  {X Y U : B.Scheme} [IsNoetherian X.1] [IsNoetherian Y.1] [IsNoetherian U.1]
  [ConnectedSpace X.1] [ConnectedSpace Y.1] [ConnectedSpace U.1]
  {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar] [Algebra k kbar]
  [IsAlgClosure k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
  (hℓ : ℓ ≠ p)
  (a : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a]
  (f : Y.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (u : U.1 ⟶ Spec (.of k)) [LocallyOfFiniteType u] [QuasiCompact u] [IsSeparated u]
  [IsAffine Y.1] [SmoothOfRelativeDimension 1 f] (g : U ⟶ X) (h : U ⟶ Y)
  [LocallyOfFiniteType (B.inclusion.map h)] [QuasiCompact (B.inclusion.map h)]
  [IsSeparated (B.inclusion.map h)]
  (jX : CompactificationOf (Over.mk a)) (jY : CompactificationOf (Over.mk f))
  (jU : CompactificationOf (Over.mk u)) (d : ℕ) (e : ℤ) (he : (d : ℤ) + 1 = e)
  (hg : B.inclusion.map g ≫ a = u) (hh : B.inclusion.map h ≫ f = u)
  (sq : IsPullback (B.inclusion.map g) (B.inclusion.map h) a f)
  (hV : ∀ (G : LAdicSheaf.{u, u + 1} B X ℓ), G.IsLisse → ∀ (m : ℕ) (i : ℤ), i < d → IsZero
    ((compactSupportSheafCohomology ℤ_[ℓ] a jX kbar i).obj
      ((LAdicSheaf.padicTower B X ℓ G).obj (op m))))

include hℓ he hg hh sq hV in
/-- The lowest-degree Künneth injection over `E`. The target is a lisse sheaf on the
product whose stalk trace is the product of the two original E-valued trace functions. -/
theorem hasBinaryKunneth_of_pullback (G : LisseCoefficientModel B X ℓ E)
    (F : LisseCoefficientModel B Y ℓ E) :
    HasBinaryKunneth kbar p q hcard a f u g h G F jX jY jU d e := by
  have : Nonempty U.1 := ConnectedSpace.toNonempty
  have : Nonempty Y.1 := ConnectedSpace.toNonempty
  let b := Module.finBasis ℚ_[ℓ] E
  let z := geometricPointAt U.1 (Classical.choice (inferInstance : Nonempty U.1))
  let x := z.map g.hom
  let y := z.map h.hom
  apply hasBinaryKunneth_of_representationModels b kbar p q hcard a f u g h jX jY jU d e x y G F
  intro r s ρ σ hρ hσ
  let R := kroneckerRepresentation (pullbackRep g.hom z ρ) (pullbackRep h.hom z σ)
  have hR : Continuous (restrictScalarsRep b R) := continuous_restrictScalarsRep_kroneckerRepresentation b
    (continuous_pullbackRep g.hom z ρ b hρ) (continuous_pullbackRep h.hom z σ b hσ)
  refine ⟨LisseCoefficientModel.ofRepresentation b z R hR, fun K _ _ v => ?_, ?_⟩
  · exact traceAt_kroneckerRepresentation_pullbackGroupMap g h z b ρ σ hρ hσ a f u v hR
  · exact exists_kunneth_representation_injection a f g h jX jY kbar p q hcard d u jU hg hh sq
      hℓ x y z b ρ σ hρ hσ
      (hV _ (LAdicSheaf.representationSheaf_isLisse B X x _ _)) e he

end ZhangWeilII.Coefficients
