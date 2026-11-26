module

public import ZhangWeilII.Coefficients.ProjectionHigher
public import ZhangWeilII.Coefficients.ProjectionNaturality
public import ZhangWeilII.Coefficients.ProjectionOfForm
public import ZhangWeilII.Coefficients.ProjectionTransport

/-! # Naturality in the coefficient pulled back from the base -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
  Stacks.EtaleCohomology

universe u

namespace ZhangWeilII

open Bridge

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable (ℓ : ℕ) [Fact ℓ.Prime] {U W : Scheme.{u}} (f : U ⟶ W)
  (j : CompactificationOf (Over.mk f)) (M : ℕ) (q : ℤ)
  {N P : EtaleModules.{u, 0} (ZMod (ℓ ^ (M + 1))) W}

/-- The projection comparison commutes with coefficient maps after restricting the
finite locally free models to integral coefficients. -/
theorem padicProjectionIsoRestrictScalars_hom_naturality_right
    (A : (killedByPow ℓ U M).FullSubcategory)
    (hN : IsLocallyFreeEtaleModule _ N) (hP : IsLocallyFreeEtaleModule _ P) (a : N ⟶ P) :
    (lowerShriekHomology ℤ_[ℓ] f j q).map
        (A.obj ◁ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).map
          ((etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W).map a)) ≫
          (padicProjectionIsoRestrictScalars ℓ f j M P hP q).hom.app A =
      (padicProjectionIsoRestrictScalars ℓ f j M N hN q).hom.app A ≫
        (lowerShriekHomology ℤ_[ℓ] f j q).obj A.obj ◁
          (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W).map a := by
  have h₁ := padicProjectionIsoToForm_hom_naturality_right ℓ f j M q A a
  have h₂ := padicProjectionIsoOfForm_hom_naturality_right ℓ f j M q A hN hP a
    (lowerShriekHomologyProjectionIso_hom_naturality_right f j hN hP a q _)
  exact (CommSq.vert_comp ⟨h₁⟩ ⟨h₂⟩).w

/-- Naturality of `R^q f_!(A ⊗ f⁻¹N) ≅ R^q f_!A ⊗ N` for an arbitrary
morphism of base sheaves admitting finite locally free models at level `M`. -/
theorem padicProjectionIsoApp_hom_naturality_right
    {N' P' : EtaleModules.{u, 0} ℤ_[ℓ] W}
    (e : (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W).obj N ≅ N')
    (d : (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W).obj P ≅ P')
    (hN : IsLocallyFreeEtaleModule _ N) (hP : IsLocallyFreeEtaleModule _ P)
    {A : EtaleModules.{u, 0} ℤ_[ℓ] U} (hA : killedByPow ℓ U M A) (b : N' ⟶ P') :
    (lowerShriekHomology ℤ_[ℓ] f j q).map (A ◁ (etaleModuleInverseImage ℤ_[ℓ] f).map b) ≫
        (padicProjectionIsoApp ℓ f j M d hP q hA).hom =
      (padicProjectionIsoApp ℓ f j M e hN q hA).hom ≫
        (lowerShriekHomology ℤ_[ℓ] f j q).obj A ◁ b := by
  let R := etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W
  let a := R.preimage (e.hom ≫ b ≫ d.inv)
  apply padicProjectionIsoApp_hom_naturality_right_of_restrictScalars ℓ f j M q e d hN hP hA a b
  · change R.map (R.preimage _) ≫ d.hom = _
    rw [Functor.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · exact padicProjectionIsoRestrictScalars_hom_naturality_right ℓ f j M q ⟨A, hA⟩ hN hP a

end ZhangWeilII
