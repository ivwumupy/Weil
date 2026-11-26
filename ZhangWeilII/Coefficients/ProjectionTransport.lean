module

public import ZhangWeilII.Kunneth.ProjectionFormula

/-! # Transport of the finite projection square along coefficient identifications -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
  Stacks.EtaleCohomology

universe u

namespace ZhangWeilII

open Bridge

private theorem transportProjectionSquare {C D : Type*} [Category* C] [Category* D]
    (S T : C ⥤ D) {N P N' P' : C} (e : N ≅ N') (d : P ≅ P')
    (a : N ⟶ P) (b : N' ⟶ P') (h : a ≫ d.hom = e.hom ≫ b)
    (s : S.obj N ⟶ T.obj N) (t : S.obj P ⟶ T.obj P) (w : S.map a ≫ t = s ≫ T.map a) :
    S.map b ≫ (S.map d.inv ≫ t ≫ T.map d.hom) =
      (S.map e.inv ≫ s ≫ T.map e.hom) ≫ T.map b := by
  have h' : b ≫ d.inv = e.inv ≫ a := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, d.hom_inv_id, Category.comp_id]
  rw [← S.map_comp_assoc, h', S.map_comp_assoc, reassoc_of% w]
  simp only [Category.assoc, ← T.map_comp, h]

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-- A compatible map on finite locally free models yields a projection square after identifying
the models with the two torsion coefficient sheaves. -/
theorem padicProjectionIsoApp_hom_naturality_right_of_restrictScalars
    (ℓ : ℕ) [Fact ℓ.Prime] {U W : Scheme.{u}} (f : U ⟶ W)
    (j : CompactificationOf (Over.mk f)) (M : ℕ) (q : ℤ)
    {N P : EtaleModules.{u, 0} (ZMod (ℓ ^ (M + 1))) W}
    {N' P' : EtaleModules.{u, 0} ℤ_[ℓ] W}
    (e : (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W).obj N ≅ N')
    (d : (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W).obj P ≅ P')
    (hN : IsLocallyFreeEtaleModule _ N) (hP : IsLocallyFreeEtaleModule _ P)
    {A : EtaleModules.{u, 0} ℤ_[ℓ] U} (hA : killedByPow ℓ U M A)
    (a : N ⟶ P) (b : N' ⟶ P')
    (h : (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W).map a ≫
      d.hom = e.hom ≫ b)
    (w : (lowerShriekHomology ℤ_[ℓ] f j q).map (A ◁ (etaleModuleInverseImage ℤ_[ℓ] f).map
          ((etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W).map a)) ≫
        (padicProjectionIsoRestrictScalars ℓ f j M P hP q).hom.app ⟨A, hA⟩ =
      (padicProjectionIsoRestrictScalars ℓ f j M N hN q).hom.app ⟨A, hA⟩ ≫
        (lowerShriekHomology ℤ_[ℓ] f j q).obj A ◁
          (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W).map a) :
    (lowerShriekHomology ℤ_[ℓ] f j q).map (A ◁ (etaleModuleInverseImage ℤ_[ℓ] f).map b) ≫
        (padicProjectionIsoApp ℓ f j M d hP q hA).hom =
      (padicProjectionIsoApp ℓ f j M e hN q hA).hom ≫
        (lowerShriekHomology ℤ_[ℓ] f j q).obj A ◁ b := by
  let H := lowerShriekHomology ℤ_[ℓ] f j q
  exact transportProjectionSquare (etaleModuleInverseImage ℤ_[ℓ] f ⋙ tensorLeft A ⋙ H)
    (tensorLeft (H.obj A)) e d _ b h _ _ w

end ZhangWeilII
