module

public import ZhangWeilII.Kunneth.ProjectionFormula

/-! # Coefficient morphisms in the finite-level projection formula -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
  Stacks.EtaleCohomology

universe u

namespace ZhangWeilII.Bridge

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-- The tensor comparison for a bounded-torsion sheaf commutes with a morphism
of the second coefficient module. -/
theorem zmodFormTensorRightIso_hom_naturality_right
    (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (M : ℕ)
    (A : (killedByPow ℓ X M).FullSubcategory)
    {N N' : EtaleModules.{u, 0} (ZMod (ℓ ^ (M + 1))) X} (b : N ⟶ N') :
    A.obj ◁ (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) X).map b ≫
        (zmodFormTensorRightIso ℓ X M N').hom.app A =
      (zmodFormTensorRightIso ℓ X M N).hom.app A ≫
        (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) X).map
          ((zmodForm ℓ X M).obj A ◁ b) := by
  let R := etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) X
  let P := (zmodForm ℓ X M).obj A
  let η := (zmodFormIso ℓ X M).inv.app A
  have hs := tensorHom_comp_etaleModuleRestrictScalarsTensorHom
    (PadicInt.toZModPow (p := ℓ) (M + 1)) (𝟙 P) b
  rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at hs
  change A.obj ◁ R.map b ≫ (η ▷ R.obj N' ≫ 𝟙 _ ≫ _) =
    (η ▷ R.obj N ≫ 𝟙 _ ≫ _) ≫ R.map (P ◁ b)
  simp only [Category.id_comp, Category.assoc]
  rw [whisker_exchange_assoc]
  exact congrArg (η ▷ R.obj N ≫ ·) hs

end ZhangWeilII.Bridge

namespace ZhangWeilII

open Bridge

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  HasDerivedCategory.standard moduleCat_hasLimitsOfSize

private theorem paste_three_squares {C : Type*} [Category* C] {A B D E A' B' D' E' : C}
    {u : A ⟶ A'} {v : B ⟶ B'} {w : D ⟶ D'} {z : E ⟶ E'}
    {a : A ⟶ B} {a' : A' ⟶ B'} {b : B ⟶ D} {b' : B' ⟶ D'} {c : D ⟶ E} {c' : D' ⟶ E'}
    (ha : u ≫ a' = a ≫ v) (hb : v ≫ b' = b ≫ w) (hc : w ≫ c' = c ≫ z) :
    u ≫ (a' ≫ b' ≫ c') = (a ≫ b ≫ c) ≫ z := by
  simp only [Category.assoc]
  rw [reassoc_of% ha, reassoc_of% hb, hc]

set_option maxHeartbeats 1200000 in
/-- Passage from a killed lattice to its finite coefficient model inside `R^q f_!`
is natural in the module pulled back from the base. -/
theorem padicProjectionIsoToForm_hom_naturality_right (ℓ : ℕ) [Fact ℓ.Prime]
    {U W : Scheme.{u}} (f : U ⟶ W) (j : CompactificationOf (Over.mk f)) (M : ℕ)
    (q : ℤ) (A : (killedByPow ℓ U M).FullSubcategory)
    {N N' : EtaleModules.{u, 0} (ZMod (ℓ ^ (M + 1))) W} (b : N ⟶ N') :
    (lowerShriekHomology ℤ_[ℓ] f j q).map
        (A.obj ◁ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).map
          ((etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W).map b)) ≫
        (padicProjectionIsoToForm ℓ f j M N' q).hom.app A =
      (padicProjectionIsoToForm ℓ f j M N q).hom.app A ≫
        (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W).map
          ((lowerShriekHomology (ZMod (ℓ ^ (M + 1))) f j q).map
            ((zmodForm ℓ U M).obj A ◁ (etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (M + 1))) f).map b)) := by
  let ρ := PadicInt.toZModPow (p := ℓ) (M + 1)
  let H := lowerShriekHomology ℤ_[ℓ] f j q
  let I := etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (M + 1))) f
  let α := etaleModuleInverseImageRestrictScalars ρ f
  let β := lowerShriekHomologyRestrictScalarsIsoInt ρ f j q
  have ha := congrArg (fun g => H.map (A.obj ◁ g)) (α.hom.naturality b)
  simp only [Functor.comp_map, MonoidalCategory.whiskerLeft_comp, Functor.map_comp] at ha
  have hb := congrArg H.map (zmodFormTensorRightIso_hom_naturality_right ℓ U M A (I.map b))
  simp only [Functor.map_comp] at hb
  have hc := β.hom.naturality ((zmodForm ℓ U M).obj A ◁ I.map b)
  simp only [padicProjectionIsoToForm, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Iso.symm_hom, Category.id_comp]
  exact paste_three_squares ha hb hc

end ZhangWeilII
