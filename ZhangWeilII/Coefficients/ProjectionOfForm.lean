module

public import ZhangWeilII.Kunneth.ProjectionFormula

/-! # Naturality of the projection formula on passage back from a finite form -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
  Stacks.EtaleCohomology

universe u

namespace ZhangWeilII

open Bridge

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-- The inverse tensor comparison for a quotient of coefficient rings is natural
in the second module. -/
theorem etaleModuleRestrictScalarsTensorRightIso_inv_naturality_right
    {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {ρ : Λ →+* Λ'}
    (hρ : Function.Surjective ρ) {X : Scheme.{u}}
    (P : EtaleModules.{u, 0} Λ' X) {N N' : EtaleModules.{u, 0} Λ' X} (b : N ⟶ N') :
    (etaleModuleRestrictScalars ρ X).map (P ◁ b) ≫
        (etaleModuleRestrictScalarsTensorRightIso hρ N').inv.app P =
      (etaleModuleRestrictScalarsTensorRightIso hρ N).inv.app P ≫
        (etaleModuleRestrictScalars ρ X).obj P ◁ (etaleModuleRestrictScalars ρ X).map b := by
  have h := tensorHom_comp_etaleModuleRestrictScalarsTensorHom ρ (𝟙 P) b
  rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
  exact (CommSq.vert_inv (g := etaleModuleRestrictScalarsTensorIso hρ P N)
    (h := etaleModuleRestrictScalarsTensorIso hρ P N') ⟨h⟩).w

section

variable (ℓ : ℕ) [Fact ℓ.Prime] {U W : Scheme.{u}} (f : U ⟶ W)
  (j : CompactificationOf (Over.mk f)) (M : ℕ) (q : ℤ)
  (A : (killedByPow ℓ U M).FullSubcategory)

set_option quotPrecheck false
local notation "ρ" => PadicInt.toZModPow (p := ℓ) (M + 1)
local notation "R" => etaleModuleRestrictScalars ρ W
local notation "H" => lowerShriekHomology (ZMod (ℓ ^ (M + 1))) f j q
local notation "Hℤ" => lowerShriekHomology ℤ_[ℓ] f j q
local notation "I" => etaleModuleInverseImage.{_, 0} (ZMod (ℓ ^ (M + 1))) f
local notation "P" => (zmodForm ℓ U M).obj A

private theorem padicProjectionIsoOfForm_hom_app
    (N : EtaleModules.{u, 0} (ZMod (ℓ ^ (M + 1))) W)
    (hN : IsLocallyFreeEtaleModule (ZMod (ℓ ^ (M + 1))) N) :
    (padicProjectionIsoOfForm ℓ f j M N hN q).hom.app A =
      (R).map ((lowerShriekHomologyProjectionIso f j N hN q).hom.app P) ≫
      (etaleModuleRestrictScalarsTensorRightIso (toZModPow_surjective ℓ M) N).inv.app ((H).obj P) ≫
      (lowerShriekHomologyRestrictScalarsIsoInt ρ f j q).inv.app P ▷ (R).obj N ≫
      (Hℤ).map ((zmodFormIso ℓ U M).hom.app A) ▷ (R).obj N := by
  simp only [padicProjectionIsoOfForm, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Iso.symm_hom, Category.id_comp, Category.comp_id, Functor.comp_map,
    Category.assoc]
  rfl

/-- A naturality square for the finite-coefficient projection formula induces the
corresponding square for passage from the finite form to the original lattice. -/
theorem padicProjectionIsoOfForm_hom_naturality_right
    {N N' : EtaleModules.{u, 0} (ZMod (ℓ ^ (M + 1))) W}
    (hN : IsLocallyFreeEtaleModule (ZMod (ℓ ^ (M + 1))) N)
    (hN' : IsLocallyFreeEtaleModule (ZMod (ℓ ^ (M + 1))) N') (b : N ⟶ N')
    (h : (H).map (P ◁ (I).map b) ≫ (lowerShriekHomologyProjectionIso f j N' hN' q).hom.app P =
      (lowerShriekHomologyProjectionIso f j N hN q).hom.app P ≫ (H).obj P ◁ b) :
    (R).map ((H).map (P ◁ (I).map b)) ≫ (padicProjectionIsoOfForm ℓ f j M N' hN' q).hom.app A =
      (padicProjectionIsoOfForm ℓ f j M N hN q).hom.app A ≫ (Hℤ).obj A.obj ◁ (R).map b := by
  have ha := congrArg (R).map h
  simp only [Functor.map_comp] at ha
  have hb := etaleModuleRestrictScalarsTensorRightIso_inv_naturality_right
    (toZModPow_surjective ℓ M) ((H).obj P) b
  have hc := whisker_exchange ((lowerShriekHomologyRestrictScalarsIsoInt ρ f j q).inv.app P)
    ((R).map b)
  have hd := whisker_exchange ((Hℤ).map ((zmodFormIso ℓ U M).hom.app A)) ((R).map b)
  rw [padicProjectionIsoOfForm_hom_app, padicProjectionIsoOfForm_hom_app]
  exact (CommSq.vert_comp ⟨ha⟩
    (CommSq.vert_comp ⟨hb⟩ (CommSq.vert_comp ⟨hc⟩ ⟨hd⟩))).w

end

end ZhangWeilII
