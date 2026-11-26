module

public import ZhangWeilII.Coefficients.PurityInverseImage
public import ZhangWeilII.Coefficients.PurityNatural
public import ZhangWeilII.Gysin.Sequence

/-! # Coefficient naturality of purity along a smooth divisor -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.EtaleCohomology.Purity

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives

private theorem map_square {C D : Type*} [Category* C] [Category* D] (T : C ⥤ D)
    {A B A' B' : C} {a : A ⟶ A'} {b : B ⟶ B'} {c : A ⟶ B} {c' : A' ⟶ B'}
    (h : a ≫ c' = c ≫ b) : T.map a ≫ T.map c' = T.map c ≫ T.map b := by
  rw [← T.map_comp, h, T.map_comp]

private theorem invert_square {C : Type*} [Category* C]
    {A B A' B' : C} (e : A ≅ B) (e' : A' ≅ B') {a : A ⟶ A'} {b : B ⟶ B'}
    (h : a ≫ e'.hom = e.hom ≫ b) : b ≫ e'.inv = e.inv ≫ a := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

private theorem paste {C : Type*} [Category* C] {A B D A' B' D' : C}
    {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'} {f : A ⟶ B} {f' : A' ⟶ B'}
    {g : B ⟶ D} {g' : B' ⟶ D'}
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ d) :
    a ≫ f' ≫ g' = (f ≫ g) ≫ d := by
  rw [reassoc_of% hf, hg, Category.assoc]

variable {B : BigEtaleSite.{u}} {ℓ : ℕ} [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S), ((smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) (SmallEtale.topology B S.1 S.property)
    (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  {X Y : B.Scheme} [IsNoetherian X.1] [IsNoetherian Y.1]
  {k : Type u} [Field k] [NeZero (ℓ : k)] (f : X.1 ⟶ Spec (.of k))
  (i : Y ⟶ X) [IsClosedImmersion (B.inclusion.map i)] {U : Scheme.{u}}
  (j : U ⟶ X.1) [IsOpenImmersion j] (hi : HasSmoothLocalEquations k (B.inclusion.map i))
  (hj : Set.range j.base = (Set.range (B.inclusion.map i).base)ᶜ)
  {F G : LAdicSheaf.{u, u + 1} B X ℓ} (hF : F.IsLisse) (hG : G.IsLisse) (φ : F ⟶ G)

set_option maxHeartbeats 1000000 in
/-- The supported degree-one purity isomorphism commutes with every morphism of lisse sheaves. -/
theorem purityTowerTargetIso_naturality :
    Functor.whiskerRight (LAdicSheaf.padicTowerMap φ)
        (etaleModuleRestriction.{u, 0} ℤ_[ℓ] j ⋙ (etaleModuleDirectImage.{u, 0} ℤ_[ℓ] j).rightDerived 1) ≫
      (purityTowerTargetIso k f i hi j hj hG).hom =
    (purityTowerTargetIso k f i hi j hj hF).hom ≫
      Functor.whiskerRight (twistTowerMap (B.inclusion.map i ≫ f) (LAdicSheaf.inverseImageMap i φ))
        (etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i)) := by
  apply NatTrans.ext
  funext n
  let L := etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i)
  let R := etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i)
  let a := (Functor.whiskerRight (LAdicSheaf.padicTowerMap φ)
    (etaleModuleRestriction.{u, 0} ℤ_[ℓ] j ⋙ (etaleModuleDirectImage.{u, 0} ℤ_[ℓ] j).rightDerived 1)).app n
  have hunit := (etaleModuleInverseImageAdj.{u, 0} ℤ_[ℓ] (B.inclusion.map i)).unit.naturality a
  have hclass := NatTrans.congr_app (purityTowerMap_naturality j
    (isUnit_natCast_globalSections_of_over (j ≫ f) (NeZero.ne (ℓ : k)).isUnit)
    (isUnit_natCast_globalSections_of_over f (NeZero.ne (ℓ : k)).isUnit)
    (B.inclusion.map i) hj.subset hi.exists_isLocalEquation f φ) n
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at hclass
  have hres := invert_square ((restrictedPurityTowerClassIso k f i hi j hj hF).app n)
    ((restrictedPurityTowerClassIso k f i hi j hj hG).app n) (map_square L hclass)
  have htw := NatTrans.congr_app (twistNegOneTowerInverseImageIso_naturality i f φ) n
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at htw
  simp only [purityTowerTargetIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    asIso_hom, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.rightUnitor_inv_app, Category.id_comp]
  exact paste hunit (paste (map_square R hres) (map_square R htw))

set_option maxHeartbeats 1000000 in
/-- The purity isomorphism used by the Gysin sequence is natural in the original coefficient lattice. -/
theorem purityTowerIso_naturality :
    Functor.whiskerRight (LAdicSheaf.padicTowerMap φ)
        (etaleModuleRestriction.{u, 0} ℤ_[ℓ] j ⋙ (etaleModuleDirectImage.{u, 0} ℤ_[ℓ] j).rightDerived 1) ≫
      (purityTowerIso B X Y ℓ f i j hG hi hj).hom =
    (purityTowerIso B X Y ℓ f i j hF hi hj).hom ≫
      Functor.whiskerRight (LAdicSheaf.padicTowerMap (twistNegOneMap (B.inclusion.map i ≫ f)
        (hF.inverseImage i) (hG.inverseImage i) (LAdicSheaf.inverseImageMap i φ)))
        (etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i)) := by
  let eF := LAdicSheaf.padicTowerTwistNegOneIso (B.inclusion.map i ≫ f) (hF.inverseImage i)
  let eG := LAdicSheaf.padicTowerTwistNegOneIso (B.inclusion.map i ≫ f) (hG.inverseImage i)
  have ht : twistTowerMap (B.inclusion.map i ≫ f) (LAdicSheaf.inverseImageMap i φ) ≫ eG.inv =
      eF.inv ≫ LAdicSheaf.padicTowerMap (twistNegOneMap (B.inclusion.map i ≫ f)
        (hF.inverseImage i) (hG.inverseImage i) (LAdicSheaf.inverseImageMap i φ)) := by
    simp only [twistNegOneMap, LAdicSheaf.padicTowerMap_homOfPadicTower, eF, eG, Iso.inv_hom_id_assoc]
  apply NatTrans.ext
  funext n
  exact paste (NatTrans.congr_app (purityTowerTargetIso_naturality f i j hi hj hF hG φ) n)
    (map_square (etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i)) (NatTrans.congr_app ht n))

end ZhangWeilII.Coefficients
