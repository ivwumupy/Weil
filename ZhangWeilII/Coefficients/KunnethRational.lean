module

public import ZhangWeilII.Kunneth.Step
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.HigherDirectImageStalkTowerNatural

/-! # Naturality of the rational cohomology comparisons for Künneth -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius
  TensorProduct

universe u
namespace ZhangWeilII.Coefficients

attribute [local instance] hasSheafify_smallEtaleTopology_moduleCat
  Sheaf.monoidalCategory isMonoidal_W_etaleModules HasDerivedCategory.standard
  moduleCat_hasLimitsOfSize

variable (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]

  (X : B.Scheme) [IsNoetherian X.1]

variable {B ℓ X} in
/-- The tensor of morphisms of lisse sheaves, constructed on their integral towers. -/
def tensorSheafMap {F F' G G' : LAdicSheaf.{u, u + 1} B X ℓ}
    (hF : F.IsLisse) (hF' : F'.IsLisse) (hG : G.IsLisse) (hG' : G'.IsLisse)
    (φ : F ⟶ F') (ψ : G ⟶ G') : tensorSheaf F G hF hG ⟶ tensorSheaf F' G' hF' hG' :=
  LAdicSheaf.homOfPadicTower ((padicTowerTensorSheafIso _ _ hF hG).hom ≫
    towerTensorMap (LAdicSheaf.padicTowerMap φ) (LAdicSheaf.padicTowerMap ψ) ≫
    (padicTowerTensorSheafIso _ _ hF' hG').inv)

variable {B ℓ X} in
/-- The tower of the tensor of two morphisms is their levelwise tensor. -/
@[reassoc]
theorem tensorSheafMap_naturality {F F' G G' : LAdicSheaf.{u, u + 1} B X ℓ}
    (hF : F.IsLisse) (hF' : F'.IsLisse) (hG : G.IsLisse) (hG' : G'.IsLisse)
    (φ : F ⟶ F') (ψ : G ⟶ G') :
    LAdicSheaf.padicTowerMap (tensorSheafMap hF hF' hG hG' φ ψ) ≫
        (padicTowerTensorSheafIso _ _ hF' hG').hom =
      (padicTowerTensorSheafIso _ _ hF hG).hom ≫
        towerTensorMap (LAdicSheaf.padicTowerMap φ) (LAdicSheaf.padicTowerMap ψ) := by
  simp [tensorSheafMap, LAdicSheaf.padicTowerMap_homOfPadicTower]

variable {k : Type u} [Field k] (f : X.1 ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar]

variable {B ℓ X} in
/-- The map on rational geometric compactly supported cohomology induced by a sheaf morphism. -/
abbrev hcMap {F G : LAdicSheaf.{u, u + 1} B X ℓ} (φ : F ⟶ G) (i : ℤ) :
    Hc B ℓ X f j kbar F i →ₗ[ℚ_[ℓ]] Hc B ℓ X f j kbar G i :=
  ((rationalLim.{u + 1} (ℓ := ℓ)).map
    (LAdicSheaf.geometricCompactlySupportedCohomologySystemMap f j kbar φ i)).hom

variable [Fintype k] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

private theorem mapIso_square {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X Y : C} (γ : X ≅ Y) {a : X ⟶ X} {b : Y ⟶ Y}
    (h : a ≫ γ.hom = γ.hom ≫ b) :
    F.map a ≫ (F.mapIso γ).hom = (F.mapIso γ).hom ≫ F.map b := by
  change F.map a ≫ F.map γ.hom = F.map γ.hom ≫ F.map b
  rw [← F.map_comp, ← F.map_comp, h]

/-- The rational limit comparison for a single sheaf simultaneously intertwines
geometric Frobenius and every integral endomorphism of the sheaf. -/
theorem exists_rationalLim_padicTower_equiv_natural (F : LAdicSheaf.{u, u + 1} B X ℓ) (i : ℤ) :
    ∃ e : (rationalLim.{u + 1} (ℓ := ℓ)).obj
          (cohomologyTower B X ℓ f j kbar (LAdicSheaf.padicTower B X ℓ F) i) ≃ₗ[ℚ_[ℓ]]
        Hc B ℓ X f j kbar F i,
      (∀ x, e (((rationalLim.{u + 1} (ℓ := ℓ)).map (cohomologyTowerFrobenius B X ℓ f j kbar p q
          hcard (LAdicSheaf.padicTower B X ℓ F) i)).hom x) =
        frobHc B ℓ X f j kbar p q hcard F i (e x)) ∧
      ∀ (φ : F ⟶ F) x, e (((rationalLim.{u + 1} (ℓ := ℓ)).map
        (Functor.whiskerRight (LAdicSheaf.padicTowerMap φ)
          (compactSupportSheafCohomology ℤ_[ℓ] f j kbar i))).hom x) = hcMap f j kbar φ i (e x) := by
  let γ := LAdicSheaf.padicTowerCohomologyIso B X ℓ f j kbar F i
  let R := rationalLim.{u + 1} (ℓ := ℓ)
  exact ⟨(R.mapIso γ).toLinearEquiv,
    fun x => ConcreteCategory.congr_hom (mapIso_square R γ
      (LAdicSheaf.padicTowerCohomologyIso_hom_frobenius B X ℓ f j kbar p q hcard F i)) x,
    fun φ x => ConcreteCategory.congr_hom (mapIso_square R γ
      (LAdicSheaf.padicTowerCohomologyIso_hom_naturality B ℓ f j kbar φ i)) x⟩

/-- The rational limit comparison for the levelwise tensor is equivariant for both
factors and for geometric Frobenius. -/
theorem exists_rationalLim_tensorSheaf_equiv_natural (F G : LAdicSheaf.{u, u + 1} B X ℓ)
    (hF : F.IsLisse) (hG : G.IsLisse) (i : ℤ) :
    ∃ e : (rationalLim.{u + 1} (ℓ := ℓ)).obj
          (cohomologyTower B X ℓ f j kbar (tensorSheafTower F G) i) ≃ₗ[ℚ_[ℓ]]
        Hc B ℓ X f j kbar (tensorSheaf F G hF hG) i,
      (∀ x, e (((rationalLim.{u + 1} (ℓ := ℓ)).map (cohomologyTowerFrobenius B X ℓ f j kbar p q
          hcard (tensorSheafTower F G) i)).hom x) =
        frobHc B ℓ X f j kbar p q hcard (tensorSheaf F G hF hG) i (e x)) ∧
      ∀ (φ : F ⟶ F) (ψ : G ⟶ G) x, e (((rationalLim.{u + 1} (ℓ := ℓ)).map
        (Functor.whiskerRight (towerTensorMap (LAdicSheaf.padicTowerMap φ) (LAdicSheaf.padicTowerMap ψ))
          (compactSupportSheafCohomology ℤ_[ℓ] f j kbar i))).hom x) =
        hcMap f j kbar (tensorSheafMap hF hF hG hG φ ψ) i (e x) := by
  let γ := (padicTowerTensorSheafIso F G hF hG).symm
  let H := compactSupportSheafCohomology ℤ_[ℓ] f j kbar i
  let δ := Functor.isoWhiskerRight γ H
  let R := rationalLim.{u + 1} (ℓ := ℓ)
  let e₁ := (R.mapIso δ).toLinearEquiv
  obtain ⟨e₂, h₂, k₂⟩ := exists_rationalLim_padicTower_equiv_natural B ℓ X f j kbar p q hcard
    (tensorSheaf F G hF hG) i
  refine ⟨e₁.trans e₂, fun x => ?_, fun φ ψ x => ?_⟩
  · have h := mapIso_square R δ (a := cohomologyTowerFrobenius B X ℓ f j kbar p q hcard
        (tensorSheafTower F G) i) (b := cohomologyTowerFrobenius B X ℓ f j kbar p q hcard
        (LAdicSheaf.padicTower B X ℓ (tensorSheaf F G hF hG)) i) (by
      ext n : 2
      exact ((compactSupportSheafFrobenius ℤ_[ℓ] f j kbar p q hcard i).naturality (γ.hom.app n)).symm)
    exact (congrArg e₂ (ConcreteCategory.congr_hom h x)).trans (h₂ (e₁ x))
  · let a := towerTensorMap (LAdicSheaf.padicTowerMap φ) (LAdicSheaf.padicTowerMap ψ)
    let b := LAdicSheaf.padicTowerMap (tensorSheafMap hF hF hG hG φ ψ)
    have h : a ≫ γ.hom = γ.hom ≫ b := by
      apply (cancel_epi γ.inv).mp
      rw [← Category.assoc, ← Category.assoc, γ.inv_hom_id, Category.id_comp]
      change ((padicTowerTensorSheafIso F G hF hG).hom ≫ a) ≫ γ.hom = b
      rw [← tensorSheafMap_naturality hF hF hG hG φ ψ, Category.assoc]
      simp [γ, b]
    have h' : Functor.whiskerRight a H ≫ δ.hom = δ.hom ≫ Functor.whiskerRight b H := by
      ext n : 2
      exact (H.map_comp _ _).symm.trans ((congrArg H.map (NatTrans.congr_app h n)).trans (H.map_comp _ _))
    exact (congrArg e₂ (ConcreteCategory.congr_hom (mapIso_square R δ h') x)).trans (k₂ _ (e₁ x))

end ZhangWeilII.Coefficients
