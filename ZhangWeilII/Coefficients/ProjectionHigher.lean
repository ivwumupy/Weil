module

public import ZhangWeilII.Coefficients.ProjectionSingle
public import ZhangWeilII.Coefficients.ProjectionDerived
public import ZhangWeilII.Coefficients.ProjectionHomology

/-! # Passing coefficient naturality of the projection formula to higher direct images -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
  Stacks.EtaleCohomology Stacks.DerivedFunctor

universe u

namespace ZhangWeilII

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  HasDerivedCategory.standard moduleCat_hasLimitsOfSize

private theorem paste_five_squares {C : Type*} [Category* C]
    {A B D E F G A' B' D' E' F' G' : C}
    {u : A ⟶ A'} {v : B ⟶ B'} {w : D ⟶ D'} {x : E ⟶ E'} {y : F ⟶ F'} {z : G ⟶ G'}
    {a : A ⟶ B} {b : B ⟶ D} {c : D ⟶ E} {d : E ⟶ F} {e : F ⟶ G}
    {a' : A' ⟶ B'} {b' : B' ⟶ D'} {c' : D' ⟶ E'} {d' : E' ⟶ F'} {e' : F' ⟶ G'}
    (ha : u ≫ a' = a ≫ v) (hb : v ≫ b' = b ≫ w) (hc : w ≫ c' = c ≫ x)
    (hd : x ≫ d' = d ≫ y) (he : y ≫ e' = e ≫ z) :
    u ≫ a' ≫ b' ≫ c' ≫ d' ≫ e' = a ≫ b ≫ c ≫ d ≫ e ≫ z := by
  rw [reassoc_of% ha, reassoc_of% hb, reassoc_of% hc, reassoc_of% hd, he]

/-- A commuting square of derived projection isomorphisms yields the corresponding square
on all higher direct images with compact support. -/
theorem lowerShriekHomologyProjectionIso_naturality_of_derived {Λ : Type} [CommRing Λ]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (j : CompactificationOf (Over.mk f))
    {N N' : EtaleModules.{u, 0} Λ Y} (hN : IsLocallyFreeEtaleModule Λ N)
    (hN' : IsLocallyFreeEtaleModule Λ N') (b : N ⟶ N') (q : ℤ) (A : EtaleModules.{u, 0} Λ X) :
    let I := etaleModuleInverseImage.{u, 0} Λ f
    let R := derivedLowerShriek.{u, 0} f j Λ
    have hf := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_inverseImage f N hN
    have hf' := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_inverseImage f N' hN'
    have hg := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith N hN
    have hg' := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith N' hN'
    haveI := hf.1; haveI := hf.2.1; haveI := hf.2.2
    haveI := hf'.1; haveI := hf'.2.1; haveI := hf'.2.2
    haveI := hg.1; haveI := hg.2.1; haveI := hg.2.2
    haveI := hg'.1; haveI := hg'.2.1; haveI := hg'.2.2
    let τ : tensorRight (I.obj N) ⟶ tensorRight (I.obj N') := (tensoringRight _).map (I.map b)
    let σ : tensorRight N ⟶ tensorRight N' := (tensoringRight _).map b
    let K := (DerivedCategory.Plus.singleFunctor (EtaleModules.{u, 0} Λ X) 0).obj A
    R.map ((mapDerivedCategoryPlusNatTrans τ).app K) ≫
        (derivedLowerShriekProjectionIso f j N' hN').hom.app K =
      (derivedLowerShriekProjectionIso f j N hN).hom.app K ≫
        (mapDerivedCategoryPlusNatTrans σ).app (R.obj K) →
      (lowerShriekHomology Λ f j q).map (A ◁ I.map b) ≫
          (lowerShriekHomologyProjectionIso f j N' hN' q).hom.app A =
        (lowerShriekHomologyProjectionIso f j N hN q).hom.app A ≫
          (lowerShriekHomology Λ f j q).obj A ◁ b := by
  intro I R hf hf' hg hg' τ σ K h
  have := hf.1; have := hf.2.1; have := hf.2.2
  have := hf'.1; have := hf'.2.1; have := hf'.2.2
  have := hg.1; have := hg.2.1; have := hg.2.2
  have := hg'.1; have := hg'.2.1; have := hg'.2.2
  let H := DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ Y) q
  let e := lowerShriekHomologyIsoSingle Λ f j q
  have ha := e.hom.naturality (τ.app A)
  have hb := congrArg (R ⋙ H).map (exactMapDerivedCategoryPlusSingle_inv_naturality τ A)
  have hc := congrArg H.map h
  have hd := exactMapDerivedCategoryPlusHomologyIso_naturality σ q (R.obj K)
  have he := (σ.naturality (e.inv.app A)).symm
  simp only [Functor.map_comp, Functor.comp_map] at ha hb hc
  simp only [lowerShriekHomologyProjectionIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.comp_map, Category.assoc, Category.id_comp, Category.comp_id]
  exact paste_five_squares ha hb hc hd he

/-- Naturality of the projection formula for every higher direct image with compact
support in a morphism of finite locally free coefficient sheaves on the base. -/
theorem lowerShriekHomologyProjectionIso_hom_naturality_right {Λ : Type} [CommRing Λ]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (j : CompactificationOf (Over.mk f))
    {N N' : EtaleModules.{u, 0} Λ Y} (hN : IsLocallyFreeEtaleModule Λ N)
    (hN' : IsLocallyFreeEtaleModule Λ N') (b : N ⟶ N') (q : ℤ) (A : EtaleModules.{u, 0} Λ X) :
    (lowerShriekHomology Λ f j q).map (A ◁ (etaleModuleInverseImage.{u, 0} Λ f).map b) ≫
        (lowerShriekHomologyProjectionIso f j N' hN' q).hom.app A =
      (lowerShriekHomologyProjectionIso f j N hN q).hom.app A ≫
        (lowerShriekHomology Λ f j q).obj A ◁ b :=
  lowerShriekHomologyProjectionIso_naturality_of_derived f j hN hN' b q A
    (derivedLowerShriekProjectionIso_hom_naturality_right f j hN hN' b
      ((DerivedCategory.Plus.singleFunctor (EtaleModules.{u, 0} Λ X) 0).obj A))

end ZhangWeilII
