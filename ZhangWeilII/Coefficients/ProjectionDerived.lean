module

public import ZhangWeilII.Coefficients.ProjectionDerivedChange
public import ZhangWeilII.Coefficients.ProjectionCompactification
public import ZhangWeilII.Coefficients.ProjectionDirect

/-! # Naturality of the projection formula for compactly supported direct image -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.DerivedFunctor

universe u

namespace ZhangWeilII

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules HasDerivedCategory.standard
  etaleModuleInverseImageSheafPullbackMonoidal
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {Λ : Type} [CommRing Λ]

local instance {S : Scheme.{u}} (V : S.Etale) :
    HasWeakSheafify (S.smallEtaleTopology.over V) (ModuleCat.{u + 1} Λ) :=
  haveI := Stacks.ConstantSheaf.hasSheafify_moduleCat.{u + 1, u, 0, u + 1}
    (S.smallEtaleTopology.over V) Λ
  inferInstance

set_option maxHeartbeats 1500000 in
/-- The projection isomorphism for `Rf_!` is natural in a morphism of locally free
coefficient sheaves on the base. -/
theorem derivedLowerShriekProjectionIso_hom_naturality_right
    {X Y : Scheme.{u}} (f : X ⟶ Y) (j : CompactificationOf (Over.mk f))
    {N N' : EtaleModules.{u, 0} Λ Y}
    (hN : Stacks.ConstantSheaf.IsLocallyConstantWith Λ Y.smallEtaleTopology
      (fun E => Module.Free Λ E ∧ Module.Finite Λ E) N)
    (hN' : Stacks.ConstantSheaf.IsLocallyConstantWith Λ Y.smallEtaleTopology
      (fun E => Module.Free Λ E ∧ Module.Finite Λ E) N') (b : N ⟶ N')
    (K : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X)) :
    have hf := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_inverseImage f N hN
    have hf' := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_inverseImage f N' hN'
    have ht := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith N hN
    have ht' := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith N' hN'
    haveI := hf.1; haveI := hf.2.1; haveI := hf.2.2
    haveI := hf'.1; haveI := hf'.2.1; haveI := hf'.2.2
    haveI := ht.1; haveI := ht.2.1; haveI := ht.2.2
    haveI := ht'.1; haveI := ht'.2.1; haveI := ht'.2.2
    (derivedLowerShriek.{u, 0} f j Λ).map ((mapDerivedCategoryPlusNatTrans
        ((tensoringRight _).map ((etaleModuleInverseImage.{u, 0} Λ f).map b))).app K) ≫
        (derivedLowerShriekProjectionIso f j N' hN').hom.app K =
      (derivedLowerShriekProjectionIso f j N hN).hom.app K ≫
        (mapDerivedCategoryPlusNatTrans ((tensoringRight _).map b)).app ((derivedLowerShriek.{u, 0} f j Λ).obj K) := by
  extract_lets hf hf' ht ht'
  obtain ⟨_, _, _⟩ := hf
  obtain ⟨_, _, _⟩ := hf'
  obtain ⟨_, _, _⟩ := ht
  obtain ⟨_, _, _⟩ := ht'
  let J := etaleModuleExtensionByZero.{u, 0} Λ j.immersion
  let G := etaleModuleDirectImage.{u, 0} Λ j.toBase
  let p := (tensoringRight _).map ((etaleModuleInverseImage.{u, 0} Λ f).map b)
  let m := (tensoringRight _).map ((etaleModuleInverseImage.{u, 0} Λ j.toBase).map b)
  let t := (tensoringRight _).map b
  have hm := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_inverseImage j.toBase N hN
  have hm' := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_inverseImage j.toBase N' hN'
  obtain ⟨_, _, _⟩ := hm
  obtain ⟨_, _, _⟩ := hm'
  have jSq := derivedBaseChangePlusIso_hom_naturality_exact J J p m
    (etaleModuleCompactificationExtensionByZeroProjectionIso f j N hN)
    (etaleModuleCompactificationExtensionByZeroProjectionIso f j N' hN')
    (fun _ _ => Functor.rightAcyclic_of_exact J _) (fun _ _ => Functor.rightAcyclic_of_exact J _)
    (NatTrans.ext (funext fun M =>
      etaleModuleCompactificationExtensionByZeroProjectionIso_hom_naturality_right f j M hN hN' b)) K
  let := etaleModuleDualExactPairingSwap N hN
  let := etaleModuleDualExactPairingSwap N' hN'
  have gSq := derivedBaseChangePlusIso_hom_naturality_exact G G m t
    (etaleModuleDirectImageProjectionIso j.toBase N hN)
    (etaleModuleDirectImageProjectionIso j.toBase N' hN')
    (fun I hI => haveI := injective_tensorRight_inverseImage_obj j.toBase N hN I hI
                 Functor.rightAcyclic_of_injective G _)
    (fun I hI => haveI := injective_tensorRight_inverseImage_obj j.toBase N' hN' I hI
                 Functor.rightAcyclic_of_injective G _)
    (NatTrans.ext (funext fun M => (etaleModuleInverseImageAdj.{u, 0} Λ j.toBase).tensorRightProjectionIso_hom_naturality_right
      M (etaleModuleDual N) (etaleModuleDual N') b)) (J.rightDerivedFunctorPlus.obj K)
  simp only [derivedLowerShriekProjectionIso, Iso.symm_hom, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Category.id_comp, Category.comp_id]
  change G.rightDerivedFunctorPlus.map (J.rightDerivedFunctorPlus.map
    ((mapDerivedCategoryPlusNatTrans p).app K)) ≫ G.rightDerivedFunctorPlus.map _ ≫ _ =
      (G.rightDerivedFunctorPlus.map _ ≫ _) ≫ _
  rw [← G.rightDerivedFunctorPlus.map_comp_assoc, jSq, G.rightDerivedFunctorPlus.map_comp,
    Category.assoc, gSq, Category.assoc]
  rfl

end ZhangWeilII
