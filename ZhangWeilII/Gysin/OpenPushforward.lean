module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTowerWeights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportTruncation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSheafExcisionIso
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DerivedTwistAcyclicTransport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.LowerShriekGysin
public import StacksFrontier.Algebra.Homology.DerivedCategory.FunctorialInjectiveResolution
public import StacksFrontier.CategoryTheory.Preadditive.Injective.GrothendieckFunctorial

/-!
# Compactly supported cohomology of the open pushforward

For an open immersion `j : U ⟶ X`, a functorial injective resolution gives a complex
computing `Rj_*j^*F`, together with the augmentation from `F[0]`. Its compactly
supported cohomology carries Frobenius and forms the middle term of the Gysin sequence.
The construction is functorial in the sheaf at every finite level.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe w v t u

namespace ZhangWeilII

/-! ### Functorial injective resolutions -/

section Resolution

variable (C : Type t) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- **A Grothendieck abelian category has functorial injective resolutions of bounded below
complexes** ([Stacks, Tags 079H, 0141]): there are an endofunctor `R` of the category of bounded
below complexes and a natural quasi-isomorphism `α : K ⟶ R(K)` such that `R(K)` consists of
injective objects, and vanishes in degrees `< a` if `K` does. -/
theorem exists_functorialInjectiveResolution :
    ∃ (R : CochainComplex.Plus C ⥤ CochainComplex.Plus C) (α : 𝟭 _ ⟶ R),
      (∀ K, QuasiIso (α.app K).hom) ∧ (∀ K n, Injective ((R.obj K).obj.X n)) ∧
        ∀ (K : CochainComplex.Plus C) (a : ℤ), K.obj.IsStrictlyGE a →
          (R.obj K).obj.IsStrictlyGE a := by
  obtain ⟨F, α, hα, hGE⟩ := CochainComplex.Plus.exists_functorial_injective_resolution_isStrictlyGE
    C (Stacks.Injectives.FunctorialEmbedding.injectiveEmbedding C)
    (Stacks.Injectives.FunctorialEmbedding.injectiveEmbeddingUnit C)
    (Stacks.Injectives.FunctorialEmbedding.mono_injectiveEmbeddingUnit_app C)
  exact ⟨F ⋙ (InjectiveObject.ι C).mapCochainComplexPlus, α, fun K => hα K,
    fun K n => ((F.obj K).obj.X n).property, hGE⟩

/-- A functorial injective resolution `K ↦ R(K)` of the bounded below complexes of a Grothendieck
abelian category, chosen once and for all (`exists_functorialInjectiveResolution`). -/
def injectiveResolutionFunctor : CochainComplex.Plus C ⥤ CochainComplex.Plus C :=
  (exists_functorialInjectiveResolution.{w} C).choose

/-- The natural quasi-isomorphism `K ⟶ R(K)` to the chosen functorial injective resolution. -/
def injectiveResolutionUnit : 𝟭 (CochainComplex.Plus C) ⟶ injectiveResolutionFunctor.{w} C :=
  (exists_functorialInjectiveResolution.{w} C).choose_spec.choose

/-- The map `K ⟶ R(K)` to the chosen functorial injective resolution is a quasi-isomorphism. -/
theorem quasiIso_injectiveResolutionUnit_app (K : CochainComplex.Plus C) :
    QuasiIso ((injectiveResolutionUnit.{w} C).app K).hom :=
  (exists_functorialInjectiveResolution.{w} C).choose_spec.choose_spec.1 K

/-- The chosen functorial injective resolution `R(K)` consists of injective objects. -/
theorem injective_injectiveResolutionFunctor_obj_X (K : CochainComplex.Plus C) (n : ℤ) :
    Injective (((injectiveResolutionFunctor.{w} C).obj K).obj.X n) :=
  (exists_functorialInjectiveResolution.{w} C).choose_spec.choose_spec.2.1 K n

end Resolution

/-! ### A functorial injective resolution computes the right derived functor -/

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- The localization functor `Comp⁺(A) ⥤ D⁺(A)` inverts quasi-isomorphisms. -/
theorem isIso_plusQ_map_of_quasiIso {K L : CochainComplex.Plus A} (φ : K ⟶ L)
    (hφ : QuasiIso φ.hom) : IsIso (DerivedCategory.Plus.Q.map φ) := by
  have : IsIso (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map φ)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hφ
  exact isIso_of_fully_faithful DerivedCategory.Plus.ι _

variable (A) in
/-- The image in `D⁺(A)` of an object placed in degree `0` is given by the single functor of
`D⁺(A)`, naturally. (This is `StacksDraft.DerivedSectionsComparison.singlePlusQIso`, for the
functor `Stacks.EtaleCohomology.singlePlus`.) -/
def singlePlusQIso :
    singlePlus A ⋙ DerivedCategory.Plus.Q ≅ DerivedCategory.Plus.singleFunctor A 0 :=
  StacksDraft.DerivedSectionsComparison.singlePlusQIso A

variable [EnoughInjectives A] (J : A ⥤ B) [J.Additive]
  (R : CochainComplex.Plus A ⥤ CochainComplex.Plus A) (α : 𝟭 _ ⟶ R)
  (hα : ∀ K, QuasiIso (α.app K).hom) (hR : ∀ K n, Injective ((R.obj K).obj.X n))

include hR in
/-- For a functor `R` on bounded below complexes with values in complexes of injective objects,
the canonical map `Q(J(R(K))) ⟶ RJ(Q(R(K)))` is an isomorphism, naturally in `K` (Leray's
acyclicity lemma, [Stacks, Tag 015E]). -/
def resolutionDerivedUnitIso :
    R ⋙ J.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅
      R ⋙ DerivedCategory.Plus.Q ⋙ J.rightDerivedFunctorPlus :=
  haveI : ∀ K, IsIso ((Functor.mapCochainComplexPlusDerivedUnit J).app (R.obj K)) := fun K =>
    isIso_mapCochainComplexPlusDerivedUnit_app_of_rightAcyclic J _
      fun n => have := hR K n; Functor.rightAcyclic_of_injective J _
  NatIso.ofComponents (fun K => asIso ((Functor.mapCochainComplexPlusDerivedUnit J).app (R.obj K)))
    fun f => (Functor.mapCochainComplexPlusDerivedUnit J).naturality (R.map f)

include hα in
/-- A functorial resolution `α : K ⟶ R(K)` induces an isomorphism `Q(K) ≅ Q(R(K))` in the derived
category, naturally in `K`. -/
def resolutionQIso : (DerivedCategory.Plus.Q : CochainComplex.Plus A ⥤ _) ≅
    R ⋙ DerivedCategory.Plus.Q :=
  haveI : ∀ K, IsIso (DerivedCategory.Plus.Q.map (α.app K)) := fun K =>
    isIso_plusQ_map_of_quasiIso _ (hα K)
  NatIso.ofComponents (fun K => asIso (DerivedCategory.Plus.Q.map (α.app K)))
    fun f => (DerivedCategory.Plus.Q.map_comp _ _).symm.trans
      ((congrArg DerivedCategory.Plus.Q.map (α.naturality f)).trans
        (DerivedCategory.Plus.Q.map_comp _ _))

include hα hR in
/-- **A functorial injective resolution computes the right derived functor**: for an additive
functor `J : A ⥤ B` and a functorial injective resolution `α : K ⟶ R(K)` of the bounded below
complexes of `A`, the complex `J(R(K))` represents `RJ(K)`, naturally in `K`. -/
def resolutionDerivedIso :
    R ⋙ J.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅
      DerivedCategory.Plus.Q ⋙ J.rightDerivedFunctorPlus :=
  resolutionDerivedUnitIso J R hR ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (resolutionQIso R α hα).symm J.rightDerivedFunctorPlus

include hα hR in
/-- Under the identification `Q(J(R(K))) ≅ RJ(Q(K))` of `resolutionDerivedIso`, the map
`J(α) : J(K) ⟶ J(R(K))` induced by the resolution is the canonical map `Q(J(K)) ⟶ RJ(Q(K))`. -/
@[reassoc]
theorem map_map_comp_resolutionDerivedIso_hom_app (K : CochainComplex.Plus A) :
    DerivedCategory.Plus.Q.map (J.mapCochainComplexPlus.map (α.app K)) ≫
        (resolutionDerivedIso J R α hα hR).hom.app K =
      (Functor.mapCochainComplexPlusDerivedUnit J).app K := by
  have h := (Functor.mapCochainComplexPlusDerivedUnit J).naturality (α.app K)
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj, Functor.id_map] at h
  have : IsIso (DerivedCategory.Plus.Q.map (α.app K)) := isIso_plusQ_map_of_quasiIso _ (hα K)
  simp [resolutionDerivedIso, resolutionDerivedUnitIso, resolutionQIso, reassoc_of% h]

include hα hR in
/-- The complex `J(R(X[0]))` represents `RJ(X[0])`, naturally in the object `X` of `A`. -/
def singleResolutionDerivedIso :
    (singlePlus A ⋙ R ⋙ J.mapCochainComplexPlus) ⋙ DerivedCategory.Plus.Q ≅
      DerivedCategory.Plus.singleFunctor A 0 ⋙ J.rightDerivedFunctorPlus :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (singlePlus A) (Functor.associator _ _ _ ≪≫
      resolutionDerivedIso J R α hα hR) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (singlePlusQIso A) J.rightDerivedFunctorPlus

/-- The cohomology objects of the image in `D⁺(A)` of a bounded below complex are those of the
complex, naturally. -/
def plusQHomologyIso (n : ℤ) :
    DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.homologyFunctor A n ≅
      CochainComplex.Plus.ι A ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n :=
  Functor.isoWhiskerLeft (CochainComplex.Plus.ι A) (DerivedCategory.homologyFunctorFactors A n)

include hα hR in
/-- **The cohomology of `J(R(X[0]))` is given by the right derived functors of `J`**: for a
functorial injective resolution `R`, the `q`-th cohomology object of the complex `J(R(X[0]))` is
`(R^q J)(X)`, naturally in the object `X` of `A`. -/
def singleResolutionHomologyIso (q : ℕ) :
    (singlePlus A ⋙ R ⋙ J.mapCochainComplexPlus) ⋙ CochainComplex.Plus.ι B ⋙
        HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) q ≅ J.rightDerived q :=
  Functor.isoWhiskerLeft _ (plusQHomologyIso (q : ℤ)).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (singleResolutionDerivedIso J R α hα hR)
      (DerivedCategory.Plus.homologyFunctor B q) ≪≫
    Functor.associator _ _ _ ≪≫ (Stacks.DerivedIndexing.rightDerivedIso J q).symm

/-- For a left exact functor `J`, the canonical map `Q(J(X[0])) ⟶ RJ(X[0])` induces an
isomorphism on `H⁰` ([Stacks, Tag 05TD]). -/
theorem isIso_homologyFunctor_map_derivedUnit_app_single [PreservesFiniteLimits J] (X : A) :
    IsIso ((DerivedCategory.Plus.homologyFunctor B 0).map
      ((Functor.mapCochainComplexPlusDerivedUnit J).app ((singlePlus A).obj X))) := by
  have h : IsIso ((DerivedCategory.Plus.homologyFunctor B 0).map
      (J.rightDerivedFunctorPlusUnith.app
        ((HomotopyCategory.Plus.quotient A).obj ((singlePlus A).obj X)))) :=
    Functor.isIso_homologyFunctor_map_rightDerivedFunctorPlusUnit_app_single J 0 X
  rw [Functor.mapCochainComplexPlusDerivedUnit_app, Functor.map_comp, Functor.map_comp]
  infer_instance

include hα hR in
/-- For a left exact functor `J` and a functorial injective resolution `α : K ⟶ R(K)`, the map
`J(α) : J(X[0]) ⟶ J(R(X[0]))` induces an isomorphism on `H⁰`: "`H⁰(J(R(X[0]))) = J(X)`". -/
theorem isIso_homologyMap_map_resolution_single [PreservesFiniteLimits J] (X : A) :
    IsIso ((HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) 0).map
      (J.mapCochainComplexPlus.map (α.app ((singlePlus A).obj X))).hom) := by
  have h := congrArg (DerivedCategory.Plus.homologyFunctor B 0).map
    (map_map_comp_resolutionDerivedIso_hom_app J R α hα hR ((singlePlus A).obj X))
  rw [Functor.map_comp] at h
  have h₁ := isIso_homologyFunctor_map_derivedUnit_app_single J X
  rw [← h] at h₁
  have h₂ : IsIso ((DerivedCategory.Plus.homologyFunctor B 0).map (DerivedCategory.Plus.Q.map
      (J.mapCochainComplexPlus.map (α.app ((singlePlus A).obj X))))) :=
    IsIso.of_isIso_comp_right _ ((DerivedCategory.Plus.homologyFunctor B 0).map
      ((resolutionDerivedIso J R α hα hR).hom.app ((singlePlus A).obj X)))
  exact (NatIso.isIso_map_iff (plusQHomologyIso 0) _).1 h₂

/-- **The augmentation** `(J X)[0] ⟶ J(R(X[0]))` of the complex `J(R(X[0]))` computing `RJ(X)`,
induced by the resolution `α : X[0] ⟶ R(X[0])`, naturally in the object `X` of `A`. -/
def singleResolutionAugmentation :
    J ⋙ singlePlus B ⟶ singlePlus A ⋙ R ⋙ J.mapCochainComplexPlus :=
  (singlePlusMapIso J).inv ≫
    Functor.whiskerLeft (singlePlus A) (Functor.whiskerRight α J.mapCochainComplexPlus)

include hα hR in
/-- For a left exact functor `J`, the augmentation `(J X)[0] ⟶ J(R(X[0]))` induces an isomorphism
on `H⁰`: "`R⁰J = J`". -/
theorem quasiIsoAt_singleResolutionAugmentation_app_zero [PreservesFiniteLimits J] (X : A) :
    QuasiIsoAt ((singleResolutionAugmentation J R α).app X).hom 0 := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h₁ := isIso_homologyMap_map_resolution_single J R α hα hR X
  have h₂ : IsIso ((HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) 0).map
      ((singlePlusMapIso J).inv.app X).hom) :=
    Functor.map_isIso _ ((CochainComplex.Plus.ι B).map ((singlePlusMapIso J).inv.app X))
  have h₃ : ((singleResolutionAugmentation J R α).app X).hom =
      ((singlePlusMapIso J).inv.app X).hom ≫
        (J.mapCochainComplexPlus.map (α.app ((singlePlus A).obj X))).hom := rfl
  rw [h₃, HomologicalComplex.homologyMap_comp]
  exact IsIso.comp_isIso' h₂ h₁

end Derived

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-! ### The complex `Rj_*j^*F` -/

section Complex

variable (Λ : Type) [Ring Λ] {X U : Scheme.{u}} (jU : U ⟶ X) [IsOpenImmersion jU]
  (R : CochainComplex.Plus (EtaleModules.{u, 0} Λ U) ⥤
    CochainComplex.Plus (EtaleModules.{u, 0} Λ U)) (α : 𝟭 _ ⟶ R)

/-- **The complex `Rj_*j^*F`**, functorially in the sheaf `F` of `Λ`-modules on `X_étale`, for an
open immersion `j : U ⟶ X` and a functorial resolution `R` of bounded below complexes on `U`
(to be thought of as an injective resolution): the direct image `j_* R(j⁻¹F[0])` of the resolution
of the restriction of `F` to `U`. -/
abbrev openPushforwardComplex :
    EtaleModules.{u, 0} Λ X ⥤ CochainComplex.Plus (EtaleModules.{u, 0} Λ X) :=
  etaleModuleRestriction.{u, 0} Λ jU ⋙ singlePlus _ ⋙ R ⋙
    (etaleModuleDirectImage.{u, 0} Λ jU).mapCochainComplexPlus

variable (hα : ∀ K, QuasiIso (α.app K).hom) (hR : ∀ K n, Injective ((R.obj K).obj.X n))

include hα hR in
/-- **The complex `openPushforwardComplex` computes `Rj_*j^*`**: for a functorial injective
resolution `α : K ⟶ R(K)` on `U`, the image of `j_* R(j⁻¹F[0])` in the derived category of
`X_étale` is the complex `Rj_*(j⁻¹F)` of the Stacks Project in Lean
(`Stacks.EtaleCohomology.purityComplex`), naturally in `F`. -/
def openPushforwardComplexQIso :
    openPushforwardComplex Λ jU R ⋙ DerivedCategory.Plus.Q ≅ purityComplex Λ jU :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (etaleModuleRestriction.{u, 0} Λ jU)
    (singleResolutionDerivedIso (etaleModuleDirectImage.{u, 0} Λ jU) R α hα hR)

include hα hR in
/-- **The cohomology sheaves of the complex `Rj_*j^*F` are the higher direct images
`R^q j_*(j⁻¹F)`**, naturally in `F`. -/
def openPushforwardComplexHomologyIso (q : ℕ) :
    openPushforwardComplex Λ jU R ⋙ CochainComplex.Plus.ι _ ⋙
        HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) q ≅
      etaleModuleRestriction.{u, 0} Λ jU ⋙ (etaleModuleDirectImage.{u, 0} Λ jU).rightDerived q :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (etaleModuleRestriction.{u, 0} Λ jU)
    (singleResolutionHomologyIso (etaleModuleDirectImage.{u, 0} Λ jU) R α hα hR q)

/-- **The augmentation `F[0] ⟶ Rj_*j^*F`**, naturally in the sheaf `F` on `X_étale`: the unit
`F ⟶ j_*j⁻¹F` of the adjunction, placed in degree `0`, followed by the map
`(j_*j⁻¹F)[0] ⟶ j_* R(j⁻¹F[0])` induced by the resolution `α`. On cohomology with compact support
it induces the first map `H^e_c(X; F) ⟶ H^e_c(X; Rj_*j^*F)` of the exact sequence (†). -/
def openPushforwardAugmentation :
    sheafSingleComplex Λ ⟶ openPushforwardComplex Λ jU R where
  app F := (sheafSingleComplex Λ).map
      ((etaleModuleRestrictionDirectImageAdj.{u, 0} Λ jU).unit.app F) ≫
    (singleResolutionAugmentation (etaleModuleDirectImage.{u, 0} Λ jU) R α).app
      ((etaleModuleRestriction.{u, 0} Λ jU).obj F)
  naturality F G f := by
    have h₁ := congrArg (sheafSingleComplex Λ).map
      ((etaleModuleRestrictionDirectImageAdj.{u, 0} Λ jU).unit.naturality f)
    have h₂ := (singleResolutionAugmentation (etaleModuleDirectImage.{u, 0} Λ jU) R α).naturality
      ((etaleModuleRestriction.{u, 0} Λ jU).map f)
    rw [Functor.map_comp, Functor.map_comp] at h₁
    dsimp only [Functor.id_map, Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h₁ h₂ ⊢
    rw [reassoc_of% h₁, Category.assoc, ← h₂]

include hα hR in
/-- **In degree `0`, the map from `F` to the complex `Rj_*j^*F` is the unit `F ⟶ j_*j⁻¹F`**: the
augmentation `F[0] ⟶ Rj_*j^*F` induces an isomorphism on `H⁰` if and only if the unit
`F ⟶ j_*j⁻¹F` of the adjunction is an isomorphism. -/
theorem quasiIsoAt_openPushforwardAugmentation_app_zero_iff (F : EtaleModules.{u, 0} Λ X) :
    QuasiIsoAt ((openPushforwardAugmentation Λ jU R α).app F).hom 0 ↔
      IsIso ((etaleModuleRestrictionDirectImageAdj.{u, 0} Λ jU).unit.app F) := by
  have h₁ := quasiIsoAt_singleResolutionAugmentation_app_zero
    (etaleModuleDirectImage.{u, 0} Λ jU) R α hα hR ((etaleModuleRestriction.{u, 0} Λ jU).obj F)
  have h₂ : ((openPushforwardAugmentation Λ jU R α).app F).hom =
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map
          ((etaleModuleRestrictionDirectImageAdj.{u, 0} Λ jU).unit.app F) ≫
        ((singleResolutionAugmentation (etaleModuleDirectImage.{u, 0} Λ jU) R α).app
          ((etaleModuleRestriction.{u, 0} Λ jU).obj F)).hom := rfl
  rw [h₂, quasiIsoAt_iff_comp_right, quasiIsoAt_iff_isIso_homologyMap]
  exact (NatIso.isIso_map_iff (HomologicalComplex.homologyFunctorSingleIso _
    (ComplexShape.up ℤ) 0) ((etaleModuleRestrictionDirectImageAdj.{u, 0} Λ jU).unit.app F))

include hα hR in
/-- The complex `Rj_*j^*F` has no cohomology in negative degrees (for any functorial injective
resolution `R`; compare `isStrictlyGE_openPushforwardComplex_obj`). -/
theorem isGE_openPushforwardComplex_obj (F : EtaleModules.{u, 0} Λ X) :
    ((openPushforwardComplex Λ jU R).obj F).obj.IsGE 0 := by
  rw [← DerivedCategory.isGE_Q_obj_iff]
  exact (DerivedCategory.Plus.isGE_ι_obj_iff _ 0).2
    (@DerivedCategory.Plus.TStructure.t.isGE_of_iso _ _ _ _ _ _ _ _ _
      ((openPushforwardComplexQIso Λ jU R α hα hR).app F).symm 0
      (Functor.isGE_rightDerivedFunctorPlus_obj _ _ 0))

end Complex

/-! ### Cohomology with compact support of `Rj_*j^*F`, for sheaves -/

section Sheaf

variable (Λ : Type) [Ring Λ] {k : Type u} [Field k] [Fintype k] {X U : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar] (jU : U ⟶ X) [IsOpenImmersion jU]
  (R : CochainComplex.Plus (EtaleModules.{u, 0} Λ U) ⥤
    CochainComplex.Plus (EtaleModules.{u, 0} Λ U)) (α : 𝟭 _ ⟶ R)

/-- **`H^e_c(X_k̄; Rj_*j^*F)`** for a sheaf `F` of `Λ`-modules on `X_étale`, functorially in `F`:
the `e`-th cohomology of the canonical `RΓ_c(X_k̄, -)` (on which the geometric Frobenius acts) of
the complex `openPushforwardComplex`. This is the analogue of
`Stacks.EtaleCohomology.compactSupportSheafCohomology`, which is the same construction for the
complex `F[0]`. -/
abbrev openPushforwardSheafCohomology (e : ℤ) :
    EtaleModules.{u, 0} Λ X ⥤ ModuleCat.{u + 1} Λ :=
  openPushforwardComplex Λ jU R ⋙ compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar ⋙
    DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) e

/-- **The map `H^e_c(X_k̄; F) ⟶ H^e_c(X_k̄; Rj_*j^*F)`** induced by the augmentation
`F[0] ⟶ Rj_*j^*F`, naturally in the sheaf `F`: the first map of the exact sequence (†), at the
level of sheaves. -/
def openPushforwardSheafCohomologyMap (e : ℤ) :
    compactSupportSheafCohomology Λ f j kbar e ⟶
      openPushforwardSheafCohomology Λ f j kbar jU R e :=
  Functor.whiskerRight (openPushforwardAugmentation Λ jU R α)
    (compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar ⋙
      DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) e)

variable (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- The canonical geometric Frobenius on `H^e_c(X_k̄; Rj_*j^*F)`, natural in the sheaf `F`: the
analogue of `Stacks.EtaleCohomology.compactSupportSheafFrobenius`. -/
abbrev openPushforwardSheafFrobenius (e : ℤ) :
    openPushforwardSheafCohomology Λ f j kbar jU R e ⟶
      openPushforwardSheafCohomology Λ f j kbar jU R e :=
  compactSupportFrobeniusAlong Λ f j kbar p q hcard (openPushforwardComplex Λ jU R) e

/-- **The maps induced on `Hⁱ_c(X_k̄, -)` by a natural transformation of functors with values in
bounded below complexes commute with the geometric Frobenius.** (The library states this for
endofunctors of the category of complexes only:
`Stacks.EtaleCohomology.compactSupportFrobeniusAlong_whiskerRight`.) -/
theorem compactSupportFrobeniusAlong_comp_whiskerRight {D : Type*} [Category* D]
    {S S' : D ⥤ CochainComplex.Plus (EtaleModules.{u, 0} Λ X)} (θ : S ⟶ S') (e : ℤ) :
    compactSupportFrobeniusAlong Λ f j kbar p q hcard S e ≫
        Functor.whiskerRight θ (compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar ⋙
          DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) e) =
      Functor.whiskerRight θ (compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar ⋙
          DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) e) ≫
        compactSupportFrobeniusAlong Λ f j kbar p q hcard S' e := by
  refine NatTrans.ext (funext fun K => ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_map,
    ← Functor.map_comp]
  congr 1
  exact ((canonicalCompactSupportFrobeniusNatTrans.{u, 0} Λ f j kbar p q hcard).naturality
    (θ.app K)).symm

/-- The map `H^e_c(X_k̄; F) ⟶ H^e_c(X_k̄; Rj_*j^*F)` commutes with the geometric Frobenius. -/
theorem openPushforwardSheafCohomologyMap_frobenius (e : ℤ) :
    compactSupportSheafFrobenius Λ f j kbar p q hcard e ≫
        openPushforwardSheafCohomologyMap Λ f j kbar jU R α e =
      openPushforwardSheafCohomologyMap Λ f j kbar jU R α e ≫
        openPushforwardSheafFrobenius Λ f j kbar jU R p q hcard e :=
  compactSupportFrobeniusAlong_comp_whiskerRight Λ f j kbar p q hcard
    (openPushforwardAugmentation Λ jU R α) e

end Sheaf

/-! ### Cohomology with compact support of `Rj_*j^*F`, for `ℓ`-adic sheaves -/

section LAdic

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime]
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
  [IsNoetherian X.1] {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  {U : Scheme.{u}} (jU : U ⟶ X.1) [IsOpenImmersion jU]
  (R : CochainComplex.Plus (EtaleModules.{u, 0} ℤ_[ℓ] U) ⥤
    CochainComplex.Plus (EtaleModules.{u, 0} ℤ_[ℓ] U)) (α : 𝟭 _ ⟶ R)
  (hα : ∀ K, QuasiIso (α.app K).hom) (hR : ∀ K n, Injective ((R.obj K).obj.X n))
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
  (F : LAdicSheaf.{u, u + 1} B X ℓ) (e : ℤ)

/-- **The inverse system `n ↦ H^e_c(X_k̄; Rj_*j^*Fₙ)`** of `ℤ_ℓ`-modules, for an `ℓ`-adic sheaf
`F = (Fₙ)` on `X`: the functor `openPushforwardSheafCohomology` applied to the tower of levels of
`F` (`Stacks.EtaleCohomology.LAdicSheaf.padicTower`). Its transition maps are induced by those of
`F`. -/
abbrev openPushforwardSystem : ℕᵒᵖ ⥤ ModuleCat.{u + 1} ℤ_[ℓ] :=
  LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardSheafCohomology ℤ_[ℓ] f j kbar jU R e

/-- The geometric Frobenius on the inverse system `n ↦ H^e_c(X_k̄; Rj_*j^*Fₙ)`. -/
abbrev openPushforwardSystemFrobenius :
    openPushforwardSystem B X ℓ f j kbar jU R F e ⟶
      openPushforwardSystem B X ℓ f j kbar jU R F e :=
  Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F)
    (openPushforwardSheafFrobenius ℤ_[ℓ] f j kbar jU R p q hcard e)

end LAdic

/-! ### The definitions for the chosen functorial injective resolution -/

section Standard

variable (Λ : Type) [Ring Λ] {X U : Scheme.{u}} (jU : U ⟶ X) [IsOpenImmersion jU]

variable (U) in
/-- The chosen functorial injective resolution `K ↦ R(K)` of the bounded below complexes of
sheaves of `Λ`-modules on `U_étale` (`injectiveResolutionFunctor`). -/
abbrev etaleInjectiveResolution :
    CochainComplex.Plus (EtaleModules.{u, 0} Λ U) ⥤ CochainComplex.Plus (EtaleModules.{u, 0} Λ U) :=
  injectiveResolutionFunctor.{u + 1} (EtaleModules.{u, 0} Λ U)

variable (U) in
/-- The natural quasi-isomorphism `K ⟶ R(K)` to the chosen functorial injective resolution of
the bounded below complexes of sheaves of `Λ`-modules on `U_étale`. -/
abbrev etaleInjectiveResolutionUnit : 𝟭 _ ⟶ etaleInjectiveResolution Λ U :=
  injectiveResolutionUnit.{u + 1} (EtaleModules.{u, 0} Λ U)

variable (U) in
/-- The map `K ⟶ R(K)` to the chosen functorial injective resolution on `U_étale` is a
quasi-isomorphism. -/
theorem quasiIso_etaleInjectiveResolutionUnit_app
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ U)) :
    QuasiIso ((etaleInjectiveResolutionUnit Λ U).app K).hom :=
  quasiIso_injectiveResolutionUnit_app _ K

variable (U) in
/-- The chosen functorial injective resolution on `U_étale` consists of injective sheaves. -/
theorem injective_etaleInjectiveResolution_obj_X
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ U)) (n : ℤ) :
    Injective (((etaleInjectiveResolution Λ U).obj K).obj.X n) :=
  injective_injectiveResolutionFunctor_obj_X _ K n

end Standard


end ZhangWeilII
