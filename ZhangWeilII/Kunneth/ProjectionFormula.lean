module

public import ZhangWeilII.Kunneth.Bridge
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LocallyFreeProjectionFormula
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LowerShriekHomologyRestrictScalars
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.IntegralTransform

/-! # The projection formula at finite levels and its naturality -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open Stacks.EtaleCohomology

universe u

namespace ZhangWeilII

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-! ### The projection formula for `R^q f_!` over a commutative ring -/

section General

/-- **An exact functor commutes with the cohomology objects of the bounded below derived
category**: `Hⁿ(F(K)) ≅ F(Hⁿ(K))`, naturally in `K`, for the degreewise action
`F.mapDerivedCategoryPlus` of `F`. -/
def exactMapDerivedCategoryPlusHomologyIso {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (n : ℤ) :
    F.mapDerivedCategoryPlus ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      DerivedCategory.Plus.homologyFunctor C n ⋙ F :=
  Functor.isoWhiskerRight (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusIso F) _ ≪≫
    Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso F n

variable {Λ : Type} [CommRing Λ] {X Y : Scheme.{u}} (f : X ⟶ Y)
  (j : CompactificationOf (Over.mk f)) (N : EtaleModules.{u, 0} Λ Y)

/-- **The projection formula for `R^q f_!` and an étale-locally free sheaf of finite rank on
the base**, over a commutative ring `Λ`: `R^q f_!(K ⊗ f⁻¹N) ≅ R^q f_!(K) ⊗ N`, naturally in the
sheaf `K` of `Λ`-modules. It is the cohomology in degree `q` of the projection formula
`Stacks.EtaleCohomology.derivedLowerShriekProjectionIso` for `Rf_!`, the functors `- ⊗ f⁻¹N`
and `- ⊗ N` being exact. -/
def lowerShriekHomologyProjectionIso (hN : IsLocallyFreeEtaleModule Λ N) (q : ℤ) :
    tensorRight ((etaleModuleInverseImage.{u, 0} Λ f).obj N) ⋙ lowerShriekHomology Λ f j q ≅
      lowerShriekHomology Λ f j q ⋙ tensorRight N :=
  have hf := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_inverseImage
    f N hN
  have hg :=
    additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith
      N hN
  haveI := hf.1; haveI := hf.2.1; haveI := hf.2.2
  haveI := hg.1; haveI := hg.2.1; haveI := hg.2.2
  let T := tensorRight ((etaleModuleInverseImage.{u, 0} Λ f).obj N)
  let S₀ := DerivedCategory.Plus.singleFunctor (EtaleModules.{u, 0} Λ X) 0
  let R := derivedLowerShriek.{u, 0} f j Λ
  let H := DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ Y) q
  let e₁ : T ⋙ lowerShriekHomology Λ f j q ≅ S₀ ⋙ T.mapDerivedCategoryPlus ⋙ R ⋙ H :=
    Functor.isoWhiskerLeft T (lowerShriekHomologyIsoSingle Λ f j q) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle T 0).symm (R ⋙ H) ≪≫
      Functor.associator _ _ _
  let e₂ : T.mapDerivedCategoryPlus ⋙ R ⋙ H ≅
      R ⋙ (tensorRight N).mapDerivedCategoryPlus ⋙ H :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (derivedLowerShriekProjectionIso f j N hN) H ≪≫
      Functor.associator _ _ _
  let e₃ : R ⋙ (tensorRight N).mapDerivedCategoryPlus ⋙ H ≅ (R ⋙ H) ⋙ tensorRight N :=
    Functor.isoWhiskerLeft R (exactMapDerivedCategoryPlusHomologyIso (tensorRight N) q) ≪≫
      (Functor.associator _ _ _).symm
  e₁ ≪≫ Functor.isoWhiskerLeft S₀ (e₂ ≪≫ e₃) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (lowerShriekHomologyIsoSingle Λ f j q).symm (tensorRight N)

/-- **`R^q f_!` vanishes for `q < 0`**: `Rf_!` preserves the lower bound of a complex. -/
theorem isZero_lowerShriekHomology_of_neg (Λ : Type) [Ring Λ] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (j : CompactificationOf (Over.mk f)) (q : ℤ) (hq : q < 0) (G : EtaleModules.{u, 0} Λ X) :
    IsZero ((lowerShriekHomology Λ f j q).obj G) := by
  have h0 : ((DerivedCategory.Plus.Q).obj ((singlePlus (EtaleModules.{u, 0} Λ X)).obj G)).IsGE
      0 := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    change (DerivedCategory.Q.obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      G)).IsGE 0
    rw [DerivedCategory.isGE_Q_obj_iff]
    infer_instance
  have h1 := isGE_derivedLowerShriek_obj Λ f j ((DerivedCategory.Plus.Q).obj
    ((singlePlus (EtaleModules.{u, 0} Λ X)).obj G)) 0
  exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 q hq

/-- **`R^q f_!` commutes with restriction of scalars, naturally, for every integer `q`**: for
`q ≥ 0` this is `Stacks.EtaleCohomology.lowerShriekHomologyRestrictScalarsIso`, and for `q < 0`
both functors are zero. -/
def lowerShriekHomologyRestrictScalarsIsoInt {Λ Λ' : Type} [CommRing Λ] [CommRing Λ']
    (ρ : Λ →+* Λ') {X Y : Scheme.{u}} (f : X ⟶ Y) (j : CompactificationOf (Over.mk f)) :
    (q : ℤ) → (etaleModuleRestrictScalars ρ X ⋙ lowerShriekHomology Λ f j q ≅
      lowerShriekHomology Λ' f j q ⋙ etaleModuleRestrictScalars ρ Y)
  | Int.ofNat n => lowerShriekHomologyRestrictScalarsIso ρ f j n
  | Int.negSucc n =>
    have h₁ : IsZero (etaleModuleRestrictScalars ρ X ⋙
        lowerShriekHomology Λ f j (Int.negSucc n)) :=
      Functor.isZero _ fun G ↦ isZero_lowerShriekHomology_of_neg Λ f j _
        (Int.negSucc_lt_zero n) ((etaleModuleRestrictScalars ρ X).obj G)
    have h₂ : IsZero (lowerShriekHomology Λ' f j (Int.negSucc n) ⋙
        etaleModuleRestrictScalars ρ Y) :=
      Functor.isZero _ fun G ↦ Functor.map_isZero (etaleModuleRestrictScalars ρ Y)
        (isZero_lowerShriekHomology_of_neg Λ' f j _ (Int.negSucc_lt_zero n) G)
    h₁.iso h₂

end General

/-! ### The projection formula for sheaves of `ℤ_ℓ`-modules killed by `ℓ^(M+1)` -/

section Padic

open Bridge

variable (ℓ : ℕ) [Fact ℓ.Prime] {U W : Scheme.{u}} (f : U ⟶ W)
  (j : CompactificationOf (Over.mk f)) (M : ℕ)
  (N' : EtaleModules.{u, 0} (ZMod (ℓ ^ (M + 1))) W)

/-- The first half of `ZhangWeilII.padicProjectionIsoRestrictScalars`: for `𝓚` killed by
`ℓ^(M+1)` with `ℤ/ℓ^(M+1)`-form `K'`, `R^q f_!(𝓚 ⊗ f⁻¹(res N')) ≅ res (R^q f_!(K' ⊗ f⁻¹N'))`,
naturally in `𝓚`. -/
def padicProjectionIsoToForm (q : ℤ) :
    (killedByPow ℓ U M).ι ⋙ tensorRight ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj
        ((etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W).obj N')) ⋙
        lowerShriekHomology ℤ_[ℓ] f j q ≅
      zmodForm ℓ U M ⋙
        tensorRight ((etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (M + 1))) f).obj N') ⋙
        lowerShriekHomology (ZMod (ℓ ^ (M + 1))) f j q ⋙
        etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W :=
  Functor.isoWhiskerLeft (killedByPow ℓ U M).ι (Functor.isoWhiskerRight (tensorRightIsoOfIso
      ((etaleModuleInverseImageRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) f).app N'))
      (lowerShriekHomology ℤ_[ℓ] f j q)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (zmodFormTensorRightIso ℓ U M
      ((etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (M + 1))) f).obj N'))
      (lowerShriekHomology ℤ_[ℓ] f j q) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (zmodForm ℓ U M) (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (lowerShriekHomologyRestrictScalarsIsoInt
        (PadicInt.toZModPow (p := ℓ) (M + 1)) f j q))

/-- The second half of `ZhangWeilII.padicProjectionIsoRestrictScalars`: for `𝓚` killed by
`ℓ^(M+1)` with `ℤ/ℓ^(M+1)`-form `K'` and `N'` étale-locally free of finite rank,
`res (R^q f_!(K' ⊗ f⁻¹N')) ≅ R^q f_!(𝓚) ⊗ res N'`, naturally in `𝓚`: the projection formula
over `ℤ/ℓ^(M+1)`. -/
def padicProjectionIsoOfForm (hN' : IsLocallyFreeEtaleModule (ZMod (ℓ ^ (M + 1))) N') (q : ℤ) :
    zmodForm ℓ U M ⋙
        tensorRight ((etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (M + 1))) f).obj N') ⋙
        lowerShriekHomology (ZMod (ℓ ^ (M + 1))) f j q ⋙
        etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W ≅
      (killedByPow ℓ U M).ι ⋙ lowerShriekHomology ℤ_[ℓ] f j q ⋙ tensorRight
        ((etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W).obj N') :=
  Functor.isoWhiskerLeft (zmodForm ℓ U M) ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (lowerShriekHomologyProjectionIso f j N' hN' q) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        (etaleModuleRestrictScalarsTensorRightIso (toZModPow_surjective ℓ M) N').symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (lowerShriekHomologyRestrictScalarsIsoInt
        (PadicInt.toZModPow (p := ℓ) (M + 1)) f j q).symm _ ≪≫ Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (zmodFormIso ℓ U M) _

/-- **(PF_ℤ) The projection formula for `R^q f_!` on sheaves of `ℤ_ℓ`-modules killed by
`ℓ^(M+1)`**, for the restriction of scalars `res N'` of an étale-locally free sheaf `N'` of
`ℤ/ℓ^(M+1)`-modules of finite rank on the base:
`R^q f_!(𝓚 ⊗ f⁻¹(res N')) ≅ R^q f_!(𝓚) ⊗ res N'`, naturally in the sheaf `𝓚` of `ℤ_ℓ`-modules
killed by `ℓ^(M+1)`. -/
def padicProjectionIsoRestrictScalars (hN' : IsLocallyFreeEtaleModule (ZMod (ℓ ^ (M + 1))) N')
    (q : ℤ) :
    (killedByPow ℓ U M).ι ⋙ tensorRight ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj
        ((etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W).obj N')) ⋙
        lowerShriekHomology ℤ_[ℓ] f j q ≅
      (killedByPow ℓ U M).ι ⋙ lowerShriekHomology ℤ_[ℓ] f j q ⋙ tensorRight
        ((etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W).obj N') :=
  padicProjectionIsoToForm ℓ f j M N' q ≪≫ padicProjectionIsoOfForm ℓ f j M N' hN' q

variable {N'} {𝓝 : EtaleModules.{u, 0} ℤ_[ℓ] W}
  (e : (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W).obj N' ≅ 𝓝)
  (hN' : IsLocallyFreeEtaleModule (ZMod (ℓ ^ (M + 1))) N') (q : ℤ)

/-- **(PF_ℤ) The projection formula for `R^q f_!` on sheaves of `ℤ_ℓ`-modules killed by
`ℓ^(M+1)`**: let `f : U ⟶ W` have the compactification `j`, and let `𝓝` be a sheaf of
`ℤ_ℓ`-modules on `W` with an étale-locally free `ℤ/ℓ^(M+1)`-form `N'` of finite rank
(`e : res N' ≅ 𝓝`). Then `R^q f_!(𝓚 ⊗ f⁻¹𝓝) ≅ R^q f_!(𝓚) ⊗ 𝓝`, naturally in the sheaf `𝓚` of
`ℤ_ℓ`-modules on `U` killed by `ℓ^(M+1)`: an isomorphism of functors on the full subcategory of
these sheaves. -/
def padicProjectionIso :
    (killedByPow ℓ U M).ι ⋙ tensorRight ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj 𝓝) ⋙
        lowerShriekHomology ℤ_[ℓ] f j q ≅
      (killedByPow ℓ U M).ι ⋙ lowerShriekHomology ℤ_[ℓ] f j q ⋙ tensorRight 𝓝 :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (tensorRightIsoOfIso
      ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).mapIso e.symm)) _) ≪≫
    padicProjectionIsoRestrictScalars ℓ f j M N' hN' q ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (tensorRightIsoOfIso e))

/-- The component of the projection formula `ZhangWeilII.padicProjectionIso` at a sheaf `𝓚` of
`ℤ_ℓ`-modules killed by `ℓ^(M+1)`: `R^q f_!(𝓚 ⊗ f⁻¹𝓝) ≅ R^q f_!(𝓚) ⊗ 𝓝`. -/
def padicProjectionIsoApp {𝓚 : EtaleModules.{u, 0} ℤ_[ℓ] U} (h𝓚 : killedByPow ℓ U M 𝓚) :
    (lowerShriekHomology ℤ_[ℓ] f j q).obj
        (𝓚 ⊗ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj 𝓝) ≅
      (lowerShriekHomology ℤ_[ℓ] f j q).obj 𝓚 ⊗ 𝓝 :=
  (padicProjectionIso ℓ f j M e hN' q).app ⟨𝓚, h𝓚⟩

/-- **The projection formula `ZhangWeilII.padicProjectionIsoApp` is natural** in the sheaf of
`ℤ_ℓ`-modules killed by `ℓ^(M+1)`. -/
theorem padicProjectionIsoApp_hom_naturality {𝓚 𝓚' : EtaleModules.{u, 0} ℤ_[ℓ] U}
    (h𝓚 : killedByPow ℓ U M 𝓚) (h𝓚' : killedByPow ℓ U M 𝓚') (φ : 𝓚 ⟶ 𝓚') :
    (lowerShriekHomology ℤ_[ℓ] f j q).map
          (φ ▷ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj 𝓝) ≫
        (padicProjectionIsoApp ℓ f j M e hN' q h𝓚').hom =
      (padicProjectionIsoApp ℓ f j M e hN' q h𝓚).hom ≫
        (lowerShriekHomology ℤ_[ℓ] f j q).map φ ▷ 𝓝 :=
  (padicProjectionIso ℓ f j M e hN' q).hom.naturality
    (ObjectProperty.homMk φ : (⟨𝓚, h𝓚⟩ : (killedByPow ℓ U M).FullSubcategory) ⟶ ⟨𝓚', h𝓚'⟩)

end Padic

/-! ### Exactness of the tensor product with a sheaf with a locally free form -/

section Exactness

open Bridge

variable {ℓ : ℕ} [Fact ℓ.Prime] {W : Scheme.{u}} {M : ℕ}
  {N' : EtaleModules.{u, 0} (ZMod (ℓ ^ (M + 1))) W} {𝓝 : EtaleModules.{u, 0} ℤ_[ℓ] W}
  (e : (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) W).obj N' ≅ 𝓝)
  (hN' : IsLocallyFreeEtaleModule (ZMod (ℓ ^ (M + 1))) N')

include e hN' in
/-- **Tensoring with a sheaf `𝓝` of `ℤ_ℓ`-modules with an étale-locally free `ℤ/ℓ^(M+1)`-form
of finite rank preserves the monomorphisms between sheaves killed by `ℓ^(M+1)`.** -/
theorem mono_whiskerRight_of_locallyFreeForm {A A' : EtaleModules.{u, 0} ℤ_[ℓ] W}
    (hA : killedByPow ℓ W M A) (hA' : killedByPow ℓ W M A') (φ : A ⟶ A') [Mono φ] :
    Mono (φ ▷ 𝓝) := by
  have h :=
    additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith
      N' hN'
  have := h.2.1
  have hm := mono_whiskerRight_restrictScalars_of_killedByPow hA hA' φ N'
  have hx : φ ▷ 𝓝 = A ◁ e.inv ≫ φ ▷ _ ≫ A' ◁ e.hom := by
    rw [← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp_assoc, e.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [hx]
  infer_instance

end Exactness

end ZhangWeilII
