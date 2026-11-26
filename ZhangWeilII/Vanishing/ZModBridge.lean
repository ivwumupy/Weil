module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseDualityOfUnit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyExt
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicUpperVanishing
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CanonicalCompactSupportComparison
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportPerfectCurveFinite
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportTowerExcision

/-!
# From `Ext` on a compactification over `k̄` to compactly supported cohomology

The paper uses "Artin's vanishing theorem and Poincaré duality" in the form `H^e_c(X_k̄; F) = 0`
for `e < d`, for `X` smooth affine of relative dimension `d` over a finite field `k` and `F`
lisse. This file is the bridge, for sheaves of `ℤ/ℓ`-modules, between

* `ZhangWeilII.SmoothAffineExtVanishing`: on a compactification `j : S → S̄` of a smooth affine
  `S` of relative dimension `d` over an algebraically closed field, `Ext^i_{S̄}(Λ, j_! F) = 0`
  for `i < d` and `F` locally constant of finite type (this is where Poincaré duality and
  Artin's vanishing theorem enter; its proof is the object of the other files of this
  directory, and here it is a hypothesis), and
* `ZhangWeilII.ZModVanishingBelowDimension`: `Hⁱ_c(X_k̄, G) = 0` for `i < d`, for the library's
  `Stacks.EtaleCohomology.compactSupportSheafCohomology`.

For `i < 0` the group vanishes for every sheaf. For `i = n ≥ 0`, `Hⁿ_c(X_k̄, G)` is the compactly
supported cohomology over `k̄` of `G|_{X_k̄}`, computed through the base change `X_k̄ → X̄_k̄` of
the compactification, hence is `Ext^n_{X̄_k̄}(Λ, j̄_!(G|_{X_k̄}))`; and `X_k̄` is smooth affine of
relative dimension `d` over `k̄`, with `G|_{X_k̄}` locally constant of finite type.

## Main definitions

* `ZhangWeilII.SmoothAffineExtVanishing`, `ZhangWeilII.ZModVanishingBelowDimension`.
* `ZhangWeilII.compactSupportSheafCohomologyAddEquivExt`:
  `Hⁿ_c(X_k̄, G) ≃+ Ext^n_{X̄_k̄}(Λ, j̄_!(G|_{X_k̄}))`.

## Main results

* `ZhangWeilII.isZero_compactSupportSheafCohomology_obj_of_neg`: vanishing in negative degrees.
* `ZhangWeilII.isZero_compactSupportSheafCohomology_zmod_of_lt`,
  `ZhangWeilII.zmodVanishingBelowDimension_of_ext`: the first statement implies the second.

## Implementation notes

`ZhangWeilII.compactSupportSheafCohomologyIsoGroup` repeats the library's
`Stacks.EtaleCohomology.compactSupportSheafCohomologyIsoCompactlySupportedCohomologyGroup`: the
library file containing it imports the library's own proof of Weil II, which this project must
not depend on, whereas its three ingredients live in files that do not.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor Stacks.Frobenius

universe u

namespace ZhangWeilII

section Comparison

attribute [local instance] HasDerivedCategory.standard

section Bridge

variable (Λ : Type) [Ring Λ] {k : Type u} [Field k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar]
  [Algebra k kbar]

/-- **`Hⁱ_c(X_k̄, G) = 0` for `i < 0`**, for every sheaf `G` of `Λ`-modules on `X_étale`, every
extension `k̄` of the base field and every compactification: `RΓ_c(X_k̄, -)` carries a complex
in degrees `≥ 0` to an object `≥ 0` of the derived category. -/
theorem isZero_compactSupportSheafCohomology_obj_of_neg (G : EtaleModules.{u, 0} Λ X) (i : ℤ)
    (hi : i < 0) : IsZero ((compactSupportSheafCohomology Λ f j kbar i).obj G) := by
  have : ((sheafSingleComplex Λ).obj G).obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj G) 0
    infer_instance
  have := isGE_compactSupportFrobeniusFunctor_obj.{u, 0} Λ f j kbar
    ((sheafSingleComplex Λ).obj G) 0
  exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 i hi

/-- **`Hⁱ_c(X_k̄, G)` is the compactly supported cohomology of `G|_{X_k̄}` over `k̄`**, computed
through the base change of the compactification, for any ring of coefficients: extension by
zero commutes with the base change to `k̄`
(`Stacks.EtaleCohomology.compactificationFieldBaseChangeExtensionByZeroIso`). This is the
library's `compactSupportSheafCohomologyIsoCompactlySupportedCohomologyGroup`, repeated here
because the file containing it depends on the library's own proof of Weil II. -/
def compactSupportSheafCohomologyIsoGroup (G : EtaleModules.{u, 0} Λ X) (i : ℤ) :
    (compactSupportSheafCohomology Λ f j kbar i).obj G ≅
      (compactlySupportedCohomologyGroup.{u, 0} kbar (pullback.snd f (specAlgebraMap k kbar))
        (compactificationFieldBaseChange f j kbar) Λ i).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleInverseImage.{u, 0} Λ (pullback.fst f (specAlgebraMap k kbar))).obj G)) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Λ) i).mapIso
    (compactSupportFrobeniusCohomologySingleIso f j kbar G ≪≫
      DerivedCategory.Plus.ι.mapIso ((etaleModuleDerivedGlobalSections.{u, 0} Λ
        (Spec (.of kbar))).mapIso ((etaleModuleDerivedDirectImage.{u, 0} Λ
          (pullback.snd j.toBase (specAlgebraMap k kbar))).mapIso
            ((DerivedCategory.Plus.singleFunctor _ 0).mapIso
              ((compactificationFieldBaseChangeExtensionByZeroIso.{u, 0} Λ f j kbar).app
                G).symm))) ≪≫
      derivedDirectImageSectionsExtensionByZeroIso f j kbar Λ _)

end Bridge

section Ext

-- With this instance (which has a free universe level) the universe level of the constant sheaf
-- below cannot be determined for a general commutative ring of coefficients; the library
-- removes it in the same way in several files.
attribute [-instance] TorsionModules.hasSheafify_smallEtaleTopology_moduleCat

variable (Λ : Type) [CommRing Λ] {k : Type u} [Field k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar]
  [Algebra k kbar]

/-- **`Hⁿ_c(X_k̄, G) ≃ Ext^n_{X̄_k̄}(Λ, j̄_!(G|_{X_k̄}))`**, where `j̄ : X_k̄ → X̄_k̄` is the base
change to `k̄` of the compactification `j : X → X̄`: the compactly supported cohomology of a
sheaf, as `Ext` out of the constant sheaf on the compactification over `k̄`
(`Stacks.EtaleCohomology.compactlySupportedCohomologyGroupSingleIsoExt`). -/
def compactSupportSheafCohomologyAddEquivExt (G : EtaleModules.{u, 0} Λ X) (n : ℕ) :
    (compactSupportSheafCohomology Λ f j kbar n).obj G ≃+
      Ext (Stacks.Cohomology.GlobalSections.constantModuleSheaf.{0, u, u + 1} Λ
          (compactificationFieldBaseChange f j kbar).space.smallEtaleTopology)
        ((etaleModuleExtensionByZero.{u, 0} Λ
          (compactificationFieldBaseChange f j kbar).immersion).obj
          ((etaleModuleInverseImage.{u, 0} Λ (pullback.fst f (specAlgebraMap k kbar))).obj G))
        n :=
  ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).mapIso
      (compactSupportSheafCohomologyIsoGroup Λ f j kbar G n) ≪≫
    compactlySupportedCohomologyGroupSingleIsoExt Λ kbar _ _ _ n).addCommGroupIsoToAddEquiv

end Ext

end Comparison

section Vanishing

attribute [local instance] moduleCat_hasLimitsOfSize

attribute [-instance] AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives

/-- **Vanishing of `Ext^i(Λ, j_! F)` below the dimension** on a compactification of a smooth
affine scheme over an algebraically closed field: for `S` smooth affine of relative dimension `d`
over an algebraically closed field `K`, `ℓ` a prime invertible in `K`, `j : S → S̄` any
compactification of `S` over `K` and `F` a locally constant sheaf of finite type of
`ℤ/ℓ`-modules on `S`, `Ext^i_{S̄}(ℤ/ℓ, j_! F) = 0` for `i < d`. As `Ext^i_{S̄}(ℤ/ℓ, j_! F)` is
`Hⁱ_c(S, F)`, this is Artin's vanishing theorem combined with Poincaré duality. -/
def SmoothAffineExtVanishing : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime] (_ : IsUnit (ℓ : K))
    {S : Scheme.{u}} (q : S ⟶ Spec (.of K)) (d : ℕ) [SmoothOfRelativeDimension d q] [IsAffine S]
    (jS : CompactificationOf (Over.mk q)) (F : EtaleModules.{u, 0} (ZMod ℓ) S)
    (_ : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) S.smallEtaleTopology F)
    (i : ℕ) (_ : i < d),
    Subsingleton (Ext (unitSheaf (X := jS.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj F) i)

attribute [local instance] HasDerivedCategory.standard

/-- **Vanishing of compactly supported cohomology below the dimension** for locally constant
sheaves of `ℤ/ℓ`-modules: for `X` smooth affine of relative dimension `d` over a field `k`, `k̄`
an algebraically closed extension of `k` in which the prime `ℓ` is invertible, any
compactification `J` of `X` over `k` and `G` a locally constant sheaf of finite type of
`ℤ/ℓ`-modules on `X`, `Hⁱ_c(X_k̄, G) = 0` for `i < d`. -/
def ZModVanishingBelowDimension : Prop :=
  ∀ {k : Type u} [Field k] (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosed kbar]
    {ℓ : ℕ} [Fact ℓ.Prime]
    {X : Scheme.{u}} [IsAffine X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] [IsSeparated f] (d : ℕ) [SmoothOfRelativeDimension d f]
    (_ : IsUnit (ℓ : kbar)) (J : CompactificationOf (Over.mk f))
    (G : EtaleModules.{u, 0} (ZMod ℓ) X)
    (_ : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) X.smallEtaleTopology G)
    (i : ℤ) (_ : i < d), IsZero ((compactSupportSheafCohomology (ZMod ℓ) f J kbar i).obj G)

/-- **Vanishing of `Hⁱ_c(X_k̄, G)` below the dimension, from the vanishing of `Ext`**: for `X`
smooth affine of relative dimension `d` over a field `k`, `k̄` an algebraically closed extension
in which `ℓ` is invertible and `G` a locally constant sheaf of finite type of `ℤ/ℓ`-modules,
`Hⁱ_c(X_k̄, G) = 0` for `i < d`. Indeed `Hⁿ_c(X_k̄, G) = Ext^n_{X̄_k̄}(Λ, j̄_!(G|_{X_k̄}))`, and
`X_k̄` is smooth affine of relative dimension `d` over `k̄`. -/
theorem isZero_compactSupportSheafCohomology_zmod_of_lt (h : SmoothAffineExtVanishing.{u})
    {k : Type u} [Field k] (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosed kbar]
    {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} [IsAffine X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (d : ℕ)
    [SmoothOfRelativeDimension d f] (hℓ : IsUnit (ℓ : kbar)) (J : CompactificationOf (Over.mk f))
    (G : EtaleModules.{u, 0} (ZMod ℓ) X)
    (hG : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) X.smallEtaleTopology G)
    (i : ℤ) (hi : i < d) :
    IsZero ((compactSupportSheafCohomology (ZMod ℓ) f J kbar i).obj G) := by
  by_cases hneg : i < 0
  · exact isZero_compactSupportSheafCohomology_obj_of_neg (ZMod ℓ) f J kbar G i hneg
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hneg)
  rw [ModuleCat.isZero_iff_subsingleton]
  refine (compactSupportSheafCohomologyAddEquivExt (ZMod ℓ) f J kbar G
    n).toEquiv.subsingleton_congr.2 ?_
  exact h hℓ (pullback.snd f (specAlgebraMap k kbar)) d (compactificationFieldBaseChange f J kbar)
    _ (isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom
      (pullback.fst f (specAlgebraMap k kbar)) (ZMod ℓ) G hG) n (by exact_mod_cast hi)

/-- **The bridge**: the vanishing of `Ext^i(Λ, j_! F)` below the dimension over algebraically
closed fields implies the vanishing of `Hⁱ_c(X_k̄, G)` below the dimension. -/
theorem zmodVanishingBelowDimension_of_ext :
    SmoothAffineExtVanishing.{u} → ZModVanishingBelowDimension.{u} := by
  intro h k _ kbar _ _ _ ℓ _ X _ f _ _ _ d _ hℓ J G hG i hi
  exact isZero_compactSupportSheafCohomology_zmod_of_lt h kbar f d hℓ J G hG i hi

end Vanishing

end ZhangWeilII
