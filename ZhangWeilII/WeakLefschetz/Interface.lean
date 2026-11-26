module

public import ZhangWeilII.Gysin.OpenPushforward
public import ZhangWeilII.Main.Inputs
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleDerivedBaseChange
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.FieldExtensionBaseChangeTheorem
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.ModuleSingleBaseChangeFromAbelian
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.BaseChangeOverField
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.PadicForgetLift
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.PurityComplexBaseChange
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.InverseImageTorsion
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ProperBaseChange
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.OpenImmersionBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldCohomology
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LowerShriekHomologyBaseChange

/-!
# Interface between the Gysin groups and the cohomology of the geometric fibre

In Section 2 of D. Zhang, *On an elementary proof of Weil II*, the middle groups
`H^e_c(X_k̄; Rj_*j^*𝒢)` of the exact sequence (†) are, in this formalization
(`ZhangWeilII.openPushforwardSheafCohomology`, see `ZhangWeilII/Gysin/OpenPushforward.lean`),
formed from a complex computing `R j_* j⁻¹ F` on `X` over the finite field `k`, which is then
pulled back to `X_k̄`. Deligne's weak Lefschetz theorem (Theorem 2.4 of the paper) is proved on the
geometric fibre: it is a statement on the cohomology sheaves of `R f_!(R j_* j⁻¹ 𝒢)` on `𝔸ⁿ` over
the algebraic closure (`ZhangWeilII/WeakLefschetz/GeometricCore.lean`). This file connects the
two.

## Main results

* `ZhangWeilII.nonempty_inverseImage_purityComplex_iso_of_fieldExtension` (I3): the formation of
  `R j_* j⁻¹ F` commutes with the extension of the base field, for a quasi-compact open
  immersion `j` and a sheaf `F` killed by an integer invertible in the base field
  ([Stacks, Tag 0F1C]).
* `ZhangWeilII.isZero_homology_derivedLowerShriek_of_iso` (S8): the vanishing of `H^e(R g_! K)`
  is invariant under an isomorphism of the source and a change of compactification
  ([Stacks, Tags 0F7L, 0F7I]).
* `ZhangWeilII.nonempty_openPushforwardSheafCohomology_iso` (M0'): the group
  `H^e_c(X_k̄; R j_* j⁻¹ F)` of `ZhangWeilII.openPushforwardSheafCohomology` at a torsion sheaf `F`
  is the `e`-th cohomology with compact support of the geometric fibre `X_k̄` with coefficients
  in `R j'_* j'⁻¹` of the pullback of `F`, for the base change `j'` of `j`.

## Implementation notes

The isomorphisms are objectwise (statements of the form `Nonempty (_ ≅ _)`): no naturality in the
sheaf is needed for the vanishing statements, so the resolution functor `R` in
`ZhangWeilII.openPushforwardSheafCohomology` need not be additive.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-! ### Base change of the complexes `R j_* j⁻¹ F` -/

/-- `π⁻¹ R j_* j⁻¹ F ≅ R j'_* j'⁻¹ π⁻¹ F` for a commutative square `j' ≫ π = π₀ ≫ j` of schemes
with `j` and `j'` open immersions, if the base change map `π⁻¹ R j_* ⟶ R j'_* π₀⁻¹` is an
isomorphism at the restriction `j⁻¹ F` of `F`, placed in degree `0`. -/
theorem nonempty_inverseImage_purityComplex_iso_of_isIso (Λ : Type) [Ring Λ]
    {X U X' U' : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (π : X' ⟶ X) (j' : U' ⟶ X')
    [IsOpenImmersion j'] (π₀ : U' ⟶ U) (w : j' ≫ π = π₀ ≫ j) (F : EtaleModules.{u, 0} Λ X)
    (h : IsIso ((etaleModuleDerivedBaseChange.{u, 0} Λ j j' π π₀ w).app
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleRestriction.{u, 0} Λ j).obj F)))) :
    Nonempty ((etaleModuleDerivedInverseImagePlus.{u, 0} Λ π).obj
        ((purityComplex Λ j).obj F) ≅
      (purityComplex Λ j').obj ((etaleModuleInverseImage.{u, 0} Λ π).obj F)) :=
  ⟨asIso ((etaleModuleDerivedBaseChange.{u, 0} Λ j j' π π₀ w).app _) ≪≫
    (etaleModuleDerivedDirectImage.{u, 0} Λ j').mapIso
      ((etaleModuleInverseImage.{u, 0} Λ π₀).mapDerivedCategoryPlusObjSingleIso _ ≪≫
        (DerivedCategory.Plus.singleFunctor _ 0).mapIso
          (etaleModuleInverseImageRestrictionSquareIso Λ j j' π π₀ w F))⟩

/-- The underlying abelian sheaf of a sheaf of modules killed by an integer `m` invertible in the
field `K`, placed in degree `0`, has cohomology sheaves which are torsion prime to the
exponential characteristic of `K`. -/
theorem isPrimeToCharacteristicTorsion_homology_single_forgetAb (K : Type u) [Field K]
    (Λ : Type) [Ring Λ] {U : Scheme.{u}} (m : ℕ) (hm : IsUnit (m : K))
    (M : EtaleModules.{u, 0} Λ U) (hM : m • 𝟙 M = 0) (q : ℤ) :
    Stacks.Torsion.IsPrimeToCharacteristicTorsion (Scheme.smallEtaleTopology U) (ringExpChar K)
      ((DerivedCategory.Plus.homologyFunctor _ q).obj
        ((DerivedCategory.Plus.singleFunctor (Sheaf (Scheme.smallEtaleTopology U) Ab.{u + 1})
          0).obj ((etaleModuleForgetAb.{u, 0} Λ U).obj M))) := by
  refine BaseChangeOverField.isPrimeToCharacteristicTorsion_homology_single _
    (BaseChangeOverField.isPrimeToCharacteristicTorsion_of_zsmul_eq_zero K (n := (m : ℤ))
      (by simpa using hm) _ fun V x => ?_) q
  rw [natCast_zsmul]
  exact etaleModule_nsmul_section_eq_zero hM (Opposite.op V) x

/-- The base change map `π⁻¹ R j_* M ⟶ R j'_* π₀⁻¹ M` along a field extension is an isomorphism
for a sheaf `M` of modules on `U` killed by an integer invertible in the base field
([Stacks, Tag 0F1C]). -/
theorem isIso_etaleModuleDerivedBaseChange_app_single_of_fieldExtension (K L : Type u) [Field K]
    [Field L] [Algebra K L] (Λ : Type) [Ring Λ] {X U X' U' : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] (π : X' ⟶ X)
    (f' : X' ⟶ Spec (.of L)) (hX' : IsPullback π f' f (specAlgebraMap K L))
    (j' : U' ⟶ X') (π₀ : U' ⟶ U) (sq : IsPullback π₀ j' j π)
    (m : ℕ) (hm : IsUnit (m : K)) (M : EtaleModules.{u, 0} Λ U) (hM : m • 𝟙 M = 0) :
    IsIso ((etaleModuleDerivedBaseChange.{u, 0} Λ j j' π π₀ sq.w.symm).app
      ((DerivedCategory.Plus.singleFunctor (EtaleModules.{u, 0} Λ U) 0).obj M)) := by
  have : QuasiSeparated j := @IsSeparated.instQuasiSeparated _ _ j
    (@IsSeparated.isSeparated_of_mono _ _ j (IsOpenImmersion.mono j))
  refine isIso_etaleModuleDerivedBaseChange_app_single_of_isIso_smallEtaleDerivedBaseChangeAb
    Λ j sq M ?_
  exact FieldExtensionBaseChange.isIso_of_isPullback K L f (j ≫ f) j rfl
    smoothLimitBaseChange_holds hX'.flip (sq.paste_vert hX').flip j' rfl sq.w.symm _
    (isPrimeToCharacteristicTorsion_homology_single_forgetAb K Λ m hm M hM)

/-- **(I3) The formation of `R j_* j⁻¹ F` commutes with the extension of the base field**:
`π⁻¹ R j_* j⁻¹ F ≅ R j'_* j'⁻¹ π⁻¹ F` for the base change `π : X_L ⟶ X` of a scheme `X` over a
field `K` along a field extension `L/K`, a quasi-compact open immersion `j : U ⟶ X` with base
change `j'`, and a sheaf `F` of `Λ`-modules on `X` killed by an integer `m` invertible in `K`
([Stacks, Tag 0F1C]). -/
theorem nonempty_inverseImage_purityComplex_iso_of_fieldExtension (K L : Type u) [Field K]
    [Field L] [Algebra K L] (Λ : Type) [CommRing Λ] {X U X' U' : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] (π : X' ⟶ X)
    (f' : X' ⟶ Spec (.of L)) (hX' : IsPullback π f' f (specAlgebraMap K L))
    (j' : U' ⟶ X') [IsOpenImmersion j'] (π₀ : U' ⟶ U) (sq : IsPullback π₀ j' j π)
    (m : ℕ) (hm : IsUnit (m : K)) (F : EtaleModules.{u, 0} Λ X) (hF : m • 𝟙 F = 0) :
    Nonempty ((etaleModuleDerivedInverseImagePlus.{u, 0} Λ π).obj
        ((purityComplex Λ j).obj F) ≅
      (purityComplex Λ j').obj ((etaleModuleInverseImage.{u, 0} Λ π).obj F)) := by
  have hM : m • 𝟙 ((etaleModuleRestriction.{u, 0} Λ j).obj F) = 0 := by
    rw [← (etaleModuleRestriction.{u, 0} Λ j).map_id, ← Functor.map_nsmul, hF, Functor.map_zero]
  exact nonempty_inverseImage_purityComplex_iso_of_isIso Λ j π j' π₀ sq.w.symm F
    (isIso_etaleModuleDerivedBaseChange_app_single_of_fieldExtension K L Λ f j π f' hX' j' π₀ sq
      m hm _ hM)

/-! ### Invariance of `R g_!` under an isomorphism of the source -/

/-- **(S8) Invariance of the vanishing of `H^e(R g_! K)` under an isomorphism of the source and a
change of compactification**: for an isomorphism `θ : X' ≅ X` of schemes over `Y` and `K` in
`D⁺_tors(X_étale, Λ)`, if `H^e(R g_! K) = 0` then `H^e(R g'_!(θ⁻¹ K)) = 0`, for any
compactifications of `g` and `g'` (proper base change along `𝟙 Y`, [Stacks, Tag 0F7L], then
independence of the compactification, [Stacks, Tag 0F7I]). -/
theorem isZero_homology_derivedLowerShriek_of_iso (Λ : Type) [CommRing Λ] {X X' Y : Scheme.{u}}
    [CompactSpace Y] [QuasiSeparatedSpace Y] (θ : X' ≅ X) (g : X ⟶ Y) (g' : X' ⟶ Y)
    (hθ : θ.hom ≫ g = g') [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g]
    (jc : CompactificationOf (Over.mk g)) (jc' : CompactificationOf (Over.mk g'))
    (K : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X)) (hK : isTorsionPlus Λ X K) (e : ℤ)
    (h : IsZero ((DerivedCategory.Plus.homologyFunctor _ e).obj
      ((derivedLowerShriek.{u, 0} g jc Λ).obj K))) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ e).obj
      ((derivedLowerShriek.{u, 0} g' jc' Λ).obj
        ((etaleModuleDerivedInverseImagePlus.{u, 0} Λ θ.hom).obj K))) := by
  subst hθ
  have sq : IsPullback θ.hom (θ.hom ≫ g) g (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  have hK' := isTorsionPlus_etaleModuleDerivedInverseImagePlus_obj Λ θ.hom K hK
  have := isIso_derivedLowerShriekBaseChange_app Λ sq jc K hK
  let e₁ := (derivedLowerShriekCompactificationIso (θ.hom ≫ g) jc' (jc.baseChange sq) Λ).app
    ⟨_, hK'⟩
  let e₂ := asIso ((derivedLowerShriekBaseChange.{u, 0} Λ sq jc).app K)
  let e₃ := etaleModuleDerivedInverseImagePlusHomologyIso Λ (𝟙 Y)
    ((derivedLowerShriek.{u, 0} g jc Λ).obj K) e
  exact ((etaleModuleInverseImage.{u, 0} Λ (𝟙 Y)).map_isZero h).of_iso
    ((DerivedCategory.Plus.homologyFunctor _ e).mapIso (e₁ ≪≫ e₂.symm) ≪≫ e₃)

/-! ### The Gysin groups and the geometric fibre -/

/-- **(M0') The Gysin groups are cohomology groups with compact support of the geometric fibre**:
for a sheaf `F` of `Λ`-modules on `X` killed by an integer `m` invertible in `k`, the group
`H^e_c(X_k̄; R j_* j⁻¹ F)` of `openPushforwardSheafCohomology` (formed from a complex computing
`R j_* j⁻¹ F` on `X`, which is then pulled back to `X_k̄`) is isomorphic to
`H^e(RΓ_c(X_k̄, R j'_* j'⁻¹ F_k̄))`, where `F_k̄` is the pullback of `F` to `X_k̄` and `j'` is the
base change of the quasi-compact open immersion `j`. The isomorphism is not claimed to be natural
in `F`, so the resolution functor `R` need not be additive. -/
theorem nonempty_openPushforwardSheafCohomology_iso (Λ : Type) [CommRing Λ] {k : Type u}
    [Field k] {X U : Scheme.{u}} (f : X ⟶ Spec (.of k)) (jc : CompactificationOf (Over.mk f))
    (kbar : Type u) [Field kbar] [Algebra k kbar] (jU : U ⟶ X) [IsOpenImmersion jU]
    [QuasiCompact jU]
    (R : CochainComplex.Plus (EtaleModules.{u, 0} Λ U) ⥤
      CochainComplex.Plus (EtaleModules.{u, 0} Λ U)) (α : 𝟭 _ ⟶ R)
    (hα : ∀ K, QuasiIso (α.app K).hom) (hR : ∀ K m, Injective ((R.obj K).obj.X m))
    {U' : Scheme.{u}} (jU' : U' ⟶ pullback f (specAlgebraMap k kbar)) [IsOpenImmersion jU']
    (π₀ : U' ⟶ U) (sq : IsPullback π₀ jU' jU (pullback.fst f (specAlgebraMap k kbar)))
    (m : ℕ) (hm : IsUnit (m : k)) (F : EtaleModules.{u, 0} Λ X) (hF : m • 𝟙 F = 0) (e : ℤ) :
    Nonempty ((openPushforwardSheafCohomology Λ f jc kbar jU R e).obj F ≅
      (DerivedCategory.Plus.homologyFunctor _ e).obj
        ((geometricCompactSupportCohomology f jc kbar Λ).obj
          ((purityComplex Λ jU').obj
            ((etaleModuleInverseImage.{u, 0} Λ
              (pullback.fst f (specAlgebraMap k kbar))).obj F)))) := by
  let π := pullback.fst f (specAlgebraMap k kbar)
  let C := (openPushforwardComplex Λ jU R).obj F
  obtain ⟨e₃⟩ := nonempty_inverseImage_purityComplex_iso_of_fieldExtension k kbar Λ f jU π
    (pullback.snd f (specAlgebraMap k kbar)) (IsPullback.of_hasPullback _ _) jU' π₀ sq m hm F hF
  let e₁ : fieldBaseChangeRestriction.{u, 0} Λ (Over.mk f) kbar C ≅
      (etaleModuleDerivedInverseImagePlus.{u, 0} Λ π).obj (DerivedCategory.Plus.Q.obj C) :=
    ((Functor.mapDerivedCategoryPlusQIso (etaleModuleInverseImage.{u, 0} Λ π)).app C).symm
  let e₂ : (etaleModuleDerivedInverseImagePlus.{u, 0} Λ π).obj (DerivedCategory.Plus.Q.obj C) ≅
      (etaleModuleDerivedInverseImagePlus.{u, 0} Λ π).obj ((purityComplex Λ jU).obj F) :=
    (etaleModuleDerivedInverseImagePlus.{u, 0} Λ π).mapIso
      ((openPushforwardComplexQIso Λ jU R α hα hR).app F)
  exact ⟨(DerivedCategory.Plus.homologyFunctor _ e).mapIso
    ((compactSupportFrobeniusCohomologyIso.{u, 0} Λ f jc kbar C).symm ≪≫
      (geometricCompactSupportCohomology f jc kbar Λ).mapIso (e₁ ≪≫ e₂ ≪≫ e₃))⟩

end ZhangWeilII
