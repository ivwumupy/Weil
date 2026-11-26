module

public import ZhangWeilII.WeakLefschetz.Commutation
public import ZhangWeilII.WeakLefschetz.Constructibility
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.PurityComplexAffineVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SeparatedFiniteType
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GaloisCohomology.TsenFunctionField
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.AffineLineNagata
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothProperHigherDirectImageLocallyConstant
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.IrreducibleGenericPoint
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SupportedSheaves
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
public import StacksFrontier.AlgebraicGeometry.F6Rank89.RegularSurfaceWitness

/-!
# Vanishing of `H^e 𝒦` on a dense open subset of the space of hyperplanes

This file is a step of the proof of Deligne's weak Lefschetz theorem (Theorem 2.4 of D. Zhang,
*On an elementary proof of Weil II*) in the situation of Construction 2.5. On the universal family
of hyperplane sections `{Q(x) + a·x + c = 0}` of `𝔸ⁿ_Ω`, parametrized by `S = Spec Ω[a₁,…,aₙ,c]`
(`ZhangWeilII.UniversalFamily`), let `𝒦 = R p_! (R J_* J⁻¹ pr_x⁻¹ 𝒢)` for a locally constant sheaf
`𝒢` of finite type of `ℤ/N`-modules on `𝔸ⁿ_Ω`. We prove that the cohomology sheaves `H^e(𝒦)`,
`e > n`, vanish at all `Ω`-points `(a, c)` of `S` outside a hypersurface `D = 0`.

The argument:

* `𝒦 ≅ R q_* 𝒲` with `𝒲 = K'_! J⁻¹ pr_x⁻¹ 𝒢` and `q : 𝒰̄ ⟶ S` affine (extension by zero at
  infinity commutes with `R J_*` on the universal family: `UniversalFamily.nonempty_𝒦_iso`);
* `dim 𝒰̄ ≤ 2n + 1` and `dim S = n + 1`, so by Artin's vanishing theorem for affine morphisms
  (Stacks 0F0X) `H^e(𝒦) = 0` for `e > 2n + 1`, and the stalks of `H^e(𝒦)` at the geometric points
  over the generic point of `S` vanish for `e > n`;
* `H^e(𝒦)` is constructible (Stacks 0GL0), because the sheaves `R^q J_* J⁻¹ pr_x⁻¹ 𝒢` are: `𝒰` is
  the complement in `𝒳` of the smooth divisor `{τ = 0}`;
* a constructible sheaf on the irreducible scheme `S` with zero generic stalks is zero on a
  nonempty open subscheme, which contains a basic open `D(D)`, `D ≠ 0`;
* the product of the finitely many polynomials `D` for `n < e ≤ 2n + 1` works for all `e > n`.

## Main results

* `ZhangWeilII.isZero_rightDerived_etaleModuleDirectImage_of_topologicalKrullDim_lt`,
  `ZhangWeilII.isZero_stalk_rightDerived_etaleModuleDirectImage_of_liesOver_genericPoint`
  : relative Artin vanishing for an affine morphism of schemes of finite type over a field.
* `ZhangWeilII.exists_isOpenImmersion_isZero_inverseImage_of_isBigSiteConstructible`,
  `ZhangWeilII.exists_ne_zero_forall_isZero_inverseImage_of_isConstructibleEtaleModule`: a
  constructible sheaf with zero generic stalks vanishes on a dense open.
* `ZhangWeilII.UniversalFamily.isConstructibleEtaleModule_homology_𝒦`: `H^e(𝒦)` is constructible.
* `ZhangWeilII.UniversalFamily.isZero_homology_𝒦_of_lt`,
  `ZhangWeilII.UniversalFamily.isZero_smallEtaleStalkAb_homology_𝒦`: the two vanishing statements.
* `ZhangWeilII.UniversalFamily.exists_ne_zero_forall_isZero_inverseImage_homology_𝒦`: the
  vanishing of the fibres of `H^e(𝒦)`, `e > n`, outside `D = 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.EtaleCohomology.Purity

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard

/-! ### Relative Artin vanishing for an affine morphism of schemes of finite type over a field -/

section AffineVanishing

/-- **Higher direct images along an affine morphism vanish above the dimension of the source**
(Stacks 0F0X): for `h : Y ⟶ X` an affine morphism of schemes locally of finite type over a field,
`dim Y ≤ d` and `W` a sheaf of `ℤ/N`-modules on `Y`, `R^q h_* W = 0` for `q > d`. -/
theorem isZero_rightDerived_etaleModuleDirectImage_of_topologicalKrullDim_lt (Ω : Type u)
    [Field Ω] {X Y : Scheme.{u}} (h : Y ⟶ X) [IsAffineHom h] (pY : Y ⟶ Spec (.of Ω))
    (pX : X ⟶ Spec (.of Ω)) [LocallyOfFiniteType pY] [LocallyOfFiniteType pX] (hh : h ≫ pX = pY)
    (d : ℕ) (hdim : topologicalKrullDim Y ≤ d) (N : ℕ) [NeZero N]
    (W : EtaleModules.{u, 0} (ZMod N) Y) (q : ℕ) (hq : d < q) :
    IsZero (((etaleModuleDirectImage.{u, 0} (ZMod N) h).rightDerived q).obj W) := by
  refine isZero_of_isZero_etaleModuleForget_obj (ZMod N) X ?_
  exact (isZero_rightDerived_etaleAbelianDirectImage_of_lt Ω pY pX h hh d _
    (torsionSheafProperty_etaleModuleForget_obj_of_nsmul_eq_zero (ZMod N) N (NeZero.pos N)
      (ZMod.natCast_self N) W)
    (by rw [Scheme.trdegLESet_eq_univ_of_topologicalKrullDim_le Ω pY hdim]; exact Set.subset_univ _)
    q hq).of_iso (etaleModuleForgetRightDerivedDirectImageIso (ZMod N) h W q)

/-- **Relative Artin vanishing at the generic point** (Stacks 0F0X): for `q : Y ⟶ S` an affine
morphism of schemes locally of finite type over a field, with `dim Y ≤ a` and `S` irreducible of
dimension `d`, the stalks of `R^e q_* G` at the geometric points over the generic point of `S`
vanish for `e + d > a`. -/
theorem isZero_stalk_rightDerived_etaleModuleDirectImage_of_liesOver_genericPoint
    (Ω : Type u) [Field Ω] {Y S : Scheme.{u}} (q : Y ⟶ S) [IsAffineHom q]
    (pY : Y ⟶ Spec (.of Ω)) (pS : S ⟶ Spec (.of Ω)) [LocallyOfFiniteType pY]
    [LocallyOfFiniteType pS] (hq : q ≫ pS = pY) [IrreducibleSpace S] (a d : ℕ)
    (hY : topologicalKrullDim Y ≤ a) (hS : topologicalKrullDim S = d) (N : ℕ) [NeZero N]
    (G : EtaleModules.{u, 0} (ZMod N) Y) (e : ℕ) (he : a < e + d) (s : GeometricPoint S)
    (hs : s.LiesOver (genericPoint S)) :
    IsZero ((smallEtaleStalkAb s.hom).obj ((etaleModuleForgetAb.{u, 0} (ZMod N) S).obj
      (((etaleModuleDirectImage.{u, 0} (ZMod N) q).rightDerived e).obj G))) := by
  have hT := torsionSheafProperty_etaleModuleForget_obj_of_nsmul_eq_zero (ZMod N) N (NeZero.pos N)
      (ZMod.natCast_self N) G
  have hsupp := smallEtaleSupport_rightDerived_etaleAbelianDirectImage_subset Ω pY pS q hq a _ hT
    (by rw [Scheme.trdegLESet_eq_univ_of_topologicalKrullDim_le Ω pY hY]; exact Set.subset_univ _) e
  have hz := (smallEtaleSupport_subset_iff _ _).1 hsupp s ?_
  · exact hz.of_iso ((smallEtaleStalkAb s.hom).mapIso
      (etaleModuleForgetRightDerivedDirectImageIso (ZMod N) q G e))
  · have hpt : s.hom (IsLocalRing.closedPoint s.residueField) = genericPoint S := by
      rw [← hs]; exact congrArg s.hom (Subsingleton.elim _ _)
    rw [hpt]
    intro hmem
    simp only [Set.mem_ofPred_eq] at hmem
    rw [trdeg_residueField_genericPoint_eq Ω pS hS] at hmem
    have : d + e ≤ a := by exact_mod_cast hmem
    omega

end AffineVanishing

/-! ### Constructible sheaves with zero generic stalk -/

section GenericStalk

/-- A locally constant sheaf of finite type on an irreducible scheme whose stalk at one geometric
point over the generic point is zero, is zero. -/
theorem isZero_of_isFiniteTypeLocallyConstant_of_isZero_smallEtaleStalkAb_genericPoint
    (Λ : Type) [CommRing Λ] {X : Scheme.{u}} [IrreducibleSpace X] (F : EtaleModules.{u, 0} Λ X)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0}
      X.smallEtaleTopology Λ F)
    (s : GeometricPoint X) (hs : s.LiesOver (genericPoint X))
    (h : IsZero ((smallEtaleStalkAb s.hom).obj ((etaleModuleForget Λ X).obj F))) : IsZero F := by
  refine isZero_of_isZero_etaleModuleForget_obj Λ X ?_
  refine isZero_of_forall_isZero_smallEtaleStalkAb _ fun t => ?_
  obtain ⟨I, V, g, hcov, hV⟩ := hF (Scheme.Etale.mk (𝟙 X))
  let Φ := Scheme.pointSmallEtale t.hom
  let x0 : Φ.fiber.obj (Scheme.Etale.mk (𝟙 X)) := Over.homMk t.hom (by simp)
  obtain ⟨W, k, hk, z, -⟩ := Φ.jointly_surjective _ hcov x0
  obtain ⟨-, k', -, ⟨i⟩, rfl⟩ := hk
  let v := Φ.fiber.map k' z
  obtain ⟨E, -, ⟨c⟩⟩ := hV i
  obtain ⟨e⟩ := nonempty_smallEtaleStalkAb_iso_of_constant Λ F (V i) E c t v
  let l0 : Spec (.of t.residueField) ⟶ (V i).left := v.left
  have : Nonempty (V i).left := ⟨l0 default⟩
  let f : (V i).left ⟶ X := (V i).hom
  have : UniversallyOpen f := UniversallyOpen.of_flat (V i).hom
  obtain ⟨y, hy⟩ := genericPoint_mem_range_of_universallyOpen f
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (V i).hom s.hom y
    (hy.trans hs.symm)
  let v' : (Scheme.pointSmallEtale s.hom).fiber.obj (V i) := Over.homMk l hl
  obtain ⟨e'⟩ := nonempty_smallEtaleStalkAb_iso_of_constant Λ F (V i) E c s v'
  exact (h.of_iso e'.symm).of_iso e

attribute [local instance] moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

/-- A constructible sheaf on an irreducible reduced scheme all of whose stalks at the geometric
points over the generic point vanish, is zero on a nonempty open subscheme. -/
theorem exists_isOpenImmersion_isZero_inverseImage_of_isBigSiteConstructible
    (B : BigEtaleSite.{u}) {Λ : Type} [CommRing Λ]
    (S : B.Scheme) [IsReduced S.obj] [IrreducibleSpace S.obj] (F : EtaleModules.{u, 0} Λ S.obj)
    (hF : IsBigSiteConstructibleEtaleModule B S Λ F)
    (h : ∀ s : GeometricPoint S.obj, s.LiesOver (genericPoint S.obj) →
      IsZero ((smallEtaleStalkAb s.hom).obj ((etaleModuleForget Λ S.obj).obj F))) :
    ∃ (U : Scheme.{u}) (j : U ⟶ S.obj), IsOpenImmersion j ∧ Nonempty U ∧
      IsZero ((etaleModuleInverseImage.{u, 0} Λ j).obj F) := by
  have hη : genericPoint S.obj ∈ genericPoints S.obj := by simp [genericPoints_eq_singleton]
  obtain ⟨O, o, ho, hηO, hlc⟩ :=
    exists_isOpenImmersion_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule B S F hF hη
  let j : O.obj ⟶ S.obj := B.inclusion.map o
  have : IsOpenImmersion j := ho
  obtain ⟨x, hx⟩ := hηO
  have : Nonempty O.obj := ⟨x⟩
  have : IrreducibleSpace O.obj :=
    Topology.IsOpenEmbedding.irreducibleSpace (f := j.base) j.isOpenEmbedding
  refine ⟨O.obj, j, ho, ‹_›, ?_⟩
  let s := GeometricPoint.ofPoint O.obj (genericPoint O.obj)
  refine isZero_of_isFiniteTypeLocallyConstant_of_isZero_smallEtaleStalkAb_genericPoint Λ _ hlc s
    (GeometricPoint.ofPoint_liesOver _ _) ?_
  have hs : (s.map j).LiesOver (genericPoint S.obj) := by
    change (s.hom ≫ j) default = _
    rw [Scheme.Hom.comp_apply, GeometricPoint.ofPoint_liesOver O.obj (genericPoint O.obj)]
    exact genericPoint_eq_of_isOpenImmersion j
  refine (h (s.map j) hs).of_iso ?_
  exact ((Scheme.pointSmallEtale s.hom).sheafFiberCompIso
        (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).app _ ≪≫
      (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).mapIso
        ((etaleModuleStalkPullbackIso Λ j s.hom).app F) ≪≫
      (((Scheme.pointSmallEtale (s.hom ≫ j)).sheafFiberCompIso
        (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).app F).symm

/-- A sheaf on `Spec A` which is zero on a nonempty open subscheme has zero inverse image at
every field-valued point `φ : A → K` with `φ D ≠ 0`, for a suitable nonzero `D ∈ A` (a basic open
`D(D)` is contained in the open subscheme). -/
theorem exists_ne_zero_forall_isZero_inverseImage_specMap {A : Type u} [CommRing A] (Λ : Type)
    [Ring Λ] (F : EtaleModules.{u, 0} Λ (Spec (.of A))) {U : Scheme.{u}} (j : U ⟶ Spec (.of A))
    [IsOpenImmersion j] [Nonempty U] (hF : IsZero ((etaleModuleInverseImage.{u, 0} Λ j).obj F)) :
    ∃ D : A, D ≠ 0 ∧ ∀ (K : Type u) [Field K] (φ : A →+* K), φ D ≠ 0 →
      IsZero ((etaleModuleInverseImage.{u, 0} Λ (Spec.map (CommRingCat.ofHom φ))).obj F) := by
  obtain ⟨y⟩ := ‹Nonempty U›
  obtain ⟨_, ⟨D, rfl⟩, hyD, hDV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (a := (j.base y : PrimeSpectrum A)) (u := Set.range j.base) ⟨y, rfl⟩
      j.isOpenEmbedding.isOpen_range
  refine ⟨D, ?_, fun K _ φ hφ => ?_⟩
  · rintro rfl
    exact hyD (Ideal.zero_mem _)
  · have hr : Set.range (Spec.map (CommRingCat.ofHom φ)).base ⊆ Set.range j.base := by
      rintro _ ⟨z, rfl⟩
      refine hDV ?_
      change D ∉ Ideal.comap φ (z : PrimeSpectrum K).asIdeal
      intro hmem
      exact (z : PrimeSpectrum K).isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ hmem (IsUnit.mk0 _ hφ))
    have hfac := IsOpenImmersion.lift_fac j (Spec.map (CommRingCat.ofHom φ)) hr
    rw [← hfac]
    exact ((etaleModuleInverseImage.{u, 0} Λ _).map_isZero hF).of_iso
      ((etaleModuleInverseImageCompIso Λ _ j).app F)

/-- **A constructible sheaf on the spectrum of a domain with zero generic stalks vanishes at the
points of a dense open subset**: there is `D ≠ 0` in `A` such that the inverse image of the sheaf
at every field-valued point `φ : A → K` with `φ D ≠ 0` is zero. -/
theorem exists_ne_zero_forall_isZero_inverseImage_of_isConstructibleEtaleModule {A : Type u}
    [CommRing A] [IsDomain A] {Λ : Type} [CommRing Λ] (F : EtaleModules.{u, 0} Λ (Spec (.of A)))
    (hF : IsConstructibleEtaleModule Λ F)
    (h : ∀ s : GeometricPoint (Spec (.of A)), s.LiesOver (genericPoint (Spec (.of A))) →
      IsZero ((smallEtaleStalkAb s.hom).obj ((etaleModuleForget Λ (Spec (.of A))).obj F))) :
    ∃ D : A, D ≠ 0 ∧ ∀ (K : Type u) [Field K] (φ : A →+* K), φ D ≠ 0 →
      IsZero ((etaleModuleInverseImage.{u, 0} Λ (Spec.map (CommRingCat.ofHom φ))).obj F) := by
  let B := BigEtaleSite.containing (Spec (.of A))
  have hS : B.Contains (Spec (.of A)) := BigEtaleSite.contains_containing _
  have hc : IsBigSiteConstructibleEtaleModule B (B.obj _ hS) Λ F :=
    (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hS _).1 hF
  have : IsReduced (B.obj _ hS).obj := inferInstanceAs (IsReduced (Spec (.of A)))
  have : IrreducibleSpace (B.obj _ hS).obj := inferInstanceAs (IrreducibleSpace (Spec (.of A)))
  obtain ⟨U, j, hj, hU, hz⟩ :=
    exists_isOpenImmersion_isZero_inverseImage_of_isBigSiteConstructible B (B.obj _ hS) F hc h
  exact exists_ne_zero_forall_isZero_inverseImage_specMap Λ F j hz

end GenericStalk

variable {Ω : Type u} [Field Ω] {n : ℕ} (𝔉 : UniversalFamily Ω n)

/-! ### The divisor `{τ = 0}` of `𝒳` and the constructibility of `R^q J_* J⁻¹ pr_x⁻¹ 𝒢` -/

section Divisor

/-- `𝒳 = Spec RX` is a Noetherian scheme. -/
theorem UniversalFamily.isNoetherian_X : IsNoetherian (Spec (.of 𝔉.RX)) := by
  have : IsNoetherianRing 𝔉.RX := Algebra.FiniteType.isNoetherianRing Ω 𝔉.RX
  infer_instance

/-- The open immersion `J : 𝒰 ⟶ 𝒳` is quasi-compact. -/
theorem UniversalFamily.quasiCompact_J : QuasiCompact 𝔉.J := by
  have : IsLocallyNoetherian (Spec (.of 𝔉.RX)) := 𝔉.isNoetherian_X.toIsLocallyNoetherian
  infer_instance

/-- The divisor `{τ = 0} ⟶ 𝒳` (the fibre of `τ` over the origin) is a closed immersion. -/
theorem UniversalFamily.isClosedImmersion_divisor :
    IsClosedImmersion (pullback.fst 𝔉.τ (origin Ω)) := by
  have := isClosedImmersion_origin Ω
  infer_instance

/-- The divisor `{τ = 0}` of `𝒳` has smooth local equations: `τ` is a smooth global equation. -/
theorem UniversalFamily.hasSmoothLocalEquations_divisor :
    HasSmoothLocalEquations Ω (pullback.fst 𝔉.τ (origin Ω)) := by
  have := 𝔉.τ_smooth
  exact HasSmoothLocalEquations.of_global_chart Ω
    (exists_global_smooth_chart_of_isPullback Ω (IsPullback.of_hasPullback 𝔉.τ (origin Ω)) ⊤
      (fun _ _ => trivial) inferInstance)

/-- `𝒰 = {τ ≠ 0}` is the complement of the divisor `{τ = 0}` in `𝒳`. -/
theorem UniversalFamily.range_J_eq_compl :
    Set.range 𝔉.J.base = (Set.range (pullback.fst 𝔉.τ (origin Ω)).base)ᶜ := by
  ext x
  rw [𝔉.range_J, Scheme.Pullback.range_fst, range_origin, Set.preimage_compl, compl_compl]
  rfl

/-- The sheaves `R^q J_* J⁻¹ pr_x⁻¹ 𝒢` on `𝒳` are constructible, for `𝒢` locally constant of
finite type: `𝒰` is the complement of the smooth divisor `{τ = 0}`. -/
theorem UniversalFamily.isConstructibleEtaleModule_rightDerived_directImage_J
    (N : ℕ) [NeZero N] (hN : IsUnit (N : Ω))
    (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω))))
    (h𝒢 : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod N)
      (Spec (.of (MvPolynomial (Fin n) Ω))).smallEtaleTopology 𝒢) (q : ℕ) :
    IsConstructibleEtaleModule (ZMod N)
      (((etaleModuleDirectImage.{u, 0} (ZMod N) 𝔉.J).rightDerived q).obj
        ((etaleModuleRestriction.{u, 0} (ZMod N) 𝔉.J).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod N) 𝔉.prx).obj 𝒢))) := by
  have := 𝔉.isNoetherian_X
  have := 𝔉.quasiCompact_J
  have := 𝔉.isClosedImmersion_divisor
  exact isConstructibleEtaleModule_rightDerived_directImage_restriction Ω N hN
    (𝔉.K ≫ 𝔉.pbar ≫ affineSpaceMap Ω (n + 1)) (pullback.fst 𝔉.τ (origin Ω))
    𝔉.hasSmoothLocalEquations_divisor 𝔉.J 𝔉.range_J_eq_compl _
    (lccModules_etaleModuleInverseImage N 𝔉.prx 𝒢 h𝒢) q

/-- The cohomology sheaves of the complex `R J_* J⁻¹ pr_x⁻¹ 𝒢` on `𝒳` are constructible, for `𝒢`
locally constant of finite type. -/
theorem UniversalFamily.isConstructibleEtaleModule_homology_purityComplex
    (N : ℕ) [NeZero N] (hN : IsUnit (N : Ω))
    (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω))))
    (h𝒢 : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod N)
      (Spec (.of (MvPolynomial (Fin n) Ω))).smallEtaleTopology 𝒢) (q : ℤ) :
    IsConstructibleEtaleModule (ZMod N) ((DerivedCategory.Plus.homologyFunctor _ q).obj
      ((purityComplex (ZMod N) 𝔉.J).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod N) 𝔉.prx).obj 𝒢))) := by
  rcases lt_or_ge q 0 with hq | hq
  · have : ((purityComplex (ZMod N) 𝔉.J).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod N) 𝔉.prx).obj 𝒢)).IsGE 0 :=
      Functor.isGE_rightDerivedFunctorPlus_obj _ _ 0
    exact (IsConstructibleEtaleModule (ZMod N)).prop_of_isZero
      (DerivedCategory.Plus.isZero_homology_of_isGE _ 0 q hq)
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    exact (IsConstructibleEtaleModule (ZMod N)).prop_of_iso
      ((Stacks.DerivedIndexing.rightDerivedIso
        (etaleModuleDirectImage.{u, 0} (ZMod N) 𝔉.J) m).app _)
      (𝔉.isConstructibleEtaleModule_rightDerived_directImage_J N hN 𝒢 h𝒢 m)

end Divisor

/-! ### Constructibility of the cohomology sheaves of `𝒦` -/

section Constructibility

/-- A sheaf of `ℤ/N`-modules, `N ≠ 0`, is a torsion sheaf: every section is killed by `N`. -/
theorem isTorsionEtaleModule_zmod (N : ℕ) [NeZero N] {X : Scheme.{u}}
    (F : EtaleModules.{u, 0} (ZMod N) X) : IsTorsionEtaleModule.{u, 0} (ZMod N) X F := by
  intro V x
  refine ⟨⊤, X.smallEtaleTopology.top_mem V, fun W g _ => ⟨N, NeZero.pos N, ?_⟩⟩
  rw [← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_self, zero_smul]

/-- **The cohomology sheaves of `𝒦 = R p_! (R J_* J⁻¹ pr_x⁻¹ 𝒢)` are constructible** (Stacks 0GL0),
for `𝒢` locally constant of finite type. -/
theorem UniversalFamily.isConstructibleEtaleModule_homology_𝒦 [Countable Ω]
    (N : ℕ) [NeZero N] (hN : IsUnit (N : Ω))
    (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω))))
    (h𝒢 : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod N)
      (Spec (.of (MvPolynomial (Fin n) Ω))).smallEtaleTopology 𝒢) (e : ℤ) :
    IsConstructibleEtaleModule (ZMod N)
      ((DerivedCategory.Plus.homologyFunctor _ e).obj (𝔉.𝒦 N 𝒢)) := by
  obtain ⟨B⟩ := (inferInstance : Nonempty BigEtaleSite.{u})
  have hX : B.Contains (Spec (.of 𝔉.RX)) := contains_spec_of_finiteType B Ω 𝔉.RX
  have hY : B.Contains (Spec (.of (MvPolynomial (Fin (n + 1)) Ω))) :=
    contains_spec_of_finiteType B Ω _
  have : CompactSpace (B.obj _ hY).obj :=
    inferInstanceAs (CompactSpace (Spec (.of (MvPolynomial (Fin (n + 1)) Ω))))
  have : QuasiSeparatedSpace (B.obj _ hY).obj :=
    inferInstanceAs (QuasiSeparatedSpace (Spec (.of (MvPolynomial (Fin (n + 1)) Ω))))
  have : IsAffineHom (𝔉.K ≫ 𝔉.pbar) := isAffineHom_of_isAffine _
  have : IsSeparated (𝔉.K ≫ 𝔉.pbar) := IsSeparated.of_isAffineHom _
  have : QuasiCompact (𝔉.K ≫ 𝔉.pbar) := quasiCompact_of_compactSpace _
  have h := (isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible B
    (X := B.obj _ hX) (Y := B.obj _ hY) (𝔉.K ≫ 𝔉.pbar) 𝔉.jc (ZMod N)).1
    ((purityComplex (ZMod N) 𝔉.J).obj ((etaleModuleInverseImage.{u, 0} (ZMod N) 𝔉.prx).obj 𝒢))
    (fun q => ⟨(isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (ZMod N) B hX _).1
        (𝔉.isConstructibleEtaleModule_homology_purityComplex N hN 𝒢 h𝒢 q),
      isTorsionEtaleModule_zmod N _⟩) e
  exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (ZMod N) B hY _).2 h

end Constructibility

/-! ### Vanishing of the cohomology sheaves of `𝒦`: in high degrees, and at the generic point -/

section Vanishing

/-- The sheaf `𝒲 = K'_! J⁻¹ pr_x⁻¹ 𝒢` on the affine scheme `𝒰̄`. -/
abbrev UniversalFamily.𝒲 (N : ℕ)
    (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω)))) :
    EtaleModules.{u, 0} (ZMod N) 𝔉.Ubar :=
  (etaleModuleExtensionByZero.{u, 0} (ZMod N) 𝔉.K').obj
    ((etaleModuleRestriction.{u, 0} (ZMod N) 𝔉.J).obj
      ((etaleModuleInverseImage.{u, 0} (ZMod N) 𝔉.prx).obj 𝒢))

/-- `H^e(𝒦) ≅ R^e q_* 𝒲` for the affine morphism `q = J̄ ≫ p̄ : 𝒰̄ ⟶ S` (from F1: extension by
zero at infinity commutes with `R J_*` on the universal family). -/
theorem UniversalFamily.nonempty_homology_𝒦_iso (N : ℕ) [NeZero N] (hN : IsUnit (N : Ω))
    (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω)))) (e : ℕ) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj (𝔉.𝒦 N 𝒢) ≅
      ((etaleModuleDirectImage.{u, 0} (ZMod N) (𝔉.Jbar ≫ 𝔉.pbar)).rightDerived e).obj
        (𝔉.𝒲 N 𝒢)) := by
  obtain ⟨φ⟩ := 𝔉.nonempty_𝒦_iso N hN 𝒢
  exact ⟨(DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).mapIso φ ≪≫
    ((Stacks.DerivedIndexing.rightDerivedIso
      (etaleModuleDirectImage.{u, 0} (ZMod N) (𝔉.Jbar ≫ 𝔉.pbar)) e).app _).symm⟩

/-- `H^e(𝒦) = 0` for `e > 2n + 1 ≥ dim 𝒰̄`: Artin vanishing for the affine morphism `q`. -/
theorem UniversalFamily.isZero_homology_𝒦_of_lt (N : ℕ) [NeZero N] (hN : IsUnit (N : Ω))
    (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω)))) (e : ℕ)
    (he : 2 * n + 1 < e) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj (𝔉.𝒦 N 𝒢)) := by
  obtain ⟨φ⟩ := 𝔉.nonempty_homology_𝒦_iso N hN 𝒢 e
  have := 𝔉.Ubar_affine
  have : IsAffineHom (𝔉.Jbar ≫ 𝔉.pbar) := isAffineHom_of_isAffine _
  exact (isZero_rightDerived_etaleModuleDirectImage_of_topologicalKrullDim_lt Ω
    (𝔉.Jbar ≫ 𝔉.pbar) ((𝔉.Jbar ≫ 𝔉.pbar) ≫ affineSpaceMap Ω (n + 1)) (affineSpaceMap Ω (n + 1))
    rfl (2 * n + 1) 𝔉.dim_Ubar N _ e he).of_iso φ

/-- The stalks of `H^e(𝒦)`, `e > n`, at the geometric points over the generic point of `S`
vanish: relative Artin vanishing for `q : 𝒰̄ ⟶ S`, as `dim 𝒰̄ ≤ 2n + 1 < e + dim S`. -/
theorem UniversalFamily.isZero_smallEtaleStalkAb_homology_𝒦 (N : ℕ) [NeZero N]
    (hN : IsUnit (N : Ω))
    (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω)))) (e : ℕ)
    (he : n < e) (s : GeometricPoint (Spec (.of (MvPolynomial (Fin (n + 1)) Ω))))
    (hs : s.LiesOver (genericPoint (Spec (.of (MvPolynomial (Fin (n + 1)) Ω))))) :
    IsZero ((smallEtaleStalkAb s.hom).obj ((etaleModuleForget (ZMod N) _).obj
      ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj (𝔉.𝒦 N 𝒢)))) := by
  obtain ⟨φ⟩ := 𝔉.nonempty_homology_𝒦_iso N hN 𝒢 e
  have := 𝔉.Ubar_affine
  have : IsAffineHom (𝔉.Jbar ≫ 𝔉.pbar) := isAffineHom_of_isAffine _
  exact (isZero_stalk_rightDerived_etaleModuleDirectImage_of_liesOver_genericPoint Ω
    (𝔉.Jbar ≫ 𝔉.pbar) ((𝔉.Jbar ≫ 𝔉.pbar) ≫ affineSpaceMap Ω (n + 1)) (affineSpaceMap Ω (n + 1))
    rfl (2 * n + 1) (n + 1) 𝔉.dim_Ubar (topologicalKrullDim_Spec_mvPolynomial Ω (n + 1)) N
    (𝔉.𝒲 N 𝒢) e (by omega) s hs).of_iso
      ((smallEtaleStalkAb s.hom).mapIso ((etaleModuleForget (ZMod N) _).mapIso φ))

end Vanishing

/-- **Vanishing of `H^e(𝒦)`, `e > n`, on a dense open subset of the space of hyperplanes.** For `𝒢`
locally constant of finite type on `𝔸ⁿ_Ω` there is `D ≠ 0` in `Ω[a₁,…,aₙ,c]` such that `H^e(𝒦)`
has zero fibre at every `Ω`-point `(a, c)` of `S` with `D(a, c) ≠ 0`, for all `e > n`: the sheaves
`H^e(𝒦)` are constructible (Stacks 0GL0), zero for `e > 2n + 1`, and for `e > n` their stalks at
the geometric points over the generic point of `S` vanish (relative Artin vanishing, through
`𝒦 ≅ R q_* 𝒲`); `D` is the product of the polynomials obtained for `n < e ≤ 2n + 1`. -/
theorem UniversalFamily.exists_ne_zero_forall_isZero_inverseImage_homology_𝒦 [Countable Ω]
    (N : ℕ) [NeZero N] (hN : IsUnit (N : Ω))
    (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω))))
    (h𝒢 : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod N)
      (Spec (.of (MvPolynomial (Fin n) Ω))).smallEtaleTopology 𝒢) :
    ∃ D : MvPolynomial (Fin (n + 1)) Ω, D ≠ 0 ∧ ∀ (a : Fin n → Ω) (c : Ω),
      MvPolynomial.eval (Fin.snoc a c : Fin (n + 1) → Ω) D ≠ 0 → ∀ e : ℤ, (n : ℤ) < e →
        IsZero ((etaleModuleInverseImage.{u, 0} (ZMod N) (Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval (Fin.snoc a c : Fin (n + 1) → Ω))))).obj
          ((DerivedCategory.Plus.homologyFunctor _ e).obj (𝔉.𝒦 N 𝒢))) := by
  have key : ∀ e : ℕ, ∃ D : MvPolynomial (Fin (n + 1)) Ω, D ≠ 0 ∧ (n < e →
      ∀ (K : Type u) [Field K] (φ : MvPolynomial (Fin (n + 1)) Ω →+* K), φ D ≠ 0 →
        IsZero ((etaleModuleInverseImage.{u, 0} (ZMod N) (Spec.map (CommRingCat.ofHom φ))).obj
          ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj (𝔉.𝒦 N 𝒢)))) := by
    intro e
    by_cases he : n < e
    · obtain ⟨D, hD0, hD⟩ :=
        exists_ne_zero_forall_isZero_inverseImage_of_isConstructibleEtaleModule _
          (𝔉.isConstructibleEtaleModule_homology_𝒦 N hN 𝒢 h𝒢 e)
          (fun s hs => 𝔉.isZero_smallEtaleStalkAb_homology_𝒦 N hN 𝒢 e he s hs)
      exact ⟨D, hD0, fun _ => hD⟩
    · exact ⟨1, one_ne_zero, fun h => absurd h he⟩
  choose D hD0 hD using key
  refine ⟨∏ e ∈ Finset.range (2 * n + 2), D e, Finset.prod_ne_zero_iff.2 fun e _ => hD0 e, ?_⟩
  intro a c hac e he
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg n) he.le)
  have hm : n < m := by exact_mod_cast he
  by_cases hm' : m < 2 * n + 2
  · rw [map_prod] at hac
    exact hD m hm Ω _ (Finset.prod_ne_zero_iff.1 hac m (Finset.mem_range.2 hm'))
  · exact (etaleModuleInverseImage.{u, 0} (ZMod N) _).map_isZero
      (𝔉.isZero_homology_𝒦_of_lt N hN 𝒢 m (by omega))

end ZhangWeilII
