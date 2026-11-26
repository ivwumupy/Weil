module

public import ZhangWeilII.Gysin.Chart
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.KummerClassMapStalks
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.TwistNegOneTowerInverseImageIso

/-!
# Cohomological purity in degree one along a smooth divisor given by local equations

In D. Zhang, *On an elementary proof of Weil II* (§2), the relative purity theorem (SGA 4 XVI 3.7),
`i^! 𝒢 ≃ i^* 𝒢[-2](-1)`, is applied to the closed embedding `i : Y → 𝔸ⁿ` of a smooth hypersurface
and a lisse sheaf `𝒢`. For the inclusion `j` of the complement of `Y` it says that `𝒢 ≃ j_* j^* 𝒢`
(`(P0)`), that `R¹ j_* j^* 𝒢 ≃ i_* i^* 𝒢(-1)` (`(P1)`) and that `R^q j_* j^* 𝒢 = 0` for `q ≥ 2`
(`(P2)`). This file proves `(P1)`, in the ℓ-adic tower form of
`Stacks.EtaleCohomology.RelativeCurvePurityLAdicInput`.

The library proves `(P1)` for an étale divisor of a smooth relative curve over a smooth scheme
over a field (`Stacks.EtaleCohomology.Purity.relativeCurvePurityLAdicInput_of_isIsoStalksOver`).
Its proof uses the relative curve only through the charts of
`Stacks.EtaleCohomology.Purity.exists_smooth_affineLine_chart`: every point of the divisor `Z` has
an open neighbourhood `V` in the ambient scheme `U` with a smooth `φ : V ⟶ 𝔸¹_k` whose fibre over
the origin is `Z ∩ V`. Here the same proof is run with these charts as the hypothesis
`ZhangWeilII.HasSmoothLocalEquations k i`, for an arbitrary closed immersion `i : Z ⟶ U` of
Noetherian schemes, `U` over a field `k` in which `ℓ` is invertible:

* the pulled back coordinates of the charts are local equations of `Z`, from which the library
  glues the fundamental class `s` of `Z` in `R¹ j_* μ_N`
  (`Stacks.EtaleCohomology.Purity.kummerDivisorSection`); no global equation of `Z` is needed;
* on a chart `V`, the class `s` is the Kummer class of the coordinate, which generates
  `R¹ j_* μ_N` freely over `ℤ/N` on the stalks over the origin: so `σ_s : ℤ/N ⟶ R¹ j_* μ_N` is
  invertible on the stalks over `Z`
  (`isIsoStalksOver_torsionSectionSheafHom_kummerDivisorSection_of_chart`);
* hence the purity map `𝓗om(μ_N, H) ⟶ R¹ j_*(j⁻¹ H)`, `α ↦ α_* s`, is invertible on the stalks
  over `Z` for `H` locally constant of finite type (`isIsoStalksOver_kummerClassMapAb_of_chart`);
* `R¹ j_*(j⁻¹ Gₙ)` is supported on `Z`, the purity maps form a morphism of towers, and the twist
  commutes with `i⁻¹` on towers: this gives the tower form
  (`purityTowerTargetIso`).

## Main results

* `HasSmoothLocalEquations.exists_isLocalEquation`: local equations around every point of `U`.
* `isIsoStalksOver_torsionSectionSheafHom_kummerDivisorSection_of_chart`: the fundamental class
  generates `R¹ j_* μ_N` on the stalks over the divisor.
* `isIsoStalksOver_kummerClassMapAb_of_chart`: stalkwise purity of the class map.
* `purityTowerTargetIso` identifies the tower of `R¹ j_*(j⁻¹ Gₙ)` with the direct image
  of the Tate-twisted tower on the divisor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
open Stacks.EtaleCohomology Stacks.EtaleCohomology.Purity Stacks.Kummer

universe w u

namespace ZhangWeilII

-- `AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives` has a free universe; with it in scope
-- the instance problems `EnoughInjectives (EtaleModules Λ X)` get stuck on a universe constraint.
attribute [-instance] AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives

/-- **A closed subscheme with smooth local equations has a local equation around every point of
the ambient scheme**: near a point of `Z` the pulled back coordinate of a chart is a local
equation; off `Z`, `1` is one. -/
theorem HasSmoothLocalEquations.exists_isLocalEquation {k : Type u} [Field k] {U Z : Scheme.{u}}
    {i : Z ⟶ U} [IsClosedImmersion i] (hi : HasSmoothLocalEquations k i) (x : U) :
    ∃ (V : U.Opens) (t : Γ(U, V)), x ∈ V ∧ IsLocalEquation i V t := by
  by_cases hx : x ∈ Set.range i.base
  · obtain ⟨z, rfl⟩ := hx
    obtain ⟨V, hzV, φ, ψ, -, hpb⟩ := hi z
    exact ⟨V, _, hzV, isLocalEquation_of_isPullback_origin k i V φ ψ hpb⟩
  · exact ⟨⟨(Set.range i.base)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩, 1, hx,
      isLocalEquation_one_of_disjoint disjoint_compl_left⟩

section Standard

-- The standard model of the derived categories, in which the base change maps of the étale
-- direct images are defined.
attribute [local instance] HasDerivedCategory.standard

variable (k : Type u) [Field k] (N : ℕ) [NeZero N] (hN : IsUnit (N : k)) {U Z U₀ : Scheme.{u}}
  (i : Z ⟶ U) [IsClosedImmersion i] (hi : HasSmoothLocalEquations k i)
  (j : U₀ ⟶ U) [IsOpenImmersion j] [QuasiCompact j]
  (hj : Set.range j.base = (Set.range i.base)ᶜ)
  (hN₀ : IsUnit ((N : ℕ) : Γ(U₀, ⊤))) (hNU : IsUnit ((N : ℕ) : Γ(U, ⊤)))
  (hcov : ∀ x : U, ∃ (V : U.Opens) (t : Γ(U, V)), x ∈ V ∧ IsLocalEquation i V t)

include hN hi in
attribute [-instance] CategoryTheory.catToReflQuiver in
/-- **The fundamental class of a smooth divisor given by local equations generates `R¹ j_* μ_N`
along the divisor**, in the standard model of the derived categories: `σ_s : ℤ/N ⟶ R¹ j_* μ_N` is
invertible on the stalks at the geometric points over `Z`. -/
theorem isIsoStalksOver_torsionSectionSheafHom_kummerDivisorSection_standard_of_chart :
    IsIsoStalksOver (Set.range i.base)
      (torsionSectionSheafHom (kummerDivisorSection j (NeZero.ne N) hN₀ hNU i hj.subset hcov)
        (nsmul_kummerDivisorSection j (NeZero.ne N) hN₀ hNU i hj.subset hcov)) := by
  intro Ω _ _ x hx
  have hN0 : N ≠ 0 := NeZero.ne N
  have : IsSeparated j := IsSeparated.isSeparated_of_mono _
  have : QuasiSeparated j := AlgebraicGeometry.IsSeparated.instQuasiSeparated _
  obtain ⟨z, hz⟩ := hx ⟨default, rfl⟩
  obtain ⟨V, hzV, φ, ψ, hsm, hpb⟩ := hi z
  have sq : IsPullback (pullback.snd j V.ι) (pullback.fst j V.ι) V.ι j :=
    (IsPullback.of_hasPullback j V.ι).flip
  have : QuasiCompact (pullback.snd j V.ι) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (IsPullback.of_hasPullback j V.ι)
      inferInstance
  obtain ⟨φ₀, sqS⟩ := exists_isPullback_punctured_of_mem_range_iff φ
    (pullback.snd j V.ι) fun v => by
      rw [Scheme.Pullback.range_snd]
      have := (mem_punctured_iff_of_chart i j hj V φ ψ hpb (𝟙 _) v).symm
      simpa only [Category.id_comp, Set.mem_preimage] using this
  set t' := φ.appTop (coordinate k) with ht'def
  have hloc := isLocalEquation_of_isPullback_origin k i V φ ψ hpb
  have hO : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := fun p _ => p.2
  have happ := appLE_ι_topIso_hom V hO t'
  have hNY : IsUnit ((N : ℕ) : Γ(pullback j V.ι, ⊤)) := by
    simpa using hNU.map (pullback.snd j V.ι ≫ V.ι).appTop.hom
  have ht' := isUnit_puncturedFunction_of_isPullback_punctured φ (pullback.snd j V.ι) φ₀ sqS
  have ht'' : IsUnit (puncturedFunction (pullback.snd j V.ι) ⊤
      (V.ι.appLE V ⊤ hO (V.topIso.hom t'))) := by rw [happ]; exact ht'
  let m : (opensToEtale V.toScheme).obj ⊤ ⟶
      (smallEtaleBaseChange V.ι).obj ((opensToEtale U).obj V) :=
    MorphismProperty.Over.homMk (pullback.lift (⊤ : V.toScheme.Opens).ι (⊤ : V.toScheme.Opens).ι
      rfl) (pullback.lift_snd _ _ _)
  have hmain := map_homEquiv_kummerBaseChangeMap_localKummerClass V.ι j (pullback.snd j V.ι)
    (pullback.fst j V.ι) sq.w hN0 hN₀ hNY V (V.topIso.hom t')
    (isUnit_puncturedFunction j hj.subset hloc.diff_range_subset_basicOpen) ⊤ hO ht'' m
  rw [localKummerClass_congr (pullback.snd j V.ι) hN0 hNY ⊤ happ ht'' ht'] at hmain
  -- the transposed base change map on the fundamental class
  set s := kummerDivisorSection j hN0 hN₀ hNU i hj.subset hcov with hs
  set Ψ := (smallEtaleAdjunctionAb V.ι).homEquiv _ _
    (kummerBaseChangeMap V.ι j (pullback.snd j V.ι) (pullback.fst j V.ι) sq.w N) with hΨ
  have hres := kummerDivisorSection_restrict j hN0 hN₀ hNU i hj.subset hcov V
    (V.topIso.hom t') hloc
  have hnat : Ψ.hom.app (op ((opensToEtale U).obj V)) (localKummerClass j hN0 hN₀ V
        (V.topIso.hom t') (isUnit_puncturedFunction j hj.subset hloc.diff_range_subset_basicOpen)) =
      (kummerTarget (pullback.snd j V.ι) N).obj.map
        ((smallEtaleBaseChange V.ι).map ((opensToEtale U).map (homOfLE (le_top : V ≤ ⊤)))).op
        (Ψ.hom.app (op ((opensToEtale U).obj ⊤)) s) := by
    rw [← hres]
    exact NatTrans.naturality_apply Ψ.hom ((opensToEtale U).map (homOfLE (le_top : V ≤ ⊤))).op s
  rw [hnat] at hmain
  have e : (kummerTarget (pullback.snd j V.ι) N).obj.map
        ((smallEtaleBaseChange V.ι).map ((opensToEtale U).map (homOfLE (le_top : V ≤ ⊤)))).op ≫
      (kummerTarget (pullback.snd j V.ι) N).obj.map m.op ≫
        (kummerTarget (pullback.snd j V.ι) N).obj.map ((isTerminal_opensToEtale_top V.toScheme).from
          ((smallEtaleBaseChange V.ι).obj ((opensToEtale U).obj ⊤))).op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← op_comp, ← op_comp,
      smallEtaleBaseChange_top_endo_eq_id V.ι (((isTerminal_opensToEtale_top V.toScheme).from
        ((smallEtaleBaseChange V.ι).obj ((opensToEtale U).obj ⊤)) ≫ m) ≫
          (smallEtaleBaseChange V.ι).map ((opensToEtale U).map (homOfLE (le_top : V ≤ ⊤)))),
      op_id, CategoryTheory.Functor.map_id]
  have hglob : Ψ.hom.app (op ((opensToEtale U).obj ⊤)) s =
      (kummerTarget (pullback.snd j V.ι) N).obj.map ((isTerminal_opensToEtale_top V.toScheme).from
        ((smallEtaleBaseChange V.ι).obj ((opensToEtale U).obj ⊤))).op
        (localKummerClass (pullback.snd j V.ι) hN0 hNY ⊤ t' ht') := by
    rw [← hmain]
    have h1 := ConcreteCategory.congr_hom e (Ψ.hom.app (op ((opensToEtale U).obj ⊤)) s)
    exact h1.symm
  -- the degree-one base change map along the open immersion `V ⊆ U` is invertible
  have : IsIso ((higherBaseChangeMapAb V.ι j (pullback.snd j V.ι) (pullback.fst j V.ι) sq.w
      (0 + 1)).app (kummerSequence.{u, 0} U₀ N).X₁) :=
    SmoothBaseChange.isIso_higherBaseChangeMapAb_of_etale
      SmoothBaseChange.etaleLocalHigherBaseChange
      V.ι (pullback.snd j V.ι) (pullback.fst j V.ι) j sq _ (0 + 1)
  have : IsIso (rootsOfUnityInverseImageComparison.{u, 0} (pullback.fst j V.ι) N) :=
    isIso_rootsOfUnityInverseImageComparison (pullback.fst j V.ι) N hN₀
  have : IsIso (kummerSequencePullbackMap (pullback.fst j V.ι) N).τ₁ := by
    change IsIso
      (((smallEtalePullbackAbIsoEtaleAbelianInverseImage (pullback.fst j V.ι)).hom.app _) ≫
        rootsOfUnityInverseImageComparison.{u, 0} (pullback.fst j V.ι) N)
    infer_instance
  have : IsIso (kummerBaseChangeMap V.ι j (pullback.snd j V.ι) (pullback.fst j V.ι) sq.w N) := by
    unfold kummerBaseChangeMap
    infer_instance
  let β : (smallEtalePullbackAb V.ι).obj (kummerTarget j N) ⟶
      ((smallEtalePushforwardAb (pullback.snd j V.ι)).rightDerived (0 + 1)).obj
        (kummerSequence.{u, 0} (pullback j V.ι) N).X₁ :=
    kummerBaseChangeMap V.ι j (pullback.snd j V.ι) (pullback.fst j V.ι) sq.w N
  have hβ : IsIso β := ‹IsIso (kummerBaseChangeMap V.ι j (pullback.snd j V.ι) (pullback.fst j V.ι)
    sq.w N)›
  have key := pullback_map_torsionSectionSheafHom_comp V.ι β s
    (nsmul_kummerDivisorSection j hN0 hN₀ hNU i hj.subset hcov) _
    (nsmul_localKummerClass (pullback.snd j V.ι) hN0 hNY ⊤ t' ht') hglob
  -- the Kummer generator of the chart
  have hσ' : IsIsoStalksOver (Set.range (pullback.snd j V.ι).base)ᶜ _ :=
    isIsoStalksOver_torsionSectionSheafHom_of_isPullback_affineLine
      φ (pullback.snd j V.ι) φ₀ sqS hN hNY ht'
  -- the geometric point factors through `V`, off `V ×_U U₀`
  have hxV : Set.range x.base ⊆ Set.range V.ι.base := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hp : p = default := Subsingleton.elim _ _
    rw [hp, ← hz]
    exact hzV
  obtain ⟨x', rfl⟩ : ∃ x' : Spec (.of Ω) ⟶ V.toScheme, x' ≫ V.ι = x :=
    ⟨_, IsOpenImmersion.lift_fac _ _ hxV⟩
  have hx'' : Set.range x'.base ⊆ (Set.range (pullback.snd j V.ι).base)ᶜ := by
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h1 : (x' ≫ V.ι).base p ∈ Set.range i.base := hx ⟨p, rfl⟩
    have h2 : (x' ≫ V.ι).base p ∈ Set.range j.base := by
      refine ⟨(pullback.fst j V.ι).base q, ?_⟩
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hq,
        Scheme.Hom.comp_apply]
    rw [hj] at h2
    exact h2 h1
  set σs := torsionSectionSheafHom s (nsmul_kummerDivisorSection j hN0 hN₀ hNU i hj.subset hcov)
    with hσs
  have hc := congrArg (smallEtaleStalkAb x').map key
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hc
  have h5 : IsIso ((smallEtaleStalkAb x').map (torsionSectionSheafHom
      (localKummerClass (pullback.snd j V.ι) hN0 hNY ⊤ t' ht')
      (nsmul_localKummerClass (pullback.snd j V.ι) hN0 hNY ⊤ t' ht'))) := hσ' x' hx''
  have h6 : IsIso ((smallEtaleStalkAb x').map ((smallEtalePullbackAbConstantIso V.ι).hom.app
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod N))))) := Functor.map_isIso _ _
  have h7 : IsIso ((smallEtaleStalkAb x').map ((smallEtalePullbackAb V.ι).map σs)) := by
    have : IsIso ((smallEtaleStalkAb x').map ((smallEtalePullbackAb V.ι).map σs) ≫
        (smallEtaleStalkAb x').map β) := by
      rw [hc]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h6 h5
    exact IsIso.of_isIso_comp_right _ ((smallEtaleStalkAb x').map β)
  exact (NatIso.isIso_map_iff (smallEtalePullbackStalkAbIso V.ι x') σs).1 h7

end Standard

section Generator

variable (k : Type u) [Field k] (N : ℕ) [NeZero N] (hN : IsUnit (N : k)) {U Z U₀ : Scheme.{u}}
  (i : Z ⟶ U) [IsClosedImmersion i] (hi : HasSmoothLocalEquations k i)
  (j : U₀ ⟶ U) [IsOpenImmersion j] [QuasiCompact j]
  (hj : Set.range j.base = (Set.range i.base)ᶜ)
  [I₀ : HasDerivedCategory.{w} (Sheaf (smallEtaleTopology U₀) Ab.{u + 1})]
  [I : HasDerivedCategory.{w} (Sheaf (smallEtaleTopology U) Ab.{u + 1})]
  (hN₀ : IsUnit ((N : ℕ) : Γ(U₀, ⊤))) (hNU : IsUnit ((N : ℕ) : Γ(U, ⊤)))
  (hcov : ∀ x : U, ∃ (V : U.Opens) (t : Γ(U, V)), x ∈ V ∧ IsLocalEquation i V t)

include hN hi in
/-- **The fundamental class of a smooth divisor given by local equations generates `R¹ j_* μ_N`
along the divisor**: for a closed immersion `i : Z ⟶ U` with smooth local equations over a field
`k`, `j : U₀ ⟶ U` the open complement and `N` invertible in `k`, the morphism
`σ_s : ℤ/N ⟶ R¹ j_* μ_N` of the fundamental class `s` of `Z` is invertible on the stalks at the
geometric points over `Z`, in any model of the derived categories. -/
theorem isIsoStalksOver_torsionSectionSheafHom_kummerDivisorSection_of_chart :
    IsIsoStalksOver (Set.range i.base)
      (torsionSectionSheafHom (kummerDivisorSection j (NeZero.ne N) hN₀ hNU i hj.subset hcov)
        (nsmul_kummerDivisorSection j (NeZero.ne N) hN₀ hNU i hj.subset hcov)) := by
  have hstd : IsIsoStalksOver (Set.range i.base) _ :=
    isIsoStalksOver_torsionSectionSheafHom_kummerDivisorSection_standard_of_chart k N hN i hi j
      hj hN₀ hNU hcov
  have hc := rightDerivedModelComparison_kummerDivisorSection j (NeZero.ne N) hN₀
    (HasDerivedCategory.standard (Sheaf (smallEtaleTopology U₀) Ab.{u + 1}))
    (HasDerivedCategory.standard (Sheaf (smallEtaleTopology U) Ab.{u + 1}))
    I₀ I hNU i hj.subset hcov
  have e := torsionSectionSheafHom_comp_eq
    ((rightDerivedModelComparison (smallEtalePushforwardAb j)
      (HasDerivedCategory.standard (Sheaf (smallEtaleTopology U₀) Ab.{u + 1}))
      (HasDerivedCategory.standard (Sheaf (smallEtaleTopology U) Ab.{u + 1})) I₀ I 1).app
        (rootsOfUnitySheaf.{u, 0} U₀ N))
    (@kummerDivisorSection _ _ j
      (HasDerivedCategory.standard (Sheaf (smallEtaleTopology U₀) Ab.{u + 1}))
      (HasDerivedCategory.standard (Sheaf (smallEtaleTopology U) Ab.{u + 1})) N (NeZero.ne N) hN₀
      hNU _ i _ hj.subset hcov)
    (@nsmul_kummerDivisorSection _ _ j N
      (HasDerivedCategory.standard (Sheaf (smallEtaleTopology U₀) Ab.{u + 1}))
      (HasDerivedCategory.standard (Sheaf (smallEtaleTopology U) Ab.{u + 1})) (NeZero.ne N) hN₀
      hNU _ i _ hj.subset hcov)
    (nsmul_kummerTarget_section j _)
  have hiso := isIso_rightDerivedModelComparison_app j
    (HasDerivedCategory.standard (Sheaf (smallEtaleTopology U₀) Ab.{u + 1}))
    (HasDerivedCategory.standard (Sheaf (smallEtaleTopology U) Ab.{u + 1})) I₀ I 1
    (rootsOfUnitySheaf.{u, 0} U₀ N)
  have e2 : torsionSectionSheafHom (kummerDivisorSection j (NeZero.ne N) hN₀ hNU i hj.subset hcov)
        (nsmul_kummerDivisorSection j (NeZero.ne N) hN₀ hNU i hj.subset hcov) =
      torsionSectionSheafHom (@kummerDivisorSection _ _ j
          (HasDerivedCategory.standard (Sheaf (smallEtaleTopology U₀) Ab.{u + 1}))
          (HasDerivedCategory.standard (Sheaf (smallEtaleTopology U) Ab.{u + 1})) N (NeZero.ne N)
          hN₀ hNU _ i _ hj.subset hcov)
        (@nsmul_kummerDivisorSection _ _ j N
          (HasDerivedCategory.standard (Sheaf (smallEtaleTopology U₀) Ab.{u + 1}))
          (HasDerivedCategory.standard (Sheaf (smallEtaleTopology U) Ab.{u + 1})) (NeZero.ne N)
          hN₀ hNU _ i _ hj.subset hcov) ≫
        (rightDerivedModelComparison (smallEtalePushforwardAb j)
          (HasDerivedCategory.standard (Sheaf (smallEtaleTopology U₀) Ab.{u + 1}))
          (HasDerivedCategory.standard (Sheaf (smallEtaleTopology U) Ab.{u + 1})) I₀ I 1).app
            (rootsOfUnitySheaf.{u, 0} U₀ N) :=
    (e.trans (torsionSectionSheafHom_congr hc _
      (nsmul_kummerDivisorSection j (NeZero.ne N) hN₀ hNU i hj.subset hcov))).symm
  rw [e2]
  exact @IsIsoStalksOver.comp_of_isIso _ _ _ _ _ _ hstd _ hiso

open GrothendieckTopology

attribute [local instance] AlgebraicGeometry.preservesFilteredColimitsOfSize_forget_addCommGrpCat

include hN hi in
/-- **The image of the fundamental class at level `n ∣ N` generates the stalks of
`R¹ j_*(j⁻¹ μ_n)` over `Z` freely over `ℤ/n`**, for a smooth divisor given by local equations. -/
theorem bijective_nsmul_germ_powClass_of_chart {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ U) (hx : Set.range x.base ⊆ Set.range i.base) (m n : ℕ) (hn : m * n = N)
    [NeZero n] (y : (Scheme.pointSmallEtale x).fiber.obj ((opensToEtale U).obj ⊤)) :
    Function.Bijective (fun a : ZMod n => a.val • (Scheme.pointSmallEtale x).toPresheafFiber
      ((opensToEtale U).obj ⊤) y (((smallEtalePushforwardAb j).rightDerived 1).obj
        ((smallEtalePullbackAb j).obj (smallEtaleModuleSheafForgetAb (ZMod N)
          (restrictRootsOfUnityModule U N m n hn)))).obj
        (powClass j 1 N (kummerDivisorPullbackSection j N hN₀ hNU i hj.subset hcov) m n hn)) := by
  have hnN : (n : ℕ) ∣ N := ⟨m, by rw [← hn, mul_comm]⟩
  have hnk : IsUnit (n : k) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hnN) hN
  have hn₀ : IsUnit ((n : ℕ) : Γ(U₀, ⊤)) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hnN) hN₀
  have hnU : IsUnit ((n : ℕ) : Γ(U, ⊤)) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hnN) hNU
  have hσ : IsIsoStalksOver (Set.range i.base) _ :=
    isIsoStalksOver_torsionSectionSheafHom_kummerDivisorSection_of_chart k n hnk i hi j hj hn₀ hnU
      hcov
  have hb := (isIso_stalk_torsionSectionSheafHom_iff x _ _ y).1 (hσ x hx)
  have hpow : powClass j 1 N (kummerDivisorPullbackSection j N hN₀ hNU i hj.subset hcov) m n hn =
      kummerDivisorPullbackSection j n hn₀ hnU i hj.subset hcov :=
    map_kummerDivisorPullbackSection j m n N hn hn₀ hnU hN₀ hNU i hj.subset hcov
  rw [hpow]
  have hfun : (fun a : ZMod n => a.val • (Scheme.pointSmallEtale x).toPresheafFiber
      ((opensToEtale U).obj ⊤) y (((smallEtalePushforwardAb j).rightDerived 1).obj
        ((smallEtalePullbackAb j).obj (smallEtaleModuleSheafForgetAb (ZMod N)
          (restrictRootsOfUnityModule U N m n hn)))).obj
        (kummerDivisorPullbackSection j n hn₀ hnU i hj.subset hcov)) =
      (Scheme.pointSmallEtale x).presheafFiber.map
          (((smallEtalePushforwardAb j).rightDerived 1).map
            (pullbackRootsOfUnityIso j n hnU).inv).hom ∘
        (fun a : ZMod n => a.val • (Scheme.pointSmallEtale x).toPresheafFiber
          ((opensToEtale U).obj ⊤) y (kummerTarget j n).obj
          (kummerDivisorSection j (NeZero.ne n) hn₀ hnU i hj.subset hcov)) := by
    funext a
    rw [Function.comp_apply, map_nsmul, Point.toPresheafFiber_naturality_apply]
    rfl
  rw [hfun]
  exact (ConcreteCategory.bijective_of_isIso ((smallEtaleStalkAb x).map
    (((smallEtalePushforwardAb j).rightDerived 1).map
      (pullbackRootsOfUnityIso j n hnU).inv))).comp hb

include hN hi in
/-- **Stalkwise purity of the class map along a smooth divisor given by local equations**
(SGA 4 XVI 3.7, Stacks, Tag 03VH): for a closed immersion `i : Z ⟶ U` of schemes over a field `k`
which has smooth local equations, `j : U₀ ⟶ U` the open complement, `N` invertible in `k` and `H`
a locally constant sheaf of finite type of `ℤ/N`-modules on `U`, the purity map
`𝓗om(μ_N, H) ⟶ R¹ j_*(j⁻¹ H)`, `α ↦ α_* s`, is invertible on the stalks at the geometric points
over `Z`. -/
theorem isIsoStalksOver_kummerClassMapAb_of_chart (fU : U ⟶ Spec (.of k))
    (H : EtaleModules.{u, 0} (ZMod N) U) (hH : lccModules U N H) :
    IsIsoStalksOver (Set.range i.base) (kummerClassMapAb j N hN₀ hNU i hj.subset hcov H) := by
  intro Ω _ _ x hx
  have : NeZero (N : k) := ⟨hN.ne_zero⟩
  exact isIso_stalk_higherDirectImageClassMap_of_generator j 1 N
    (kummerDivisorPullbackSection j N hN₀ hNU i hj.subset hcov) fU x
    (fun m n hn _ y => bijective_nsmul_germ_powClass_of_chart k N hN i hi j hj hN₀ hNU hcov x hx
      m n hn y) H hH

end Generator

section LAdic

open AlgebraicGeometry.SmallEtale

attribute [local instance] neZero_pow_of_fact_prime

variable (B : BigEtaleSite.{u}) (ℓ : ℕ) [hℓp : Fact ℓ.Prime]
  [hRA : ∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [hWSo : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [hWS : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]

variable {B ℓ} (k : Type u) [Field k] [NeZero (ℓ : k)] {U Z : B.Scheme} [hUn : IsNoetherian U.1]
  [hZn : IsNoetherian Z.1] {U₀ : Scheme.{u}} (fU : U.1 ⟶ Spec (.of k)) (i : Z ⟶ U)
  [IsClosedImmersion (B.inclusion.map i)] (hi : HasSmoothLocalEquations k (B.inclusion.map i))
  (j : U₀ ⟶ U.1) [IsOpenImmersion j]
  (hj : Set.range j.base = (Set.range (B.inclusion.map i).base)ᶜ)
  {G : LAdicSheaf.{u, u + 1} B U ℓ} (hG : G.IsLisse)

attribute [local instance] HasDerivedCategory.standard

/-- The degree-one Kummer class map on the ambient towers. -/
def smoothDivisorClassTowerMap (G : LAdicSheaf.{u, u + 1} B U ℓ) :
    LAdicSheaf.twistNegOneTower fU G ⟶ purityTowerTarget j G :=
  purityTowerMap j G
    (isUnit_natCast_globalSections_of_over (j ≫ fU) (NeZero.ne (ℓ : k)).isUnit)
    (isUnit_natCast_globalSections_of_over fU (NeZero.ne (ℓ : k)).isUnit)
    (B.inclusion.map i) hj.subset hi.exists_isLocalEquation fU

/-- The Kummer class gives an isomorphism after restriction to the smooth divisor. -/
def restrictedPurityTowerClassIso :
    LAdicSheaf.twistNegOneTower fU G ⋙ etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i) ≅
      purityTowerTarget j G ⋙ etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i) := by
  have hℓk : IsUnit (ℓ : k) := (NeZero.ne _).isUnit
  have hℓ : IsUnit ((ℓ : ℕ) : Γ(U.1, ⊤)) := isUnit_natCast_globalSections_of_over fU hℓk
  have hℓ₀ : IsUnit ((ℓ : ℕ) : Γ(U₀, ⊤)) := isUnit_natCast_globalSections_of_over (j ≫ fU) hℓk
  have hcov : ∀ x : U.1, ∃ (V : U.1.Opens) (t : Γ(U.1, V)), x ∈ V ∧
      IsLocalEquation (B.inclusion.map i) V t := hi.exists_isLocalEquation
  have : IsLocallyNoetherian U.1 := hUn.toIsLocallyNoetherian
  have : QuasiCompact j := inferInstance
  let c := purityTowerMap j G hℓ₀ hℓ (B.inclusion.map i) hj.subset hcov fU
  -- the purity maps are invertible after `i⁻¹`
  have hc : ∀ n : ℕᵒᵖ, IsIso ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i)).map
      (c.app n)) := by
    rintro ⟨n⟩
    have hH : lccModules U.1 (ℓ ^ (n + 1)) (LAdicSheaf.etaleLevel B U ℓ G n) :=
      (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_functor_iff B U
        (ZMod (ℓ ^ (n + 1))) (G.level n)).2
        (@LAdicSheaf.isFiniteTypeLocallyConstant_level_of_isLisse B U ℓ hℓp hRA hWSo hWS hUn G hG n)
    have hk : IsUnit (((ℓ ^ (n + 1) : ℕ)) : k) := by rw [Nat.cast_pow]; exact hℓk.pow _
    have d1 := isIsoStalksOver_kummerClassMapAb_of_chart (U := U.1) (Z := Z.1) k (ℓ ^ (n + 1)) hk
      (B.inclusion.map i) hi j hj
    have d2 := d1 (by rw [Nat.cast_pow]; exact hℓ₀.pow _) (by rw [Nat.cast_pow]; exact hℓ.pow _)
      hcov fU
    have h0 : IsIsoStalksOver (Set.range (B.inclusion.map i).base) _ :=
      d2 (LAdicSheaf.etaleLevel B U ℓ G n) hH
    refine isIso_etaleModuleInverseImage_map_of_isIsoStalksOver ℤ_[ℓ] (B.inclusion.map i) _ ?_
    have e1 : (etaleModuleForgetAb.{u, 0} ℤ_[ℓ] U.1).map (c.app (op n)) =
        purityTowerLevelMapAb j G hℓ₀ hℓ (B.inclusion.map i) hj.subset hcov fU n :=
      (congrArg _ (purityTowerMap_app j G hℓ₀ hℓ (B.inclusion.map i) hj.subset hcov fU n)).trans
        (etaleModuleForgetAb_map_purityTowerLevelMap j G hℓ₀ hℓ (B.inclusion.map i) hj.subset hcov
          fU n)
    change IsIsoStalksOver _ ((etaleModuleForgetAb.{u, 0} ℤ_[ℓ] U.1).map (c.app (op n)))
    rw [e1]
    exact @IsIsoStalksOver.comp_of_isIso _ _ _ _ _ _ h0 _ (Iso.isIso_hom
      (((smallEtalePushforwardAb j).rightDerived 1).mapIso ((smallEtalePullbackAb j).mapIso
        ((etaleModuleForgetAb.{u, 0} ℤ_[ℓ] U.1).mapIso ((sheafEquivRestrictScalarsIso B U.1
          U.property (PadicInt.toZModPow (p := ℓ) (n + 1))).app (G.level n)))) ≪≫
        (etaleModuleForgetHigherDirectImageRestrictionIso ℤ_[ℓ] j
          ((LAdicSheaf.padicTower B U ℓ G).obj (op n)) 1).symm))
  have : IsIso (Functor.whiskerRight c (etaleModuleInverseImage.{u, 0} ℤ_[ℓ]
      (B.inclusion.map i))) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ hc
  exact asIso (Functor.whiskerRight c (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i)))

/-- **The ℓ-adic tower form of cohomological purity in degree one along a smooth divisor given by
local equations**, with the twisted tower: for `G` lisse on `U`, the tower `n ↦ R¹ j_*(j⁻¹ Gₙ)`
of sheaves of `ℤ_ℓ`-modules is `i_*` of the tower `n ↦ 𝓗om(μ_{ℓⁿ⁺¹}, (i⁻¹ G)ₙ)`. -/
def purityTowerTargetIso :
    purityTowerTarget j G ≅
      LAdicSheaf.twistNegOneTower (B.inclusion.map i ≫ fU) (LAdicSheaf.inverseImage i G) ⋙
        etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i) := by
  have hℓk : IsUnit (ℓ : k) := (NeZero.ne _).isUnit
  have hℓ : IsUnit ((ℓ : ℕ) : Γ(U.1, ⊤)) := isUnit_natCast_globalSections_of_over fU hℓk
  have : IsLocallyNoetherian U.1 := hUn.toIsLocallyNoetherian
  have : QuasiCompact j := inferInstance
  -- `R¹ j_*(j⁻¹ Gₙ)` is supported on `Z`
  have hu : ∀ n : ℕᵒᵖ, IsIso ((etaleModuleInverseImageAdj.{u, 0} ℤ_[ℓ] (B.inclusion.map i)).unit.app
      ((purityTowerTarget j G).obj n)) := by
    rintro ⟨n⟩
    have hF : ℓ ^ (n + 1) • 𝟙 ((etaleModuleRestriction.{u, 0} ℤ_[ℓ] j).obj
        (towerObj (LAdicSheaf.padicTower B U ℓ G) n)) = 0 := by
      rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul,
        LAdicSheaf.padicTower_annihilated, Functor.map_zero]
    exact isIso_unit_rightDerived_directImage_of_nsmul_id_eq_zero ℤ_[ℓ]
      (pow_pos (Fact.out : ℓ.Prime).pos (n + 1))
      (by rw [Int.cast_natCast, Nat.cast_pow]; exact hℓ.pow _) j (B.inclusion.map i) hj _ hF 1
      Nat.one_pos
  have : IsIso (Functor.whiskerLeft (purityTowerTarget j G)
      (etaleModuleInverseImageAdj.{u, 0} ℤ_[ℓ] (B.inclusion.map i)).unit) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ hu
  exact (Functor.rightUnitor _).symm ≪≫
    asIso (Functor.whiskerLeft (purityTowerTarget j G)
      (etaleModuleInverseImageAdj.{u, 0} ℤ_[ℓ] (B.inclusion.map i)).unit) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (restrictedPurityTowerClassIso k fU i hi j hj hG).symm _ ≪≫
    Functor.isoWhiskerRight (LAdicSheaf.twistNegOneTowerInverseImageIso i fU G) _

end LAdic

end ZhangWeilII

end
