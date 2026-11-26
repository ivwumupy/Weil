module

public import ZhangWeilII.Gysin.ChartPurityUnit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.PurityComplexBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurveFirstBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.Unconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.BaseChangeAllDegrees
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.CitedInputs
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.IntegralDirectImagePasting

/-!
# Base change for `R j_* j⁻¹ H` at a smooth equation

In D. Zhang, *On an elementary proof of Weil II*, Deligne's weak Lefschetz theorem (Theorem 2.4)
is used in the situation of Construction 2.5: for a lisse sheaf `𝒢` on `𝔸ⁿ` and a general
hyperplane section `Y = {P = 0}` with open complement `j`, the groups `H^e_c(𝔸ⁿ; R j_* j⁻¹ 𝒢)`
vanish for `e > n`. The project proves this on the universal family of hyperplane sections
`𝒳 = 𝔸ⁿ × S`, on which the universal equation `τ : 𝒳 ⟶ 𝔸¹` is smooth, with the complex
`R J_* J⁻¹ 𝒢_S` for the complement `J` of `{τ = 0}`, and then specialises to the fibre over a
point `s` of the parameter space `S`. For the specialisation one needs that the formation of
`R J_* J⁻¹ 𝒢_S` commutes with the restriction to the fibre `𝔸ⁿ ⟶ 𝒳`, on which `τ` restricts to
the equation `P_s` of the hyperplane section, smooth in a neighbourhood of `Y_s` when `Y_s` is
smooth. This file proves that statement in the following generality.

Let `k` be a field, `N` an integer invertible in `k`, `Φ : U ⟶ 𝔸¹_k` a smooth morphism and
`j : U₀ ⟶ U` the open immersion of `{Φ ≠ 0}`. Let `u' : U' ⟶ U` be *any* morphism such that
`u' ≫ Φ` is smooth on an open `V' ⊆ U'` containing its zero locus, and `j' : U₀' ⟶ U'` the base
change of `j`. Then for every locally constant sheaf `H` of finite type of `ℤ/N`-modules on `U`
the base change map `u'⁻¹ R j_*(j⁻¹ H) ⟶ R j'_*(u₀⁻¹ j⁻¹ H)` is an isomorphism.

The proof is on the underlying abelian sheaves, one degree at a time, and étale locally on `U'`
(`Stacks.EtaleCohomology.isIso_of_forall_exists_isIso_smallEtalePullbackAb`):

* over `U₀'` the base change map is invertible for formal reasons: `j⁻¹ R^q j_*` and
  `j'⁻¹ R^q j'_*` are the degree-`q` direct images of identities;
* around a point of `V'`, take an étale `e : T ⟶ U` on which `H` is constant, and its base
  change `T' ⟶ V' ⊆ U'`. The base change maps along the étale `T ⟶ U` and `T' ⟶ U'` are
  invertible, so by the cube lemma
  (`Stacks.EtaleCohomology.isIso_map_higherBaseChangeMapAb_app_of_cube`) it suffices to treat the
  square over `ũ : T' ⟶ T`. There the coefficients are the inverse image of a constant sheaf on
  `𝐆_m` along the chart `φ = e ≫ Φ`, and both `φ` and `ũ ≫ φ` are smooth: smooth base change
  (Stacks 0EYU) for `𝐆_m ⊆ 𝔸¹_k` along `φ` and along `ũ ≫ φ`, and cancellation in the pasting
  law of base change maps, give the claim.

No purity statement and no relative-curve structure is used: in contrast with
`Stacks.EtaleCohomology.Purity.purityFirstBaseChangeIso_of_relativeCurve`, the two charts have
literally the same coordinate, so the Kummer computation is not needed.

## Main results

* `ZhangWeilII.isIso_higherBaseChangeMapAb_app_of_chart_comp`: the base change map over a chart
  with a pulled back coordinate.
* `ZhangWeilII.isIso_smallEtalePullbackAb_map_higherBaseChangeMapAb_app_of_chart_cube`: the cube
  over an étale chart.
* `ZhangWeilII.isIso_higherBaseChangeMapAb_app_restriction_of_smooth_equation`: the statement
  for the underlying abelian sheaves, in every degree.
* `ZhangWeilII.isIso_etaleModuleDerivedBaseChange_app_single_restriction_of_smooth_equation`:
  the base change map `u'⁻¹ R j_*(j⁻¹ H) ⟶ R j'_*(u₀⁻¹ j⁻¹ H)` in `D⁺` is an isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.EtaleCohomology.Purity

attribute [local instance] HasDerivedCategory.standard

universe u

namespace ZhangWeilII

/-- The base change map of a square whose direct-image legs are identities is invertible in
every degree. -/
theorem isIso_higherBaseChangeMapAb_app_of_id_id {X' S : Scheme.{u}} (f : X' ⟶ S)
    (w : 𝟙 X' ≫ f = f ≫ 𝟙 S) (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology S) Ab.{u + 1}) :
    IsIso ((higherBaseChangeMapAb f (𝟙 S) (𝟙 X') f w q).app G) := by
  have sq : IsPullback (𝟙 X') f f (𝟙 S) := IsPullback.of_horiz_isIso ⟨w⟩
  have := isIso_smallEtaleDerivedBaseChangeAb_of_isIntegralHom f (𝟙 S) (𝟙 X') f sq
  rw [isIso_higherBaseChangeMapAb_app_iff]
  infer_instance

/-- **Over the open subscheme the base change map is invertible.** For open immersions `j`,
`j'` and a commutative square `j' ≫ u' = u₀ ≫ j`, the inverse image along `j'` of the base change
map `u'⁻¹ R^q j_* ⟶ R^q j'_* u₀⁻¹` is invertible: both `j⁻¹ R^q j_*` and `j'⁻¹ R^q j'_*` are the
degree-`q` direct image of an identity. -/
theorem isIso_smallEtalePullbackAb_map_higherBaseChangeMapAb_app_self {U U₀ U' U₀' : Scheme.{u}}
    (j : U₀ ⟶ U) [IsOpenImmersion j] (u' : U' ⟶ U) (j' : U₀' ⟶ U') [IsOpenImmersion j']
    (u₀ : U₀' ⟶ U₀) (w : j' ≫ u' = u₀ ≫ j) (q : ℕ)
    (F : Sheaf (Scheme.smallEtaleTopology U₀) Ab.{u + 1}) :
    IsIso ((smallEtalePullbackAb j').map ((higherBaseChangeMapAb u' j j' u₀ w q).app F)) := by
  have hB := isIso_higherBaseChangeMapAb_app_of_isOpenImmersion
    (IsKernelPair.id_of_mono j : IsPullback (𝟙 U₀) (𝟙 U₀) j j) q F
  have hA := isIso_higherBaseChangeMapAb_app_of_isOpenImmersion
    (IsKernelPair.id_of_mono j' : IsPullback (𝟙 U₀') (𝟙 U₀') j' j') q
    ((smallEtalePullbackAb u₀).obj F)
  have hC := isIso_higherBaseChangeMapAb_app_of_id_id u₀ (by simp) q
    ((smallEtalePullbackAb (𝟙 U₀)).obj F)
  exact isIso_map_higherBaseChangeMapAb_app_of_cube j j' (𝟙 U₀) (𝟙 U₀') u' u₀ w j (𝟙 U₀) rfl j'
    (𝟙 U₀') rfl u₀ u₀ (by simp) w (by simp) q F hB hA hC

/-- **Base change over a chart with a pulled back coordinate.** Let `φ : S ⟶ 𝔸¹_k` be smooth,
`g : T ⟶ S` the inverse image of `𝐆_m`, and `ũ : X' ⟶ S` a morphism with `ũ ≫ φ` smooth, with
`h : Y ⟶ X'` the inverse image of `𝐆_m`. On sheaves pulled back from `𝐆_m`, torsion of orders
invertible on `𝔸¹_k`, the base change map `ũ⁻¹ R^q g_* ⟶ R^q h_* e⁻¹` is invertible in every
degree: smooth base change along `φ` and along `ũ ≫ φ`, and cancellation in the pasting law. -/
theorem isIso_higherBaseChangeMapAb_app_of_chart_comp {k : Type u} [Field k]
    {S T X' Y : Scheme.{u}} (ũ : X' ⟶ S) (g : T ⟶ S) (h : Y ⟶ X') (e : Y ⟶ T)
    (w : h ≫ ũ = e ≫ g) (φ : S ⟶ affineLine k) [Smooth φ] (φ₀ : T ⟶ (punctured k).toScheme)
    (sqS : IsPullback g φ₀ φ (punctured k).ι) [Smooth (ũ ≫ φ)]
    (sqX : IsPullback h (e ≫ φ₀) (ũ ≫ φ) (punctured k).ι)
    (F : Sheaf (Scheme.smallEtaleTopology (punctured k).toScheme) Ab.{u + 1})
    (hF : ∀ (t : GeometricPoint (punctured k).toScheme) (a : (smallEtaleStalkAb t.hom).obj F),
      ∃ n : ℕ, 0 < n ∧ IsUnit ((n : ℤ) : Γ(affineLine k, ⊤)) ∧ n • a = 0) (q : ℕ) :
    IsIso ((higherBaseChangeMapAb ũ g h e w q).app ((smallEtalePullbackAb φ₀).obj F)) := by
  have : IsSeparated (punctured k).ι := IsSeparated.isSeparated_of_mono _
  have : QuasiSeparated (punctured k).ι := AlgebraicGeometry.IsSeparated.instQuasiSeparated _
  have h1 := SmoothBaseChange.isIso_higherBaseChangeMapAb_app_of_smooth φ g φ₀ (punctured k).ι
    sqS F hF q
  have h2 := SmoothBaseChange.isIso_higherBaseChangeMapAb_app_of_smooth (ũ ≫ φ) h (e ≫ φ₀)
    (punctured k).ι sqX F hF q
  exact isIso_higherBaseChangeMapAb_app_of_paste_left (punctured k).ι g h φ ũ φ₀ e sqS.w w q F
    h2 inferInstance

/-- The stalks of the underlying abelian sheaf of a sheaf of `ℤ/N`-modules are killed by `N`,
which is positive and invertible on `𝔸¹_k` when `N` is invertible in `k`. -/
private theorem exists_isUnit_affineLine_nsmul_eq_zero_stalk {k : Type u} [Field k] {N : ℕ}
    (hN : IsUnit (N : k)) {X : Scheme.{u}} (M : EtaleModules.{u, 0} (ZMod N) X)
    (t : GeometricPoint X)
    (a : (smallEtaleStalkAb t.hom).obj ((etaleModuleForgetAb.{u, 0} (ZMod N) X).obj M)) :
    ∃ n : ℕ, 0 < n ∧ IsUnit ((n : ℤ) : Γ(affineLine k, ⊤)) ∧ n • a = 0 := by
  refine ⟨N, Nat.pos_of_ne_zero (by rintro rfl; simp at hN), ?_,
    nsmul_eq_zero_stalk_of_nsmul_id (nsmul_id_etaleModuleForgetUniv_zmod M) t a⟩
  exact_mod_cast isUnit_natCast_globalSections_of_over (ℓ := N) (affineLine k ↘ Spec (.of k)) hN

/-- **The cube over an étale chart.** Consider a cartesian square of `j`, `j'` over
`u' : U' ⟶ U`, étale maps `e : T ⟶ U` and `e' : T' ⟶ U'` with a map `ũ : T' ⟶ T` over `u'`, and
a smooth chart `φ : T ⟶ 𝔸¹_k` cutting out `T₀ = T ×_U U₀` as the inverse image of `𝐆_m`, with
`ũ ≫ φ` smooth. If the inverse image of `F` to `T₀` is pulled back from a sheaf on `𝐆_m` with
torsion of orders invertible on `𝔸¹_k`, then the inverse image along `e'` of the degree-`q` base
change map of `F` is invertible. -/
theorem isIso_smallEtalePullbackAb_map_higherBaseChangeMapAb_app_of_chart_cube {k : Type u}
    [Field k] {U U₀ U' U₀' T T₀ T' T₀' : Scheme.{u}} (j : U₀ ⟶ U) (j' : U₀' ⟶ U') (u' : U' ⟶ U)
    (u₀ : U₀' ⟶ U₀) (sq : IsPullback u₀ j' j u') (e : T ⟶ U) [Etale e] (jt : T₀ ⟶ T)
    (e₀ : T₀ ⟶ U₀) (sqB : IsPullback jt e₀ e j) (e' : T' ⟶ U') [Etale e'] (jt' : T₀' ⟶ T')
    (e₀' : T₀' ⟶ U₀') (sqA : IsPullback jt' e₀' e' j') (ut : T' ⟶ T) (hu : e' ≫ u' = ut ≫ e)
    (φ : T ⟶ affineLine k) [Smooth φ] [Smooth (ut ≫ φ)] (φ₀ : T₀ ⟶ (punctured k).toScheme)
    (sqS : IsPullback jt φ₀ φ (punctured k).ι) (q : ℕ)
    (F : Sheaf (Scheme.smallEtaleTopology U₀) Ab.{u + 1})
    (G : Sheaf (Scheme.smallEtaleTopology (punctured k).toScheme) Ab.{u + 1})
    (hG : ∀ (t : GeometricPoint (punctured k).toScheme) (a : (smallEtaleStalkAb t.hom).obj G),
      ∃ n : ℕ, 0 < n ∧ IsUnit ((n : ℤ) : Γ(affineLine k, ⊤)) ∧ n • a = 0)
    (eF : (smallEtalePullbackAb e₀).obj F ≅ (smallEtalePullbackAb φ₀).obj G) :
    IsIso ((smallEtalePullbackAb e').map
      ((higherBaseChangeMapAb u' j j' u₀ sq.w.symm q).app F)) := by
  have hlift : (e₀' ≫ u₀) ≫ j = (jt' ≫ ut) ≫ e := by
    rw [Category.assoc, sq.w, ← Category.assoc, ← sqA.w, Category.assoc, hu, Category.assoc]
  obtain ⟨ut₀, wut, hv⟩ : ∃ ut₀ : T₀' ⟶ T₀, jt' ≫ ut = ut₀ ≫ jt ∧ e₀' ≫ u₀ = ut₀ ≫ e₀ :=
    ⟨sqB.lift (jt' ≫ ut) (e₀' ≫ u₀) hlift.symm, (sqB.lift_fst _ _ _).symm,
      (sqB.lift_snd _ _ _).symm⟩
  -- the squares over `e` and `e'`: étale base change
  have hB := SmoothBaseChange.isIso_higherBaseChangeMapAb_of_etale
    SmoothBaseChange.etaleLocalHigherBaseChange e jt e₀ j sqB F q
  have hA := SmoothBaseChange.isIso_higherBaseChangeMapAb_of_etale
    SmoothBaseChange.etaleLocalHigherBaseChange e' jt' e₀' j' sqA
    ((smallEtalePullbackAb u₀).obj F) q
  -- the square over `ũ`: the chart
  have sqT : IsPullback jt' ut₀ ut jt := by
    refine IsPullback.of_bot ?_ wut sqB
    rw [← hu, ← hv]
    exact sqA.paste_vert sq.flip
  have sqX : IsPullback jt' (ut₀ ≫ φ₀) (ut ≫ φ) (punctured k).ι := sqT.paste_vert sqS
  have hC : IsIso ((higherBaseChangeMapAb ut jt jt' ut₀ wut q).app
      ((smallEtalePullbackAb e₀).obj F)) :=
    isIso_app_of_iso_of_isIso (higherBaseChangeMapAb ut jt jt' ut₀ wut q) eF.symm
      (isIso_higherBaseChangeMapAb_app_of_chart_comp ut jt jt' ut₀ wut φ φ₀ sqS sqX G hG q)
  exact isIso_map_higherBaseChangeMapAb_app_of_cube j j' jt jt' u' u₀ sq.w.symm e e₀ sqB.w e'
    e₀' sqA.w ut ut₀ wut hu hv q F hB hA hC

/-- **The base change map near a point where the pulled back equation is smooth.** In the
setting of `isIso_etaleModuleDerivedBaseChange_app_single_restriction_of_smooth_equation`, every
point of the open `V'` on which `u' ≫ Φ` is smooth has an étale neighbourhood along which the
inverse image of the degree-`q` base change map of `j⁻¹ H` is invertible. -/
private theorem exists_isIso_smallEtalePullbackAb_map_higherBaseChangeMapAb_app_of_smooth_equation
    (k : Type u) [Field k] (N : ℕ) (hN : IsUnit (N : k)) {U U₀ U' U₀' : Scheme.{u}}
    (Φ : U ⟶ affineLine k) [Smooth Φ] (j : U₀ ⟶ U) [IsOpenImmersion j]
    (hj : ∀ x, x ∈ Set.range j.base ↔ Φ.base x ∈ (punctured k : Set (affineLine k)))
    (u' : U' ⟶ U) (j' : U₀' ⟶ U') [IsOpenImmersion j'] (u₀ : U₀' ⟶ U₀)
    (sq : IsPullback u₀ j' j u') (V' : U'.Opens) (hΦ' : Smooth (V'.ι ≫ u' ≫ Φ))
    (H : EtaleModules.{u, 0} (ZMod N) U) (hH : lccModules U N H) (q : ℕ) (p : U')
    (hp : p ∈ V') :
    ∃ (W : Scheme.{u}) (e' : W ⟶ U'), p ∈ Set.range e'.base ∧
      IsIso ((smallEtalePullbackAb e').map ((higherBaseChangeMapAb u' j j' u₀ sq.w.symm q).app
        ((etaleModuleForgetAb.{u, 0} (ZMod N) U₀).obj
          ((etaleModuleRestriction.{u, 0} (ZMod N) j).obj H)))) := by
  -- an étale neighbourhood of `u' p` on which `H` is constant
  obtain ⟨T, e, he, E, ⟨t, ht⟩, -, ⟨c⟩⟩ :=
    exists_etale_inverseImage_constant_of_isFiniteTypeLocallyConstant (ZMod N) H hH (u'.base p)
  have sqB : IsPullback (pullback.snd j e) (pullback.fst j e) e j :=
    (IsPullback.of_hasPullback j e).flip
  -- its base change to `V'`
  let v : V'.toScheme ⟶ U := V'.ι ≫ u'
  let e' : pullback e v ⟶ U' := pullback.snd e v ≫ V'.ι
  have hu : e' ≫ u' = pullback.fst e v ≫ e := by
    rw [Category.assoc]
    exact pullback.condition.symm
  have : Etale (pullback.snd e v) := MorphismProperty.of_isPullback (P := @Etale)
    (IsPullback.of_hasPullback e v) inferInstance
  have : Etale e' := inferInstanceAs (Etale (pullback.snd e v ≫ V'.ι))
  have sqA : IsPullback (pullback.snd j' e') (pullback.fst j' e') e' j' :=
    (IsPullback.of_hasPullback j' e').flip
  -- the chart `φ = e ≫ Φ` on `T`, whose pullback to `T'` is smooth
  let φ : T ⟶ affineLine k := e ≫ Φ
  have : Smooth e := SmoothOfRelativeDimension.smooth 0 e
  have : Smooth φ := inferInstanceAs (Smooth (e ≫ Φ))
  have hφ' : pullback.fst e v ≫ φ = pullback.snd e v ≫ V'.ι ≫ u' ≫ Φ := by
    change pullback.fst e v ≫ e ≫ Φ = _
    rw [← Category.assoc, pullback.condition, Category.assoc, Category.assoc]
  have : Smooth (pullback.fst e v ≫ φ) := by
    rw [hφ']
    have : Smooth (pullback.snd e v) := SmoothOfRelativeDimension.smooth 0 _
    infer_instance
  obtain ⟨φ₀, sqS⟩ := exists_isPullback_punctured_of_mem_range j e φ fun x => by
    rw [hj]
    rfl
  -- the coefficients on `T₀` are pulled back from the constant sheaf on `𝐆_m`
  obtain ⟨eF⟩ := nonempty_smallEtalePullbackAb_restriction_iso_constant (ZMod N) H j e E c
    (pullback.fst j e) (pullback.snd j e) sqB.w φ₀
  -- the point of `T'` over `p`
  obtain ⟨x', -, hx'⟩ := Scheme.Pullback.exists_preimage_pullback (f := e) (g := v) t
    (⟨p, hp⟩ : V') ht
  refine ⟨pullback e v, e', ⟨x', ?_⟩, ?_⟩
  · change V'.ι.base ((pullback.snd e v).base x') = p
    rw [hx']
    rfl
  · exact isIso_smallEtalePullbackAb_map_higherBaseChangeMapAb_app_of_chart_cube j j' u' u₀ sq e
      (pullback.snd j e) (pullback.fst j e) sqB e' (pullback.snd j' e') (pullback.fst j' e') sqA
      (pullback.fst e v) hu φ φ₀ sqS q _ _
      (exists_isUnit_affineLine_nsmul_eq_zero_stalk hN _) eF

/-- **The base change maps of `j⁻¹ H` at a smooth equation, on abelian sheaves.** In the
setting of `isIso_etaleModuleDerivedBaseChange_app_single_restriction_of_smooth_equation`, the
base change map `u'⁻¹ R^q j_*(j⁻¹ H) ⟶ R^q j'_*(u₀⁻¹ j⁻¹ H)` of the underlying abelian sheaves
is invertible in every degree `q`. -/
theorem isIso_higherBaseChangeMapAb_app_restriction_of_smooth_equation
    (k : Type u) [Field k] (N : ℕ) (hN : IsUnit (N : k)) {U U₀ U' U₀' : Scheme.{u}}
    (Φ : U ⟶ affineLine k) [Smooth Φ] (j : U₀ ⟶ U) [IsOpenImmersion j]
    (hj : ∀ x, x ∈ Set.range j.base ↔ Φ.base x ∈ (punctured k : Set (affineLine k)))
    (u' : U' ⟶ U) (j' : U₀' ⟶ U') [IsOpenImmersion j'] (u₀ : U₀' ⟶ U₀)
    (sq : IsPullback u₀ j' j u') (V' : U'.Opens) (hV' : (Set.range j'.base)ᶜ ⊆ (V' : Set U'))
    (hΦ' : Smooth (V'.ι ≫ u' ≫ Φ)) (H : EtaleModules.{u, 0} (ZMod N) U) (hH : lccModules U N H)
    (q : ℕ) :
    IsIso ((higherBaseChangeMapAb u' j j' u₀ sq.w.symm q).app
      ((etaleModuleForgetAb.{u, 0} (ZMod N) U₀).obj
        ((etaleModuleRestriction.{u, 0} (ZMod N) j).obj H))) := by
  apply isIso_of_forall_exists_isIso_smallEtalePullbackAb
  intro p
  by_cases hp : p ∈ Set.range j'.base
  · exact ⟨U₀', j', hp,
      isIso_smallEtalePullbackAb_map_higherBaseChangeMapAb_app_self j u' j' u₀ sq.w.symm q _⟩
  · exact exists_isIso_smallEtalePullbackAb_map_higherBaseChangeMapAb_app_of_smooth_equation k N
      hN Φ j hj u' j' u₀ sq V' hΦ' H hH q p (hV' hp)

/-- **(A) Base change for `R j_* j⁻¹ H` at a smooth equation.** Let `Φ : U ⟶ 𝔸¹_k` be smooth,
`j : U₀ ⟶ U` the inclusion of `{Φ ≠ 0}`, and `u' : U' ⟶ U` an arbitrary morphism such that
`u' ≫ Φ` is smooth on an open `V'` containing its zero locus (the complement of the base change
`j'` of `j`). For `N` invertible in `k` and `H` a locally constant sheaf of finite type of
`ℤ/N`-modules on `U`, the base change map `u'⁻¹ R j_*(j⁻¹ H) ⟶ R j'_*(u₀⁻¹ j⁻¹ H)` is an
isomorphism in `D⁺(U', ℤ/N)`: it is so on the underlying abelian sheaves in every degree
(`ZhangWeilII.isIso_higherBaseChangeMapAb_app_restriction_of_smooth_equation`). The hypotheses
`NeZero N` and the quasi-compactness of `j` and `j'` are not used. -/
theorem isIso_etaleModuleDerivedBaseChange_app_single_restriction_of_smooth_equation
    (k : Type u) [Field k] (N : ℕ) [NeZero N] (hN : IsUnit (N : k)) {U U₀ U' U₀' : Scheme.{u}}
    (Φ : U ⟶ Purity.affineLine k) [Smooth Φ] (j : U₀ ⟶ U) [IsOpenImmersion j] [QuasiCompact j]
    (hj : ∀ x, x ∈ Set.range j.base ↔ Φ.base x ∈ (Purity.punctured k : Set (Purity.affineLine k)))
    (u' : U' ⟶ U) (j' : U₀' ⟶ U') [IsOpenImmersion j'] [QuasiCompact j'] (u₀ : U₀' ⟶ U₀)
    (sq : IsPullback u₀ j' j u') (V' : U'.Opens) (hV' : (Set.range j'.base)ᶜ ⊆ (V' : Set U'))
    (hΦ' : Smooth (V'.ι ≫ u' ≫ Φ)) (H : EtaleModules.{u, 0} (ZMod N) U) (hH : lccModules U N H) :
    IsIso ((etaleModuleDerivedBaseChange (ZMod N) j j' u' u₀ sq.w.symm).app
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleRestriction.{u, 0} (ZMod N) j).obj H))) :=
  isIso_etaleModuleDerivedBaseChange_app_single_of_isIso_smallEtaleDerivedBaseChangeAb
    (ZMod N) j sq _
    (isIso_smallEtaleDerivedBaseChangeAb_app_single_of_forall u' j j' u₀ sq.w.symm _ fun q =>
      isIso_higherBaseChangeMapAb_app_restriction_of_smooth_equation k N hN Φ j hj u' j' u₀ sq
        V' hV' hΦ' H hH q)

end ZhangWeilII
