module

public import ZhangWeilII.Gysin.Chart
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurveUnitIso
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.AffineLineConstantUnit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.AffineLineField
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.LowerShriekGysinFamily
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTowerWeights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicFiniteEtaleDirectImageRealizable

/-!
# Cohomological purity along a smooth divisor given by local equations: `(P0)` and `(P2)`

In D. Zhang, *On an elementary proof of Weil II* (§2), the relative purity theorem (SGA 4 XVI 3.7),
`i^! 𝒢 ≃ i^* 𝒢[-2](-1)`, is applied to the closed embedding `i : Y → 𝔸ⁿ` of a smooth hypersurface
and a lisse sheaf `𝒢`. For the inclusion `j` of the complement of `Y` it says that `𝒢 ≃ j_* j^* 𝒢`
(`(P0)`), that `R¹ j_* j^* 𝒢 ≃ i_* i^* 𝒢(-1)` (`(P1)`) and that `R^q j_* j^* 𝒢 = 0` for `q ≥ 2`
(`(P2)`). This file proves `(P0)` and `(P2)`, in the form of the propositions
`Stacks.EtaleCohomology.PurityUnitIso` and `Stacks.EtaleCohomology.PurityHigherDirectImageVanishing`
of the library, and for the levels of a lisse ℓ-adic sheaf read as sheaves of `ℤ_ℓ`-modules.

The library proves `(P0)` and `(P2)` for an étale divisor of a smooth relative curve over a smooth
scheme over a field (`Stacks.EtaleCohomology.Purity.purityUnitIso_of_affineLine`,
`Stacks.EtaleCohomology.Purity.purityHigherDirectImageVanishing_of_affineLine`). Its proofs use the
relative curve only through the charts of
`Stacks.EtaleCohomology.Purity.exists_smooth_affineLine_chart`: every point of the divisor `Z` has
an open neighbourhood `V` in the ambient scheme `U` with a smooth `φ : V ⟶ 𝔸¹_k` whose fibre over
the origin is `Z ∩ V`. Here the same proofs are run with these charts as the hypothesis
`ZhangWeilII.HasSmoothLocalEquations k i`, for a morphism `i : Z ⟶ U` of schemes with `U` over a
field `k` in which `N` is invertible, and `j : U₀ ⟶ U` a quasi-compact open immersion onto the
complement of the image of `i` (quasi-compactness is automatic when `U` is locally noetherian, for
instance locally of finite type over `k`):

* both statements are checked after inverse image along a jointly surjective family of étale maps
  to `U`; over `U₀` they hold for formal reasons;
* around a point of `Z`, on an étale `T ⟶ U` through a chart on which `H` is constant, smooth base
  change along `T ⟶ U` and along the smooth `T ⟶ 𝔸¹_k` reduces them to the unit and the higher
  direct images of constant torsion sheaves along `𝐆_m ⊆ 𝔸¹_k`
  (`Stacks.EtaleCohomology.Purity.affineLineConstantUnitIso`,
  `Stacks.EtaleCohomology.Purity.affineLineTorsionVanishing`).

## Main results

* `ZhangWeilII.purityUnitIso_of_hasSmoothLocalEquations`: `(P0)`, the unit `H ⟶ j_* j⁻¹ H` is an
  isomorphism for `H` locally constant of finite type of `ℤ/N`-modules.
* `ZhangWeilII.purityHigherDirectImageVanishing_of_hasSmoothLocalEquations`: `(P2)`,
  `R^q j_*(j⁻¹ H) = 0` for `q ≥ 2`.
* `ZhangWeilII.isIso_unit_padicTower_of_hasSmoothLocalEquations`,
  `ZhangWeilII.isZero_rightDerived_padicTower_of_hasSmoothLocalEquations`: `(P0)` and `(P2)` for
  the terms of the tower of levels `Stacks.EtaleCohomology.LAdicSheaf.padicTower` of a lisse
  ℓ-adic sheaf, sheaves of `ℤ_ℓ`-modules.
* `ZhangWeilII.isIso_unit_padicTower_of_purityUnitIso`,
  `ZhangWeilII.isZero_rightDerived_padicTower_of_purityHigherDirectImageVanishing`: the transfer
  of `(P0)` and `(P2)` from sheaves of `ℤ/ℓⁿ⁺¹`-modules to the tower of levels.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale AlgebraicGeometry.SmallEtale Opposite
open Stacks.EtaleCohomology Stacks.EtaleCohomology.Purity

universe u

namespace ZhangWeilII

/-- An additive functor sends an object killed by `n` to an object killed by `n`. -/
private theorem nsmul_id_obj_eq_zero {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) [F.Additive] {X : C} {n : ℕ} (h : n • 𝟙 X = 0) :
    n • 𝟙 (F.obj X) = 0 := by
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, h, Functor.map_zero]

/-- A natural number invertible in a field is positive. -/
private theorem pos_of_isUnit_natCast {k : Type*} [Field k] {N : ℕ} (hN : IsUnit (N : k)) :
    0 < N :=
  Nat.pos_of_ne_zero fun h => hN.ne_zero (by rw [h, Nat.cast_zero])

/-- If `ℓ` is invertible in a field `k`, then so is `ℓⁿ⁺¹`. -/
private theorem isUnit_natCast_pow_succ {k : Type*} [Field k] {ℓ : ℕ} (hℓ : IsUnit (ℓ : k))
    (n : ℕ) : IsUnit ((ℓ ^ (n + 1) : ℕ) : k) := by
  rw [Nat.cast_pow]
  exact hℓ.pow _

/-- The restriction along an étale monomorphism `j` of the unit `F ⟶ j_* j⁻¹ F` is invertible,
by the triangle identity. -/
private theorem isIso_etaleRestriction_map_unit {U₀ U : Scheme.{u}} (j : U₀ ⟶ U) [Etale j]
    [Mono j] (F : Sheaf (smallEtaleTopology U) Ab.{u + 1}) :
    IsIso ((etaleRestriction.{u, 0} j).map ((etaleRestrictionAbAdj j).unit.app F)) := by
  have := isIso_smallEtaleRestrictionAdjunctionAb_counit j
  have ht : (etaleRestriction.{u, 0} j).map ((etaleRestrictionAbAdj j).unit.app F) ≫
      (etaleRestrictionAbAdj j).counit.app ((etaleRestriction.{u, 0} j).obj F) = 𝟙 _ :=
    (etaleRestrictionAbAdj j).left_triangle_components F
  have hc : IsIso ((etaleRestrictionAbAdj j).counit.app ((etaleRestriction.{u, 0} j).obj F)) :=
    NatIso.isIso_app_of_isIso _ _
  have h1 : IsIso ((etaleRestriction.{u, 0} j).map ((etaleRestrictionAbAdj j).unit.app F) ≫
      (etaleRestrictionAbAdj j).counit.app ((etaleRestriction.{u, 0} j).obj F)) := by
    rw [ht]
    exact IsIso.id _
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hc h1

variable {k : Type u} [Field k]

/-- **The unit of an open immersion `j` after a smooth `e` over `𝐀¹_k`.** If `j⁻¹ A` is killed by
`N` invertible in `k`, `e⁻¹ A` is constant on a group killed by `N`, and the base change of `j`
along `e` is the base change of `𝐆_m ⊆ 𝐀¹_k` along a smooth `φT`, then `e⁻¹` of the unit
`A ⟶ j_* j⁻¹ A` is invertible given `Stacks.EtaleCohomology.Purity.AffineLineConstantUnitIso k`. -/
private theorem isIso_smallEtalePullbackAb_map_unit_of_affineLine
    (hB : AffineLineConstantUnitIso k) {U U₀ T : Scheme.{u}} (j : U₀ ⟶ U) [QuasiCompact j]
    [QuasiSeparated j] (e : T ⟶ U) [Smooth e] (φT : T ⟶ affineLine k) [Smooth φT]
    (φ₀ : pullback j e ⟶ (punctured k).toScheme)
    (sq : IsPullback (pullback.snd j e) φ₀ φT (punctured k).ι) (N : ℕ) (hN0 : 0 < N)
    (hN : IsUnit (N : k)) (hunit : IsUnit ((N : ℤ) : Γ(U, ⊤)))
    (A : Sheaf (smallEtaleTopology U) Ab.{u + 1}) (hA : N • 𝟙 ((smallEtalePullbackAb j).obj A) = 0)
    (M : Ab.{u + 1}) (hM : N • 𝟙 M = 0)
    (cT : (smallEtalePullbackAb e).obj A ≅
      (constantSheaf (smallEtaleTopology T) Ab.{u + 1}).obj M) :
    IsIso ((smallEtalePullbackAb e).map ((smallEtaleAdjunctionAb j).unit.app A)) := by
  have sqU : IsPullback (pullback.snd j e) (pullback.fst j e) e j :=
    (IsPullback.of_hasPullback j e).flip
  have hβ0 := SmoothBaseChange.isIso_higherBaseChangeMapAb_app_of_smooth e
    (pullback.snd j e) (pullback.fst j e) j sqU ((smallEtalePullbackAb j).obj A)
    (fun t a => ⟨N, hN0, hunit, nsmul_eq_zero_stalk_of_nsmul_id hA t a⟩) 0
  have hβ := (isIso_higherBaseChangeMapAb_zero_app_iff e j (pullback.snd j e)
    (pullback.fst j e) sqU.w _).1 hβ0
  rw [isIso_smallEtalePullbackAb_map_unit_iff e j (pullback.snd j e) (pullback.fst j e) sqU.w
    A hβ]
  exact isIso_app_of_iso_of_isIso _ cT.symm
    (isIso_unit_of_isPullback_affineLine hB φT (pullback.snd j e) φ₀ sq M N hN0 hN hM)

/-- **`(P0)` of purity near a point of the divisor.** In the setting of
`ZhangWeilII.purityUnitIso_of_hasSmoothLocalEquations`, every point of `Z` lies in the image of an
étale `e : T ⟶ U` along which the inverse image of the unit `H ⟶ j_* j⁻¹ H` is invertible. -/
private theorem exists_isIso_inverseImage_unit_of_mem_divisor (k : Type u) [Field k] (N : ℕ)
    (hN : IsUnit (N : k)) (hB : AffineLineConstantUnitIso k) {U Z U₀ : Scheme.{u}}
    (pU : U ⟶ Spec (.of k)) (i : Z ⟶ U) (hi : HasSmoothLocalEquations k i) (j : U₀ ⟶ U)
    [IsOpenImmersion j] [QuasiCompact j]
    (hj : Set.range j.base = (Set.range i.base)ᶜ) (H : EtaleModules.{u, 0} (ZMod N) U)
    (hH : lccModules U N H) (z : Z) :
    ∃ (T : Scheme.{u}) (e : T ⟶ U), i.base z ∈ Set.range e.base ∧
      IsIso ((etaleModuleInverseImage.{u, 0} (ZMod N) e).map
        ((etaleModuleRestrictionDirectImageAdj.{u, 0} (ZMod N) j).unit.app H)) := by
  have hN0 : 0 < N := pos_of_isUnit_natCast hN
  have : IsSeparated j := IsSeparated.isSeparated_of_mono _
  have : QuasiSeparated j := AlgebraicGeometry.IsSeparated.instQuasiSeparated _
  set Ha := (etaleModuleForgetAb.{u, 0} (ZMod N) U).obj H
  obtain ⟨V, hzV, φV₀, ψ, hsm, hpb⟩ := hi z
  let φV : V.toScheme ⟶ affineLine k := φV₀
  have : Smooth φV := hsm
  obtain ⟨T₁, e₁, he₁, E, ⟨t₁, ht₁⟩, -, ⟨c⟩⟩ :=
    exists_etale_inverseImage_constant_of_isFiniteTypeLocallyConstant (ZMod N) H hH (i.base z)
  let T : T₁.Opens := e₁ ⁻¹ᵁ V
  let e : T.toScheme ⟶ U := T.ι ≫ e₁
  have : Etale e := inferInstance
  have : Smooth e := SmoothOfRelativeDimension.smooth 0 e
  let φT : T.toScheme ⟶ affineLine k := (e₁ ∣_ V) ≫ φV
  have : Smooth (e₁ ∣_ V) := by
    have : Etale (e₁ ∣_ V) := MorphismProperty.of_isPullback (P := @Etale)
      (isPullback_morphismRestrict e₁ V).flip inferInstance
    exact SmoothOfRelativeDimension.smooth 0 _
  have : Smooth φT := inferInstance
  have he : e = (e₁ ∣_ V) ≫ V.ι := (morphismRestrict_ι e₁ V).symm
  have ht₁T : t₁ ∈ T := by
    change e₁.base t₁ ∈ V
    rw [ht₁]
    exact hzV
  refine ⟨T.toScheme, e, ⟨⟨t₁, ht₁T⟩, ht₁⟩, isIso_etaleModuleInverseImage_map_unit_of_ab j e H ?_⟩
  obtain ⟨φ₀, sq⟩ := exists_isPullback_punctured_of_mem_range j e φT fun t => by
    have h₃ : e.base t = V.ι.base ((e₁ ∣_ V).base t) := by rw [he, Scheme.Hom.comp_apply]
    rw [h₃]
    exact mem_punctured_iff_mem_range_of_isPullback_origin i j hj V ψ φV hpb _
  have hκ : (smallEtaleAdjunctionAb j).unit.app Ha ≫ (smallEtalePushforwardAb j).map
      ((smallEtalePullbackAbIsoEtaleRestriction j).hom.app Ha) =
      (etaleRestrictionAbAdj j).unit.app Ha :=
    Adjunction.unit_leftAdjointUniq_hom_app _ _ Ha
  suffices hu : IsIso ((smallEtalePullbackAb e).map ((smallEtaleAdjunctionAb j).unit.app Ha)) by
    have key : IsIso ((smallEtalePullbackAb e).map ((smallEtaleAdjunctionAb j).unit.app Ha ≫
        (smallEtalePushforwardAb j).map
          ((smallEtalePullbackAbIsoEtaleRestriction j).hom.app Ha))) := by
      rw [CategoryTheory.Functor.map_comp]
      infer_instance
    exact hκ ▸ key
  have hjH : N • 𝟙 ((smallEtalePullbackAb j).obj Ha) = 0 := by
    exact nsmul_id_obj_eq_zero _ (nsmul_id_etaleModuleForgetUniv_zmod H)
  have hunit : IsUnit ((N : ℤ) : Γ(U, ⊤)) := by
    exact_mod_cast isUnit_natCast_globalSections_of_over (ℓ := N) pU hN
  obtain ⟨cT⟩ := nonempty_smallEtalePullbackAb_forget_iso_constant (ZMod N) H e₁ E c T.ι
  exact isIso_smallEtalePullbackAb_map_unit_of_affineLine hB j e φT φ₀ sq N hN0 hN hunit Ha hjH
    _ (nsmul_id_forget₂_zmod E) cT

/-- **`(P0)` of cohomological purity along a smooth divisor given by local equations.** Let `U`
be a scheme over a field `k`, `i : Z ⟶ U` a morphism with smooth local equations
(`ZhangWeilII.HasSmoothLocalEquations`), `j : U₀ ⟶ U` the open complement of its image, a
quasi-compact open immersion (as is every open immersion when `U` is locally noetherian, for
instance locally of finite type over `k`), and `N` an integer invertible in `k`. Then the unit
`H ⟶ j_* j⁻¹ H` is an isomorphism for every locally constant sheaf `H` of finite type of
`ℤ/N`-modules on `U` (SGA 4 XVI 3.7, in codimension one). -/
theorem purityUnitIso_of_hasSmoothLocalEquations (k : Type u) [Field k] (N : ℕ)
    (hN : IsUnit (N : k)) {U Z U₀ : Scheme.{u}} (pU : U ⟶ Spec (.of k)) (i : Z ⟶ U)
    (hi : HasSmoothLocalEquations k i) (j : U₀ ⟶ U) [IsOpenImmersion j] [QuasiCompact j]
    (hj : Set.range j.base = (Set.range i.base)ᶜ) :
    PurityUnitIso N j := by
  intro H hH
  have hloc : ∀ x : U, ∃ (T : Scheme.{u}) (e : T ⟶ U), x ∈ Set.range e.base ∧
      IsIso ((etaleModuleInverseImage.{u, 0} (ZMod N) e).map
        ((etaleModuleRestrictionDirectImageAdj.{u, 0} (ZMod N) j).unit.app H)) := by
    intro x
    by_cases hx : x ∈ Set.range j.base
    · refine ⟨U₀, j, hx, isIso_etaleModuleInverseImage_map_unit_of_ab j j H ?_⟩
      rw [NatIso.isIso_map_iff (smallEtalePullbackAbIsoEtaleRestriction j)]
      exact isIso_etaleRestriction_map_unit j _
    · obtain ⟨z, rfl⟩ : x ∈ Set.range i.base := by
        by_contra h
        exact hx (hj ▸ h)
      exact exists_isIso_inverseImage_unit_of_mem_divisor k N hN (affineLineConstantUnitIso k)
        pU i hi j hj H hH z
  choose T e he hiso using hloc
  exact isIso_of_isIso_etaleModuleInverseImage_family (ZMod N) e
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨x, he x⟩) _ hiso

/-- **`(P2)` of purity near a point of the divisor.** In the setting of
`ZhangWeilII.purityHigherDirectImageVanishing_of_hasSmoothLocalEquations`, around a point of `Z`
the higher direct images `R^q j_*(j⁻¹ H)`, `q ≥ 2`, vanish after inverse image along an étale
map, given the vanishing along `𝐆_m ⊆ 𝐀¹_k`. -/
private theorem exists_etale_isZero_inverseImage_rightDerived_of_mem_divisor (k : Type u)
    [Field k] (N : ℕ) (hN : IsUnit (N : k)) (hA : AffineLineTorsionVanishing k)
    {U Z U₀ : Scheme.{u}} (i : Z ⟶ U) (hi : HasSmoothLocalEquations k i) (j : U₀ ⟶ U)
    [IsOpenImmersion j] [QuasiCompact j]
    (hj : Set.range j.base = (Set.range i.base)ᶜ) (H : EtaleModules.{u, 0} (ZMod N) U)
    (hH : lccModules U N H) (q : ℕ) (hq : 2 ≤ q)
    (htors : ∀ (t : GeometricPoint U₀) (a : (smallEtaleStalkAb t.hom).obj
        ((etaleModuleForgetAb.{u, 0} (ZMod N) U₀).obj
          ((etaleModuleRestriction.{u, 0} (ZMod N) j).obj H))),
      ∃ n : ℕ, 0 < n ∧ IsUnit ((n : ℤ) : Γ(U, ⊤)) ∧ n • a = 0) (z : Z) :
    ∃ (T : Scheme.{u}) (e : T ⟶ U), i.base z ∈ Set.range e.base ∧
      IsZero ((etaleModuleInverseImage.{u, 0} (ZMod N) e).obj
        (((etaleModuleDirectImage.{u, 0} (ZMod N) j).rightDerived q).obj
          ((etaleModuleRestriction.{u, 0} (ZMod N) j).obj H))) := by
  have hN0 := pos_of_isUnit_natCast hN
  have : IsSeparated j := IsSeparated.isSeparated_of_mono _
  have : QuasiSeparated j := AlgebraicGeometry.IsSeparated.instQuasiSeparated _
  set Fa := (etaleModuleForgetAb.{u, 0} (ZMod N) U₀).obj
    ((etaleModuleRestriction.{u, 0} (ZMod N) j).obj H)
  obtain ⟨V, hzV, φV₀, ψ, hsm, hpb⟩ := hi z
  let φV : V.toScheme ⟶ affineLine k := φV₀
  have : Smooth φV := hsm
  obtain ⟨T₁, e₁, he₁, E, ⟨t₁, ht₁⟩, -, ⟨c⟩⟩ :=
    exists_etale_inverseImage_constant_of_isFiniteTypeLocallyConstant (ZMod N) H hH (i.base z)
  let T : T₁.Opens := e₁ ⁻¹ᵁ V
  let e : T.toScheme ⟶ U := T.ι ≫ e₁
  have : Etale e := inferInstance
  have : Smooth e := SmoothOfRelativeDimension.smooth 0 e
  let φT : T.toScheme ⟶ affineLine k := (e₁ ∣_ V) ≫ φV
  have : Etale (e₁ ∣_ V) := MorphismProperty.of_isPullback (P := @Etale)
    (isPullback_morphismRestrict e₁ V).flip inferInstance
  have : Smooth (e₁ ∣_ V) := SmoothOfRelativeDimension.smooth 0 _
  have : Smooth φT := inferInstance
  have he : e = (e₁ ∣_ V) ≫ V.ι := (morphismRestrict_ι e₁ V).symm
  have ht₁T : e₁.base t₁ ∈ V := ht₁ ▸ hzV
  refine ⟨T.toScheme, e, ⟨⟨t₁, ht₁T⟩, ht₁⟩,
    isZero_etaleModuleInverseImage_rightDerived_of_ab _ j e _ q ?_⟩
  have sqU : IsPullback (pullback.snd j e) (pullback.fst j e) e j :=
    (IsPullback.of_hasPullback j e).flip
  obtain ⟨φ₀, sq⟩ := exists_isPullback_punctured_of_mem_range j e φT fun t => by
    have h₃ : e.base t = V.ι.base ((e₁ ∣_ V).base t) := by rw [he, Scheme.Hom.comp_apply]
    rw [h₃]
    exact mem_punctured_iff_mem_range_of_isPullback_origin i j hj V ψ φV hpb _
  let G := (etaleModuleForgetAb.{u, 0} (ZMod N) (punctured k).toScheme).obj
    ((constantSheaf (smallEtaleTopology (punctured k).toScheme)
      (ModuleCat.{u + 1} (ZMod N))).obj E)
  have hz := isZero_rightDerived_of_isPullback_affineLine hA φT (pullback.snd j e) φ₀ sq G N
    hN0 hN (nsmul_id_etaleModuleForgetUniv_zmod _) q hq
  obtain ⟨eF⟩ := nonempty_smallEtalePullbackAb_restriction_iso_constant (ZMod N) H j e₁ E c
    (pullback.fst j e) (pullback.snd j e ≫ T.ι)
    (by rw [Category.assoc]; exact (pullback.condition (f := j) (g := e)).symm) φ₀
  have := SmoothBaseChange.isIso_higherBaseChangeMapAb_app_of_smooth e (pullback.snd j e)
    (pullback.fst j e) j sqU Fa htors q
  exact (hz.of_iso (((smallEtalePushforwardAb (pullback.snd j e)).rightDerived q).mapIso
    eF)).of_iso (asIso ((higherBaseChangeMapAb e j (pullback.snd j e) (pullback.fst j e)
      sqU.w q).app Fa))

/-- **`(P2)` of cohomological purity along a smooth divisor given by local equations.** Let `U`
be a scheme over a field `k`, `i : Z ⟶ U` a morphism with smooth local equations
(`ZhangWeilII.HasSmoothLocalEquations`), `j : U₀ ⟶ U` the open complement of its image, a
quasi-compact open immersion (as is every open immersion when `U` is locally noetherian, for
instance locally of finite type over `k`), and `N` an integer invertible in `k`. Then
`R^q j_*(j⁻¹ H) = 0` for `q ≥ 2` and every locally constant sheaf `H` of finite type of
`ℤ/N`-modules on `U` (SGA 4 XVI 3.7, in codimension one). -/
theorem purityHigherDirectImageVanishing_of_hasSmoothLocalEquations (k : Type u) [Field k]
    (N : ℕ) (hN : IsUnit (N : k)) {U Z U₀ : Scheme.{u}} (pU : U ⟶ Spec (.of k)) (i : Z ⟶ U)
    (hi : HasSmoothLocalEquations k i) (j : U₀ ⟶ U) [IsOpenImmersion j] [QuasiCompact j]
    (hj : Set.range j.base = (Set.range i.base)ᶜ) :
    PurityHigherDirectImageVanishing N j := by
  intro H hH q hq
  have hN0 := pos_of_isUnit_natCast hN
  set F := (etaleModuleRestriction.{u, 0} (ZMod N) j).obj H
  set Fa := (etaleModuleForgetAb.{u, 0} (ZMod N) U₀).obj F
  have hunit : IsUnit ((N : ℤ) : Γ(U, ⊤)) := by
    exact_mod_cast isUnit_natCast_globalSections_of_over (ℓ := N) pU hN
  have htors : ∀ (t : GeometricPoint U₀) (a : (smallEtaleStalkAb t.hom).obj Fa),
      ∃ n : ℕ, 0 < n ∧ IsUnit ((n : ℤ) : Γ(U, ⊤)) ∧ n • a = 0 := fun t a =>
    ⟨N, hN0, hunit, nsmul_eq_zero_stalk_of_nsmul_id (nsmul_id_etaleModuleForgetUniv_zmod F) t a⟩
  have hloc : ∀ x : U, ∃ (T : Scheme.{u}) (e : T ⟶ U), x ∈ Set.range e.base ∧
      IsZero ((etaleModuleInverseImage.{u, 0} (ZMod N) e).obj
        (((etaleModuleDirectImage.{u, 0} (ZMod N) j).rightDerived q).obj F)) := by
    intro x
    by_cases hx : x ∈ Set.range j.base
    · refine ⟨U₀, j, hx, isZero_etaleModuleInverseImage_rightDerived_of_ab _ j j F q ?_⟩
      exact (isZero_restriction_rightDerived_of_isOpenImmersion j Fa htors q (by omega)).of_iso
        ((smallEtalePullbackAbIsoEtaleRestriction j).app _)
    · obtain ⟨z, rfl⟩ : x ∈ Set.range i.base := by
        by_contra h
        exact hx (hj ▸ h)
      exact exists_etale_isZero_inverseImage_rightDerived_of_mem_divisor k N hN
        (affineLineTorsionVanishing k) i hi j hj H hH q hq htors z
  choose T e he hz using hloc
  exact isZero_of_forall_isZero_etaleModuleInverseImage (ZMod N) e
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨x, he x⟩) _ hz

section LAdic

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
  (U : B.Scheme) [IsNoetherian U.obj]

/-- The levels of a lisse ℓ-adic sheaf, read on Mathlib's small étale site, are locally constant
of finite type. -/
theorem lccModules_etaleLevel_of_isLisse (G : LAdicSheaf.{u, u + 1} B U ℓ) (hG : G.IsLisse)
    (n : ℕ) : lccModules U.obj (ℓ ^ (n + 1)) (LAdicSheaf.etaleLevel B U ℓ G n) :=
  (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_functor_iff B U _ _).2
    (LAdicSheaf.isFiniteTypeLocallyConstant_level_of_isLisse G hG n)

/-- The `n`-th term of the tower of levels of an ℓ-adic sheaf `G`, a sheaf of `ℤ_ℓ`-modules, is
the level `Gₙ`, a sheaf of `ℤ/ℓⁿ⁺¹`-modules, read through restriction of scalars. -/
def padicTowerObjIso (G : LAdicSheaf.{u, u + 1} B U ℓ) (n : ℕ) :
    (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (n + 1)) U.obj).obj
        (LAdicSheaf.etaleLevel B U ℓ G n) ≅
      (LAdicSheaf.padicTower B U ℓ G).obj (op n) :=
  (sheafEquivRestrictScalarsIso B U.obj U.property (PadicInt.toZModPow (p := ℓ) (n + 1))).app
    (G.level n)

variable {U}

/-- **`(P0)` for the levels of a lisse ℓ-adic sheaf**, as sheaves of `ℤ_ℓ`-modules: if the unit
`H ⟶ j_* j⁻¹ H` is an isomorphism for the locally constant sheaves of finite type of
`ℤ/ℓⁿ⁺¹`-modules, then it is one at the `n`-th term of the tower of levels of a lisse `G`. -/
theorem isIso_unit_padicTower_of_purityUnitIso {U₀ : Scheme.{u}} (j : U₀ ⟶ U.obj)
    [IsOpenImmersion j] (G : LAdicSheaf.{u, u + 1} B U ℓ) (hG : G.IsLisse) (n : ℕ)
    (hP0 : PurityUnitIso (ℓ ^ (n + 1)) j) :
    IsIso ((etaleModuleRestrictionDirectImageAdj.{u, 0} ℤ_[ℓ] j).unit.app
      ((LAdicSheaf.padicTower B U ℓ G).obj (op n))) := by
  have h0 := isIso_unit_restrictScalars (PadicInt.toZModPow (p := ℓ) (n + 1)) j _
    (hP0 _ (lccModules_etaleLevel_of_isLisse B ℓ U G hG n))
  have hn := (etaleModuleRestrictionDirectImageAdj.{u, 0} ℤ_[ℓ] j).unit.naturality
    (padicTowerObjIso B ℓ U G n).hom
  have : IsIso ((etaleModuleRestrictionDirectImageAdj.{u, 0} ℤ_[ℓ] j).unit.app
      ((etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (n + 1)) U.obj).obj
        (LAdicSheaf.etaleLevel B U ℓ G n))) := h0
  exact IsIso.of_isIso_fac_left hn

/-- **`(P2)` for the levels of a lisse ℓ-adic sheaf**, as sheaves of `ℤ_ℓ`-modules: if
`R^q j_*(j⁻¹ H) = 0` for `q ≥ 2` and the locally constant sheaves `H` of finite type of
`ℤ/ℓⁿ⁺¹`-modules, then the same holds for the `n`-th term of the tower of levels of a lisse
`G`. -/
theorem isZero_rightDerived_padicTower_of_purityHigherDirectImageVanishing {U₀ : Scheme.{u}}
    (j : U₀ ⟶ U.obj) [IsOpenImmersion j] (G : LAdicSheaf.{u, u + 1} B U ℓ) (hG : G.IsLisse)
    (n : ℕ) (hP2 : PurityHigherDirectImageVanishing (ℓ ^ (n + 1)) j) (q : ℕ) (hq : 2 ≤ q) :
    IsZero (((etaleModuleDirectImage.{u, 0} ℤ_[ℓ] j).rightDerived q).obj
      ((etaleModuleRestriction.{u, 0} ℤ_[ℓ] j).obj
        ((LAdicSheaf.padicTower B U ℓ G).obj (op n)))) :=
  IsZero.of_iso (isZero_rightDerived_directImage_restrictScalars _ j _ q
      (hP2 _ (lccModules_etaleLevel_of_isLisse B ℓ U G hG n) q hq))
    (((etaleModuleDirectImage.{u, 0} ℤ_[ℓ] j).rightDerived q).mapIso
      ((etaleModuleRestriction.{u, 0} ℤ_[ℓ] j).mapIso (padicTowerObjIso B ℓ U G n))).symm

/-- **`(P0)` of cohomological purity for the levels of a lisse ℓ-adic sheaf along a smooth divisor
given by local equations.** Let `U` be a noetherian scheme over a field `k` in which `ℓ` is
invertible, `i : Z ⟶ U` a morphism with smooth local equations
(`ZhangWeilII.HasSmoothLocalEquations`) and `j : U₀ ⟶ U` the open complement of its image. For a
lisse ℓ-adic sheaf `G` on `U`, the unit `Gₙ ⟶ j_* j⁻¹ Gₙ` is an isomorphism at every term of the
tower of levels of `G`, as sheaves of `ℤ_ℓ`-modules. -/
theorem isIso_unit_padicTower_of_hasSmoothLocalEquations (k : Type u) [Field k]
    (hℓ : IsUnit (ℓ : k)) {Z U₀ : Scheme.{u}} (pU : U.obj ⟶ Spec (.of k)) (i : Z ⟶ U.obj)
    (hi : HasSmoothLocalEquations k i) (j : U₀ ⟶ U.obj) [IsOpenImmersion j]
    (hj : Set.range j.base = (Set.range i.base)ᶜ) (G : LAdicSheaf.{u, u + 1} B U ℓ)
    (hG : G.IsLisse) (a : ℕᵒᵖ) :
    IsIso ((etaleModuleRestrictionDirectImageAdj.{u, 0} ℤ_[ℓ] j).unit.app
      ((LAdicSheaf.padicTower B U ℓ G).obj a)) := by
  obtain ⟨n⟩ := a
  have : IsLocallyNoetherian U.obj := (inferInstance : IsNoetherian U.obj).toIsLocallyNoetherian
  exact isIso_unit_padicTower_of_purityUnitIso B ℓ j G hG n
    (purityUnitIso_of_hasSmoothLocalEquations k _ (isUnit_natCast_pow_succ hℓ n) pU i hi j hj)

/-- **`(P2)` of cohomological purity for the levels of a lisse ℓ-adic sheaf along a smooth divisor
given by local equations.** Let `U` be a noetherian scheme over a field `k` in which `ℓ` is
invertible, `i : Z ⟶ U` a morphism with smooth local equations
(`ZhangWeilII.HasSmoothLocalEquations`) and `j : U₀ ⟶ U` the open complement of its image. For a
lisse ℓ-adic sheaf `G` on `U`, `R^q j_*(j⁻¹ Gₙ) = 0` for `q ≥ 2` at every term of the tower of
levels of `G`, as sheaves of `ℤ_ℓ`-modules. -/
theorem isZero_rightDerived_padicTower_of_hasSmoothLocalEquations (k : Type u) [Field k]
    (hℓ : IsUnit (ℓ : k)) {Z U₀ : Scheme.{u}} (pU : U.obj ⟶ Spec (.of k)) (i : Z ⟶ U.obj)
    (hi : HasSmoothLocalEquations k i) (j : U₀ ⟶ U.obj) [IsOpenImmersion j]
    (hj : Set.range j.base = (Set.range i.base)ᶜ) (G : LAdicSheaf.{u, u + 1} B U ℓ)
    (hG : G.IsLisse) (a : ℕᵒᵖ) (q : ℕ) (hq : 2 ≤ q) :
    IsZero (((etaleModuleDirectImage.{u, 0} ℤ_[ℓ] j).rightDerived q).obj
      ((etaleModuleRestriction.{u, 0} ℤ_[ℓ] j).obj ((LAdicSheaf.padicTower B U ℓ G).obj a))) := by
  obtain ⟨n⟩ := a
  have : IsLocallyNoetherian U.obj := (inferInstance : IsNoetherian U.obj).toIsLocallyNoetherian
  exact isZero_rightDerived_padicTower_of_purityHigherDirectImageVanishing B ℓ j G hG n
    (purityHigherDirectImageVanishing_of_hasSmoothLocalEquations k _
      (isUnit_natCast_pow_succ hℓ n) pU i hi j hj) q hq

end LAdic

end ZhangWeilII
