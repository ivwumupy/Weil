module

public import ZhangWeilII.Gysin.ChartPurityUnit
public import ZhangWeilII.Gysin.ChartPurityClass
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.PurityComplexBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI

/-!
# Constructibility of `R^q j_* j⁻¹ H` for the complement of a smooth divisor

In D. Zhang, *On an elementary proof of Weil II*, Deligne's weak Lefschetz theorem (Theorem 2.4)
is proved in the situation of Construction 2.5 by a dévissage on a family `𝒳` with a smooth
function `τ : 𝒳 ⟶ 𝔸¹`. One step needs the higher direct images `R^q j_* j⁻¹ H` of a locally
constant sheaf `H` of finite type along the inclusion `j` of the complement of the smooth divisor
`{τ = 0}` to be constructible, in order to apply the finiteness theorem for `Rf_!` to the complex
`Rj_* j⁻¹ H`. The library has no finiteness theorem for `Rj_*`; here it follows from cohomological
purity (SGA 4 XVI 3.7), which computes these sheaves.

Let `U` be a scheme over a field `k`, `i : Z ⟶ U` a closed immersion with smooth local equations
(`ZhangWeilII.HasSmoothLocalEquations k i`), `j : U₀ ⟶ U` the open complement, `N` invertible in
`k` and `H` a locally constant sheaf of finite type of `ℤ/N`-modules on `U`. Then

* `R⁰ j_* j⁻¹ H = j_* j⁻¹ H ≅ H` (`ZhangWeilII.purityUnitIso_of_hasSmoothLocalEquations`);
* `R¹ j_* j⁻¹ H ≅ i_* i⁻¹ 𝓗om(μ_N, H)`: the sheaf `R¹ j_* j⁻¹ H` is supported on `Z`, and the
  purity map `𝓗om(μ_N, H) ⟶ R¹ j_* j⁻¹ H`, `α ↦ α_* s` for `s` the fundamental class of `Z`
  (`Stacks.EtaleCohomology.Purity.kummerClassMap`), is invertible on the stalks over `Z`
  (`ZhangWeilII.isIsoStalksOver_kummerClassMapAb_of_chart`);
* `R^q j_* j⁻¹ H = 0` for `q ≥ 2`
  (`ZhangWeilII.purityHigherDirectImageVanishing_of_hasSmoothLocalEquations`).

The Tate twist `𝓗om(μ_N, H)` is locally constant of finite type, and the direct image along a
closed immersion into a Noetherian scheme preserves constructible sheaves.

## Main results

* `ZhangWeilII.nonempty_rightDerived_one_directImage_restriction_iso`: cohomological purity in
  degree one for sheaves of `ℤ/N`-modules, `R¹ j_* j⁻¹ H ≅ i_* i⁻¹ 𝓗om(μ_N, H)`.
* `ZhangWeilII.isConstructibleEtaleModule_rightDerived_directImage_restriction`: `R^q j_* j⁻¹ H`
  is constructible for every `q`, for `U` Noetherian.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.EtaleCohomology.Purity

attribute [local instance] HasDerivedCategory.standard

universe u

namespace ZhangWeilII

/-- A locally constant sheaf of finite type of `ℤ/N`-modules is constructible (Stacks, Tag 03RW):
its transport to the small étale site of Tag 021B is locally constant of finite type. This is
`Stacks.EtaleCohomology.isConstructibleEtaleModule_of_isFiniteTypeLocallyConstant` of the library,
proved again here to keep the imports of this file light. -/
private theorem isConstructibleEtaleModule_of_lccModules {X : Scheme.{u}} {N : ℕ}
    {F : EtaleModules.{u, 0} (ZMod N) X} (hF : lccModules X N F) :
    IsConstructibleEtaleModule (ZMod N) F := by
  let B := BigEtaleSite.containing X
  have hX : B.Contains X := BigEtaleSite.contains_containing X
  have := fun (S T : B.Scheme) (f : T ⟶ S) =>
    SmallEtale.isRightAdjointPushforward_moduleCat.{u, 0, 0} B (ZMod N) f
  have := SmallEtale.hasWeakSheafifyOver_moduleCat.{u, 0, 0} B (ZMod N)
  refine isConstructibleModuleSheaf_of_isFiniteTypeLocallyConstant B (B.obj X hX) (ZMod N) _ ?_
  exact (isFiniteTypeLocallyConstantModuleSheaf_etaleModuleToBoundedSite_iff (ZMod N) B hX F).2 hF

/-- A sheaf of `ℤ/N`-modules is killed by `N`. -/
private theorem nsmul_id_etaleModules_zmod_eq_zero {X : Scheme.{u}} (N : ℕ)
    (F : EtaleModules.{u, 0} (ZMod N) X) : N • 𝟙 F = 0 := by
  rw [nsmul_id_sheaf_zmod_eq F (a := N) (b := 0) (by simp), zero_smul]

/-- **Cohomological purity in degree one for sheaves of `ℤ/N`-modules** (SGA 4 XVI 3.7, the
statement `(P1)`): for a closed immersion `i : Z ⟶ U` with smooth local equations over a field
`k`, `j : U₀ ⟶ U` the open complement, `N` invertible in `k` and `H` a locally constant sheaf of
finite type of `ℤ/N`-modules on `U`, the sheaf `R¹ j_*(j⁻¹ H)` is `i_* i⁻¹` of the Tate twist
`H(-1) = 𝓗om(μ_N, H)`. The isomorphism is the unit `R¹ j_*(j⁻¹ H) ⟶ i_* i⁻¹ R¹ j_*(j⁻¹ H)`
(the sheaf is supported on `Z`) followed by the inverse of `i_* i⁻¹` of the purity map
`Stacks.EtaleCohomology.Purity.kummerClassMap`. -/
theorem nonempty_rightDerived_one_directImage_restriction_iso
    (k : Type u) [Field k] (N : ℕ) [NeZero N] (hN : IsUnit (N : k)) {U Z U₀ : Scheme.{u}}
    (pU : U ⟶ Spec (.of k)) (i : Z ⟶ U) [IsClosedImmersion i]
    (hi : HasSmoothLocalEquations k i) (j : U₀ ⟶ U) [IsOpenImmersion j] [QuasiCompact j]
    (hj : Set.range j.base = (Set.range i.base)ᶜ) (H : EtaleModules.{u, 0} (ZMod N) U)
    (hH : lccModules U N H) :
    Nonempty (((etaleModuleDirectImage.{u, 0} (ZMod N) j).rightDerived 1).obj
        ((etaleModuleRestriction.{u, 0} (ZMod N) j).obj H) ≅
      (etaleModuleDirectImage.{u, 0} (ZMod N) i).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod N) i).obj
          (Stacks.Kummer.twistNegOneModule.{u, 0} U N H))) := by
  have hNU : IsUnit ((N : ℕ) : Γ(U, ⊤)) := isUnit_natCast_globalSections_of_over pU hN
  have hN₀ : IsUnit ((N : ℕ) : Γ(U₀, ⊤)) := isUnit_natCast_globalSections_of_over (j ≫ pU) hN
  have hcov : ∀ x : U, ∃ (V : U.Opens) (t : Γ(U, V)), x ∈ V ∧ IsLocalEquation i V t :=
    hi.exists_isLocalEquation
  let c := kummerClassMap j N hN₀ hNU i hj.subset hcov H
  -- the purity map is invertible after `i⁻¹`
  have hc : IsIso ((etaleModuleInverseImage.{u, 0} (ZMod N) i).map c) := by
    refine isIso_etaleModuleInverseImage_map_of_isIsoStalksOver (ZMod N) i c ?_
    rw [etaleModuleForgetAb_map_kummerClassMap]
    exact @IsIsoStalksOver.comp_of_isIso _ _ _ _ _ _
      (isIsoStalksOver_kummerClassMapAb_of_chart k N hN i hi j hj hN₀ hNU hcov pU H hH) _
      (Iso.isIso_inv _)
  -- `R¹ j_*(j⁻¹ H)` is supported on `Z`
  have hu : IsIso ((etaleModuleInverseImageAdj.{u, 0} (ZMod N) i).unit.app
      (((etaleModuleDirectImage.{u, 0} (ZMod N) j).rightDerived 1).obj
        ((etaleModuleRestriction.{u, 0} (ZMod N) j).obj H))) :=
    isIso_unit_rightDerived_directImage_of_nsmul_id_eq_zero (ZMod N) (NeZero.pos N)
      (by exact_mod_cast hNU) j i hj _ (nsmul_id_etaleModules_zmod_eq_zero N _) 1 Nat.one_pos
  exact ⟨@asIso _ _ _ _ _ hu ≪≫ (etaleModuleDirectImage.{u, 0} (ZMod N) i).mapIso
    (asIso ((etaleModuleInverseImage.{u, 0} (ZMod N) i).map c)).symm⟩

/-- **Constructibility of the higher direct images along the complement of a smooth divisor**
(statement (B) in the proof of the weak Lefschetz theorem). Let `U` be a Noetherian scheme over a
field `k`, `i : Z ⟶ U` a closed immersion with smooth local equations, `j : U₀ ⟶ U` the open
complement, `N` invertible in `k` and `H` a locally constant sheaf of finite type of
`ℤ/N`-modules on `U`. Then every `R^q j_*(j⁻¹ H)` is a constructible sheaf of `ℤ/N`-modules: it
is `H` for `q = 0`, `i_* i⁻¹ H(-1)` for `q = 1` (the Kummer class map,
`ZhangWeilII.nonempty_rightDerived_one_directImage_restriction_iso`) and zero for `q ≥ 2`. -/
theorem isConstructibleEtaleModule_rightDerived_directImage_restriction
    (k : Type u) [Field k] (N : ℕ) [NeZero N] (hN : IsUnit (N : k)) {U Z U₀ : Scheme.{u}}
    [IsNoetherian U] (pU : U ⟶ Spec (.of k)) (i : Z ⟶ U) [IsClosedImmersion i]
    (hi : HasSmoothLocalEquations k i) (j : U₀ ⟶ U) [IsOpenImmersion j] [QuasiCompact j]
    (hj : Set.range j.base = (Set.range i.base)ᶜ) (H : EtaleModules.{u, 0} (ZMod N) U)
    (hH : lccModules U N H) (q : ℕ) :
    IsConstructibleEtaleModule (ZMod N)
      (((etaleModuleDirectImage.{u, 0} (ZMod N) j).rightDerived q).obj
        ((etaleModuleRestriction.{u, 0} (ZMod N) j).obj H)) := by
  match q with
  | 0 =>
    -- `R⁰ j_* j⁻¹ H ≅ j_* j⁻¹ H ≅ H`
    have := purityUnitIso_of_hasSmoothLocalEquations k N hN pU i hi j hj H hH
    exact (IsConstructibleEtaleModule (ZMod N)).prop_of_iso
      (asIso ((etaleModuleRestrictionDirectImageAdj.{u, 0} (ZMod N) j).unit.app H) ≪≫
        ((etaleModuleDirectImage.{u, 0} (ZMod N) j).rightDerivedZeroIsoSelf.app _).symm)
      (isConstructibleEtaleModule_of_lccModules hH)
  | 1 =>
    -- `R¹ j_* j⁻¹ H ≅ i_* i⁻¹ H(-1)`, and `H(-1)` is locally constant of finite type
    have : NeZero (N : k) := ⟨hN.ne_zero⟩
    have : IsLocallyNoetherian U := (‹IsNoetherian U› : IsNoetherian U).toIsLocallyNoetherian
    have : QuasiSeparatedSpace U := IsLocallyNoetherian.quasiSeparatedSpace
    have : CompactSpace U := (‹IsNoetherian U› : IsNoetherian U).toCompactSpace
    have : TopologicalSpace.NoetherianSpace U := IsNoetherian.noetherianSpace
    have hT : lccModules U N (Stacks.Kummer.twistNegOneModule.{u, 0} U N H) :=
      Stacks.Kummer.isFiniteTypeLocallyConstant_twistNegOneModule pU N H hH
    obtain ⟨e⟩ := nonempty_rightDerived_one_directImage_restriction_iso k N hN pU i hi j hj H hH
    exact (IsConstructibleEtaleModule (ZMod N)).prop_of_iso e.symm
      (isConstructibleEtaleModule_etaleModuleDirectImage_of_isClosedImmersion (ZMod N) i
        (TopologicalSpace.NoetherianSpace.isCompact _) _
        (isConstructibleEtaleModule_etaleModuleInverseImage (ZMod N) i _
          (isConstructibleEtaleModule_of_lccModules hT)))
  | q + 2 =>
    exact (IsConstructibleEtaleModule (ZMod N)).prop_of_isZero
      (purityHigherDirectImageVanishing_of_hasSmoothLocalEquations k N hN pU i hi j hj H hH
        (q + 2) (by omega))

end ZhangWeilII
