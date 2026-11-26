module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicLimitWeights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.PurityComplexRestrictScalars

/-!
# Dévissage: rational limits of bounded torsion, and half exactness

Deligne's weak Lefschetz theorem (Theorem 2.4 of D. Zhang, *On an elementary proof of Weil II*)
is proved for an `ℓ`-adic sheaf `𝒢` by a dévissage over its levels: the vanishing of
`Hᵉ(R g_!(R j_* j⁻¹ H))` (with `j` the inclusion of the complement of the hypersurface and `g`
the structure morphism) is first obtained for the reduction modulo `ℓ` of a torsion free model of
`𝒢`, then for all the levels of this model by induction along the short exact sequences
`0 → 𝒢_a → 𝒢_{a+b+1} → 𝒢_b → 0` of its levels, and finally the cohomology of the levels of `𝒢`
itself is killed by a fixed power of `ℓ`, so that it disappears in the rational limit
`(lim -) ⊗ ℚ_ℓ`. This file provides the three formal ingredients of this dévissage; they are
used in `ZhangWeilII.WeakLefschetz.UpperVanishing`.

## Main results

* `ZhangWeilII.subsingleton_rationalLim_obj_of_pow_nsmul_eq_zero` (S6): the rational limit
  `(lim S) ⊗ ℚ_ℓ` of an inverse system `S` of `ℤ_ℓ`-modules all killed by `ℓ^N` is zero. Indeed
  `ℓ^N` kills `lim S` (`ZhangWeilII.nsmul_id_limit_eq_zero`), and a `ℤ_ℓ`-module killed by `ℓ^N`
  vanishes after `- ⊗ ℚ_ℓ`
  (`ZhangWeilII.subsingleton_extendScalars_padic_of_pow_nsmul_eq_zero`).
* `ZhangWeilII.exact_map_purityComplex_comp_derivedLowerShriek_comp_homologyFunctor`: for a short
  exact sequence `0 → H₁ → H₂ → H₃ → 0` of sheaves of `Λ`-modules on `U`, the sequence
  `Hᵉ(R g_!(R j_* j⁻¹ H₁)) → Hᵉ(R g_!(R j_* j⁻¹ H₂)) → Hᵉ(R g_!(R j_* j⁻¹ H₃))` is exact.
* `ZhangWeilII.isZero_homology_derivedLowerShriek_purityComplex_X₂` (S7): hence the middle term
  vanishes if the outer ones do.

## Implementation notes

The exactness is the long exact homology sequence of a distinguished triangle: restriction to the
open `U₀` is exact, a short exact sequence of sheaves gives a distinguished triangle in `D⁺`
(`Stacks.DerivedIndexing.singleTrianglePlus_distinguished`), the functors `R j_*` and `R g_!` are
triangulated, and `DerivedCategory.Plus.homologyFunctor` is homological. It is stated for any
triangulated functor `D⁺(𝒜) ⥤ D⁺(ℬ)` in
`ZhangWeilII.exact_map_singleFunctor_comp_homologyFunctor`. As in the library,
`Stacks.EtaleCohomology.derivedLowerShriek` lives in the standard model
`HasDerivedCategory.standard`, and so do the statements here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Opposite

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

universe u v

namespace ZhangWeilII

/-! ### Rational limits of inverse systems of bounded torsion -/

/-- If `n • 𝟙` vanishes on every term of a diagram, it vanishes on the limit. -/
theorem nsmul_id_limit_eq_zero {C : Type*} [Category C] [Preadditive C] {J : Type*} [Category J]
    (S : J ⥤ C) [HasLimit S] (n : ℕ) (h : ∀ j, n • 𝟙 (S.obj j) = 0) : n • 𝟙 (limit S) = 0 := by
  refine limit.hom_ext fun j => ?_
  rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp, ← Category.comp_id (limit.π S j),
    ← Preadditive.comp_nsmul, h, comp_zero]

/-- A `ℤ_ℓ`-module killed by `ℓ^N` vanishes after extension of scalars to `ℚ_ℓ`. -/
theorem subsingleton_extendScalars_padic_of_pow_nsmul_eq_zero {ℓ : ℕ} [Fact ℓ.Prime]
    (L : ModuleCat.{v} ℤ_[ℓ]) (N : ℕ) (h : (ℓ ^ N) • 𝟙 L = 0) :
    Subsingleton ((ModuleCat.extendScalars.{0, 0, v} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).obj L) := by
  have hadd : (ModuleCat.extendScalars.{0, 0, v} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{v, 0, 0} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).left_adjoint_additive
  have h' := congrArg (ModuleCat.extendScalars.{0, 0, v} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map h
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at h'
  have key : ∀ x : (ModuleCat.extendScalars.{0, 0, v} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).obj L,
      x = 0 := fun x => by
    have hx : (ℓ ^ N) • x = 0 := by
      have := congrArg (fun f => f.hom x) h'
      simpa only [ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq, ModuleCat.hom_zero, LinearMap.zero_apply] using this
    have hne : ((ℓ ^ N : ℕ) : ℚ_[ℓ]) ≠ 0 := by
      exact_mod_cast pow_ne_zero N (Fact.out : ℓ.Prime).ne_zero
    rw [← Nat.cast_smul_eq_nsmul ℚ_[ℓ]] at hx
    exact (smul_eq_zero.1 hx).resolve_left hne
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- (S6) The rational limit of an inverse system of `ℤ_ℓ`-modules all killed by `ℓ^N` is zero. -/
theorem subsingleton_rationalLim_obj_of_pow_nsmul_eq_zero {ℓ : ℕ} [Fact ℓ.Prime]
    [HasLimitsOfShape ℕᵒᵖ (ModuleCat.{v} ℤ_[ℓ])] (S : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]) (N : ℕ)
    (h : ∀ m : ℕ, (ℓ ^ N) • 𝟙 (S.obj (op m)) = 0) :
    Subsingleton ((rationalLim (ℓ := ℓ)).obj S) :=
  subsingleton_extendScalars_padic_of_pow_nsmul_eq_zero (limit S) N
    (nsmul_id_limit_eq_zero S (ℓ ^ N) fun j => h j.unop)

/-! ### Half exactness of `H ↦ Hᵉ(R g_!(R j_* j⁻¹ H))` -/

section Abstract

open Pretriangulated

variable {A B : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [Category* B] [Abelian B]
  [HasDerivedCategory B] (Φ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B) [Φ.CommShift ℤ]
  [Φ.IsTriangulated]

/-- For a triangulated functor `Φ : D⁺(𝒜) ⥤ D⁺(ℬ)` and a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of `𝒜`, the sequence `Hᵉ(Φ(X₁[0])) → Hᵉ(Φ(X₂[0])) → Hᵉ(Φ(X₃[0]))` is
exact: it is a piece of the long exact homology sequence of the image under `Φ` of the
distinguished triangle `X₁[0] → X₂[0] → X₃[0] → X₁[1]`. -/
theorem exact_map_singleFunctor_comp_homologyFunctor {S : ShortComplex A} (hS : S.ShortExact)
    (e : ℤ) :
    (S.map (DerivedCategory.Plus.singleFunctor A 0 ⋙ Φ ⋙
      DerivedCategory.Plus.homologyFunctor B e)).Exact :=
  (DerivedCategory.Plus.homologyFunctor B 0).homologySequence_exact₂ _
    (Φ.map_distinguished _ (Stacks.DerivedIndexing.singleTrianglePlus_distinguished hS)) e

end Abstract

/-- For a short exact sequence `0 → H₁ → H₂ → H₃ → 0` of sheaves on `U`, the sequence
`Hᵉ(R g_!(R j_* j⁻¹ H₁)) → Hᵉ(R g_!(R j_* j⁻¹ H₂)) → Hᵉ(R g_!(R j_* j⁻¹ H₃))` is exact:
restriction to the open `U₀` is exact, and `R g_! ∘ R j_*` is a triangulated functor. -/
theorem exact_map_purityComplex_comp_derivedLowerShriek_comp_homologyFunctor (Λ : Type)
    [CommRing Λ] {U U₀ W : Scheme.{u}} (j : U₀ ⟶ U) [IsOpenImmersion j] (g : U ⟶ W)
    (jg : CompactificationOf (Over.mk g)) {S : ShortComplex (EtaleModules.{u, 0} Λ U)}
    (hS : S.ShortExact) (e : ℤ) :
    (S.map (purityComplex Λ j ⋙ derivedLowerShriek.{u, 0} g jg Λ ⋙
      DerivedCategory.Plus.homologyFunctor _ e)).Exact :=
  exact_map_singleFunctor_comp_homologyFunctor
    (etaleModuleDerivedDirectImage.{u, 0} Λ j ⋙ derivedLowerShriek.{u, 0} g jg Λ)
    (hS.map_of_exact (etaleModuleRestriction.{u, 0} Λ j)) e

/-- (S7) `H ↦ H^e(R g_!(R j_* j⁻¹ H))` is half exact: for a short exact sequence of sheaves the
middle term vanishes (resp. is killed by `m`) if the outer ones are. -/
theorem isZero_homology_derivedLowerShriek_purityComplex_X₂ (Λ : Type) [CommRing Λ]
    {U U₀ W : Scheme.{u}} (j : U₀ ⟶ U) [IsOpenImmersion j] (g : U ⟶ W)
    (jg : CompactificationOf (Over.mk g)) {S : ShortComplex (EtaleModules.{u, 0} Λ U)}
    (hS : S.ShortExact) (e : ℤ)
    (h₁ : IsZero ((DerivedCategory.Plus.homologyFunctor _ e).obj
      ((derivedLowerShriek.{u, 0} g jg Λ).obj ((purityComplex Λ j).obj S.X₁))))
    (h₃ : IsZero ((DerivedCategory.Plus.homologyFunctor _ e).obj
      ((derivedLowerShriek.{u, 0} g jg Λ).obj ((purityComplex Λ j).obj S.X₃)))) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ e).obj
      ((derivedLowerShriek.{u, 0} g jg Λ).obj ((purityComplex Λ j).obj S.X₂))) :=
  (exact_map_purityComplex_comp_derivedLowerShriek_comp_homologyFunctor Λ j g jg hS e).isZero_X₂
    (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

end ZhangWeilII
