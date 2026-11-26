module

public import ZhangWeilII.WeakLefschetz.Family
public import ZhangWeilII.WeakLefschetz.Excision
public import ZhangWeilII.WeakLefschetz.LocalCriterion
public import ZhangWeilII.WeakLefschetz.ProductVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurveHigherVanishing

/-!
# Extension by zero at infinity commutes with `Rj_*` on the universal family

This is the first step of the proof of Deligne's weak Lefschetz theorem (Theorem 2.4 of
D. Zhang, *On an elementary proof of Weil II*) in the situation of Construction 2.5: on the
universal family of hyperplane sections `𝔉 : UniversalFamily Ω n`, with `K : 𝒳 ⟶ 𝒳̄` the
compactification of `𝒳 = 𝔸ⁿ × S`, `J̄ : 𝒰̄ ⟶ 𝒳̄` the complement of the universal hyperplane,
`𝒰 = 𝒳 ∩ 𝒰̄` and `J : 𝒰 ⟶ 𝒳`, `K' : 𝒰 ⟶ 𝒰̄`, one has for every sheaf `𝒢` of `ℤ/N`-modules on
`𝔸ⁿ_Ω` (`N` invertible in `Ω`), with `F = J⁻¹ pr_x⁻¹ 𝒢`,

`K_! R J_* F ≅ R J̄_* (K'_! F)`  in `D⁺(𝒳̄_étale, ℤ/N)`,

and consequently `𝒦 = R p_! (R J_* F) = R p̄_* K_! R J_* F ≅ R (J̄ ≫ p̄)_* (K'_! F)`, where
`J̄ ≫ p̄ : 𝒰̄ ⟶ S` is affine. (Deligne obtains the commutation for a general hyperplane from his
generic base change theorem; on the universal family it is a product situation near infinity.)

## Proof

By the excision statement `ZhangWeilII.nonempty_extensionByZero_derivedDirectImage_iso_of_isZero`
it suffices to show that `N = R J̄_* (K'_! F)` has zero inverse image on the closed complement of
`𝒳` in `𝒳̄`. By the local criterion
`ZhangWeilII.isZero_inverseImage_mapDerivedCategoryPlus_obj_of_family` this is checked at the
points of the boundary, each of which lies in `𝒰̄` or in one of the charts `D k` (`𝔉.cover`):

* over `𝒰̄`, the restriction of `N` is `K'_! F`, which vanishes outside `𝒰 = 𝒰̄ ∩ 𝒳`
  (`UniversalFamily.isZero_inverseImage_homology_of_Ubar`);
* over the chart `D k = T k × 𝔸¹`, where `𝒰̄ ∩ D k = T k × 𝔾_m` (`𝔉.D_prod`, `𝔉.range_Jbar`),
  base change along the open immersion `d k` identifies the restriction of `N` with
  `R h_* (e⁻¹ K'_! F)`, `h : 𝒰̄ ∩ D k ⟶ D k`, and `e⁻¹ K'_! F` is the inverse image from `T k` of
  `E = (uT k)_! ((ρ k)⁻¹ 𝒢)` (`𝔉.σ_sq`, `𝔉.σ_ρ`;
  `UniversalFamily.nonempty_inverseImage_extensionByZero_iso_of_chart`). The boundary lies over
  the complement of `T₀ k` in `T k`, where `E` vanishes, so the product vanishing
  `ZhangWeilII.isZero_inverseImage_rightDerived_directImage_of_isPullback` (from
  [Stacks, Tag 0F1N]) applies (`UniversalFamily.isZero_inverseImage_homology_of_chart`).

## Main results

* `UniversalFamily.isZero_inverseImage_derivedDirectImage_of_disjoint`: the vanishing of
  `R J̄_* (K'_! F)` along any morphism to `𝒳̄` whose image misses `𝒳`.
* `UniversalFamily.nonempty_𝒦_iso`: `𝒦 ≅ R (J̄ ≫ p̄)_* (K'_! (J⁻¹ pr_x⁻¹ 𝒢))` (Claim 1).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.EtaleCohomology.Purity

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard
  CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits

open Stacks.DerivedFunctor

/-! ### General lemmas on inverse images, direct images and extensions by zero -/

/-- If `g⁻¹ K = 0` in `D⁺`, then the cohomology sheaves of `K` have zero inverse image along `g`
(inverse image is exact). -/
theorem isZero_inverseImage_homology_of_isZero (Λ : Type) [CommRing Λ] {Y Y' : Scheme.{u}}
    (g : Y' ⟶ Y) (K : DerivedCategory.Plus (EtaleModules.{u, 0} Λ Y)) (q : ℤ)
    (hK : IsZero ((etaleModuleInverseImage.{u, 0} Λ g).mapDerivedCategoryPlus.obj K)) :
    IsZero ((etaleModuleInverseImage.{u, 0} Λ g).obj
      ((DerivedCategory.Plus.homologyFunctor _ q).obj K)) :=
  ((DerivedCategory.Plus.homologyFunctor _ q).map_isZero hK).of_iso
    ((StacksDraft.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
      (etaleModuleInverseImage.{u, 0} Λ g) q).app (DerivedCategory.Plus.ι.obj K)).symm

/-- The inverse image of `R v_* G` along a morphism `c ≫ v` factoring through the open immersion
`v` vanishes as soon as `c⁻¹ G` does: the restriction of `R v_* G` to `V` is `G`. -/
theorem isZero_inverseImage_derivedDirectImage_of_factor (Λ : Type) [CommRing Λ]
    {V X Z : Scheme.{u}} (v : V ⟶ X) [IsOpenImmersion v] (c : Z ⟶ V)
    (G : DerivedCategory.Plus (EtaleModules.{u, 0} Λ V))
    (hG : IsZero ((etaleModuleInverseImage.{u, 0} Λ c).mapDerivedCategoryPlus.obj G)) :
    IsZero ((etaleModuleInverseImage.{u, 0} Λ (c ≫ v)).mapDerivedCategoryPlus.obj
      ((etaleModuleDerivedDirectImage.{u, 0} Λ v).obj G)) := by
  obtain ⟨eV⟩ := nonempty_etaleModuleDerivedInverseImagePlus_derivedDirectImage_iso_self Λ v G
  exact hG.of_iso
    ((mapDerivedCategoryPlusNatIso (etaleModuleInverseImageCompIso.{u, 0} Λ c v)).app _ ≪≫
      (mapDerivedCategoryPlusCompIso (etaleModuleInverseImage.{u, 0} Λ v)
        (etaleModuleInverseImage.{u, 0} Λ c)).symm.app _ ≪≫
      (etaleModuleInverseImage.{u, 0} Λ c).mapDerivedCategoryPlus.mapIso eV)

/-- Base change along an open immersion `d`, on cohomology sheaves: for a cartesian square
`e : W ⟶ V`, `h : W ⟶ D` over `v : V ⟶ X`, `d : D ⟶ X`, the inverse image along `c ≫ d` of
`H^q(R v_* G)` vanishes as soon as the inverse image along `c` of `H^q(R h_* (e⁻¹ G))` does. -/
theorem isZero_inverseImage_homology_derivedDirectImage_of_isPullback (Λ : Type) [CommRing Λ]
    {V X D W Z : Scheme.{u}} (v : V ⟶ X) (d : D ⟶ X) [IsOpenImmersion d] (e : W ⟶ V)
    (h : W ⟶ D) (sq : IsPullback e h v d) (c : Z ⟶ D)
    (G : DerivedCategory.Plus (EtaleModules.{u, 0} Λ V)) (q : ℤ)
    (hG : IsZero ((etaleModuleInverseImage.{u, 0} Λ c).obj
      ((DerivedCategory.Plus.homologyFunctor _ q).obj
        ((etaleModuleDerivedDirectImage.{u, 0} Λ h).obj
          ((etaleModuleInverseImage.{u, 0} Λ e).mapDerivedCategoryPlus.obj G))))) :
    IsZero ((etaleModuleInverseImage.{u, 0} Λ (c ≫ d)).obj
      ((DerivedCategory.Plus.homologyFunctor _ q).obj
        ((etaleModuleDerivedDirectImage.{u, 0} Λ v).obj G))) := by
  have hbc := isIso_etaleModuleDerivedBaseChange_of_isOpenImmersion Λ v sq G
  exact hG.of_iso ((etaleModuleInverseImageCompIso.{u, 0} Λ c d).app _ ≪≫
    (etaleModuleInverseImage.{u, 0} Λ c).mapIso
      (((StacksDraft.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
        (etaleModuleInverseImage.{u, 0} Λ d) q).app (DerivedCategory.Plus.ι.obj _)).symm ≪≫
        (DerivedCategory.Plus.homologyFunctor _ q).mapIso
          (asIso ((etaleModuleDerivedBaseChange.{u, 0} Λ v h d e sq.w.symm).app G))))

/-- The cohomology sheaves of `R h_* (A[0])` are the higher direct images `R^m h_* A`: if these
have zero inverse image along `c` for all `m : ℕ`, then so have all `H^q(R h_* (A[0]))`,
`q : ℤ`. -/
theorem isZero_inverseImage_homology_derivedDirectImage_single (Λ : Type) [CommRing Λ]
    {W D Z : Scheme.{u}} (h : W ⟶ D) (c : Z ⟶ D) (A : EtaleModules.{u, 0} Λ W)
    (hA : ∀ m : ℕ, IsZero ((etaleModuleInverseImage.{u, 0} Λ c).obj
      (((etaleModuleDirectImage.{u, 0} Λ h).rightDerived m).obj A))) (q : ℤ) :
    IsZero ((etaleModuleInverseImage.{u, 0} Λ c).obj
      ((DerivedCategory.Plus.homologyFunctor _ q).obj
        ((etaleModuleDerivedDirectImage.{u, 0} Λ h).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj A)))) := by
  rcases lt_or_ge q 0 with hq | hq
  · exact (etaleModuleInverseImage.{u, 0} Λ c).map_isZero
      (((Functor.isZero_and_preservesFiniteLimits_and_isIso_iff_preservesFiniteLimits
        (etaleModuleDirectImage.{u, 0} Λ h) _
        (etaleModuleDirectImage.{u, 0} Λ h).rightDerivedFunctorPlusUnith).1 q hq).obj A)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = m := ⟨q.toNat, by omega⟩
    exact (hA m).of_iso ((etaleModuleInverseImage.{u, 0} Λ c).mapIso
      ((Stacks.DerivedIndexing.rightDerivedIso (etaleModuleDirectImage.{u, 0} Λ h) m).app
        A).symm)

/-- Two cartesian squares over the same open immersion `k₀ : W₀ ⟶ W`, one over the open
immersion `a : U ⟶ V` along `e : W ⟶ V` and one over the open immersion `b : T₀ ⟶ T` along
`f : W ⟶ T`, identify `e⁻¹ a_! (r₁⁻¹ 𝒢)` with `f⁻¹ b_! (r₂⁻¹ 𝒢)` when the two composites
`W₀ ⟶ B` agree: both are `k₀_!` of the inverse image of `𝒢` on `W₀`. -/
theorem nonempty_inverseImage_extensionByZero_iso_of_isPullback (Λ : Type) [CommRing Λ]
    {W W₀ V U T T₀ B : Scheme.{u}} (e : W ⟶ V) (a : U ⟶ V) [IsOpenImmersion a] (e₀ : W₀ ⟶ U)
    (k₀ : W₀ ⟶ W) [IsOpenImmersion k₀] (sq₁ : IsPullback e₀ k₀ a e) (f : W ⟶ T) (b : T₀ ⟶ T)
    [IsOpenImmersion b] (m : W₀ ⟶ T₀) (sq₂ : IsPullback m k₀ b f) (r₁ : U ⟶ B) (r₂ : T₀ ⟶ B)
    (hr : e₀ ≫ r₁ = m ≫ r₂) (𝒢 : EtaleModules.{u, 0} Λ B) :
    Nonempty ((etaleModuleInverseImage.{u, 0} Λ e).obj
        ((etaleModuleExtensionByZero.{u, 0} Λ a).obj
          ((etaleModuleInverseImage.{u, 0} Λ r₁).obj 𝒢)) ≅
      (etaleModuleInverseImage.{u, 0} Λ f).obj
        ((etaleModuleExtensionByZero.{u, 0} Λ b).obj
          ((etaleModuleInverseImage.{u, 0} Λ r₂).obj 𝒢))) :=
  ⟨(etaleModuleInverseImageExtensionByZeroIso.{u, 0} Λ sq₁).symm.app _ ≪≫
    (etaleModuleExtensionByZero.{u, 0} Λ k₀).mapIso
      ((etaleModuleInverseImageCompIso.{u, 0} Λ e₀ r₁).symm.app 𝒢 ≪≫
        eqToIso (congrArg (fun t => (etaleModuleInverseImage.{u, 0} Λ t).obj 𝒢) hr) ≪≫
        (etaleModuleInverseImageCompIso.{u, 0} Λ m r₂).app 𝒢) ≪≫
    (etaleModuleInverseImageExtensionByZeroIso.{u, 0} Λ sq₂).app _⟩

/-- The residue field point of `z : Z` lifts through any open immersion `v : V ⟶ X` whose image
contains the image of `z` under `i : Z ⟶ X`. -/
theorem exists_lift_fromSpecResidueField {X Z V : Scheme.{u}} (i : Z ⟶ X) (v : V ⟶ X)
    [IsOpenImmersion v] (z : Z) (hz : i.base z ∈ Set.range v.base) :
    ∃ c : Spec (Z.residueField z) ⟶ V, c ≫ v = Z.fromSpecResidueField z ≫ i := by
  refine ⟨IsOpenImmersion.lift v (Z.fromSpecResidueField z ≫ i) ?_,
    IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨y, rfl⟩
  have hy : (Z.fromSpecResidueField z).base y ∈ Set.range (Z.fromSpecResidueField z).base :=
    ⟨y, rfl⟩
  rw [Scheme.range_fromSpecResidueField, Set.mem_singleton_iff] at hy
  rw [Scheme.Hom.comp_apply, hy]
  exact hz

variable {Ω : Type u} [Field Ω] {n : ℕ} (𝔉 : UniversalFamily Ω n)

attribute [local instance] UniversalFamily.uT_open UniversalFamily.d_open UniversalFamily.πT_ft
  UniversalFamily.πT_qc

/-! ### Vanishing on the charts at infinity -/

/-- **Product vanishing on the chart `D k = T k × 𝔸¹`.** Let `h : W ⟶ D k` be the inclusion of
`W = 𝒰̄ ∩ D k = T k × 𝔾_m` and `E = (uT k)_! ((ρ k)⁻¹ 𝒢)` on `T k`. For `c : Z ⟶ D k` whose image
in `𝒳̄` misses `𝒳`, the inverse image along `c` of `R^m h_* ((h ≫ pT k)⁻¹ E)` vanishes. -/
theorem UniversalFamily.isZero_inverseImage_rightDerived_of_chart (N : ℕ) [NeZero N]
    (hN : IsUnit (N : Ω)) (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω))))
    (k : Fin n) {Z : Scheme.{u}} (c : Z ⟶ 𝔉.D k)
    (hc : Disjoint (Set.range (c ≫ 𝔉.d k).base) (Set.range 𝔉.K.base)) (m : ℕ) :
    IsZero ((etaleModuleInverseImage.{u, 0} (ZMod N) c).obj
      (((etaleModuleDirectImage.{u, 0} (ZMod N) (pullback.snd 𝔉.Jbar (𝔉.d k))).rightDerived m).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod N) (pullback.snd 𝔉.Jbar (𝔉.d k) ≫ 𝔉.pT k)).obj
          ((etaleModuleExtensionByZero.{u, 0} (ZMod N) (𝔉.uT k)).obj
            ((etaleModuleInverseImage.{u, 0} (ZMod N) (𝔉.ρ k)).obj 𝒢))))) := by
  obtain ⟨φ₀, hφ₀⟩ := exists_isPullback_punctured_of_mem_range 𝔉.Jbar (𝔉.d k) (𝔉.t k)
    (fun x => (𝔉.range_Jbar k x).symm)
  refine isZero_inverseImage_rightDerived_directImage_of_isPullback Ω N hN (𝔉.πT k)
    (Purity.affineLine Ω ↘ Spec (.of Ω)) (Purity.punctured Ω).ι (𝔉.pT k) (𝔉.t k) (𝔉.D_prod k)
    (pullback.snd 𝔉.Jbar (𝔉.d k)) φ₀ hφ₀ (c ≫ 𝔉.pT k) c (𝟙 Z) (Category.id_comp _).symm _ ?_ m
  refine isZero_etaleModuleInverseImage_extensionByZero_of_disjoint (ZMod N) (c ≫ 𝔉.pT k)
    (𝔉.uT k) ?_ _
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
  obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback (𝔉.σ_sq k) w (c.base z)
    (by rw [hw, Scheme.Hom.comp_apply])
  refine Set.disjoint_left.1 hc ⟨z, rfl⟩ ⟨(pullback.fst 𝔉.K (𝔉.d k)).base y, ?_⟩
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hy,
    Scheme.Hom.comp_apply]

/-- **The sheaf `K'_! (J⁻¹ pr_x⁻¹ 𝒢)` on the chart `D k`.** On `W = 𝒰̄ ∩ D k = T k × 𝔾_m`, with
projections `e : W ⟶ 𝒰̄` and `h : W ⟶ D k`, the sheaf `e⁻¹ K'_! (J⁻¹ pr_x⁻¹ 𝒢)` is the inverse
image along `h ≫ pT k : W ⟶ T k` of `E = (uT k)_! ((ρ k)⁻¹ 𝒢)`: both are the extension by zero
from `𝒳 ∩ 𝒰̄ ∩ D k` of the inverse image of `𝒢`. -/
theorem UniversalFamily.nonempty_inverseImage_extensionByZero_iso_of_chart (N : ℕ)
    (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω)))) (k : Fin n) :
    Nonempty ((etaleModuleInverseImage.{u, 0} (ZMod N) (pullback.fst 𝔉.Jbar (𝔉.d k))).obj
        ((etaleModuleExtensionByZero.{u, 0} (ZMod N) 𝔉.K').obj
          ((etaleModuleRestriction.{u, 0} (ZMod N) 𝔉.J).obj
            ((etaleModuleInverseImage.{u, 0} (ZMod N) 𝔉.prx).obj 𝒢))) ≅
      (etaleModuleInverseImage.{u, 0} (ZMod N) (pullback.snd 𝔉.Jbar (𝔉.d k) ≫ 𝔉.pT k)).obj
        ((etaleModuleExtensionByZero.{u, 0} (ZMod N) (𝔉.uT k)).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod N) (𝔉.ρ k)).obj 𝒢))) := by
  have sq₁ := IsPullback.of_hasPullback 𝔉.K' (pullback.fst 𝔉.Jbar (𝔉.d k))
  have hw : (pullback.fst 𝔉.K' (pullback.fst 𝔉.Jbar (𝔉.d k)) ≫ 𝔉.J) ≫ 𝔉.K =
      (pullback.snd 𝔉.K' (pullback.fst 𝔉.Jbar (𝔉.d k)) ≫ pullback.snd 𝔉.Jbar (𝔉.d k)) ≫
        𝔉.d k := by
    rw [Category.assoc, ← 𝔉.sq.w, ← Category.assoc, sq₁.w, Category.assoc, Category.assoc,
      pullback.condition]
  have hm' : IsPullback (pullback.lift _ _ hw)
      (pullback.snd 𝔉.K' (pullback.fst 𝔉.Jbar (𝔉.d k))) (pullback.snd 𝔉.K (𝔉.d k))
      (pullback.snd 𝔉.Jbar (𝔉.d k)) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback 𝔉.K (𝔉.d k))
    have h₁ := sq₁.paste_horiz 𝔉.sq.flip
    rwa [pullback.lift_fst, ← pullback.condition]
  have sq₂ := hm'.paste_horiz (𝔉.σ_sq k)
  have hr : pullback.fst 𝔉.K' (pullback.fst 𝔉.Jbar (𝔉.d k)) ≫ (𝔉.J ≫ 𝔉.prx) =
      (pullback.lift _ _ hw ≫ 𝔉.σ k) ≫ 𝔉.ρ k := by
    rw [Category.assoc, 𝔉.σ_ρ k, pullback.lift_fst_assoc, Category.assoc]
  obtain ⟨φ⟩ := nonempty_inverseImage_extensionByZero_iso_of_isPullback (ZMod N) _ 𝔉.K' _ _ sq₁
    _ (𝔉.uT k) _ sq₂ (𝔉.J ≫ 𝔉.prx) (𝔉.ρ k) hr 𝒢
  exact ⟨(etaleModuleInverseImage.{u, 0} (ZMod N) _).mapIso
    ((etaleModuleExtensionByZero.{u, 0} (ZMod N) 𝔉.K').mapIso
      ((etaleModuleInverseImageRestrictionIso.{u, 0} (ZMod N) 𝔉.J).symm.app _ ≪≫
        (etaleModuleInverseImageCompIso.{u, 0} (ZMod N) 𝔉.J 𝔉.prx).symm.app 𝒢)) ≪≫ φ⟩

/-- **Vanishing on the chart `D k`.** For `c : Z ⟶ D k` whose image in `𝒳̄` misses `𝒳`, the
cohomology sheaves of `R J̄_* (K'_! (J⁻¹ pr_x⁻¹ 𝒢))` have zero inverse image along `c ≫ d k`. -/
theorem UniversalFamily.isZero_inverseImage_homology_of_chart (N : ℕ) [NeZero N]
    (hN : IsUnit (N : Ω)) (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω))))
    (k : Fin n) {Z : Scheme.{u}} (c : Z ⟶ 𝔉.D k)
    (hc : Disjoint (Set.range (c ≫ 𝔉.d k).base) (Set.range 𝔉.K.base)) (q : ℤ) :
    IsZero ((etaleModuleInverseImage.{u, 0} (ZMod N) (c ≫ 𝔉.d k)).obj
      ((DerivedCategory.Plus.homologyFunctor _ q).obj
        ((etaleModuleDerivedDirectImage.{u, 0} (ZMod N) 𝔉.Jbar).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((etaleModuleExtensionByZero.{u, 0} (ZMod N) 𝔉.K').obj
              ((etaleModuleRestriction.{u, 0} (ZMod N) 𝔉.J).obj
                ((etaleModuleInverseImage.{u, 0} (ZMod N) 𝔉.prx).obj 𝒢))))))) := by
  obtain ⟨φ⟩ := 𝔉.nonempty_inverseImage_extensionByZero_iso_of_chart N 𝒢 k
  refine isZero_inverseImage_homology_derivedDirectImage_of_isPullback (ZMod N) 𝔉.Jbar (𝔉.d k)
    _ _ (IsPullback.of_hasPullback 𝔉.Jbar (𝔉.d k)) c _ q ?_
  refine (isZero_inverseImage_homology_derivedDirectImage_single (ZMod N)
    (pullback.snd 𝔉.Jbar (𝔉.d k)) c _
    (𝔉.isZero_inverseImage_rightDerived_of_chart N hN 𝒢 k c hc) q).of_iso ?_
  exact (etaleModuleInverseImage.{u, 0} (ZMod N) c).mapIso
    ((DerivedCategory.Plus.homologyFunctor _ q).mapIso
      ((etaleModuleDerivedDirectImage.{u, 0} (ZMod N) (pullback.snd 𝔉.Jbar (𝔉.d k))).mapIso
        ((etaleModuleInverseImage.{u, 0} (ZMod N)
            (pullback.fst 𝔉.Jbar (𝔉.d k))).mapDerivedCategoryPlusObjSingleIso _ ≪≫
          (DerivedCategory.Plus.singleFunctor _ 0).mapIso φ)))

/-- **Vanishing on `𝒰̄`.** For `c : Z ⟶ 𝒰̄` whose image in `𝒳̄` misses `𝒳`, the cohomology
sheaves of `R J̄_* (K'_! (J⁻¹ pr_x⁻¹ 𝒢))` have zero inverse image along `c ≫ J̄`: the restriction
of `R J̄_*` to `𝒰̄` is the identity, and `K'_!` of a sheaf vanishes outside `𝒰 = 𝒰̄ ∩ 𝒳`. -/
theorem UniversalFamily.isZero_inverseImage_homology_of_Ubar (N : ℕ)
    (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω))))
    {Z : Scheme.{u}} (c : Z ⟶ 𝔉.Ubar)
    (hc : Disjoint (Set.range (c ≫ 𝔉.Jbar).base) (Set.range 𝔉.K.base)) (q : ℤ) :
    IsZero ((etaleModuleInverseImage.{u, 0} (ZMod N) (c ≫ 𝔉.Jbar)).obj
      ((DerivedCategory.Plus.homologyFunctor _ q).obj
        ((etaleModuleDerivedDirectImage.{u, 0} (ZMod N) 𝔉.Jbar).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((etaleModuleExtensionByZero.{u, 0} (ZMod N) 𝔉.K').obj
              ((etaleModuleRestriction.{u, 0} (ZMod N) 𝔉.J).obj
                ((etaleModuleInverseImage.{u, 0} (ZMod N) 𝔉.prx).obj 𝒢))))))) := by
  refine isZero_inverseImage_homology_of_isZero (ZMod N) _ _ q
    (isZero_inverseImage_derivedDirectImage_of_factor (ZMod N) 𝔉.Jbar c _ ?_)
  refine ((DerivedCategory.Plus.singleFunctor _ 0).map_isZero
    (isZero_etaleModuleInverseImage_extensionByZero_of_disjoint (ZMod N) c 𝔉.K' ?_ _)).of_iso
    ((etaleModuleInverseImage.{u, 0} (ZMod N) c).mapDerivedCategoryPlusObjSingleIso _)
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
  refine Set.disjoint_left.1 hc ⟨z, rfl⟩ ⟨𝔉.J.base w, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← 𝔉.sq.w, Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply]

/-- **Vanishing on the boundary.** For `i : Z ⟶ 𝒳̄` whose image misses `𝒳`, one has
`i⁻¹ R J̄_* (K'_! (J⁻¹ pr_x⁻¹ 𝒢)) = 0`: by the local criterion this is checked at the points of
`Z`, each of which lies over `𝒰̄` or over one of the charts `D k`. -/
theorem UniversalFamily.isZero_inverseImage_derivedDirectImage_of_disjoint (N : ℕ) [NeZero N]
    (hN : IsUnit (N : Ω)) (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω))))
    {Z : Scheme.{u}} (i : Z ⟶ 𝔉.Xbar) (hi : Disjoint (Set.range i.base) (Set.range 𝔉.K.base)) :
    IsZero ((etaleModuleInverseImage.{u, 0} (ZMod N) i).mapDerivedCategoryPlus.obj
      ((etaleModuleDerivedDirectImage.{u, 0} (ZMod N) 𝔉.Jbar).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleExtensionByZero.{u, 0} (ZMod N) 𝔉.K').obj
            ((etaleModuleRestriction.{u, 0} (ZMod N) 𝔉.J).obj
              ((etaleModuleInverseImage.{u, 0} (ZMod N) 𝔉.prx).obj 𝒢)))))) := by
  refine isZero_inverseImage_mapDerivedCategoryPlus_obj_of_family (ZMod N) i _
    (fun z : Z => Z.fromSpecResidueField z) ?_ ?_
  · refine Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 ⟨z, ?_⟩
    rw [Scheme.range_fromSpecResidueField]
    rfl
  · intro z q
    have hsub : Set.range (Z.fromSpecResidueField z ≫ i).base ⊆ Set.range i.base := by
      rintro _ ⟨y, rfl⟩
      exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
    have hcov : i.base z ∈ Set.range 𝔉.K.base ∪ Set.range 𝔉.Jbar.base ∪
        ⋃ k, Set.range (𝔉.d k).base := by
      rw [𝔉.cover]
      trivial
    rcases hcov with (h | h) | h
    · exact absurd h (Set.disjoint_left.1 hi ⟨z, rfl⟩)
    · obtain ⟨c, hc⟩ := exists_lift_fromSpecResidueField i 𝔉.Jbar z h
      rw [← hc]
      exact 𝔉.isZero_inverseImage_homology_of_Ubar N 𝒢 c
        (by rw [hc]; exact hi.mono_left hsub) q
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h
      obtain ⟨c, hc⟩ := exists_lift_fromSpecResidueField i (𝔉.d k) z hk
      rw [← hc]
      exact 𝔉.isZero_inverseImage_homology_of_chart N hN 𝒢 k c
        (by rw [hc]; exact hi.mono_left hsub) q

/-! ### The commutation -/

/-- **Extension by zero at infinity commutes with `Rj_*` on the universal family** (F1; Claim 1
of the plan): `𝒦 = R p_! (R J_* J⁻¹ pr_x⁻¹ 𝒢) ≅ R q_* (K'_! (J⁻¹ pr_x⁻¹ 𝒢))`, `q = J̄ ≫ p̄` affine,
for every sheaf `𝒢` of `ℤ/N`-modules on `𝔸ⁿ_Ω`, `N` invertible in `Ω`. Indeed
`𝒦 = R p̄_* K_! R J_* F` with `F = J⁻¹ pr_x⁻¹ 𝒢 ≅ K'⁻¹ K'_! F`, the excision isomorphism gives
`K_! R J_* (K'⁻¹ K'_! F) ≅ R J̄_* (K'_! F)` because `R J̄_* (K'_! F)` vanishes on the boundary
`𝒳̄ ∖ 𝒳`, and `R p̄_* R J̄_* ≅ R (J̄ ≫ p̄)_*`. -/
theorem UniversalFamily.nonempty_𝒦_iso (N : ℕ) [NeZero N] (hN : IsUnit (N : Ω))
    (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω)))) :
    Nonempty (𝔉.𝒦 N 𝒢 ≅
      (etaleModuleDerivedDirectImage.{u, 0} (ZMod N) (𝔉.Jbar ≫ 𝔉.pbar)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleExtensionByZero.{u, 0} (ZMod N) 𝔉.K').obj
            ((etaleModuleRestriction.{u, 0} (ZMod N) 𝔉.J).obj
              ((etaleModuleInverseImage.{u, 0} (ZMod N) 𝔉.prx).obj 𝒢))))) := by
  have hKi := range_eq_compl_range_closedComplementι 𝔉.K
  have hZ := 𝔉.isZero_inverseImage_derivedDirectImage_of_disjoint N hN 𝒢 (closedComplementι 𝔉.K)
    (by rw [hKi]; exact disjoint_compl_right)
  obtain ⟨φ⟩ := nonempty_extensionByZero_derivedDirectImage_iso_of_isZero (ZMod N) 𝔉.K
    (closedComplementι 𝔉.K) hKi 𝔉.Jbar 𝔉.K' 𝔉.J 𝔉.sq _ hZ
  let F := (etaleModuleRestriction.{u, 0} (ZMod N) 𝔉.J).obj
    ((etaleModuleInverseImage.{u, 0} (ZMod N) 𝔉.prx).obj 𝒢)
  -- `K'⁻¹ K'_! F ≅ F`
  let eF : (etaleModuleInverseImage.{u, 0} (ZMod N) 𝔉.K').obj
      ((etaleModuleExtensionByZero.{u, 0} (ZMod N) 𝔉.K').obj F) ≅ F :=
    (etaleModuleInverseImageRestrictionIso.{u, 0} (ZMod N) 𝔉.K').app _ ≪≫
      (asIso ((etaleModuleExtensionByZeroAdj.{u, 0} (ZMod N) 𝔉.K').unit.app F)).symm
  exact ⟨(etaleModuleDerivedDirectImage.{u, 0} (ZMod N) 𝔉.pbar).mapIso
      ((etaleModuleDerivedExtensionByZero.{u, 0} (ZMod N) 𝔉.K).mapIso
        ((etaleModuleDerivedDirectImage.{u, 0} (ZMod N) 𝔉.J).mapIso
          ((DerivedCategory.Plus.singleFunctor _ 0).mapIso eF.symm ≪≫
            ((etaleModuleInverseImage.{u, 0} (ZMod N)
              𝔉.K').mapDerivedCategoryPlusObjSingleIso _).symm)) ≪≫ φ) ≪≫
    ((etaleModuleDerivedDirectImageComp.{u, 0} (ZMod N) 𝔉.Jbar 𝔉.pbar _ rfl).app _).symm⟩

end ZhangWeilII
