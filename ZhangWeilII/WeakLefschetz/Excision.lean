module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.DirectImageExcision

/-!
# Excision with a vanishing hypothesis on the boundary

Let `e : U ⟶ X` be an open immersion with closed complement `i : D ⟶ X`, let `v : V ⟶ X` be a
second open immersion and `U₀ = V ×_X U` with projections `e' : U₀ ⟶ V` and `j' : U₀ ⟶ U`. For
`G` in `D⁺(V_étale, Λ)` such that `i⁻¹ R v_* G = 0`,

`e_! R j'_* (e'⁻¹ G) ≅ R v_* G` in `D⁺(X_étale, Λ)`.

Indeed `N = R v_* G` restricts to `R j'_* (e'⁻¹ G)` on `U` by base change along the open
immersion `e`, and the triangle `e_! e⁻¹ N ⟶ N ⟶ i_* i⁻¹ N` of [Stacks, Tag 0GKL] identifies
`e_! e⁻¹ N` with `N` when `i⁻¹ N = 0`.

This generalizes the library's
`Stacks.EtaleCohomology.nonempty_etaleModuleDerivedExtensionByZero_derivedDirectImage_iso`, where
`D` is contained in `V` and `G` is an extension by zero from `U₀` (so that the vanishing on the
boundary is automatic); the proof is the same. In the proof of Deligne's weak Lefschetz theorem
(Theorem 2.4 of the paper, in the situation of Construction 2.5) it is applied to the
compactified universal family `X`, with `U = D₊(z₀)`, `D = V₊(z₀)` and `V = D₊(h)`: there the
boundary `D` is *not* contained in `V`, and the vanishing of `i⁻¹ R v_* G` is checked on the
charts `D₊(h)` and `D₊(zᵢ)`, which cover `D`
(`ZhangWeilII.isZero_inverseImage_mapDerivedCategoryPlus_obj_of_family`).

## Main results

* `ZhangWeilII.nonempty_extensionByZero_restriction_iso_of_isZero`: `e_! e⁻¹ N ≅ N` for `N` in
  `D⁺(X_étale, Λ)` with `i⁻¹ N = 0`.
* `ZhangWeilII.nonempty_extensionByZero_derivedDirectImage_iso_of_isZero`: the excision
  isomorphism `e_! R j'_* (e'⁻¹ G) ≅ R v_* G` when `i⁻¹ R v_* G = 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
  Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

namespace ZhangWeilII

section Localization

open CategoryTheory.Pretriangulated Stacks.DerivedFunctor

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits

/-- An object `N` of `D⁺(X_étale, Λ)` whose inverse image on the closed complement `i : D ⟶ X` of
the open immersion `e : U ⟶ X` vanishes is the extension by zero of its restriction to `U`:
`e_! e⁻¹ N ≅ N`. This follows from the triangle `e_! e⁻¹ N ⟶ N ⟶ i_* i⁻¹ N` of
[Stacks, Tag 0GKL]. -/
theorem nonempty_extensionByZero_restriction_iso_of_isZero (Λ : Type) [CommRing Λ]
    {X U D : Scheme.{u}} (e : U ⟶ X) [IsOpenImmersion e] (i : D ⟶ X) [IsClosedImmersion i]
    (hei : Set.range e.base = (Set.range i.base)ᶜ)
    (N : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X))
    (hZ : IsZero ((etaleModuleInverseImage.{u, 0} Λ i).mapDerivedCategoryPlus.obj N)) :
    Nonempty ((etaleModuleDerivedExtensionByZero.{u, 0} Λ e).obj
      ((etaleModuleRestriction.{u, 0} Λ e).mapDerivedCategoryPlus.obj N) ≅ N) := by
  set KU := (etaleModuleRestriction.{u, 0} Λ e).mapDerivedCategoryPlus.obj N
  set KZ := (etaleModuleInverseImage.{u, 0} Λ i).mapDerivedCategoryPlus.obj N
  obtain ⟨δ, hδ⟩ := exists_distTriang_etaleModuleExtensionByZero_directImage Λ i e hei
    (DerivedCategory.Plus.ι.obj N)
  obtain ⟨a₀, b₀, c₀, h₀⟩ := DerivedCategory.Plus.exists_distinguished_of_ι_objIso _ hδ
    ((etaleModuleDerivedExtensionByZero.{u, 0} Λ e).obj KU) N
    ((etaleModuleDerivedDirectImage.{u, 0} Λ i).obj KZ)
    (DerivedCategory.Plus.ι.mapIso
        ((exactMapDerivedCategoryPlusIso (etaleModuleExtensionByZero.{u, 0} Λ e)).symm.app KU) ≪≫
      (Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _).symm.app
        (DerivedCategory.Plus.ι.obj N))
    (Iso.refl _)
    (DerivedCategory.Plus.ι.mapIso
        ((exactMapDerivedCategoryPlusIso (etaleModuleDirectImage.{u, 0} Λ i)).symm.app KZ) ≪≫
      (Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _).symm.app
        (DerivedCategory.Plus.ι.obj N))
  have : IsIso a₀ := (Triangle.isZero₃_iff_isIso₁ _ h₀).1
    ((etaleModuleDerivedDirectImage.{u, 0} Λ i).map_isZero hZ)
  exact ⟨asIso a₀⟩

end Localization

/-- **Excision with the vanishing on the boundary as a hypothesis.** Let `e : U ⟶ X` be an open
immersion with closed complement `i : D ⟶ X`, `v : V ⟶ X` an open immersion, and `U₀ = V ×_X U`
with projections `e' : U₀ ⟶ V` and `j' : U₀ ⟶ U`. For `G` in `D⁺(V_étale, Λ)` with
`i⁻¹ R v_* G = 0`, one has `e_! R j'_* (e'⁻¹ G) ≅ R v_* G`. -/
theorem nonempty_extensionByZero_derivedDirectImage_iso_of_isZero (Λ : Type) [CommRing Λ]
    {X U U₀ V D : Scheme.{u}} (e : U ⟶ X) [IsOpenImmersion e] (i : D ⟶ X) [IsClosedImmersion i]
    (hei : Set.range e.base = (Set.range i.base)ᶜ) (v : V ⟶ X) [IsOpenImmersion v]
    (e' : U₀ ⟶ V) [IsOpenImmersion e'] (j' : U₀ ⟶ U) [IsOpenImmersion j']
    (sq : IsPullback e' j' v e) (G : DerivedCategory.Plus (EtaleModules.{u, 0} Λ V))
    (hZ : IsZero ((etaleModuleInverseImage.{u, 0} Λ i).mapDerivedCategoryPlus.obj
      ((etaleModuleDerivedDirectImage.{u, 0} Λ v).obj G))) :
    Nonempty ((etaleModuleDerivedExtensionByZero.{u, 0} Λ e).obj
        ((etaleModuleDerivedDirectImage.{u, 0} Λ j').obj
          ((etaleModuleInverseImage.{u, 0} Λ e').mapDerivedCategoryPlus.obj G)) ≅
      (etaleModuleDerivedDirectImage.{u, 0} Λ v).obj G) := by
  obtain ⟨φ⟩ := nonempty_extensionByZero_restriction_iso_of_isZero Λ e i hei _ hZ
  have hbc := isIso_etaleModuleDerivedBaseChange_of_isOpenImmersion Λ v sq G
  exact ⟨(etaleModuleDerivedExtensionByZero.{u, 0} Λ e).mapIso
    ((Stacks.DerivedFunctor.mapDerivedCategoryPlusNatIso
        (etaleModuleInverseImageRestrictionIso.{u, 0} Λ e)).symm.app _ ≪≫
      asIso ((etaleModuleDerivedBaseChange.{u, 0} Λ v j' e e' sq.w.symm).app G)).symm ≪≫ φ⟩

end ZhangWeilII
