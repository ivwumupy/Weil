module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.DirectImageExcision
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageFamilyVanishing

/-!
# A local criterion for the vanishing of an inverse image in the derived category

Let `i : D ⟶ X` be a morphism of schemes and `N` an object of `D⁺(X_étale, Λ)`. If
`g a : T a ⟶ D` is a jointly surjective family of morphisms such that the cohomology sheaves of
`N` have zero inverse image along every composite `g a ≫ i`, then `i⁻¹ N = 0` in
`D⁺(D_étale, Λ)`.

Indeed inverse image is exact, so that `ℋ^q(i⁻¹ N) = i⁻¹ ℋ^q(N)`; a sheaf on `D` whose inverse
images along a jointly surjective family vanish is zero
(`Stacks.EtaleCohomology.isZero_of_forall_isZero_etaleModuleInverseImage`); and an object of `D⁺`
with zero cohomology sheaves is zero.

In the proof of Deligne's weak Lefschetz theorem (Theorem 2.4 of the paper, in the situation of
Construction 2.5), this reduces the vanishing on the boundary required by the excision
isomorphism `ZhangWeilII.nonempty_extensionByZero_derivedDirectImage_iso_of_isZero` to a
vanishing on the charts `D₊(h)` and `D₊(zᵢ)` of the compactified universal family, whose traces
on the boundary `V₊(z₀)` cover it.

## Main results

* `ZhangWeilII.isZero_inverseImage_mapDerivedCategoryPlus_obj_of_family`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
  Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits

universe u

namespace ZhangWeilII

/-- **A local criterion for the vanishing of an inverse image in `D⁺`.** For `i : D ⟶ X` and `N`
in `D⁺(X_étale, Λ)`, one has `i⁻¹ N = 0` as soon as the cohomology sheaves of `N` have zero
inverse image along `g a ≫ i` for a jointly surjective family of morphisms `g a : T a ⟶ D`. -/
theorem isZero_inverseImage_mapDerivedCategoryPlus_obj_of_family (Λ : Type) [CommRing Λ]
    {X D : Scheme.{u}} (i : D ⟶ X) (N : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X))
    {ι : Type u} {T : ι → Scheme.{u}} (g : ∀ a, T a ⟶ D)
    (hg : ⋃ a, Set.range (g a).base = Set.univ)
    (h : ∀ (a : ι) (q : ℤ), IsZero ((etaleModuleInverseImage.{u, 0} Λ (g a ≫ i)).obj
      ((DerivedCategory.Plus.homologyFunctor _ q).obj N))) :
    IsZero ((etaleModuleInverseImage.{u, 0} Λ i).mapDerivedCategoryPlus.obj N) := by
  refine isZero_of_forall_isZero_homology_plus _ fun q => ?_
  refine IsZero.of_iso ?_ (etaleModuleDerivedInverseImagePlusHomologyIso Λ i N q)
  refine isZero_of_forall_isZero_etaleModuleInverseImage Λ g hg _ fun a => ?_
  exact (h a q).of_iso ((etaleModuleInverseImageCompIso.{u, 0} Λ (g a) i).app _).symm

end ZhangWeilII
