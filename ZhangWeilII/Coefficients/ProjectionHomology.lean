module

public import ZhangWeilII.Kunneth.ProjectionFormula
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryNatTrans

/-! # Naturality of the cohomology comparison for exact coefficient functors -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Stacks.DerivedFunctor

namespace ZhangWeilII

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  {T S : C ⥤ D} [T.Additive] [S.Additive] [PreservesFiniteLimits T] [PreservesFiniteLimits S]
  [PreservesFiniteColimits T] [PreservesFiniteColimits S]

private theorem exactMapDerivedCategoryPlusHomologyIso_hom_app (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (n : ℤ) (K : DerivedCategory.Plus C) :
    (exactMapDerivedCategoryPlusHomologyIso F n).hom.app K =
      (derivedHomologyIso F n).hom.app (DerivedCategory.Plus.ι.obj K) := by
  change ((DerivedCategory.Plus.homologyFunctor D n).map
    ((exactMapDerivedCategoryPlusIso F).hom.app K)) ≫
      (DerivedCategory.Plus.homologyFunctor D n).map ((exactMapDerivedCategoryPlusIso F).inv.app K) ≫ _ = _
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- A change of exact functor commutes with the passage from its action on complexes
to its action on the degree-`n` cohomology object. -/
theorem exactMapDerivedCategoryPlusHomologyIso_naturality (τ : T ⟶ S) (n : ℤ)
    (K : DerivedCategory.Plus C) :
    (DerivedCategory.Plus.homologyFunctor D n).map ((mapDerivedCategoryPlusNatTrans τ).app K) ≫
        (exactMapDerivedCategoryPlusHomologyIso S n).hom.app K =
      (exactMapDerivedCategoryPlusHomologyIso T n).hom.app K ≫
        τ.app ((DerivedCategory.Plus.homologyFunctor C n).obj K) := by
  rw [exactMapDerivedCategoryPlusHomologyIso_hom_app, exactMapDerivedCategoryPlusHomologyIso_hom_app]
  exact NatTrans.congr_app (derivedHomologyIso_naturality τ n) (DerivedCategory.Plus.ι.obj K)

end ZhangWeilII
