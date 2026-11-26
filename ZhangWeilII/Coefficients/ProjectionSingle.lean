module

public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryPlusNatTransSingle
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryPlusObjSingleIsoQ
public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorConnectingMorphism

/-! # Naturality of the degree-zero comparison used in the projection formula -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Stacks.DerivedFunctor

namespace ZhangWeilII

variable {A B : Type*} [Category* A] [Category* B]
  [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  {T S : A ⥤ B} [T.Additive] [S.Additive]
  [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [PreservesFiniteLimits S] [PreservesFiniteColimits S]

/-- The two constructions of the degree-zero comparison agree after inclusion in the
unbounded derived category, where both are the single-functor comparison. -/
private theorem exactMapDerivedCategoryPlusSingle_app (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (X : A) :
    (exactMapDerivedCategoryPlusSingle F 0).app X = F.mapDerivedCategoryPlusObjSingleIso X := by
  apply Iso.ext
  apply DerivedCategory.Plus.ι.map_injective
  exact (ι_map_exactMapDerivedCategoryPlusSingle_hom_app F 0 X).trans
    (F.ι_map_mapDerivedCategoryPlusObjSingleIso_hom X).symm

/-- Placing a component of a transformation between exact functors in degree zero
commutes with the inverse single-functor comparison. -/
@[reassoc]
theorem exactMapDerivedCategoryPlusSingle_inv_naturality (τ : T ⟶ S) (X : A) :
    (DerivedCategory.Plus.singleFunctor B 0).map (τ.app X) ≫
        (exactMapDerivedCategoryPlusSingle S 0).inv.app X =
      (exactMapDerivedCategoryPlusSingle T 0).inv.app X ≫
        (mapDerivedCategoryPlusNatTrans τ).app ((DerivedCategory.Plus.singleFunctor A 0).obj X) := by
  change _ ≫ ((exactMapDerivedCategoryPlusSingle S 0).app X).inv =
    ((exactMapDerivedCategoryPlusSingle T 0).app X).inv ≫ _
  rw [exactMapDerivedCategoryPlusSingle_app, exactMapDerivedCategoryPlusSingle_app]
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (mapDerivedCategoryPlusNatTrans_app_single τ X).symm

end ZhangWeilII
