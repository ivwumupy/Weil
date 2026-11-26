module

public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedBaseChangePlusPasting
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryNatTrans

/-! # Naturality of derived base change in the two exact functors -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open Stacks.DerivedFunctor Stacks.Cohomology.DerivedBaseChangePlus
open Stacks.Cohomology.BoundedBelowComplexes

namespace ZhangWeilII

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Abelian A] [Abelian A'] [Abelian B] [Abelian B']
  [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B] [HasDerivedCategory B']
  [EnoughInjectives A] [EnoughInjectives A']
  (F : A ⥤ B) (G : A' ⥤ B') [F.Additive] [G.Additive]
  {P P' : A ⥤ A'} {T T' : B ⥤ B'} [P.Additive] [P'.Additive] [T.Additive] [T'.Additive]
  [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  [PreservesFiniteLimits P'] [PreservesFiniteColimits P']
  [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [PreservesFiniteLimits T'] [PreservesFiniteColimits T']

/-- A morphism of the exact sides of a base-change square induces a commuting
square on the bounded below derived categories. -/
theorem derivedBaseChangePlus_naturality_exact
    (p : P ⟶ P') (t : T ⟶ T') (e : F ⋙ T ⟶ P ⋙ G) (e' : F ⋙ T' ⟶ P' ⋙ G)
    (h : Functor.whiskerLeft F t ≫ e' = e ≫ Functor.whiskerRight p G) :
    Functor.whiskerLeft F.rightDerivedFunctorPlus (mapDerivedCategoryPlusNatTrans t) ≫
        derivedBaseChangePlus F G T' P' e' =
      derivedBaseChangePlus F G T P e ≫
        Functor.whiskerRight (mapDerivedCategoryPlusNatTrans p) G.rightDerivedFunctorPlus := by
  apply (F.rightDerivedFunctorPlus ⋙ T.mapDerivedCategoryPlus).rightDerived_ext
    (derivedBaseChangePlusUnit F T) (HomotopyCategory.Plus.quasiIso A)
  refine NatTrans.ext (funext fun K => ?_)
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj, derivedBaseChangePlusUnit]
  have nt := (mapDerivedCategoryPlusNatTrans t).naturality (F.rightDerivedFunctorPlusUnith.app K)
  rw [reassoc_of% nt, derivedBaseChangePlus_fac, ← Category.assoc, derivedBaseChangePlus_fac,
    derivedBaseChangePlusAux_app', derivedBaseChangePlusAux_app']
  have ft : (mapDerivedCategoryPlusNatTrans t).app
        (DerivedCategory.Plus.Qh.obj (F.mapHomotopyCategoryPlus.obj K)) ≫
      T'.mapDerivedCategoryPlusFactorsh.hom.app (F.mapHomotopyCategoryPlus.obj K) =
      T.mapDerivedCategoryPlusFactorsh.hom.app (F.mapHomotopyCategoryPlus.obj K) ≫
        DerivedCategory.Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatTrans t).app
          (F.mapHomotopyCategoryPlus.obj K)) := by
    apply DerivedCategory.Plus.ι.map_injective
    simp only [Functor.map_comp]
    exact mapDerivedNatTrans_factorsh_app t _
  have fp : DerivedCategory.Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatTrans p).app K) ≫
      P'.mapDerivedCategoryPlusFactorsh.inv.app K =
      P.mapDerivedCategoryPlusFactorsh.inv.app K ≫
        (mapDerivedCategoryPlusNatTrans p).app (DerivedCategory.Plus.Qh.obj K) := by
    apply DerivedCategory.Plus.ι.map_injective
    simp only [Functor.map_comp]
    exact Qh_map_comp_mapDerivedCategoryFactorsh_inv_app p _
  have hk : (Functor.mapHomotopyCategoryPlusNatTrans t).app (F.mapHomotopyCategoryPlus.obj K) ≫
        hmap T' P' e' K =
      hmap T P e K ≫ G.mapHomotopyCategoryPlus.map
        ((Functor.mapHomotopyCategoryPlusNatTrans p).app K) := by
    have hh := congrArg (fun f => (Functor.mapHomotopyCategoryPlusNatTrans f).app K) h
    simp only [Functor.mapHomotopyCategoryPlusNatTrans_comp_app] at hh
    exact hh
  have hq : DerivedCategory.Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatTrans t).app
          (F.mapHomotopyCategoryPlus.obj K)) ≫ DerivedCategory.Plus.Qh.map (hmap T' P' e' K) =
      DerivedCategory.Plus.Qh.map (hmap T P e K) ≫ DerivedCategory.Plus.Qh.map
        (G.mapHomotopyCategoryPlus.map ((Functor.mapHomotopyCategoryPlusNatTrans p).app K)) :=
    (Functor.map_comp _ _ _).symm.trans ((congrArg _ hk).trans (Functor.map_comp _ _ _))
  have hu := G.rightDerivedFunctorPlusUnith.naturality
    ((Functor.mapHomotopyCategoryPlusNatTrans p).app K)
  simp only [Category.assoc]
  rw [reassoc_of% ft, reassoc_of% hq, reassoc_of% hu, ← Functor.map_comp, fp, Functor.map_comp]

/-- Naturality of the base-change isomorphism for compatible morphisms of exact
functors, evaluated on a bounded below complex. -/
theorem derivedBaseChangePlusIso_hom_naturality_exact [EnoughInjectives B]
    (p : P ⟶ P') (t : T ⟶ T') (e : P ⋙ G ≅ F ⋙ T) (e' : P' ⋙ G ≅ F ⋙ T')
    (he : ∀ I : A, Injective I → G.rightAcyclic (P.obj I))
    (he' : ∀ I : A, Injective I → G.rightAcyclic (P'.obj I))
    (h : Functor.whiskerRight p G ≫ e'.hom = e.hom ≫ Functor.whiskerLeft F t)
    (K : DerivedCategory.Plus A) :
    G.rightDerivedFunctorPlus.map ((mapDerivedCategoryPlusNatTrans p).app K) ≫
        (derivedBaseChangePlusIso P' T' F G e' he').hom.app K =
      (derivedBaseChangePlusIso P T F G e he).hom.app K ≫
        (mapDerivedCategoryPlusNatTrans t).app (F.rightDerivedFunctorPlus.obj K) := by
  have hi : Functor.whiskerLeft F t ≫ e'.inv = e.inv ≫ Functor.whiskerRight p G := by
    rw [← cancel_epi e.hom, ← Category.assoc, ← h]
    simp
  have hd := derivedBaseChangePlus_naturality_exact F G p t e.inv e'.inv hi
  rw [← derivedBaseChangePlusIso_inv P T F G e he,
    ← derivedBaseChangePlusIso_inv P' T' F G e' he'] at hd
  have hk := congr_app hd K
  dsimp only [Functor.whiskerLeft_app, Functor.whiskerRight_app, NatTrans.comp_app] at hk
  rw [← cancel_epi ((derivedBaseChangePlusIso P T F G e he).inv.app K),
    ← Category.assoc, ← hk]
  simp

end ZhangWeilII
