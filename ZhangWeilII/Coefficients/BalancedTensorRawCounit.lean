module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseEtaleSheafTensorStalk
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.AbelianFiniteGModulesPairingNaturality

/-! # Additivity of the stalk counit for tensor pairings -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.ConstantSheaf
  Stacks.GroupCohomology Opposite

universe u

attribute [local instance] cartesianMonoidalSheafType braidedSheafType
  braidedContinuousGSetIsFinite braidedι_continuousGSetIsFinite
  cartesianMonoidalContinuousGSet braidedContinuousGSet
  braidedFiniteLocallyConstantSetSheaf braidedι_finiteLocallyConstantSetSheaf


namespace Stacks.EtaleCohomology

variable (B : BigEtaleSite.{u}) (X : B.Scheme) [ConnectedSpace X.1] {x s : GeometricPoint X.1}
  (t : finiteEtaleFiberFunctor s ≅ finiteEtaleFiberFunctor x)

private abbrev GMod := (ContinuousGAddCommGrp.isFinite.{u + 1, u + 1}
  (EtaleFundamentalGroup X.1 x)).FullSubcategory

private theorem stalkCounit_set_map {A A' : GMod B X (x := x)} (f : A ⟶ A') :
    (sheafCompose _ (forget AddCommGrpCat.{u + 1})).map
        (((canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x).inverse.map f).hom) ≫
      eqToHom (sheafCompose_forget_finiteLocallyConstantAbelianEquivalenceOfSetEquivalence_inverse_obj
        _ (canonicalFiniteLocallyConstantSetsEquivalence B X x) A') =
    eqToHom (sheafCompose_forget_finiteLocallyConstantAbelianEquivalenceOfSetEquivalence_inverse_obj
        _ (canonicalFiniteLocallyConstantSetsEquivalence B X x) A) ≫
      ((canonicalFiniteLocallyConstantSetsEquivalence B X x).inverse.map
        (finiteGModuleCommGrpMap f).hom.hom.hom).hom := by
  ext U a
  exact finiteLocallyConstantInverseObjIso_hom_app_map _ _ f U a

private theorem stalkCounit_fiber_map
    {A A' : (ContinuousGSet.isFinite.{u+1, u+1} (EtaleFundamentalGroup X.1 x)).FullSubcategory}
    (f : A ⟶ A')
    (z : (etaleStalkFunctor.{u, u+1} B X.1 X.2 s).obj
      ((canonicalFiniteLocallyConstantSetsEquivalence B X x).inverse.obj A).obj) :
    fiberCounit (ω := etaleStalkFunctor.{u, u+1} B X.1 X.2 s)
      (finiteLocallyConstantStalkForgetIso B X t) A'
      ((etaleStalkFunctor.{u, u+1} B X.1 X.2 s).map
        ((canonicalFiniteLocallyConstantSetsEquivalence B X x).inverse.map f).hom z) =
      (finiteGSetForget.{u, u+1} _).map f
        (fiberCounit (ω := etaleStalkFunctor.{u, u+1} B X.1 X.2 s)
          (finiteLocallyConstantStalkForgetIso B X t) A z) := by
  let e := canonicalFiniteLocallyConstantSetsEquivalence B X x
  let Φ := finiteGSetForget.{u, u+1} (EtaleFundamentalGroup X.1 x)
  have h₁ := types_congr_hom ((finiteLocallyConstantStalkForgetIso B X t).hom.naturality
    (e.inverse.map f)) z
  have h₂ := types_congr_hom (congrArg Φ.map (e.counitIso.hom.naturality f))
    ((finiteLocallyConstantStalkForgetIso B X t).hom.app (e.inverse.obj A) z)
  rw [Functor.map_comp, Functor.map_comp] at h₂
  exact (congrArg (Φ.map (e.counitIso.hom.app A')) h₁).trans h₂

private theorem abelianStalkCounit_naturality
    {A A' : GMod B X (x := x)} (f : A ⟶ A')
    (z : (abelianEtaleStalkFunctor.{u, u + 1} B X.1 X.2 s).obj
      ((canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x).inverse.obj A).obj) :
    finiteLocallyConstantAbelianStalkCounit B X t A'
      ((abelianEtaleStalkFunctor.{u, u + 1} B X.1 X.2 s).map
        ((canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x).inverse.map f).hom z) =
      f.hom.hom.hom.hom.hom (finiteLocallyConstantAbelianStalkCounit B X t A z) := by
  let η := abelianEtaleStalkForgetIso.{u, u+1} B X.1 X.2 s
  let F := etaleStalkFunctor.{u, u+1} B X.1 X.2 s
  let e := canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x
  have h₁ := types_congr_hom (η.inv.naturality (e.inverse.map f).hom) z
  have h₂ := types_congr_hom (congrArg F.map (stalkCounit_set_map B X f))
    (η.inv.app _ z)
  simp only [Functor.map_comp, types_comp_apply] at h₂
  unfold finiteLocallyConstantAbelianStalkCounit
  rw [← finiteGModuleCommGrpCounit_map f, ← stalkCounit_fiber_map B X t (finiteGModuleCommGrpMap f).hom.hom.hom]
  apply congrArg
  apply congrArg
  exact ((congrArg (F.map _) h₁).trans h₂).trans
    (types_congr_hom (F.map_comp _ _) _)

/-- The set-valued stalk counit of a finite abelian local system preserves addition. -/
theorem finiteLocallyConstantAbelianStalkCounit_add
    (A : (ContinuousGAddCommGrp.isFinite.{u + 1, u + 1}
      (EtaleFundamentalGroup X.1 x)).FullSubcategory)
    (v w : (abelianEtaleStalkFunctor.{u, u + 1} B X.1 X.2 s).obj
      ((canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x).inverse.obj A).obj) :
    finiteLocallyConstantAbelianStalkCounit B X t A (v + w) =
      finiteLocallyConstantAbelianStalkCounit B X t A v +
        finiteLocallyConstantAbelianStalkCounit B X t A w := by
  let e := canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x
  let F := e.inverse ⋙ ObjectProperty.ι _ ⋙ abelianEtaleStalkFunctor.{u, u+1} B X.1 X.2 s
  let H := (ContinuousGAddCommGrp.isFinite.{u+1, u+1} (EtaleFundamentalGroup X.1 x)).ι ⋙
    ContinuousGAddCommGrp.forget (EtaleFundamentalGroup X.1 x)
  let η : F ⋙ forget AddCommGrpCat ≅ H ⋙ forget AddCommGrpCat := NatIso.ofComponents
    (fun A => (Equiv.ofBijective (finiteLocallyConstantAbelianStalkCounit B X t A)
      (finiteLocallyConstantAbelianStalkCounit_bijective B X t A)).toIso)
    (fun {A A'} f => by ext z; exact abelianStalkCounit_naturality B X t f z)
  have : H.Additive := ⟨rfl⟩
  have : HasBinaryProducts (GMod B X (x := x)) :=
    Adjunction.hasLimitsOfShape_of_equivalence e.inverse
  have : HasBinaryBiproducts (GMod B X (x := x)) := .of_hasBinaryProducts
  exact natIsoForget_add η A v w

/-- The comparison used to evaluate the stalk of a bilinear tensor pairing preserves sums. -/
theorem lisseEtaleSheafStalkCounit_add (x : GeometricPoint X.1) (Λ : Type) [CommRing Λ] [Finite Λ]
    {s : GeometricPoint X.1} (t : finiteEtaleFiberFunctor s ≅ finiteEtaleFiberFunctor x)
    (P : FiniteTypeContinuousModule.{0, u+1, u+1} Λ (EtaleFundamentalGroup X.1 x))
    (v w : (Scheme.pointSmallEtale s.hom).sheafFiber (A := ModuleCat.{u+1} Λ) |>.obj
      ((lisseEtaleSheaf B X x Λ).obj P)) :
    lisseEtaleSheafStalkCounit B X x Λ t P (v + w) =
      lisseEtaleSheafStalkCounit B X x Λ t P v +
        lisseEtaleSheafStalkCounit B X x Λ t P w := by
  simp only [lisseEtaleSheafStalkCounit, map_add]
  exact finiteLocallyConstantAbelianStalkCounit_add B X t _ _ _

end Stacks.EtaleCohomology
