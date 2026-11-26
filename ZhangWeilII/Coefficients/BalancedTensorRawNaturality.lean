module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseEtaleSheafTensorNaturality

/-! # Naturality of the tensor pairing for finite lisse sheaves -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry Opposite
  Stacks.ConstantSheaf Stacks.GroupCohomology Stacks.EtaleCohomology

universe u

namespace ZhangWeilII.Coefficients

local instance (Λ : Type) [Ring Λ] : HasLimitsOfSize.{u, u} (ModuleCat.{u + 1} Λ) :=
  ModuleCat.hasLimitsOfSize.{u, u, u + 1, 0}

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules

variable (B : BigEtaleSite.{u}) (X : B.Scheme) [ConnectedSpace X.1] (x : GeometricPoint X.1)
  (Λ : Type) [CommRing Λ] [Finite Λ]
  {P P' Q Q' R R' : FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ (EtaleFundamentalGroup X.1 x)}
  (μ : P.obj.obj.obj.V →ₗ[Λ] Q.obj.obj.obj.V →ₗ[Λ] R.obj.obj.obj.V)
  (hμ : ∀ (g : EtaleFundamentalGroup X.1 x) (a : P.obj.obj.obj.V) (b : Q.obj.obj.obj.V),
    μ ((P.obj.obj.obj.ρ g).asHom.hom a) ((Q.obj.obj.obj.ρ g).asHom.hom b) =
      (R.obj.obj.obj.ρ g).asHom.hom (μ a b))

/-- Postcomposition of a finite equivariant pairing induces postcomposition of its
lisse sheaf morphism. -/
theorem lisseEtaleSheafTensorHom_comp (c : R ⟶ R')
    (ν : P.obj.obj.obj.V →ₗ[Λ] Q.obj.obj.obj.V →ₗ[Λ] R'.obj.obj.obj.V)
    (hν : ∀ (g : EtaleFundamentalGroup X.1 x) (a : P.obj.obj.obj.V) (b : Q.obj.obj.obj.V),
      ν ((P.obj.obj.obj.ρ g).asHom.hom a) ((Q.obj.obj.obj.ρ g).asHom.hom b) =
        (R'.obj.obj.obj.ρ g).asHom.hom (ν a b))
    (h : ∀ a b, ν a b = c.hom.hom.hom.hom.hom (μ a b)) :
    lisseEtaleSheafTensorHom B X x Λ μ hμ ≫ (lisseEtaleSheaf B X x Λ).map c =
      lisseEtaleSheafTensorHom B X x Λ ν hν := by
  let E := SmallEtale.sheafEquiv B X.1 X.2 (ModuleCat.{u + 1} Λ)
  let G := SmallEtale.toEtaleSite B X.1 X.2
  let S := lisseSheaf B X x Λ
  let T := lisseEtaleSheaf B X x Λ
  have hpair (U : (SmallEtale B X.1 X.2)ᵒᵖ) (a : (S.obj P).obj.obj U) (b : (S.obj Q).obj.obj U) :
      ((S.map c).hom.app U).hom (lisseSheafBilinear B X x Λ μ hμ U a b) =
        lisseSheafBilinear B X x Λ ν hν U a b :=
    map_finiteLocallyConstantPairing (SmallEtale.topology B X.1 X.2)
      (canonicalFiniteLocallyConstantSetsEquivalence B X x)
      ((finiteTypeContinuousModuleForgetAbelian Λ (EtaleFundamentalGroup X.1 x)).map c)
      (finiteTypeContinuousModuleBilinearAddHom Λ μ) hμ
      (finiteTypeContinuousModuleBilinearAddHom Λ ν) hν h U a b
  have hsub (U : (SmallEtale B X.1 X.2)ᵒᵖ) (a : (T.obj P).obj.obj (G.op.obj U))
      (b : (T.obj Q).obj.obj (G.op.obj U)) :
      ((T.map c).hom.app (G.op.obj U)).hom (lisseEtaleSheafSubsiteBilinear B X x Λ μ hμ U a b) =
        lisseEtaleSheafSubsiteBilinear B X x Λ ν hν U a b := by
    let a' := ((E.unitInv.app (S.obj P)).hom.app U).hom a
    let b' := ((E.unitInv.app (S.obj Q)).hom.app U).hom b
    change ((T.map c).hom.app (G.op.obj U)).hom
      (((E.unit.app (S.obj R)).hom.app U).hom (lisseSheafBilinear B X x Λ μ hμ U a' b')) =
      ((E.unit.app (S.obj R')).hom.app U).hom (lisseSheafBilinear B X x Λ ν hν U a' b')
    have hnat := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun k => k.hom) (E.unit.naturality (S.map c))) U)
      (lisseSheafBilinear B X x Λ μ hμ U a' b')
    exact hnat.symm.trans (congrArg ((E.unit.app (S.obj R')).hom.app U).hom (hpair U a' b'))
  simp only [lisseEtaleSheafTensorHom, Sheaf.tensorDesc, Category.assoc,
    ← Adjunction.homEquiv_naturality_right_symm]
  apply congrArg (_ ≫ ·)
  apply congrArg (_ ≫ ·)
  apply congrArg _
  let A := (T.obj P).obj ⊗ (T.obj Q).obj
  have hext (f g : A ⟶ (T.obj R').obj) (hfg : Functor.whiskerLeft G.op f =
      Functor.whiskerLeft G.op g) : f = g := by
    rw [← Functor.IsCoverDense.sheafHom_eq (ℱ' := T.obj R') G f,
      ← Functor.IsCoverDense.sheafHom_eq (ℱ' := T.obj R') G g, hfg]
  apply hext
  ext U : 2
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  change ((T.map c).hom.app (G.op.obj U)).hom (lisseEtaleSheafBilinear B X x Λ μ hμ (G.op.obj U) a b)
    = lisseEtaleSheafBilinear B X x Λ ν hν (G.op.obj U) a b
  simpa only [G, lisseEtaleSheafBilinear, Sheaf.denseExtensionBilinear_apply] using hsub U a b

/-- The morphism of finite lisse sheaves associated to a bilinear pairing is natural
in both tensor factors and in the output representation. -/
theorem lisseEtaleSheafTensorHom_natural (a : P ⟶ P') (b : Q ⟶ Q') (c : R ⟶ R')
    (μ' : P'.obj.obj.obj.V →ₗ[Λ] Q'.obj.obj.obj.V →ₗ[Λ] R'.obj.obj.obj.V)
    (hμ' : ∀ (g : EtaleFundamentalGroup X.1 x) (p : P'.obj.obj.obj.V) (q : Q'.obj.obj.obj.V),
      μ' ((P'.obj.obj.obj.ρ g).asHom.hom p) ((Q'.obj.obj.obj.ρ g).asHom.hom q) =
        (R'.obj.obj.obj.ρ g).asHom.hom (μ' p q))
    (h : ∀ p q, μ' (a.hom.hom.hom.hom.hom p) (b.hom.hom.hom.hom.hom q) =
      c.hom.hom.hom.hom.hom (μ p q)) :
    ((lisseEtaleSheaf B X x Λ).map a ⊗ₘ (lisseEtaleSheaf B X x Λ).map b) ≫
      lisseEtaleSheafTensorHom B X x Λ μ' hμ' =
      lisseEtaleSheafTensorHom B X x Λ μ hμ ≫ (lisseEtaleSheaf B X x Λ).map c := by
  let ν := μ.compr₂ c.hom.hom.hom.hom.hom
  have hν : ∀ (g : EtaleFundamentalGroup X.1 x) (p : P.obj.obj.obj.V) (q : Q.obj.obj.obj.V),
      ν ((P.obj.obj.obj.ρ g).asHom.hom p) ((Q.obj.obj.obj.ρ g).asHom.hom q) =
        (R'.obj.obj.obj.ρ g).asHom.hom (ν p q) := by
    intro g p q
    change c.hom.hom.hom.hom.hom (μ _ _) = _
    rw [hμ]
    exact ConcreteCategory.congr_hom (c.hom.hom.hom.comm g) _
  let β := μ'.compl₂ b.hom.hom.hom.hom.hom
  have hβ : ∀ (g : EtaleFundamentalGroup X.1 x) (p : P'.obj.obj.obj.V) (q : Q.obj.obj.obj.V),
      β ((P'.obj.obj.obj.ρ g).asHom.hom p) ((Q.obj.obj.obj.ρ g).asHom.hom q) =
        (R'.obj.obj.obj.ρ g).asHom.hom (β p q) := by
    intro g p q
    change μ' _ (b.hom.hom.hom.hom.hom ((Q.obj.obj.obj.ρ g).asHom.hom q)) = _
    rw [show b.hom.hom.hom.hom.hom ((Q.obj.obj.obj.ρ g).asHom.hom q) =
      (Q'.obj.obj.obj.ρ g).asHom.hom (b.hom.hom.hom.hom.hom q) from
      ConcreteCategory.congr_hom (b.hom.hom.hom.comm g) q, hμ']
    rfl
  let T := lisseEtaleSheaf B X x Λ
  have hright : T.obj P' ◁ T.map b ≫ lisseEtaleSheafTensorHom B X x Λ μ' hμ' =
      lisseEtaleSheafTensorHom B X x Λ β hβ := by
    rw [lisseEtaleSheafTensorHom, lisseEtaleSheafTensorHom, Sheaf.whiskerLeft_tensorDesc]
    congr 1
    exact funext (lisseEtaleSheafBilinear_map_right B X x Λ μ' hμ' b β hβ (fun _ _ => rfl))
  have hleft : T.map a ▷ T.obj Q ≫ lisseEtaleSheafTensorHom B X x Λ β hβ =
      lisseEtaleSheafTensorHom B X x Λ ν hν := by
    rw [lisseEtaleSheafTensorHom, lisseEtaleSheafTensorHom, Sheaf.whiskerRight_tensorDesc]
    congr 1
    exact funext (lisseEtaleSheafBilinear_map_left B X x Λ β hβ a ν hν (fun p q => (h p q).symm))
  exact (MonoidalCategory.tensorHom_def_assoc _ _ _).trans <|
    (congrArg (T.map a ▷ T.obj Q ≫ ·) hright).trans <| hleft.trans
      (lisseEtaleSheafTensorHom_comp B X x Λ μ hμ c ν hν (fun _ _ => rfl)).symm

end ZhangWeilII.Coefficients
