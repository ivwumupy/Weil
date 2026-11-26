module

public import ZhangWeilII.Coefficients.BalancedTensorRawCounit

/-! # Tensor products of finite monodromy modules on the small étale site -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
  Stacks.ConstantSheaf Stacks.GroupCohomology

universe u

namespace ZhangWeilII.Coefficients

open Stacks.EtaleCohomology

local instance (Λ : Type) [Ring Λ] : HasLimitsOfSize.{u,u} (ModuleCat.{u+1} Λ) :=
  ModuleCat.hasLimitsOfSize.{u,u,u+1,0}

local instance (Λ : Type) [Ring Λ] : HasColimitsOfSize.{u,u} (ModuleCat.{u+1} Λ) :=
  ModuleCat.hasColimitsOfSize.{u+1,0,u,u} Λ

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  AlgebraicGeometry.moduleCat_preservesColimits_tensorLeft
  AlgebraicGeometry.moduleCat_preservesColimits_tensorRight

variable (B : BigEtaleSite.{u}) (X : B.Scheme) [ConnectedSpace X.1] (x : GeometricPoint X.1)
  (Λ : Type) [CommRing Λ] [Finite Λ]
  {P Q R : FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ (EtaleFundamentalGroup X.1 x)}
  (μ : P.obj.obj.obj.V →ₗ[Λ] Q.obj.obj.obj.V →ₗ[Λ] R.obj.obj.obj.V)
  (hμ : ∀ (g : EtaleFundamentalGroup X.1 x) (a : P.obj.obj.obj.V) (b : Q.obj.obj.obj.V),
    μ ((P.obj.obj.obj.ρ g).asHom.hom a) ((Q.obj.obj.obj.ρ g).asHom.hom b) =
      (R.obj.obj.obj.ρ g).asHom.hom (μ a b))

/-- An equivariant bilinear pairing whose linearization is an equivalence induces an
isomorphism of lisse sheaves, by computing on all geometric stalks. -/
theorem isIso_lisseEtaleSheafTensorHom_of_bijective
    (h : Function.Bijective (TensorProduct.lift μ)) :
    IsIso (lisseEtaleSheafTensorHom B X x Λ μ hμ) := by
  refine isIso_of_forall_isIso_etaleModuleSheafFiber_map _ fun s => ?_
  obtain ⟨t⟩ := nonempty_finiteEtaleFiberFunctorIso (X := X.1) (x := s) (x' := x)
  let Φ := (Scheme.pointSmallEtale s.hom).sheafFiber (A := ModuleCat.{u + 1} Λ)
  let m := Functor.LaxMonoidal.μ Φ ((lisseEtaleSheaf B X x Λ).obj P)
    ((lisseEtaleSheaf B X x Λ).obj Q) ≫ Φ.map (lisseEtaleSheafTensorHom B X x Λ μ hμ)
  have : Module.Finite Λ P.obj.obj.obj.V := P.property
  have : Module.Finite Λ Q.obj.obj.obj.V := Q.property
  have : Finite (TensorProduct Λ P.obj.obj.obj.V Q.obj.obj.obj.V) := Module.finite_of_finite Λ
  let eP := (lisseEtaleSheafModuleFiberIso B X x Λ t P).toLinearEquiv
  let eQ := (lisseEtaleSheafModuleFiberIso B X x Λ t Q).toLinearEquiv
  let eR := (lisseEtaleSheafModuleFiberIso B X x Λ t R).toLinearEquiv
  let eT := TensorProduct.congr eP eQ
  have : Finite ((Φ.obj ((lisseEtaleSheaf B X x Λ).obj P) ⊗
      Φ.obj ((lisseEtaleSheaf B X x Λ).obj Q) : ModuleCat.{u + 1} Λ)) :=
    Finite.of_equiv _ eT.toEquiv.symm
  let cR := lisseEtaleSheafStalkCounit B X x Λ t R
  have hsurj (v : TensorProduct Λ P.obj.obj.obj.V Q.obj.obj.obj.V) :
      ∃ w, cR (m.hom w) = TensorProduct.lift μ v := by
    induction v with
    | tmul a b =>
      obtain ⟨a', rfl⟩ := (lisseEtaleSheafStalkCounit_bijective B X x Λ t P).surjective a
      obtain ⟨b', rfl⟩ := (lisseEtaleSheafStalkCounit_bijective B X x Λ t Q).surjective b
      exact ⟨a' ⊗ₜ b', lisseEtaleSheafStalkCounit_tensorHom B X x Λ t μ hμ a' b'⟩
    | add z w hz hw =>
      obtain ⟨a, ha⟩ := hz
      obtain ⟨b, hb⟩ := hw
      refine ⟨a + b, ?_⟩
      rw [m.hom.map_add, (TensorProduct.lift μ).map_add]
      exact (lisseEtaleSheafStalkCounit_add B X x Λ t R _ _).trans (congrArg₂ (· + ·) ha hb)
  have hs : Function.Surjective m.hom := fun z => by
    obtain ⟨v, hv⟩ := h.surjective (cR z)
    obtain ⟨w, hw⟩ := hsurj v
    exact ⟨w, (lisseEtaleSheafStalkCounit_bijective B X x Λ t R).injective (hw.trans hv)⟩
  have hb := hs.bijective_of_nat_card_le <|
    (Nat.card_congr eT.toEquiv).trans_le
      (((Nat.card_congr (LinearEquiv.ofBijective _ h).toEquiv).trans
        (Nat.card_congr eR.toEquiv).symm).le)
  have : IsIso m := (ConcreteCategory.isIso_iff_bijective m).2 hb
  exact IsIso.of_isIso_comp_left (Functor.LaxMonoidal.μ Φ ((lisseEtaleSheaf B X x Λ).obj P)
    ((lisseEtaleSheaf B X x Λ).obj Q)) _

end ZhangWeilII.Coefficients
