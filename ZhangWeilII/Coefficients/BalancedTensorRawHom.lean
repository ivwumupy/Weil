module

public import ZhangWeilII.Kunneth.TensorFlat
public import ZhangWeilII.Main.Instances
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.SmallEtaleSitePresentation

/-! # Finiteness of the maps between two levels of lisse sheaves -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.LAdicTower AlgebraicGeometry
  AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.ConstantSheaf Stacks.GroupCohomology

universe u

namespace ZhangWeilII.Coefficients

variable {B : BigEtaleSite.{u}} {X : B.Scheme} [ConnectedSpace X.1]

/-- On a connected scheme a map between two finite locally constant module sheaves is
determined by its map of finite modules under the fundamental group equivalence. -/
theorem finite_hom_of_isFiniteTypeLocallyConstant (x : GeometricPoint X.1)
    (Λ : Type) [Ring Λ] [Finite Λ] {P Q : EtaleModules.{u, 0} Λ X.1}
    (hP : IsFiniteTypeLocallyConstant Λ X.1.smallEtaleTopology P)
    (hQ : IsFiniteTypeLocallyConstant Λ X.1.smallEtaleTopology Q) : Finite (P ⟶ Q) := by
  let E := finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite B X x Λ
  have finiteHom (A D : FiniteTypeContinuousModule.{0, u+1, u+1} Λ (EtaleFundamentalGroup X.1 x)) :
      Finite (A ⟶ D) := by
    have : Module.Finite Λ A.obj.obj.obj.V := A.property
    have : Module.Finite Λ D.obj.obj.obj.V := D.property
    have : Finite A.obj.obj.obj.V := Module.finite_of_finite Λ
    have : Finite D.obj.obj.obj.V := Module.finite_of_finite Λ
    refine Finite.of_injective
      (fun f : A ⟶ D => (fun a : A.obj.obj.obj.V => f.hom.hom.hom.hom.hom a)) ?_
    intro f g h
    apply InducedCategory.hom_ext
    apply InducedCategory.hom_ext
    apply InducedCategory.hom_ext
    exact Action.hom_ext _ _ (ModuleCat.hom_ext (DFunLike.coe_injective h))
  have := finiteHom (E.functor.obj ⟨P, hP⟩) (E.functor.obj ⟨Q, hQ⟩)
  exact Finite.of_injective
    (fun f : P ⟶ Q => E.functor.map (ObjectProperty.homMk (X := ⟨P, hP⟩) (Y := ⟨Q, hQ⟩) f))
    (fun _ _ h => congrArg InducedCategory.Hom.hom (E.functor.map_injective h))

attribute [local instance] isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over
  hasWeakSheafify

/-- The Hom set of two levels of lisse sheaves stays finite after restricting scalars
from `ℤ/ℓⁿ⁺¹` to `ℤ_ℓ`. -/
theorem finite_hom_padicTower_of_isLisse (x : GeometricPoint X.1) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsNoetherian X.1] (F G : LAdicSheaf.{u, u+1} B X ℓ) (hF : F.IsLisse) (hG : G.IsLisse)
    (n : ℕ) : Finite (towerObj (LAdicSheaf.padicTower B X ℓ F) n ⟶
      towerObj (LAdicSheaf.padicTower B X ℓ G) n) := by
  let R := ZMod (ℓ ^ (n + 1))
  have h (A : LAdicSheaf.{u, u+1} B X ℓ) (hA : A.IsLisse) :
      IsFiniteTypeLocallyConstant R X.1.smallEtaleTopology (LAdicSheaf.etaleLevel B X ℓ A n) :=
    (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_functor_iff B X R _).2
      (LAdicSheaf.isFiniteTypeLocallyConstant_level_of_isLisse A hA n)
  have := finite_hom_of_isFiniteTypeLocallyConstant x R (h F hF) (h G hG)
  let H := Bridge.etaleModuleRestrictScalarsFullyFaithful (Bridge.toZModPow_surjective ℓ n) X.1
  exact Finite.of_equiv _ (H.homEquiv.trans
    ((restrictScalarsEtaleLevelIso F n).homCongr (restrictScalarsEtaleLevelIso G n)))

end ZhangWeilII.Coefficients
