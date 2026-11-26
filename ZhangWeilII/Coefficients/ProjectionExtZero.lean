module

public import StacksFrontier.CategoryTheory.Monoidal.RigidProjectionFormula

/-! # Second-variable naturality of the left-adjoint projection formula -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalCategory C] [MonoidalCategory D]

private theorem map_tensorRightAdjunction_unit (R : D ⥤ C) [R.Monoidal]
    (X N P : D) [ExactPairing N P] :
    letI := ExactPairing.map R N P
    (tensorRightAdjunction (R.obj N) (R.obj P)).unit.app (R.obj X) ≫
      μ R X N ▷ R.obj P =
        R.map ((tensorRightAdjunction N P).unit.app X) ≫ δ R (X ⊗ N) P := by
  let := ExactPairing.map R N P
  simp only [tensorRightAdjunction, mkOfHomEquiv_unit_app, tensorRightHomEquiv,
    Equiv.coe_fn_mk, ExactPairing.map_coevaluation,
    Functor.map_comp, Category.assoc]
  rw [Functor.Monoidal.map_rightUnitor_inv R X, Functor.Monoidal.map_whiskerLeft R X (η_ N P),
    Functor.Monoidal.map_associator_inv R X N P]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp,
    Functor.Monoidal.μ_δ_assoc]
  simp

variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [R.Monoidal]

/-- Under adjunction, the projection is the unit tensored with the coefficient object,
followed by the tensor structure map of the monoidal right adjoint. -/
theorem homEquiv_tensorRightProjectionIsoOfMonoidalRight_hom_app
    (M : C) (N P : D) [ExactPairing N P] :
    adj.homEquiv (M ⊗ R.obj N) (L.obj M ⊗ N)
        ((adj.tensorRightProjectionIsoOfMonoidalRight N P).hom.app M) =
      adj.unit.app M ▷ R.obj N ≫ μ R (L.obj M) N := by
  let := ExactPairing.map R N P
  let t := tensorRightAdjunction (R.obj N) (R.obj P)
  let s := tensorRightAdjunction N P
  apply (t.homEquiv M _).injective
  have h := homEquiv_leftAdjointUniq_hom_app (t.comp adj)
    ((adj.comp s).ofNatIsoRight (tensorRightCompIso R P)) M
  rw [comp_homEquiv] at h
  change t.homEquiv _ _ (adj.homEquiv _ _ _) = _ at h
  refine h.trans ?_
  change ((adj.comp s).unit.app M ≫ δ R (L.obj M ⊗ N) P) = _
  rw [comp_unit_app, Category.assoc, t.homEquiv_naturality_right]
  change _ = t.homEquiv _ _ ((tensorRight (R.obj N)).map (adj.unit.app M)) ≫ _
  rw [t.homEquiv_unit, t.unit_naturality (adj.unit.app M)]
  change _ = (adj.unit.app M ≫ t.unit.app (R.obj (L.obj M))) ≫ μ R (L.obj M) N ▷ R.obj P
  rw [Category.assoc, map_tensorRightAdjunction_unit R (L.obj M) N P]

/-- The left-adjoint projection formula commutes with every morphism between
objects admitting right duals. -/
@[reassoc]
theorem tensorRightProjectionIsoOfMonoidalRight_hom_naturality_right
    (M : C) {N₁ N₂ : D} (P₁ P₂ : D) [ExactPairing N₁ P₁] [ExactPairing N₂ P₂]
    (b : N₁ ⟶ N₂) :
    L.map (M ◁ R.map b) ≫ (adj.tensorRightProjectionIsoOfMonoidalRight N₂ P₂).hom.app M =
      (adj.tensorRightProjectionIsoOfMonoidalRight N₁ P₁).hom.app M ≫ L.obj M ◁ b := by
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  change M ◁ R.map b ≫ adj.homEquiv (M ⊗ R.obj N₂) (L.obj M ⊗ N₂) _ =
    adj.homEquiv (M ⊗ R.obj N₁) (L.obj M ⊗ N₁) _ ≫ _
  rw [homEquiv_tensorRightProjectionIsoOfMonoidalRight_hom_app adj M N₂ P₂,
    homEquiv_tensorRightProjectionIsoOfMonoidalRight_hom_app adj M N₁ P₁,
    Category.assoc, whisker_exchange_assoc]
  exact congrArg (adj.unit.app M ▷ R.obj N₁ ≫ ·) (μ_natural_right R (L.obj M) b)

end CategoryTheory.Adjunction
