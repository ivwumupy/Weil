module

public import StacksFrontier.CategoryTheory.Monoidal.RigidProjectionFormula

/-! # Transport of the evaluation map used in the projection formula -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Functor.Monoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- A monoidal functor intertwines the counit of a tensor adjunction with
evaluation against the image pairing. -/
theorem map_tensorRightEvaluation (F : C ⥤ D) [F.Monoidal] (M N K : C) [ExactPairing K N] :
    μ F (M ⊗ N) K ≫ F.map ((α_ M N K).hom ≫ M ◁ ε_ K N ≫ (ρ_ M).hom) =
      δ F M N ▷ F.obj K ≫ (α_ (F.obj M) (F.obj N) (F.obj K)).hom ≫
        F.obj M ◁ (μ F N K ≫ F.map (ε_ K N) ≫ η F) ≫ (ρ_ (F.obj M)).hom := by
  simp only [Functor.map_comp, map_associator, map_whiskerLeft, map_rightUnitor,
    Category.assoc, μ_δ_assoc, MonoidalCategory.whiskerLeft_comp]

end CategoryTheory.Functor.Monoidal
