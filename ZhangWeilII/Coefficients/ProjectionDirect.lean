module

public import ZhangWeilII.Coefficients.ProjectionPairing

/-! # Naturality of the projection formula for a monoidal left adjoint -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Monoidal]

private theorem tensorEvaluation_naturality {X Y N K : D} (f : X ⟶ Y)
    (e : N ⊗ K ⟶ 𝟙_ D) :
    (α_ X N K).hom ≫ X ◁ e ≫ (ρ_ X).hom ≫ f =
      f ▷ N ▷ K ≫ (α_ Y N K).hom ≫ Y ◁ e ≫ (ρ_ Y).hom := by
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- The inverse projection map is adjoint to the counit tensored with the identity. -/
theorem tensorRightProjectionIso_inv_app_eq (M : D) (N K : C) [ExactPairing K N] :
    (adj.tensorRightProjectionIso N K).inv.app M =
      adj.homEquiv _ _ (δ F (G.obj M) N ≫ adj.counit.app M ▷ F.obj N) := by
  let := ExactPairing.map F K N
  let A := adj.comp (tensorRightAdjunction (F.obj K) (F.obj N))
  let B := ((tensorRightAdjunction K N).comp adj).ofNatIsoLeft (tensorRightCompIso F K)
  change (B.rightAdjointUniq A).hom.app M = _
  apply (A.homEquiv _ _).symm.injective
  rw [homEquiv_symm_rightAdjointUniq_hom_app]
  simp only [A, comp_homEquiv, Equiv.symm_trans_apply]
  simp only [B, ofNatIsoLeft, NatTrans.comp_app, Functor.whiskerLeft_app, comp_counit_app]
  simp only [tensorRightAdjunction, mkOfHomEquiv_homEquiv]
  change μ F (G.obj M ⊗ N) K ≫ F.map (𝟙 (G.obj M ⊗ N) ▷ K ≫
      (α_ _ _ _).hom ≫ _ ◁ ε_ K N ≫ (ρ_ _).hom) ≫ adj.counit.app M =
    (tensorRightHomEquiv _ (F.obj K) (F.obj N) M).symm
      ((adj.homEquiv (G.obj M ⊗ N) (M ⊗ F.obj N)).symm
        (adj.homEquiv _ _ (δ F (G.obj M) N ≫ adj.counit.app M ▷ F.obj N)))
  rw [Equiv.symm_apply_apply]
  simp only [id_whiskerRight, Category.id_comp]
  rw [← Category.assoc, Functor.Monoidal.map_tensorRightEvaluation]
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk, comp_whiskerRight, Category.assoc]
  exact congrArg (_ ≫ ·) (tensorEvaluation_naturality (adj.counit.app M) (μ F N K ≫ F.map (ε_ K N) ≫ η F))

/-- Naturality of the projection formula in the dualizable tensor factor. -/
theorem tensorRightProjectionIso_hom_naturality_right (M : D)
    {N P : C} (K L : C) [ExactPairing K N] [ExactPairing L P] (b : N ⟶ P) :
    G.map (M ◁ F.map b) ≫ (adj.tensorRightProjectionIso P L).hom.app M =
      (adj.tensorRightProjectionIso N K).hom.app M ≫ G.obj M ◁ b := by
  let i := (adj.tensorRightProjectionIso N K).app M
  let j := (adj.tensorRightProjectionIso P L).app M
  change _ ≫ j.hom = i.hom ≫ _
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  change (adj.tensorRightProjectionIso N K).inv.app M ≫ _ =
    _ ≫ (adj.tensorRightProjectionIso P L).inv.app M
  rw [tensorRightProjectionIso_inv_app_eq, tensorRightProjectionIso_inv_app_eq]
  symm
  apply adj.homEquiv_naturality_left_square (G.obj M ◁ b) _ _ (M ◁ F.map b)
  rw [← δ_natural_right_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (whisker_exchange (adj.counit.app M) (F.map b))

end CategoryTheory.Adjunction
