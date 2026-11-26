module

public import ZhangWeilII.Kunneth.TowerAlgebra

/-!
# Coefficient actions on the Künneth injection

The maps at a fixed truncation can be chosen simultaneously equivariant for Frobenius and
for endomorphisms arising from the coefficient ring. The maps for different truncations need
not agree. The finite inverse limit preserves all these equivariances.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct Stacks.EtaleCohomology

namespace ZhangWeilII

universe v

variable {R : Type*} [Ring R] {D T : ℕᵒᵖ ⥤ ModuleCat.{v} R} (FD : D ⟶ D) (FT : T ⟶ T)
  (P : ∀ m : ℕ, (D.obj (op m) ⟶ T.obj (op m)) → Prop)

private def constrainedTowerHomSystem : ℕᵒᵖ ⥤ Type v where
  obj M := {ϑ : ∀ m : ℕ, m ≤ M.unop → (D.obj (op m) ⟶ T.obj (op m)) //
    IsTruncatedTowerHom FD FT M.unop ϑ ∧ ∀ m hm, P m (ϑ m hm)}
  map {M M'} f := ↾(fun ϑ => ⟨fun m hm => ϑ.1 m (hm.trans (leOfHom f.unop)),
    ⟨⟨fun m hm => ϑ.2.1.injective m _, fun m hm => ϑ.2.1.comm m _,
      fun m hm => ϑ.2.1.equivariant m _⟩, fun m hm => ϑ.2.2 m _⟩⟩)
  map_id M := by ext ϑ; rfl
  map_comp f g := by ext ϑ; rfl

/-- An injective equivariant map of finite towers satisfying any prescribed levelwise
condition, given such maps on all finite truncations. -/
theorem exists_towerHom_of_levelwise_condition
    (hD : ∀ m : ℕ, Finite (D.obj (op m))) (hT : ∀ m : ℕ, Finite (T.obj (op m)))
    (h : ∀ M : ℕ, ∃ ϑ : ∀ m : ℕ, m ≤ M → (D.obj (op m) ⟶ T.obj (op m)),
      IsTruncatedTowerHom FD FT M ϑ ∧ ∀ m hm, P m (ϑ m hm)) :
    ∃ ϑ : D ⟶ T, (∀ m : ℕ, Function.Injective (ϑ.app (op m))) ∧ FD ≫ ϑ = ϑ ≫ FT ∧
      ∀ m : ℕ, P m (ϑ.app (op m)) := by
  let S := constrainedTowerHomSystem FD FT P
  have homFinite (m : ℕ) : Finite (D.obj (op m) ⟶ T.obj (op m)) := by
    have := hD m
    have := hT m
    exact Finite.of_injective (fun f : D.obj (op m) ⟶ T.obj (op m) => (f.hom : _ → _))
      (fun f g hfg => ModuleCat.hom_ext (DFunLike.coe_injective hfg))
  have (M : ℕᵒᵖ) : Finite (S.obj M) :=
    Finite.of_injective (fun (ϑ : S.obj M) (m : Fin (M.unop + 1)) =>
      ϑ.val m.val (Nat.lt_succ_iff.1 m.isLt)) (fun _ _ hϑ => Subtype.ext
        (funext fun m => funext fun hm => congrFun hϑ ⟨m, Nat.lt_succ_iff.2 hm⟩))
  have (M : ℕᵒᵖ) : Nonempty (S.obj M) := by
    obtain ⟨ϑ, hϑ⟩ := h M.unop
    exact ⟨⟨ϑ, hϑ⟩⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system S
  let ϑ (m : ℕ) := (s (op m)).val m le_rfl
  have comm (m : ℕ) : D.map (homOfLE (Nat.le_succ m)).op ≫ ϑ m =
      ϑ (m + 1) ≫ T.map (homOfLE (Nat.le_succ m)).op := by
    have res : (s (op (m + 1))).val m (Nat.le_succ m) = ϑ m :=
      congrArg (fun x : S.obj (op m) => x.val m le_rfl) (hs (homOfLE (Nat.le_succ m)).op)
    rw [← res]
    exact (s (op (m + 1))).property.1.comm m le_rfl
  refine ⟨NatTrans.ofOpSequence ϑ comm, fun m => (s (op m)).property.1.injective m le_rfl,
    ?_, fun m => (s (op m)).property.2 m le_rfl⟩
  ext n : 2
  exact (s n).property.1.equivariant n.unop le_rfl

section Rational

variable {ℓ : ℕ} [Fact ℓ.Prime] [HasLimitsOfShape ℕᵒᵖ (ModuleCat.{v} ℤ_[ℓ])]
  {Ω V W : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]}

/-- The rational Künneth injection can simultaneously intertwine a family of actions.
Here the index type can include Frobenius together with integral coefficient endomorphisms
acting on either tensor factor. -/
theorem exists_rationalLim_tensor_injection_equivariant {I : Type*}
    (A : I → (Ω ⟶ Ω)) (B : I → (V ⟶ V)) (C : I → (W ⟶ W))
    (hΩ : ∀ m : ℕ, Finite (Ω.obj (op m))) (hV : ∀ m : ℕ, Finite (V.obj (op m)))
    (hW : ∀ m : ℕ, Finite (W.obj (op m))) (hTensor : Function.Injective (rationalLimTensorMap Ω V))
    (h : ∀ M : ℕ, ∃ ϑ : ∀ m : ℕ, m ≤ M → ((tensorTower Ω V).obj (op m) ⟶ W.obj (op m)),
      IsTruncatedTowerHom (𝟙 _) (𝟙 _) M ϑ ∧ ∀ m hm i,
        (tensorTowerMap (A i) (B i)).app (op m) ≫ ϑ m hm = ϑ m hm ≫ (C i).app (op m)) :
    ∃ κ : ((rationalLim (ℓ := ℓ)).obj Ω) ⊗[ℚ_[ℓ]] ((rationalLim (ℓ := ℓ)).obj V) →ₗ[ℚ_[ℓ]]
        (rationalLim (ℓ := ℓ)).obj W,
      Function.Injective κ ∧ ∀ i,
        κ ∘ₗ TensorProduct.map ((rationalLim (ℓ := ℓ)).map (A i)).hom
            ((rationalLim (ℓ := ℓ)).map (B i)).hom =
          ((rationalLim (ℓ := ℓ)).map (C i)).hom ∘ₗ κ := by
  obtain ⟨ϑ, hϑ, -, hacts⟩ := exists_towerHom_of_levelwise_condition (𝟙 (tensorTower Ω V)) (𝟙 W)
    (fun m f => ∀ i, (tensorTowerMap (A i) (B i)).app (op m) ≫ f = f ≫ (C i).app (op m))
    (fun m => finite_tensorTower_obj (op m) (hΩ m) (hV m)) hW h
  refine ⟨((rationalLim (ℓ := ℓ)).map ϑ).hom ∘ₗ rationalLimTensorMap Ω V,
    (injective_rationalLim_map ϑ hϑ).comp hTensor, fun i => ?_⟩
  have comm : tensorTowerMap (A i) (B i) ≫ ϑ = ϑ ≫ C i := by
    ext n : 2
    exact hacts n.unop i
  rw [LinearMap.comp_assoc, rationalLimTensorMap_naturality, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← Functor.map_comp,
    ← Functor.map_comp, comm]

end Rational

end ZhangWeilII
