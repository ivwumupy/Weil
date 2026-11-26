module

public import ZhangWeilII.Cohomology.GysinSequence
public import ZhangWeilII.Gysin.TowerSequence

/-!
# Passing the Gysin sequence to rational cohomology

Finiteness of the outer terms at each level implies finiteness of the middle term.
The inverse limit, followed by extension of scalars to `ℚ_ℓ`, gives the exact
sequence in compactly supported cohomology.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology

universe v

namespace ZhangWeilII

/-! ### Finiteness of the middle terms -/

/-- The middle term of an exact sequence `A → M → B` with finite outer terms is finite. -/
theorem finite_of_exact {A M B G : Type*} [AddGroup M] [AddGroup B] [FunLike G M B]
    [AddMonoidHomClass G M B] {f : A → M} {g : G} (h : Function.Exact f g) [Finite A]
    [Finite B] : Finite M := by
  -- `(a, b) ↦ f a + s b` is surjective, for a set-theoretic section `s` of `g` over its image
  refine Finite.of_surjective (fun p : A × B => f p.1 + Function.invFun g p.2) fun m => ?_
  have hm : g (m - Function.invFun g (g m)) = 0 := by
    rw [map_sub, Function.invFun_eq (f := (g : M → B)) ⟨m, rfl⟩, sub_self]
  obtain ⟨a, ha⟩ := (h _).mp hm
  exact ⟨(a, g m), by simp [ha]⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {A B : ℤ → (ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ])}
  {FA : ∀ i, A i ⟶ A i} {FB : ∀ i, B i ⟶ B i}

/-- A level of a middle term `M i` of a long exact sequence of inverse systems is finite if the
same levels of the neighbouring outer terms `A i` and `B (i - 1)` are. -/
theorem TowerGysinSequence.finite_M_obj (T : TowerGysinSequence A B FA FB) (i i' : ℤ)
    (h : i' + 1 = i) (n : ℕᵒᵖ) [Finite ((A i).obj n)] [Finite ((B i').obj n)] :
    Finite ((T.M i).obj n) :=
  finite_of_exact (T.exact_α_β i i' h n)

/-- The levels of the middle terms of a long exact sequence of inverse systems are finite if the
levels of the outer terms are. -/
theorem TowerGysinSequence.finite_M (T : TowerGysinSequence A B FA FB)
    (hA : ∀ i n, Finite ((A i).obj n)) (hB : ∀ i n, Finite ((B i).obj n)) (i : ℤ) (n : ℕᵒᵖ) :
    Finite ((T.M i).obj n) :=
  have := hA i n
  have := hB (i - 1) n
  T.finite_M_obj i (i - 1) (sub_add_cancel i 1) n

variable [HasLimitsOfShape ℕᵒᵖ (ModuleCat.{v} ℤ_[ℓ])]

namespace TowerGysinSequence

/-! ### The exact sequence of rational limits -/

/-- **The long exact sequence (†) of `ℚ_ℓ`-vector spaces**, obtained from a long exact sequence
`T` of inverse systems of `ℤ_ℓ`-modules by passing to the rational limits `(lim -) ⊗ ℚ_ℓ`:

`0 → A d → M d → B (d - 1) → A (d + 1) → M (d + 1) → B d → A (d + 2) → ⋯`

(rational limits understood), with the endomorphisms induced by those of `T`. Exactness passes to
the limit because the levels of the outer terms, hence of all terms, are finite. The sequence
begins with an injection because the rational limit of `B (d - 2)` vanishes (in the paper: by
Artin's vanishing theorem and Poincaré duality on the hypersurface `Y`, of dimension `d - 1`). -/
def rational (T : TowerGysinSequence A B FA FB) (d : ℤ)
    (hA : ∀ i n, Finite ((A i).obj n)) (hB : ∀ i n, Finite ((B i).obj n))
    (h0 : Subsingleton ((rationalLim (ℓ := ℓ)).obj (B (d - 2)))) :
    GysinSequence (K := ℚ_[ℓ])
      (fun e : ℕ => (rationalLim (ℓ := ℓ)).obj (A ((d : ℤ) + e)))
      (fun e : ℕ => (rationalLim (ℓ := ℓ)).obj (B ((d : ℤ) - 1 + e)))
      (fun e : ℕ => ((rationalLim (ℓ := ℓ)).map (FA ((d : ℤ) + e))).hom)
      (fun e : ℕ => ((rationalLim (ℓ := ℓ)).map (FB ((d : ℤ) - 1 + e))).hom) where
  M e := (rationalLim (ℓ := ℓ)).obj (T.M (d + e))
  addCommGroup e := ((rationalLim (ℓ := ℓ)).obj (T.M (d + e))).isAddCommGroup
  module e := ((rationalLim (ℓ := ℓ)).obj (T.M (d + e))).isModule
  F e := ((rationalLim (ℓ := ℓ)).map (T.F (d + e))).hom
  α e := ((rationalLim (ℓ := ℓ)).map (T.α (d + e))).hom
  β e := ((rationalLim (ℓ := ℓ)).map (T.β (d + e) (d - 1 + e) (by ring))).hom
  γ e := ((rationalLim (ℓ := ℓ)).map (T.γ (d - 1 + e) (d + ((e + 1 : ℕ) : ℤ))
    (by push_cast; ring))).hom
  α_comp e := by
    rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp,
      T.α_comp]
  β_comp e := by
    rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp,
      T.β_comp]
  γ_comp e := by
    rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp,
      T.γ_comp]
  injective_α_zero := by
    -- `B (d - 2) → A d → M d` is exact in the limit, and the limit of `B (d - 2)` vanishes
    have hex := exact_rationalLimMap_of_finite (T.γ (d - 2) (d + ((0 : ℕ) : ℤ)) (by simp))
      (T.α (d + ((0 : ℕ) : ℤ))) (T.exact_γ_α _ _ _) (hB _)
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨b, rfl⟩ := (hex x).mp hx
    rw [Subsingleton.elim b 0, map_zero]
  exact_α_β e := exact_rationalLimMap_of_finite _ _ (T.exact_α_β _ _ _) (hA _)
  exact_β_γ e := exact_rationalLimMap_of_finite _ _ (T.exact_β_γ _ _ _ _ _) (T.finite_M hA hB _)
  exact_γ_α e := exact_rationalLimMap_of_finite _ _ (T.exact_γ_α _ _ _) (hB _)

end TowerGysinSequence

end ZhangWeilII
