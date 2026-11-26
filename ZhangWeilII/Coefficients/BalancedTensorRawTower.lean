module

public import StacksFrontier.CategoryTheory.Abelian.StrictLAdicTower
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Functor.OfSequence

/-! # Gluing equivariant isomorphisms between strict adic towers

For a strict tower, an isomorphism at one level induces isomorphisms at all lower levels
by passing to cokernels. If the Hom sets are finite, the resulting inverse system of
equivariant isomorphisms has a section.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.LAdicTower Opposite

namespace ZhangWeilII.Coefficients

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ℓ : ℕ} {P Q : ℕᵒᵖ ⥤ C} (hP : IsStrict P ℓ) (hQ : IsStrict Q ℓ)

private def restrictLevelMap (n : ℕ) (f : towerObj P (n + 1) ⟶ towerObj Q (n + 1)) :
    {g : towerObj P n ⟶ towerObj Q n //
      towerMap P (Nat.le_succ n) ≫ g = f ≫ towerMap Q (Nat.le_succ n)} :=
  CokernelCofork.IsColimit.desc' (hP.isCokernel n) _ (by
    rw [Abelian.nsmul_id_comp, hQ.annihilated n, comp_zero])

private def restrictLevelIso (n : ℕ) (e : towerObj P (n + 1) ≅ towerObj Q (n + 1)) :
    towerObj P n ≅ towerObj Q n where
  hom := (restrictLevelMap hP hQ n e.hom).1
  inv := (restrictLevelMap hQ hP n e.inv).1
  hom_inv_id := by
    have := hP.epi n
    rw [← cancel_epi (towerMap P (Nat.le_succ n)), ← Category.assoc,
      (restrictLevelMap hP hQ n e.hom).2, Category.assoc, (restrictLevelMap hQ hP n e.inv).2]
    simp
  inv_hom_id := by
    have := hQ.epi n
    rw [← cancel_epi (towerMap Q (Nat.le_succ n)), ← Category.assoc,
      (restrictLevelMap hQ hP n e.inv).2, Category.assoc, (restrictLevelMap hP hQ n e.hom).2]
    simp

variable {I : Type*} (A : I → (P ⟶ P)) (B : I → (Q ⟶ Q))

private abbrev EquivariantLevelIso (n : ℕ) :=
  {e : towerObj P n ≅ towerObj Q n // ∀ i, (A i).app (op n) ≫ e.hom = e.hom ≫ (B i).app (op n)}

private def restrictEquivariantLevelIso (n : ℕ) :
    EquivariantLevelIso A B (n + 1) → EquivariantLevelIso A B n := by
  rintro ⟨e, he⟩
  refine ⟨restrictLevelIso hP hQ n e, fun i => ?_⟩
  have := hP.epi n
  have fac := (restrictLevelMap hP hQ n e.hom).2
  change (A i).app (op n) ≫ (restrictLevelMap hP hQ n e.hom).1 =
    (restrictLevelMap hP hQ n e.hom).1 ≫ (B i).app (op n)
  rw [← cancel_epi (towerMap P (Nat.le_succ n)), ← Category.assoc, (A i).naturality,
    Category.assoc, fac, ← Category.assoc, he, Category.assoc,
    ← (B i).naturality, ← Category.assoc]
  exact (congrArg (· ≫ (B i).app (op n)) fac.symm).trans (Category.assoc _ _ _)

include hP hQ in
/-- Equivariant isomorphisms at every level of two strict adic towers with finite Hom sets
give a single equivariant isomorphism of towers. -/
theorem exists_towerIso_of_equivariant_levelIso
    (hfin : ∀ n, Finite (towerObj P n ⟶ towerObj Q n))
    (h : ∀ n, ∃ e : towerObj P n ≅ towerObj Q n,
      ∀ i, (A i).app (op n) ≫ e.hom = e.hom ≫ (B i).app (op n)) :
    ∃ e : P ≅ Q, ∀ i, A i ≫ e.hom = e.hom ≫ B i := by
  let S : ℕᵒᵖ ⥤ Type v := Functor.ofOpSequence fun n =>
    ↾(restrictEquivariantLevelIso hP hQ A B n)
  have (j : ℕᵒᵖ) : Finite (S.obj j) := by
    have := hfin j.unop
    exact Finite.of_injective (fun e : EquivariantLevelIso A B j.unop => e.val.hom)
      (fun _ _ hfg => Subtype.ext (Iso.ext hfg))
  have (j : ℕᵒᵖ) : Nonempty (S.obj j) := by
    obtain ⟨e, he⟩ := h j.unop
    exact ⟨⟨e, he⟩⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system S
  let e (n : ℕ) := (s (op n)).val
  have comm (n : ℕ) : towerMap P (Nat.le_succ n) ≫ (e n).hom =
      (e (n + 1)).hom ≫ towerMap Q (Nat.le_succ n) := by
    have hx := hs (homOfLE (Nat.le_succ n)).op
    dsimp only [S] at hx
    rw [Functor.ofOpSequence_map_homOfLE_succ] at hx
    change restrictEquivariantLevelIso hP hQ A B n (s (op (n + 1))) = s (op n) at hx
    change _ ≫ (s (op n)).val.hom = _
    rw [← hx]
    exact (restrictLevelMap hP hQ n (e (n + 1)).hom).2
  let φ := NatTrans.ofOpSequence (fun n => (e n).hom) comm
  have (j : ℕᵒᵖ) : IsIso (φ.app j) := inferInstanceAs (IsIso (e j.unop).hom)
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  refine ⟨asIso φ, fun i => ?_⟩
  ext j
  exact (s j).property i

end ZhangWeilII.Coefficients
