module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicLimitWeights

/-!
# Long exact sequences of inverse systems of `ℤ_ℓ`-modules

The cohomology groups of `ℓ`-adic sheaves are the limits of the inverse systems of the cohomology
groups of their finite levels (tensored with `ℚ_ℓ`). The long exact sequence (†) of D. Zhang,
*On an elementary proof of Weil II*,

`⋯ → H^i_c(X; F) → H^i_c(X; Rj_*j^*F) → H^{i-1}_c(Y; i^*F(-1)) → H^{i+1}_c(X; F) → ⋯`,

is first obtained at each finite level, compatibly with the transition maps and with the
Frobenius endomorphisms. This file defines the structure recording such a family of exact
sequences.

## Main definitions

* `ZhangWeilII.TowerGysinSequence A B FA FB`: for inverse systems `A i` and `B i` (`i ∈ ℤ`) of
  `ℤ_ℓ`-modules with endomorphisms `FA i`, `FB i`, a long exact sequence of inverse systems
  `⋯ → A i → M i → B (i - 1) → A (i + 1) → ⋯`, exact at every level, whose maps commute with the
  endomorphisms. The inverse systems `M i` and their endomorphisms are part of the data.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v

namespace ZhangWeilII

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- A long exact sequence of inverse systems of `ℤ_ℓ`-modules

`⋯ → A i --α--> M i --β--> B (i - 1) --γ--> A (i + 1) → ⋯`,

exact at every level `n`, with endomorphisms `FA i`, `F i`, `FB i` of the inverse systems
commuting with the maps. To avoid transports along equalities of integers, the maps `β` and `γ`
take the indices of their source and target together with the relation between them. -/
structure TowerGysinSequence (A B : ℤ → (ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]))
    (FA : ∀ i, A i ⟶ A i) (FB : ∀ i, B i ⟶ B i) where
  /-- The middle terms. -/
  M : ℤ → (ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ])
  /-- The endomorphisms of the middle terms. -/
  F : ∀ i, M i ⟶ M i
  /-- The maps `A i → M i`. -/
  α : ∀ i, A i ⟶ M i
  /-- The maps `M i → B (i - 1)`. -/
  β : ∀ i i', i' + 1 = i → (M i ⟶ B i')
  /-- The maps `B (i - 1) → A (i + 1)`. -/
  γ : ∀ i i', i + 2 = i' → (B i ⟶ A i')
  α_comp : ∀ i, FA i ≫ α i = α i ≫ F i
  β_comp : ∀ i i' (h : i' + 1 = i), F i ≫ β i i' h = β i i' h ≫ FB i'
  γ_comp : ∀ i i' (h : i + 2 = i'), FB i ≫ γ i i' h = γ i i' h ≫ FA i'
  exact_α_β : ∀ i i' (h : i' + 1 = i) (n : ℕᵒᵖ),
    Function.Exact ((α i).app n).hom ((β i i' h).app n).hom
  exact_β_γ : ∀ i i' i'' (h : i' + 1 = i) (h' : i' + 2 = i'') (n : ℕᵒᵖ),
    Function.Exact ((β i i' h).app n).hom ((γ i' i'' h').app n).hom
  exact_γ_α : ∀ i i' (h : i + 2 = i') (n : ℕᵒᵖ),
    Function.Exact ((γ i i' h).app n).hom ((α i').app n).hom

end ZhangWeilII
