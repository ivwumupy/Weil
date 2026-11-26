module

public import ZhangWeilII.WeakLefschetz.Quadric

/-!
# The dimension of the complement of the universal hyperplane

In the proof of Deligne's weak Lefschetz theorem (Theorem 2.4 of D. Zhang, *On an elementary proof
of Weil II*) on the universal family of hyperplane sections, the affine open `𝒰̄ = D₊(h)` of the
family of quadrics `𝒳̄` (the complement of the universal hyperplane `h`) has dimension at most
`2n + 1`. Indeed, with `y_j = z_j / h`, the relation `h / h = 1` eliminates `y_{n+1}`, and `𝒰̄` is
the hypersurface `y₀ (1 - ∑ aᵢ yᵢ - c y₀) = Q(y₁, …, yₙ)` of the affine space of dimension
`2n + 2` over `Ω` with coordinates `a₁, …, aₙ, c, y₀, y₁, …, yₙ`.

## Main results

* `topologicalKrullDim_chartRingH_le`: `dim 𝒰̄ ≤ 2n + 1`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization MvPolynomial

universe u

namespace ZhangWeilII

section QuadricDim

variable (Ω : Type u) [Field Ω] (n : ℕ)

/-- The fraction `y_j = z_j / h` in the coordinate ring of `𝒰̄ = D₊(h)`. -/
def fracH (j : QC n) : ChartRingH Ω n :=
  frac (hyperplane_mem Ω n) (cls (familyIdeal Ω n) (X j)) (cls_mem _ (isHomogeneous_X _ j))

/-- The relation `y_{n+1} + ∑ aᵢ yᵢ + c y₀ = 1` in the coordinate ring of `D₊(h)`. -/
theorem fracH_last_add : fracH Ω n .last +
    ∑ i : Fin n, algebraMap (ParamRing Ω n) (ChartRingH Ω n) (X i.castSucc) * fracH Ω n (.mid i) +
      algebraMap (ParamRing Ω n) (ChartRingH Ω n) (X (Fin.last n)) * fracH Ω n .z0 = 1 := by
  have h := (aeval_frac (hyperplane_mem Ω n) (hyperplanePoly Ω n)
    (hyperplanePoly_isHomogeneous Ω n)).trans (frac_self (hyperplane_mem Ω n))
  rw [hyperplanePoly, map_add, map_add, map_sum, map_mul, aeval_X, aeval_X, aeval_C] at h
  simp only [map_mul, aeval_X, aeval_C] at h
  exact h

/-- The equation `y₀ y_{n+1} = Q(y₁, …, yₙ)` of the quadric in the coordinate ring of `D₊(h)`. -/
theorem fracH_quadric : fracH Ω n .z0 * fracH Ω n .last =
    aeval (fun i => fracH Ω n (.mid i)) (quadForm Ω n) := by
  have hz : cls (familyIdeal Ω n) (quadric _ (quadForm Ω n)) = 0 :=
    cls_quadric (quadForm_isHomogeneous Ω n)
  have h := congrArg val (aeval_frac (hyperplane_mem Ω n) (quadric _ (quadForm Ω n))
    (quadric_isHomogeneous (quadForm_isHomogeneous Ω n)))
  rw [Away.val_mk, hz, Localization.mk_zero] at h
  have h' := val_injective _ (h.trans val_zero.symm)
  rw [quadric, map_sub, map_mul, aeval_X, aeval_X, aeval_rename, sub_eq_zero] at h'
  exact h'

/-- The generators `y₀ = z₀ / h` (at `none`) and `yᵢ = zᵢ / h` (at `some i`) of the coordinate
ring of `D₊(h)`. -/
def genH : Option (Fin n) → ChartRingH Ω n
  | none => fracH Ω n .z0
  | some i => fracH Ω n (.mid i)

/-- The presentation `A[y₀, y₁, …, yₙ] → 𝒜_(h)`, `y_j ↦ z_j / h`. -/
def presH : MvPolynomial (Option (Fin n)) (ParamRing Ω n) →ₐ[ParamRing Ω n] ChartRingH Ω n :=
  aeval (genH Ω n)

/-- The fractions `z_j / h` lie in the image of the presentation `presH`. -/
theorem fracH_mem_range (j : QC n) : fracH Ω n j ∈ (presH Ω n).range := by
  cases j with
  | z0 => exact ⟨X none, aeval_X _ _⟩
  | mid i => exact ⟨X (some i), aeval_X _ _⟩
  | last =>
    have h := eq_sub_of_add_eq (eq_sub_of_add_eq (fracH_last_add Ω n))
    rw [h]
    exact Subalgebra.sub_mem _ (Subalgebra.sub_mem _ (Subalgebra.one_mem _)
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ⟨X none, aeval_X _ _⟩))
      (Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        ⟨X (some i), aeval_X _ _⟩)

/-- The presentation `presH` is surjective: the coordinate ring of `D₊(h)` is generated over `A`
by `y₀, y₁, …, yₙ`. -/
theorem presH_surjective : Function.Surjective (presH Ω n) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_frac_eq_top (hyperplane_mem Ω n)]
  exact Algebra.adjoin_le (Set.range_subset_iff.2 (fracH_mem_range Ω n))

/-- The equation `y₀ (1 - c y₀ - ∑ aᵢ yᵢ) - Q(y₁, …, yₙ)` of `D₊(h)` in the affine space over `A`
with coordinates `y₀, y₁, …, yₙ`. -/
def relH : MvPolynomial (Option (Fin n)) (ParamRing Ω n) :=
  X none * (1 - C (X (Fin.last n)) * X none - ∑ i : Fin n, C (X i.castSucc) * X (some i)) -
    rename some (quadForm Ω n)

/-- The equation `relH` vanishes in the coordinate ring of `D₊(h)`. -/
theorem presH_relH : presH Ω n (relH Ω n) = 0 := by
  have h := eq_sub_of_add_eq (eq_sub_of_add_eq (fracH_last_add Ω n))
  have hc : genH Ω n ∘ some = fun i => fracH Ω n (.mid i) := rfl
  rw [relH, presH, map_sub, aeval_rename, hc, ← fracH_quadric, sub_eq_zero, map_mul, aeval_X,
    map_sub, map_sub, map_one, map_mul, aeval_X, aeval_C, map_sum]
  simp only [map_mul, aeval_X, aeval_C]
  exact congrArg (fracH Ω n .z0 * ·) h.symm

/-- The equation `relH` is not zero: its value at `y₀ = 1`, `yᵢ = 0`, `a = 0`, `c = 0` is `1`. -/
theorem relH_ne_zero : relH Ω n ≠ 0 := by
  intro h0
  have hQ : constantCoeff (quadForm Ω n) = 0 :=
    (quadForm_isHomogeneous Ω n).coeff_eq_zero (d := 0) (by simp)
  have hc : (fun o : Option (Fin n) => o.elim (1 : Ω) fun _ => 0) ∘ some = fun _ => 0 := rfl
  have h := congrArg (eval₂Hom (constantCoeff : ParamRing Ω n →+* Ω)
    (fun o : Option (Fin n) => o.elim 1 fun _ => 0)) h0
  rw [relH, map_sub, eval₂Hom_rename, hc, eval₂Hom_zero'_apply, hQ] at h
  simp at h

/-- The polynomial ring over `Ω` in `2n + 2` variables, as the polynomial ring over
`A = Ω[a₁, …, aₙ, c]` in the variables `y₀, y₁, …, yₙ`. -/
def polyEquivH : MvPolynomial (Fin (2 * n + 1 + 1)) Ω ≃+*
    MvPolynomial (Option (Fin n)) (ParamRing Ω n) :=
  (renameEquiv Ω (Fintype.equivFinOfCardEq (α := Option (Fin n) ⊕ Fin (n + 1)) (by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
    omega))).symm.toRingEquiv.trans (sumAlgEquiv Ω (Option (Fin n)) (Fin (n + 1))).toRingEquiv

/-- **The dimension of `𝒰̄ = D₊(h)`**, the complement of the universal hyperplane in the universal
family of quadrics, is at most `2n + 1`: it is a hypersurface in an affine space of dimension
`2n + 2` over `Ω`. -/
theorem topologicalKrullDim_chartRingH_le :
    topologicalKrullDim (Spec (.of (ChartRingH Ω n))) ≤ (2 * n + 1 : ℕ) :=
  topologicalKrullDim_Spec_le ((presH Ω n).toRingHom.comp (polyEquivH Ω n).toRingHom)
    ((presH_surjective Ω n).comp (polyEquivH Ω n).surjective)
    (q := (polyEquivH Ω n).symm (relH Ω n))
    ((map_ne_zero_iff _ (polyEquivH Ω n).symm.injective).2 (relH_ne_zero Ω n))
    (by
      change presH Ω n ((polyEquivH Ω n) ((polyEquivH Ω n).symm (relH Ω n))) = 0
      rw [RingEquiv.apply_symm_apply, presH_relH])

end QuadricDim

end ZhangWeilII
