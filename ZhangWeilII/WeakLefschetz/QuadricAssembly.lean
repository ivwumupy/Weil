module

public import ZhangWeilII.WeakLefschetz.Family
public import ZhangWeilII.WeakLefschetz.QuadricAffine
public import ZhangWeilII.WeakLefschetz.QuadricDim
public import ZhangWeilII.WeakLefschetz.QuadricCharts

/-!
# Construction of the universal family of hyperplane sections

This file assembles the universal family of hyperplane sections `{Q(x) + a·x + c = 0}` of `𝔸ⁿ`
(see `ZhangWeilII.WeakLefschetz.Family`) from the universal quadric

`𝒳̄ = Proj (A[z₀, …, z_{n+1}] / (z₀ z_{n+1} − Q(z₁, …, zₙ)))`, `A = Ω[a₁, …, aₙ, c]`,

constructed in `ZhangWeilII.WeakLefschetz.Quadric`:

* the chart `𝒳 = D₊(z₀) = 𝔸ⁿ × S`, the universal equation `τ` and the fibres over the
  `Ω`-points of `S` (`ZhangWeilII.WeakLefschetz.QuadricDefs`,
  `ZhangWeilII.WeakLefschetz.QuadricAffine`);
* the affine open `𝒰̄ = D₊(h)`, the complement of the universal hyperplane section, of dimension
  `≤ 2n + 1` (`ZhangWeilII.WeakLefschetz.QuadricDim`);
* the charts `D₊(zᵢ) ≅ Tᵢ × 𝔸¹` at infinity, in which the pair `(𝒳̄, 𝒰̄)` is a product
  (`ZhangWeilII.WeakLefschetz.QuadricCharts`).

## Main results

* `universalFamily Ω n : UniversalFamily Ω n`: the universal family.
* `nonempty_universalFamily`: the form used by the sheaf-theoretic arguments.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.EtaleCohomology.Purity

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard

/-- The open immersion `K : 𝒳 ⟶ 𝒳̄` has the same image as the chart `D₊(z₀) ⟶ 𝒳̄`. -/
theorem range_familyK (Ω : Type u) [Field Ω] (n : ℕ) :
    Set.range (familyK Ω n).base = Set.range (ιZero Ω n).base := by
  rw [← chartZeroIso_inv_ιZero, Scheme.Hom.comp_base, TopCat.coe_comp]
  refine Function.Surjective.range_comp (fun x => ⟨(chartZeroIso Ω n).hom.base x, ?_⟩) _
  rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
  rfl

/-- (`cover`) The charts `𝒳 = D₊(z₀)`, `𝒰̄ = D₊(h)` and `D₊(zᵢ)`, `1 ≤ i ≤ n`, cover `𝒳̄`. -/
theorem cover_Xbar_familyK (Ω : Type u) [Field Ω] (n : ℕ) :
    Set.range (familyK Ω n).base ∪ Set.range (Jbar Ω n).base ∪
      ⋃ i, Set.range (dMid Ω n i).base = Set.univ := by
  rw [range_familyK]
  exact cover_Xbar Ω n

/-- The universal family of hyperplane sections `{Q(x) + a·x + c = 0}` of `𝔸ⁿ_Ω`, parametrized
by `S = Spec Ω[a₁, …, aₙ, c]`, with its compactification by the universal quadric. -/
def universalFamily (Ω : Type u) [Field Ω] (n : ℕ) : UniversalFamily Ω n where
  Xbar := Xbar Ω n
  pbar := pbar Ω n
  proper := inferInstance
  RX := AffineRing Ω n
  K := familyK Ω n
  K_open := inferInstance
  prx := familyPrx Ω n
  X_prod := isPullback_familyPrx Ω n
  τ := familyτ Ω n
  τ_smooth := inferInstance
  Ubar := Spec (.of (ChartRingH Ω n))
  Jbar := Jbar Ω n
  Jbar_open := inferInstance
  Ubar_affine := inferInstance
  dim_Ubar := topologicalKrullDim_chartRingH_le Ω n
  U := familyU Ω n
  J := familyJ Ω n
  K' := familyK' Ω n
  J_open := inferInstance
  K'_open := inferInstance
  sq := isPullback_familyK'_familyJ Ω n
  range_J := range_familyJ Ω n
  fib := familyFib Ω n
  fib_sq := isPullback_familyFib Ω n
  fib_prx := familyFib_prx Ω n
  fib_τ := familyFib_τ Ω n
  D := fun i => Spec (.of (ChartRingMid Ω n i))
  d := dMid Ω n
  d_open := fun _ => inferInstance
  cover := cover_Xbar_familyK Ω n
  T := chartT Ω n
  πT := chartπT Ω n
  πT_ft := fun _ => inferInstance
  πT_qc := fun _ => inferInstance
  pT := chartpT Ω n
  t := chartt Ω n
  D_prod := isPullback_chartpT_chartt Ω n
  range_Jbar := dMid_mem_range_Jbar_iff Ω n
  T₀ := chartT₀ Ω n
  uT := chartuT Ω n
  uT_open := fun _ => inferInstance
  ρ := chartρ Ω n
  σ := chartσ Ω n
  σ_sq := isPullback_chartσ Ω n
  σ_ρ := chartσ_comp_chartρ Ω n

/-- (F0, package WL1) The universal family exists. -/
theorem nonempty_universalFamily (Ω : Type u) [Field Ω] (n : ℕ) :
    Nonempty (UniversalFamily Ω n) :=
  ⟨universalFamily Ω n⟩

end ZhangWeilII
