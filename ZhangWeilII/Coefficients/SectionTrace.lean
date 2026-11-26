module

public import ZhangWeilII.Coefficients.SheafTraceFormula

/-! # The finite cohomological sums in the hyperplane-section argument -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify

variable {B : BigEtaleSite.{u}} {X : B.Scheme} [IsNoetherian X.1] [ConnectedSpace X.1]
  {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  (E : Type) [Field E] [Algebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
  [Algebra O E] [IsLocalization (Submonoid.powers (ℓ : O)) E]
  [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] O E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]
  (F : LAdicSheaf.CoefficientSheaf B X ℓ O)
  {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [QuasiCompact f]

/-- The coefficient-valued point sum equals the signed sum over the cohomology
degrees in `[d,d+N)`. The sign parameter accommodates the shift for the hypersurface. -/
theorem sum_range_trace_frobHc_pow_eq_finsum (hF : F.toLAdicSheaf.IsLisse) [IsSeparated f]
    (D : ℕ) [SmoothOfRelativeDimension D f] (j : CompactificationOf (Over.mk f))
    (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar]
    [ConnectedSpace ↥(Limits.pullback f (specAlgebraMap k kbar))]
    (p e : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ e) (hℓ : ℓ ≠ p)
    (K : Type u) [Field K] [Finite K] [Algebra k K]
    (d : ℤ) (c N : ℕ) (hc : Even ((c : ℤ) + d))
    (hlow : ∀ i : ℤ, i < d → Subsingleton (Hc B ℓ X f j kbar F.toLAdicSheaf i))
    (hup : ∀ i : ℤ, d + N ≤ i → Subsingleton (Hc B ℓ X f j kbar F.toLAdicSheaf i)) :
    ∑ i ∈ Finset.range N, (-1 : E) ^ (c + i) *
        (letI := F.rationalCohomologyModule f j kbar (d + i) E
         LinearMap.trace E _ (frobHc E F f j kbar p e hcard (d + i) ^ Module.finrank k K)) =
      ∑ᶠ y : fieldValuedPoints f K, frobeniusTraceAt E F y.1 := by
  rw [finsum_frobeniusTraceAt_eq E F f hF D j kbar p e hcard hℓ K,
    finsum_int_eq_sum_range _ d N fun i hi => ?_]
  · exact Finset.sum_congr rfl fun i _ => by rw [ite_even_eq_neg_one_pow hc i]
  · have := hi.elim (hlow i) (hup i)
    let := F.rationalCohomologyModule f j kbar i E
    rw [trace_eq_zero_of_subsingleton, mul_zero]

end ZhangWeilII.Coefficients
