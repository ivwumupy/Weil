module

public import ZhangWeilII.Coefficients.Frobenius
public import ZhangWeilII.Coefficients.Trace

/-! # Frobenius traces summed over finite extension points -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  ZhangWeilII.isRightAdjoint_sheafPushforwardContinuous ZhangWeilII.hasWeakSheafify_over
  ZhangWeilII.hasWeakSheafify

variable {B : BigEtaleSite.{u}} {X : B.Scheme} [IsNoetherian X.1] {ℓ : ℕ} [Fact ℓ.Prime]
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] (E : Type) [Field E]
  [Algebra O E] [IsLocalization (Submonoid.powers (ℓ : O)) E]
  (F : LAdicSheaf.CoefficientSheaf B X ℓ O)

variable {k : Type u} [Field k] (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]

/-- Regroup the `E`-valued stalk traces over `X(K)` by the underlying closed point. -/
theorem finsum_frobeniusTraceAt_eq_finsum_closedPoints [Finite k]
    (K : Type u) [Field K] [Algebra k K] [Finite K] :
    ∑ᶠ y : fieldValuedPoints f K, frobeniusTraceAt E F y.1 =
      ∑ᶠ (x : closedPoints X.1) (_ : residueDegree f x.1 ∣ Module.finrank k K),
        letI := F.rationalStalkModule (geometricPointAt X.1 x.1) E
        (residueDegree f x.1 : E) * LinearMap.trace E _
          (F.rationalStalkFrobenius E x.1 (finite_residueField f x.1 x.2) ^
            (Module.finrank k K / residueDegree f x.1)) := by
  classical
  have hpos : 0 < Module.finrank k K := Module.finrank_pos
  -- The summand only depends on the point underlying `y`.
  let G : X.1 → E := fun x =>
    letI := F.rationalStalkModule (geometricPointAt X.1 x) E
    if h : Finite (X.1.residueField x) then LinearMap.trace E _
      (F.rationalStalkFrobenius E x h ^ (Module.finrank k K / residueDegree f x))
    else 0
  have hG : ∀ y : fieldValuedPoints f K,
      frobeniusTraceAt E F y.1 = G (fieldValuedPointsEquiv f K y).1 := by
    intro y
    change _ = G (pointOf y.1)
    simp only [G]
    rw [dite_eq_left (finite_residueField_pointOf y.1), ← frobeniusDegree_eq_div f y.1]
    rfl
  rw [finsum_congr hG, finsum_fieldValuedPoints_eq_sum f K G]
  refine Eq.trans ?_ (finsum_cond_eq_sum_of_cond_iff
    (t := (closedPointsDegreeLE f (Module.finrank k K)).filter
      (fun x => residueDegree f x.1 ∣ Module.finrank k K)) _ fun {x} _ => ?_).symm
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [G]
    rw [dite_eq_left (finite_residueField f x.1 x.2), nsmul_eq_mul]
  · rw [Finset.mem_filter]
    simp only [closedPointsDegreeLE, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun hx => ⟨Nat.le_of_dvd hpos hx, hx⟩, And.right⟩

end ZhangWeilII.Coefficients
