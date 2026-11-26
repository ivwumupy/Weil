module

public import ZhangWeilII.Main.Proposition
public import ZhangWeilII.Main.Instances
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoefficientSheafRationalStalk

/-! # Frobenius at a fixed coefficient embedding

For an integral coefficient model with an action of `O`, we take characteristic polynomials
and traces over `E = O[1/ℓ]`. In particular the bound on a stalk uses just one embedding of
`E` into the complex numbers, as in Theorem 1.1.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  ZhangWeilII.isRightAdjoint_sheafPushforwardContinuous ZhangWeilII.hasWeakSheafify_over
  ZhangWeilII.hasWeakSheafify

variable {B : BigEtaleSite.{u}} {X : B.Scheme} [IsNoetherian X.1] {ℓ : ℕ} [Fact ℓ.Prime]
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] (E : Type) [Field E] [Algebra ℚ_[ℓ] E]
  [Algebra O E] [IsLocalization (Submonoid.powers (ℓ : O)) E]
  (F : LAdicSheaf.CoefficientSheaf B X ℓ O)

section Point

variable {K : Type u} [Field K] [Finite K]

/-- The `E`-linear Frobenius at a finite-field-valued point. -/
def frobeniusAt (y : Spec (.of K) ⟶ X.1) :=
  letI := F.rationalStalkModule (geometricPointAt X.1 (pointOf y)) E
  F.rationalStalkFrobenius E (pointOf y) (finite_residueField_pointOf y) ^ frobeniusDegree y

/-- The trace function before applying the coefficient embedding. -/
def frobeniusTraceAt (y : Spec (.of K) ⟶ X.1) : E :=
  letI := F.rationalStalkModule (geometricPointAt X.1 (pointOf y)) E
  LinearMap.trace E _ (frobeniusAt E F y)

variable [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] O E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]

omit [IsLocalization (Submonoid.powers (ℓ : O)) E] in
private theorem scalarMap_eq (c : ℤ_[ℓ]) :
    algebraMap O E (algebraMap ℤ_[ℓ] O c) = algebraMap ℚ_[ℓ] E (c : ℚ_[ℓ]) :=
  (IsScalarTower.algebraMap_apply ℤ_[ℓ] O E c).symm.trans
    (IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] E c)

/-- The stalk as a finite-dimensional `E`-space. -/
theorem finiteDimensional_stalk (s : GeometricPoint X.1) :
    letI := F.rationalStalkModule s E
    FiniteDimensional E (LAdicSheaf.rationalStalkLeft B X ℓ F.toLAdicSheaf s) := by
  let := F.rationalStalkModule s E
  let := F.rationalStalkModule_isScalarTower s E (scalarMap_eq (O := O) E)
  exact Module.Finite.of_restrictScalars_finite ℚ_[ℓ] E _

/-- Pointwise weight at the single specified embedding of the coefficient field. -/
def HasPointwiseWeightLE (ι : E →+* ℂ) (w : ℝ) : Prop :=
  ∀ (K : Type u) [Field K] [Finite K] (y : Spec (.of K) ⟶ X.1),
    letI := F.rationalStalkModule (geometricPointAt X.1 (pointOf y)) E
    letI := finiteDimensional_stalk E F (geometricPointAt X.1 (pointOf y))
    HasWeightsLE ι (Nat.card K) w (frobeniusAt E F y)

/-- Over a connected scheme the trace estimates on all finite-field-valued points have a
common constant. The rational rank of the underlying sheaf is one such constant. -/
theorem exists_norm_map_frobeniusTraceAt_le [ConnectedSpace X.1] [FiniteDimensional ℚ_[ℓ] E]
    (hF : F.toLAdicSheaf.IsLisse) {ι : E →+* ℂ} {w : ℝ} (h : HasPointwiseWeightLE E F ι w) :
    ∃ r : ℕ, ∀ (K : Type u) [Field K] [Finite K] (y : Spec (.of K) ⟶ X.1),
      ‖ι (frobeniusTraceAt E F y)‖ ≤ r * (Nat.card K : ℝ) ^ (w / 2) := by
  obtain ⟨r, hr⟩ := exists_finrank_rationalStalkLeft_eq B ℓ X F.toLAdicSheaf hF
  refine ⟨r, fun K _ _ y => ?_⟩
  let s := geometricPointAt X.1 (pointOf y)
  let V := LAdicSheaf.rationalStalkLeft B X ℓ F.toLAdicSheaf s
  let := F.rationalStalkModule s E
  let := F.rationalStalkModule_isScalarTower s E (scalarMap_eq (O := O) E)
  let := finiteDimensional_stalk E F s
  let φ := frobeniusAt E F y
  let R := (φ.charpoly.map ι).roots
  have htrace := map_trace_pow_eq_sum_roots ι φ 1
  simp only [pow_one, Multiset.map_id'] at htrace
  change ‖ι (LinearMap.trace E V φ)‖ ≤ _
  rw [htrace]
  have hcard : Multiset.card R ≤ r := calc
    Multiset.card R ≤ (φ.charpoly.map ι).natDegree := Polynomial.card_roots' _
    _ = Module.finrank E V := by rw [Polynomial.natDegree_map, LinearMap.charpoly_natDegree]
    _ ≤ Module.finrank ℚ_[ℓ] V := Module.finrank_top_le_finrank_of_isScalarTower _ _ _
    _ = r := hr s
  calc ‖R.sum‖ ≤ (R.map (‖·‖)).sum := norm_multiset_sum_le R
    _ ≤ Multiset.card (R.map (‖·‖)) • (Nat.card K : ℝ) ^ (w / 2) := by
      apply Multiset.sum_le_card_nsmul
      intro z hz
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
      exact h K y a (Polynomial.isRoot_of_mem_roots ha)
    _ ≤ _ := by rw [Multiset.card_map, nsmul_eq_mul]; gcongr

end Point

section Cohomology

variable {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  (p e : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ e)

/-- Geometric Frobenius on compactly supported cohomology over the coefficient field. -/
abbrev frobHc (i : ℤ) :=
  F.rationalGeometricCompactlySupportedFrobenius f j kbar i E p e hcard

include hcard in
/-- The compactly supported cohomology is finite-dimensional over the coefficient field. -/
theorem finiteDimensional_Hc [IsAlgClosure k kbar] [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] O E]
    [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E] (hℓ : ℓ ≠ p) (i : ℤ) :
    letI := F.rationalCohomologyModule f j kbar i E
    FiniteDimensional E (Hc B ℓ X f j kbar F.toLAdicSheaf i) := by
  let := F.rationalCohomologyModule f j kbar i E
  let := F.rationalCohomologyModule_isScalarTower f j kbar i E (scalarMap_eq (O := O) E)
  let := ZhangWeilII.finiteDimensional_Hc B ℓ X f j kbar p e hcard hℓ F.toLAdicSheaf i
  exact Module.Finite.of_restrictScalars_finite ℚ_[ℓ] E _

end Cohomology
end ZhangWeilII.Coefficients
