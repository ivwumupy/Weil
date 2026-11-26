module

public import ZhangWeilII.Coefficients.Section
public import ZhangWeilII.Coefficients.SectionTrace
public import ZhangWeilII.Vanishing.Main

/-! # Cohomology and trace identities of a chosen weak Lefschetz section -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius TensorProduct

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify

variable {B : BigEtaleSite.{u}} {ℓ : ℕ} [Fact ℓ.Prime]
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] (E : Type) [Field E]
  [Algebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] [Algebra O E]
  [IsLocalization (Submonoid.powers (ℓ : O)) E] [Algebra ℤ_[ℓ] E]
  [IsScalarTower ℤ_[ℓ] O E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]
  {k : Type u} [Field k] [Fintype k] {k' : Type u} [Field k'] [Fintype k'] [Algebra k k']
  (kbar : Type u) [Field kbar] [Algebra k kbar] [Algebra k' kbar] [IsScalarTower k k' kbar]
  [IsAlgClosure k' kbar] (p q' : ℕ) [Fact p.Prime] [CharP k' p]
  (hcard' : Fintype.card k' = p ^ q') [NeZero (ℓ : k')] (hℓ : ℓ ≠ p)
  {n : ℕ} (a : Fin n → k') (c : k')

variable {X Y : B.Scheme} [IsNoetherian X.1] [IsNoetherian Y.1]
  {fX : X.1 ⟶ Spec (.of k')} {fY : Y.1 ⟶ Spec (.of k')}
  [LocallyOfFiniteType fX] [QuasiCompact fX] [IsSeparated fX]
  [LocallyOfFiniteType fY] [QuasiCompact fY] [IsSeparated fY]
  [IsAffine X.1] [IsAffine Y.1] [SmoothOfRelativeDimension n fX] [SmoothOfRelativeDimension (n - 1) fY]
  [ConnectedSpace X.1] [ConnectedSpace Y.1]
  [ConnectedSpace ↥(pullback fX (specAlgebraMap k' kbar))]
  [ConnectedSpace ↥(pullback fY (specAlgebraMap k' kbar))]

variable (F : LAdicSheaf.CoefficientSheaf B X ℓ O)
  (G : LAdicSheaf.CoefficientSheaf B Y ℓ O)
  (jX : CompactificationOf (Over.mk fX)) (jY : CompactificationOf (Over.mk fY))
  {V : Type (u + 1)} [AddCommGroup V] [Module E V]
  (φ : Module.End E V) (t : ∀ (K : Type u) [Field K] [Fintype K] [Algebra k K], K → E)

local notation "HXA" => fun i : ℕ => Hc B ℓ X fX jX kbar F.toLAdicSheaf ((n : ℤ) + i)
local notation "C" => fun i : ℕ => Hc B ℓ Y fY jY kbar G.toLAdicSheaf ((n : ℤ) - 1 + i)
local notation "FrobX" => fun i : ℕ => frobHc E F fX jX kbar p q' hcard' ((n : ℤ) + i)
local notation "FC" => fun i : ℕ => frobHc E G fY jY kbar p q' hcard' ((n : ℤ) - 1 + i)

set_option maxHeartbeats 800000 in
include hℓ in
/-- Equations (2.2.1) and the Gysin sequence of a smooth, geometrically connected
section give the data for the exponential-sum argument in tensor degree `n`.
The two point sums and the tensor injection concern the same coefficient sheaves. -/
theorem sectionData_of_weakLefschetz
    (hF : F.toLAdicSheaf.IsLisse) (hG : G.toLAdicSheaf.IsLisse)
    (d : ℕ) (hd : d ≠ 0) (hq : Fintype.card k' = Fintype.card k ^ d)
    (hX : ∀ (K : Type u) [Field K] [Fintype K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K],
      ∑ᶠ y : fieldValuedPoints fX K, frobeniusTraceAt E F y.1 =
        ∑ x : Fin n → K, ∏ i, t K (x i))
    (hY : ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] [Algebra k K] [Algebra k' K]
      [IsScalarTower k k' K], ∑ᶠ y : fieldValuedPoints fY K, frobeniusTraceAt E G y.1 =
        (Fintype.card K : E) * ∑ x : Fin n → K with
          sectionFn (fun i => algebraMap k' K (a i)) (algebraMap k' K c) x = 0, ∏ i, t K (x i)) :
    letI modX (i : ℕ) : Module E (HXA i) := F.rationalCohomologyModule fX jX kbar ((n : ℤ) + i) E
    letI modY (i : ℕ) : Module E (C i) := G.rationalCohomologyModule fY jY kbar ((n : ℤ) - 1 + i) E
    ∀ S : @GysinSequence E _ HXA C _ modX _ modY FrobX FC, S.WeakLefschetz →
      ∀ κ : (⨂[E] _ : Fin n, V) →ₗ[E] HXA 0, Function.Injective κ →
        κ ∘ₗ (PiTensorProduct.map (fun _ : Fin n => φ)) ^ d = FrobX 0 ∘ₗ κ →
        Nonempty (SectionData (k := k) φ t n) := by
  classical
  let modX (i : ℕ) : Module E (HXA i) := F.rationalCohomologyModule fX jX kbar ((n : ℤ) + i) E
  let modY (i : ℕ) : Module E (C i) := G.rationalCohomologyModule fY jY kbar ((n : ℤ) - 1 + i) E
  intro S hS κ hκ hcomm
  have lowX (i : ℤ) (hi : i < n) : Subsingleton (Hc B ℓ X fX jX kbar F.toLAdicSheaf i) :=
    vanishingBelowDimension B ℓ X k' fX jX kbar n (NeZero.ne _) _ hF i hi
  have lowY (i : ℤ) (hi : i < (n : ℤ) - 1) : Subsingleton (Hc B ℓ Y fY jY kbar G.toLAdicSheaf i) :=
    vanishingBelowDimension B ℓ Y k' fY jY kbar (n - 1) (NeZero.ne _) _ hG i (by omega)
  obtain ⟨NX, hNX⟩ := exists_forall_subsingleton_rationalGeometricCompactlySupportedCohomology
    B X ℓ fX jX kbar F.toLAdicSheaf
  obtain ⟨NY, hNY⟩ := exists_forall_subsingleton_rationalGeometricCompactlySupportedCohomology
    B Y ℓ fY jY kbar G.toLAdicSheaf
  let N := NX + NY + 1
  have upX (i : ℤ) (hi : (n : ℤ) + N ≤ i) : Subsingleton (Hc B ℓ X fX jX kbar F.toLAdicSheaf i) :=
    hNX i (by dsimp [N] at hi; omega)
  have upY (i : ℤ) (hi : (n : ℤ) - 1 + N ≤ i) : Subsingleton (Hc B ℓ Y fY jY kbar G.toLAdicSheaf i) :=
    hNY i (by dsimp [N] at hi; omega)
  refine ⟨{
    d := d
    degree_ne_zero := hd
    A := HXA
    B := C
    modA := fun i => F.rationalCohomologyModule fX jX kbar ((n : ℤ) + i) E
    modB := fun i => G.rationalCohomologyModule fY jY kbar ((n : ℤ) - 1 + i) E
    finiteA := fun i => finiteDimensional_Hc E F fX jX kbar p q' hcard' hℓ _
    finiteB := fun i => finiteDimensional_Hc E G fY jY kbar p q' hcard' hℓ _
    FA := FrobX
    FB := FC
    seq := S
    lef := hS
    κ := κ
    injective := hκ
    comm := hcomm
    cutoff := N
    vanishA := fun i hi => upX _ (by omega)
    vanishB := fun i hi => upY _ (by omega)
    traces := ?_ }⟩
  intro m hm
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k'
  obtain ⟨K, hcardK, hrank⟩ :=
    FiniteField.exists_intermediateField_card_eq_pow k' kbar p q' hcard' (n := m) hm
  have : Finite K := Nat.finite_of_card_ne_zero
    (by rw [hcardK]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let : Fintype K := Fintype.ofFinite K
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    fun i => algebraMap k' K (a i), algebraMap k' K c, ?_, ?_, ?_⟩
  · rw [Module.card_eq_pow_finrank (K := k') (V := K), hrank, hq]
  · have h := sum_range_trace_frobHc_pow_eq_finsum E F fX hF n jX kbar p q' hcard' hℓ K
      n n N ⟨n, by ring⟩ lowX upX
    rw [hrank, hX] at h
    exact h
  · have h := sum_range_trace_frobHc_pow_eq_finsum E G fY hG (n - 1) jY kbar p q' hcard' hℓ K
      ((n : ℤ) - 1) (n + 1) N ⟨n, by push_cast; ring⟩ lowY upY
    rw [hrank, hY] at h
    exact (Finset.sum_congr rfl (fun i _ => by rw [Nat.add_right_comm n i 1])).trans h

end ZhangWeilII.Coefficients
