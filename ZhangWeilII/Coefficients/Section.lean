module

public import ZhangWeilII.Coefficients.BaseChange
public import ZhangWeilII.Coefficients.Frobenius
public import ZhangWeilII.LinearAlgebra.TensorPower
public import ZhangWeilII.Cohomology.Proposition
public import ZhangWeilII.Analytic.TraceCharacter

/-! # The weight bound from a weak Lefschetz section over a finite coefficient field

The section can require a finite extension of the ground field for each tensor degree.
The trace identities below take values in the coefficient field, before choosing an embedding.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius TensorProduct
open scoped BigOperators

universe u v

namespace ZhangWeilII.Coefficients

variable {k : Type u} [Field k] [Fintype k] {E : Type} [Field E]
  {V : Type v} [AddCommGroup V] [Module E V] [FiniteDimensional E V]

/-- The geometric inputs in tensor degree `n` of the proof of Proposition 1.5.
`A i` and `B i` represent degrees `n+i` on the affine space and `n-1+i` on the
Tate-twisted hyperplane section, over a ground field of degree `d` over `k`. -/
structure SectionData (φ : Module.End E V)
    (t : ∀ (K : Type u) [Field K] [Fintype K] [Algebra k K], K → E) (n : ℕ) where
  d : ℕ
  degree_ne_zero : d ≠ 0
  A : ℕ → Type v
  B : ℕ → Type v
  [addA : ∀ i, AddCommGroup (A i)]
  [addB : ∀ i, AddCommGroup (B i)]
  [modA : ∀ i, Module E (A i)]
  [modB : ∀ i, Module E (B i)]
  [finiteA : ∀ i, FiniteDimensional E (A i)]
  [finiteB : ∀ i, FiniteDimensional E (B i)]
  FA : ∀ i, Module.End E (A i)
  FB : ∀ i, Module.End E (B i)
  seq : GysinSequence A B FA FB
  lef : seq.WeakLefschetz
  κ : (⨂[E] _ : Fin n, V) →ₗ[E] A 0
  injective : Function.Injective κ
  comm : κ ∘ₗ (PiTensorProduct.map (fun _ : Fin n => φ)) ^ d = FA 0 ∘ₗ κ
  cutoff : ℕ
  vanishA : ∀ i, cutoff ≤ i → Subsingleton (A i)
  vanishB : ∀ i, cutoff ≤ i → Subsingleton (B i)
  traces : ∀ m : ℕ, 1 ≤ m →
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra k K)
      (a : Fin n → K) (c : K),
      Fintype.card K = (Fintype.card k ^ d) ^ m ∧
      ∑ i ∈ Finset.range cutoff, (-1 : E) ^ (n + i) * LinearMap.trace E _ (FA i ^ m) =
        ∑ x : Fin n → K, ∏ j, t K (x j) ∧
      ∑ i ∈ Finset.range cutoff, (-1 : E) ^ (n + i + 1) * LinearMap.trace E _ (FB i ^ m) =
        (Fintype.card K : E) * ∑ x : Fin n → K with sectionFn a c x = 0, ∏ j, t K (x j)

attribute [local instance] SectionData.addA SectionData.addB SectionData.modA SectionData.modB
  SectionData.finiteA SectionData.finiteB

/-- The trace estimate on each section, followed by descent in the ground field and
the tensor power limit. Only the specified complex embedding occurs. -/
theorem hasWeightsLE_of_sections {φ : Module.End E V}
    {t : ∀ (K : Type u) [Field K] [Fintype K] [Algebra k K], K → E}
    (ι : E →+* ℂ) (w : ℝ) (r : ℕ)
    (ht : ∀ (K : Type u) [Field K] [Fintype K] [Algebra k K] (x : K),
      ‖ι (t K x)‖ ≤ r * (Fintype.card K : ℝ) ^ (w / 2))
    (sections : ∀ n : ℕ, 2 ≤ n → Nonempty (SectionData φ t n)) :
    HasWeightsLE ι (Fintype.card k) (w + 1) φ := by
  intro z hz
  have hq : 0 < (Fintype.card k : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine le_rpow_of_forall_pow_le (norm_nonneg z) hq fun n hn => ?_
  obtain ⟨s⟩ := sections n hn
  have hA := s.seq.hasWeightsLE_of_weakLefschetz hn s.lef s.cutoff s.vanishA s.vanishB
    (ι := ι) (q := Fintype.card k ^ s.d) (pow_pos Fintype.card_pos _) r w
  have hweight : HasWeightsLE ι ((Fintype.card k : ℝ) ^ s.d) (n * (w + 1) + 3) (s.FA 0) := by
    rw [← Nat.cast_pow]
    apply hA
    intro m hm
    obtain ⟨K, _, _, _, _, a, c, hc, hX, hY⟩ := s.traces m hm
    obtain ⟨ψ, hψ⟩ := exists_addChar_ne_one K
    refine ⟨K, inferInstance, inferInstance, inferInstance, ψ, a, c, fun x => ι (t K x),
      hc, hψ, ?_, ?_, ?_⟩
    · intro x
      simpa only [hc, Nat.cast_pow] using ht K x
    · simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_prod] using congrArg ι hX
    · simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_prod, map_natCast]
        using congrArg ι hY
  have hTensor := hweight.of_pow_of_injective hq s.injective s.degree_ne_zero s.comm
  simpa only [norm_pow] using hTensor (z ^ n) (isRoot_charpoly_piTensorMap ι hz n)

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify

/-- Theorem 1.1 for a finite coefficient model, conditional on the section data above.
The hypothesis and conclusion are inequalities on eigenvalues in the algebraic closure. -/
theorem weil_II_of_sectionData {B : BigEtaleSite.{u}} {ℓ : ℕ} [Fact ℓ.Prime]
    {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Algebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    [Algebra O E] [IsLocalization (Submonoid.powers (ℓ : O)) E] [Algebra ℤ_[ℓ] E]
    [IsScalarTower ℤ_[ℓ] O E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]
    (L : Type) [Field L] [Algebra E L] [IsAlgClosed L]
    (F : LAdicSheaf.CoefficientSheaf B (affineLine B k) ℓ O) (hF : F.toLAdicSheaf.IsLisse)
    (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar]
    (p e : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ e) (hℓ : ℓ ≠ p)
    (j : CompactificationOf (Over.mk (affineLineMap k))) (ι : L →+* ℂ) (w : ℝ)
    (hw : ∀ (K : Type u) [Field K] [Finite K] (y : Spec (.of K) ⟶ (affineLine B k).1),
      letI := F.rationalStalkModule (geometricPointAt _ (pointOf y)) E
      ∀ γ : L, Module.End.HasEigenvalue ((frobeniusAt E F y).baseChange L) γ →
        ‖ι γ‖ ≤ (Nat.card K : ℝ) ^ (w / 2))
    (sections :
      letI := F.rationalCohomologyModule (affineLineMap k) j kbar 1 E
      ∀ n : ℕ, 2 ≤ n → Nonempty (SectionData (k := k) (frobHc E F (affineLineMap k) j kbar p e hcard 1)
        (fun K _ _ _ x => frobeniusTraceAt E F (affineLinePoint k x)) n)) :
    letI := F.rationalCohomologyModule (affineLineMap k) j kbar 1 E
    ∀ α : L, Module.End.HasEigenvalue ((frobHc E F (affineLineMap k) j kbar p e hcard 1).baseChange L) α →
      ‖ι α‖ ≤ (Fintype.card k : ℝ) ^ ((w + 1) / 2) := by
  let ιE := ι.comp (algebraMap E L)
  have hwE : HasPointwiseWeightLE E F ιE w := by
    intro K _ _ y
    let := F.rationalStalkModule (geometricPointAt _ (pointOf y)) E
    let := finiteDimensional_stalk E F (geometricPointAt _ (pointOf y))
    let f := frobeniusAt E F y
    exact (hasWeightsLE_baseChange_iff f ι _ _).mp
      ((hasWeightsLE_iff_forall_eigenvalue (f.baseChange L) ι _ _).mpr (hw K y))
  obtain ⟨r, hr⟩ := exists_norm_map_frobeniusTraceAt_le E F hF hwE
  let := F.rationalCohomologyModule (affineLineMap k) j kbar 1 E
  let := finiteDimensional_Hc E F (affineLineMap k) j kbar p e hcard hℓ 1
  let φ := frobHc E F (affineLineMap k) j kbar p e hcard 1
  apply (hasWeightsLE_iff_forall_eigenvalue (φ.baseChange L) ι _ _).mp
  apply (hasWeightsLE_baseChange_iff φ ι _ _).mpr
  exact hasWeightsLE_of_sections ιE w r (fun K _ _ _ x => by
    simpa only [Nat.card_eq_fintype_card] using hr K (affineLinePoint k x)) sections

end ZhangWeilII.Coefficients
