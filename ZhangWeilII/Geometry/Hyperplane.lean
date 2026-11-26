module

public import ZhangWeilII.Analytic.PathSum
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.RingHom.LocallyStandardSmooth

/-!
# Construction 2.5: the hyperplane section

This file formalizes the algebraic part of Construction 2.5 of D. Zhang, *On an elementary proof
of Weil II*.

Consider the closed embedding `𝔸ⁿ → 𝔸ⁿ⁺¹`,
`(x₁, …, xₙ) ↦ (z₁, …, zₙ, z_{n+1}) = (x₁, …, xₙ, x₁x₂ + ⋯ + x_{n-1}xₙ)`, and let `Y ⊂ 𝔸ⁿ` be the
preimage of a hyperplane `a₁z₁ + ⋯ + aₙzₙ + a_{n+1}z_{n+1} + c = 0`. For a general hyperplane
`a_{n+1} ≠ 0`, so we may normalize `a_{n+1} = 1`; then `Y = {P = 0}` with
`P = x₁x₂ + ⋯ + x_{n-1}xₙ + a₁x₁ + ⋯ + aₙxₙ + c`.

The weak Lefschetz theorem provides a dense open set of hyperplanes; in the chart `a_{n+1} = 1`
it contains a nonempty principal open `{D ≠ 0}` of the space of coefficients `(a₁, …, aₙ, c)`.
After passing to a finite extension of the ground field, one can choose the coefficients in this
open set so that `Y` is smooth (`exists_smooth_section`).

## Main definitions

* `ZhangWeilII.sectionPoly a c`: the polynomial `P`.
* `ZhangWeilII.IsSmoothHypersurface P`: the hypersurface `{P = 0}` is smooth in the sense of the
  Jacobian criterion.

## Main results

* `exists_tangency_polynomial`: the hyperplanes tangent to a hypersurface `{Q = 0}` (in the
  normalized chart) are contained in a proper closed subset of the space of hyperplanes: there are
  `n + 1` coefficients but the tangent hyperplanes are parametrized by the `n` coordinates of the
  point of tangency.
* `exists_smooth_section`: **Construction 2.5**, the choice of the hyperplane.
-/

@[expose] public section

namespace ZhangWeilII

open MvPolynomial

/-! ### The polynomial `P` -/

/-- Ring homomorphisms commute with the quadratic form `x₁x₂ + ⋯ + x_{n-1}xₙ`. -/
theorem map_pathForm {R S F : Type*} [CommSemiring R] [CommSemiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) {n : ℕ} (x : Fin n → R) :
    f (pathForm x) = pathForm fun i => f (x i) := by
  simp only [pathForm, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- Ring homomorphisms commute with the polynomial function `P` of Construction 2.5. -/
theorem map_sectionFn {R S F : Type*} [CommSemiring R] [CommSemiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) {n : ℕ} (a : Fin n → R) (c : R) (x : Fin n → R) :
    f (sectionFn a c x) = sectionFn (fun i => f (a i)) (f c) fun i => f (x i) := by
  simp only [sectionFn, map_add, map_sum, map_mul, map_pathForm]

/-- The polynomial `P = x₁x₂ + ⋯ + x_{n-1}xₙ + a₁x₁ + ⋯ + aₙxₙ + c` of Construction 2.5. -/
noncomputable def sectionPoly {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) (c : R) :
    MvPolynomial (Fin n) R :=
  sectionFn (fun i => C (a i)) (C c) X

/-- The polynomial `P` written out. -/
theorem sectionPoly_eq {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) (c : R) :
    sectionPoly a c = pathForm X + ∑ i, C (a i) * X i + C c :=
  rfl

/-- The value of `P` at a point is `sectionFn a c x`. -/
theorem eval_sectionPoly {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) (c : R)
    (x : Fin n → R) : eval x (sectionPoly a c) = sectionFn a c x := by
  simp [sectionPoly, map_sectionFn]

/-- The value of `P` at a point with coordinates in an `R`-algebra. -/
theorem aeval_sectionPoly {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (a : Fin n → R) (c : R) (x : Fin n → S) :
    aeval x (sectionPoly a c) =
      sectionFn (fun i => algebraMap R S (a i)) (algebraMap R S c) x := by
  simp [sectionPoly, map_sectionFn]

/-- The polynomial `P` is compatible with change of the coefficient ring. -/
theorem map_sectionPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (a : Fin n → R) (c : R) :
    MvPolynomial.map f (sectionPoly a c) = sectionPoly (fun i => f (a i)) (f c) := by
  simp [sectionPoly, map_sectionFn]

/-- The partial derivatives of `P` are those of its quadratic part, shifted by the coefficients
of the linear part. -/
theorem pderiv_sectionPoly {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) (c : R)
    (i : Fin n) :
    pderiv i (sectionPoly a c) = pderiv i (pathForm X : MvPolynomial (Fin n) R) + C (a i) := by
  classical
  simp [sectionPoly_eq, Pi.single_apply]

/-! ### The Jacobian criterion -/

/-- The hypersurface `{P = 0}` of `𝔸ᴺ` is *smooth in the sense of the Jacobian criterion*: `P` and
its partial derivatives generate the unit ideal. -/
def IsSmoothHypersurface {k : Type*} [CommRing k] {N : ℕ} (P : MvPolynomial (Fin N) k) : Prop :=
  Ideal.span (insert P (Set.range fun i => pderiv i P)) = ⊤

/-- If `P` has no singular zero over an algebraically closed extension `K` of `k`, then `P` and
its partial derivatives generate the unit ideal of `k[x₁,…,x_N]` (Hilbert's Nullstellensatz). -/
theorem isSmoothHypersurface_of_no_singular_zero {k : Type*} [Field k] {N : ℕ} {K : Type*}
    [Field K] [Algebra k K] [IsAlgClosed K] (P : MvPolynomial (Fin N) k)
    (h : ∀ x : Fin N → K, aeval x P = 0 → ∃ i, aeval x (pderiv i P) ≠ 0) :
    IsSmoothHypersurface P := by
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  have hz : P ∈ M := hle (Ideal.subset_span (Set.mem_insert _ _))
  rw [hx] at hz
  obtain ⟨i, hi⟩ := h x (by simpa using hz)
  have hd : pderiv i P ∈ M :=
    hle (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i)))
  rw [hx] at hd
  exact hi (by simpa using hd)

/-- If `{P = 0}` is smooth in the sense of the Jacobian criterion, the classes of the partial
derivatives of `P` generate the unit ideal of `k[x₁,…,x_N]/(P)`. -/
theorem IsSmoothHypersurface.span_range_mk_pderiv {k : Type*} [CommRing k] {N : ℕ}
    {P : MvPolynomial (Fin N) k} (h : IsSmoothHypersurface P) :
    Ideal.span (Set.range fun i => Ideal.Quotient.mk (Ideal.span {P}) (pderiv i P)) = ⊤ := by
  have hmap := congrArg (Ideal.map (Ideal.Quotient.mk (Ideal.span {P}))) h
  rw [Ideal.map_top, Ideal.map_span, Set.image_insert_eq,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self P), Ideal.span_insert_zero,
    ← Set.range_comp] at hmap
  exact hmap

/-! ### Tangent hyperplanes -/

/-- A singular zero determines every hyperplane coefficient as a polynomial in the coordinates
of that zero: if `x` is a singular zero of `Q + b₁x₁ + ⋯ + b_N x_N + b₀`, then `bᵢ = -∂ᵢQ(x)` and
`b₀ = -Q(x) + ∑ᵢ ∂ᵢQ(x) xᵢ`. This is the parametrization of the bad coefficients by the points
of `𝔸ᴺ`; the constant coefficient `b₀` is indexed by `none`. -/
noncomputable def tangentParameters {R : Type*} [CommRing R] {N : ℕ}
    (Q : MvPolynomial (Fin N) R) : Option (Fin N) → MvPolynomial (Fin N) R
  | some i => -pderiv i Q
  | none => -Q + ∑ i, pderiv i Q * X i

/-- The coefficients of tangent hyperplanes obey a nonzero polynomial relation: there are `N + 1`
coefficients, and they are polynomials in only `N` point coordinates. -/
theorem exists_tangency_relation {k : Type*} [Field k] {N : ℕ} (Q : MvPolynomial (Fin N) k) :
    ∃ T : MvPolynomial (Option (Fin N)) k, T ≠ 0 ∧ aeval (tangentParameters Q) T = 0 := by
  have h : ¬ AlgebraicIndependent k (tangentParameters Q) := by
    intro hi
    have hc := hi.lift_cardinalMk_le_trdeg
    simp at hc
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨T, hT, hne⟩ := h
  exact ⟨T, hne, hT⟩

/-- A hyperplane section with a singular point is the tangent hyperplane section at that
point. -/
theorem eval_tangentParameters_of_singular {R : Type*} [CommRing R] {N : ℕ}
    (Q : MvPolynomial (Fin N) R) (b : Option (Fin N) → R) (x : Fin N → R)
    (hz : eval x Q + ∑ i, b (some i) * x i + b none = 0)
    (hd : ∀ i, eval x (pderiv i Q) + b (some i) = 0) :
    (fun i => eval x (tangentParameters Q i)) = b := by
  have hb (i) : b (some i) = -eval x (pderiv i Q) := by linear_combination hd i
  funext i
  cases i with
  | some i => simp [tangentParameters, hb]
  | none =>
    simp only [hb, neg_mul, Finset.sum_neg_distrib] at hz
    simp only [tangentParameters, map_add, map_neg, map_sum, map_mul, eval_X]
    linear_combination -hz

/-- The tangent hyperplanes are contained in a hypersurface of the space of hyperplanes: there
is a nonzero polynomial `T` in the coefficients `(b₁, …, b_N, b₀)` which vanishes whenever
`Q + b₁x₁ + ⋯ + b_N x_N + b₀` has a singular zero. -/
theorem exists_tangency_polynomial {k : Type*} [Field k] {N : ℕ} (Q : MvPolynomial (Fin N) k) :
    ∃ T : MvPolynomial (Option (Fin N)) k, T ≠ 0 ∧
      ∀ (b : Option (Fin N) → k) (x : Fin N → k),
        eval x Q + ∑ i, b (some i) * x i + b none = 0 →
        (∀ i, eval x (pderiv i Q) + b (some i) = 0) → eval b T = 0 := by
  obtain ⟨T, hT, hrel⟩ := exists_tangency_relation Q
  refine ⟨T, hT, fun b x hz hd => ?_⟩
  have h := comp_aeval_apply (f := tangentParameters Q)
    (aeval x : MvPolynomial (Fin N) k →ₐ[k] k) T
  rw [hrel, map_zero] at h
  simp only [aeval_eq_eval] at h
  rw [eval_tangentParameters_of_singular Q b x hz hd] at h
  exact h.symm

/-! ### Construction 2.5 -/

/-- **Construction 2.5**, choice of the hyperplane. Let `K` be an algebraic closure of `k` and
`D` a nonzero polynomial in the coefficients `(a₁, …, aₙ, c)` (a nonempty principal open of the
space of hyperplanes, e.g. inside the open set furnished by the weak Lefschetz theorem). Then
there are a finite extension `k'` of `k` inside `K` and coefficients `a₁, …, aₙ, c ∈ k'` in this
open set such that `Y = {P = 0}` is smooth over `k'` (in the sense of the Jacobian criterion,
see `IsSmoothHypersurface.smooth`). -/
theorem exists_smooth_section (k : Type*) [Field k] (K : Type*) [Field K] [Algebra k K]
    [IsAlgClosed K] [Algebra.IsAlgebraic k K] (n : ℕ) (D : MvPolynomial (Fin (n + 1)) K)
    (hD : D ≠ 0) :
    ∃ (k' : IntermediateField k K) (_ : FiniteDimensional k k') (a : Fin n → k') (c : k'),
      eval (fun i => ((Fin.snoc a c : Fin (n + 1) → k') i : K)) D ≠ 0 ∧
      IsSmoothHypersurface (sectionPoly a c) := by
  classical
  -- the tangent hyperplanes of the quadric `x₁x₂ + ⋯ + x_{n-1}xₙ` lie in `{T = 0}`
  obtain ⟨T, hT, htan⟩ := exists_tangency_polynomial (pathForm X : MvPolynomial (Fin n) K)
  -- reindex `D` by `Option (Fin n)`, the constant coefficient `c` corresponding to `none`
  have hD' : rename finSuccEquivLast D ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ finSuccEquivLast.injective)).mpr hD
  -- `K` is infinite, so `T * D` does not vanish at some point `b`
  obtain ⟨b, hb⟩ : ∃ b : Option (Fin n) → K, eval b (T * rename finSuccEquivLast D) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hT hD' (MvPolynomial.funext fun b => by simpa using h b)
  rw [map_mul, mul_ne_zero_iff] at hb
  -- the coordinates of `b` generate a finite extension of `k`
  let k' : IntermediateField k K := IntermediateField.adjoin k (Set.range b)
  have hk' : FiniteDimensional k k' :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  let b' (i : Option (Fin n)) : k' :=
    ⟨b i, IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩
  refine ⟨k', hk', fun i => b' (some i), b' none, ?_, ?_⟩
  · have hsnoc : (fun i => ((Fin.snoc (fun i => b' (some i)) (b' none) : Fin (n + 1) → k') i : K))
        = b ∘ finSuccEquivLast := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [b']
      · simp [b']
    rw [hsnoc, ← eval_rename]
    exact hb.2
  · refine isSmoothHypersurface_of_no_singular_zero (K := K) _ fun x hx => ?_
    by_contra! h
    refine hb.1 (htan b x ?_ fun i => ?_)
    · rw [aeval_sectionPoly] at hx
      simpa [sectionFn, map_pathForm, b'] using hx
    · have hi := h i
      rw [pderiv_sectionPoly, map_add, aeval_C] at hi
      have hmap : MvPolynomial.map (algebraMap k' K) (pathForm X : MvPolynomial (Fin n) k') =
          pathForm X := by
        simp [map_pathForm]
      rw [← hmap, pderiv_map, eval_map, ← aeval_def]
      exact hi

end ZhangWeilII
