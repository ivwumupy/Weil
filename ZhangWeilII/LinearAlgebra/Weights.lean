module

public import ZhangWeilII.Analytic.PowerSeries
public import ZhangWeilII.LinearAlgebra.ExactTrace
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Weights of an endomorphism

In D. Zhang, *On an elementary proof of Weil II*, a cohomology group *has weights `≤ w`* if every
eigenvalue `β` of the geometric Frobenius `F` on it satisfies `|ι(β)| ≤ q^{w/2}`, for a fixed
embedding `ι` of the coefficient field into `ℂ`.

Here the cohomology group is a finite-dimensional vector space `V` over a field `K`, the Frobenius
is an endomorphism `φ` of `V`, `ι : K →+* ℂ` is a ring homomorphism, and the numbers `ι(β)` are
the complex roots of the image under `ι` of the characteristic polynomial of `φ`. (For `K = ℚ̄_ℓ`
these are literally the `ι(β)`, `β` an eigenvalue of `φ`.)

## Main definitions

* `ZhangWeilII.HasWeightsLE ι q w φ`: every eigenvalue of `φ` has `ι`-absolute value `≤ q^{w/2}`.

## Main results

* `charpoly_dvd_charpoly_of_injective`, `HasWeightsLE.of_injective`: weights pass to
  `φ`-stable subspaces (used for the injections of the Künneth formula and of the exact
  sequence (†)).
* `roots_charpoly_pow`, `roots_map_charpoly_pow`: the eigenvalues of `φ^m` are the `m`-th powers
  of the eigenvalues of `φ`, with multiplicity.
* `map_trace_pow_eq_sum_roots`: `ι Tr(φ^m) = ∑_j ι(β_j)^m`.
* `hasWeightsLE_of_norm_trace_pow_le`: the transition from traces to eigenvalues in **Lemma 2.1**.
* `isRoot_charpoly_pow`, `HasWeightsLE.of_pow`: the invariance of weights under passing to a
  finite extension of the ground field, where `φ` is replaced by `φ^d` and `q` by `q^d`.
-/

@[expose] public section

namespace ZhangWeilII

open Polynomial

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- The endomorphism `φ` *has `ι`-weights `≤ w`* (relative to `q`) if every eigenvalue `β` of `φ`
satisfies `|ι(β)| ≤ q^{w/2}`. The numbers `ι(β)` are the complex roots of the image under `ι` of
the characteristic polynomial of `φ`. -/
def HasWeightsLE (ι : K →+* ℂ) (q w : ℝ) (φ : Module.End K V) : Prop :=
  ∀ z : ℂ, (φ.charpoly.map ι).IsRoot z → ‖z‖ ≤ q ^ (w / 2)

/-! ### Subspaces -/

/-- The characteristic polynomial of the restriction of an endomorphism to a stable subspace
divides its characteristic polynomial; here the subspace is given by an injective equivariant
map. -/
theorem charpoly_dvd_charpoly_of_injective {f : V →ₗ[K] W} (hf : Function.Injective f)
    {φ : Module.End K V} {Φ : Module.End K W} (h : f ∘ₗ φ = Φ ∘ₗ f) :
    φ.charpoly ∣ Φ.charpoly := by
  -- The image of `f` is `Φ`-stable, so `Φ` induces an endomorphism of `W ⧸ range f`.
  have hstable : LinearMap.range f ≤ (LinearMap.range f).comap Φ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨φ x, congr($h x)⟩
  -- Apply the multiplicativity of the characteristic polynomial to
  -- `0 → V → W → W ⧸ range f → 0`.
  exact Dvd.intro _ (charpoly_eq_mul_of_exact hf (LinearMap.exact_map_mkQ_range f)
    (Submodule.mkQ_surjective _) h (Submodule.mapQ_mkQ _ _ Φ (h := hstable)).symm).symm

/-- Weights pass to stable subspaces: if `V → W` is an injective map commuting with the
endomorphisms and `W` has weights `≤ w`, then so does `V`. -/
theorem HasWeightsLE.of_injective {ι : K →+* ℂ} {q w : ℝ} {f : V →ₗ[K] W}
    (hf : Function.Injective f) {φ : Module.End K V} {Φ : Module.End K W} (h : f ∘ₗ φ = Φ ∘ₗ f)
    (hΦ : HasWeightsLE ι q w Φ) : HasWeightsLE ι q w φ := by
  intro z hz
  exact hΦ z (hz.dvd (Polynomial.map_dvd ι (charpoly_dvd_charpoly_of_injective hf h)))

/-! ### Eigenvalues of powers -/

/-- The characteristic polynomial of the multiplication by a scalar `c` on a vector space of
finite dimension `n` is `(X - c) ^ n`. -/
theorem charpoly_smul_one {k : Type*} [Field k] {U : Type*} [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] (c : k) :
    (c • (1 : Module.End k U)).charpoly = (X - C c) ^ Module.finrank k U := by
  have h := LinearMap.charpoly_sub_smul (0 : Module.End k U) (-c)
  rw [zero_sub, neg_smul, neg_neg, LinearMap.charpoly_zero] at h
  simp [h, sub_eq_add_neg]

/-- Over an algebraically closed field, the roots of the characteristic polynomial of `ψ ^ m` are
the `m`-th powers of the roots of the characteristic polynomial of `ψ`, with multiplicity. -/
theorem roots_charpoly_pow {k : Type*} [Field k] [IsAlgClosed k] {U : Type*} [AddCommGroup U]
    [Module k U] [FiniteDimensional k U] (ψ : Module.End k U) (m : ℕ) :
    (ψ ^ m).charpoly.roots = ψ.charpoly.roots.map (· ^ m) := by
  induction hn : Module.finrank k U using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    rcases subsingleton_or_nontrivial U with hU | hU
    · -- In dimension `0` all characteristic polynomials are `1`.
      have h1 (χ : Module.End k U) : χ.charpoly = 1 :=
        eq_one_of_monic_natDegree_zero χ.charpoly_monic
          (by rw [LinearMap.charpoly_natDegree, Module.finrank_zero_of_subsingleton])
      simp [h1]
    · -- Otherwise `ψ` has an eigenvector `v`, with eigenvalue `μ`. Let `f : k → U` be the
      -- parametrization `c ↦ c • v` of the line `k v`; it intertwines `μ` and `ψ`.
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ψ
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      let f : k →ₗ[k] U := LinearMap.toSpanSingleton k U v
      have hf : Function.Injective f := smul_left_injective k hv.2
      let φ' : Module.End k k := μ • 1
      have h₁ : f ∘ₗ φ' = ψ ∘ₗ f := by
        ext
        simp [f, φ', hv.apply_eq_smul]
      -- The line is `ψ`-stable; let `φ''` be the endomorphism induced by `ψ` on the quotient.
      have hN : LinearMap.range f ≤ (LinearMap.range f).comap ψ := by
        rintro _ ⟨c, rfl⟩
        exact ⟨φ' c, congr($h₁ c)⟩
      let φ'' : Module.End k (U ⧸ LinearMap.range f) := (LinearMap.range f).mapQ _ ψ hN
      have h₂ : (LinearMap.range f).mkQ ∘ₗ ψ = φ'' ∘ₗ (LinearMap.range f).mkQ :=
        (Submodule.mapQ_mkQ _ _ ψ).symm
      have hlt : Module.finrank k (U ⧸ LinearMap.range f) < n := by
        have := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
        rw [LinearMap.finrank_range_of_inj hf, Module.finrank_self] at this
        omega
      -- Compare the characteristic polynomials of `ψ` and of `ψ ^ m` along the exact sequence
      -- `0 → k → U → U ⧸ k v → 0`, and apply the induction hypothesis to the quotient.
      have e₁ : ψ.charpoly = φ'.charpoly * φ''.charpoly :=
        charpoly_eq_mul_of_exact hf (LinearMap.exact_map_mkQ_range f) (Submodule.mkQ_surjective _)
          h₁ h₂
      have e₂ : (ψ ^ m).charpoly = (φ' ^ m).charpoly * (φ'' ^ m).charpoly :=
        charpoly_eq_mul_of_exact hf (LinearMap.exact_map_mkQ_range f) (Submodule.mkQ_surjective _)
          (Module.End.commute_pow_left_of_commute h₁.symm m).symm
          (Module.End.commute_pow_left_of_commute h₂.symm m).symm
      have hφ' : φ' ^ m = (μ ^ m) • 1 := by simp [φ', smul_pow]
      rw [e₁, e₂, roots_mul (φ'.charpoly_monic.mul φ''.charpoly_monic).ne_zero,
        roots_mul ((φ' ^ m).charpoly_monic.mul (φ'' ^ m).charpoly_monic).ne_zero,
        Multiset.map_add, ih _ hlt φ'' rfl, hφ', charpoly_smul_one, charpoly_smul_one,
        Module.finrank_self, pow_one, pow_one, roots_X_sub_C, roots_X_sub_C,
        Multiset.map_singleton]

/-- The eigenvalues of `φ ^ m`, seen through `ι`, are the `m`-th powers of the eigenvalues of
`φ`, with multiplicity. -/
theorem roots_map_charpoly_pow (ι : K →+* ℂ) (φ : Module.End K V) (m : ℕ) :
    ((φ ^ m).charpoly.map ι).roots = (φ.charpoly.map ι).roots.map (· ^ m) := by
  -- Base change to `ℂ` along `ι`.
  let : Algebra K ℂ := ι.toAlgebra
  have e (χ : Module.End K V) : χ.charpoly.map ι = (χ.baseChange ℂ).charpoly :=
    (LinearMap.charpoly_baseChange χ ℂ).symm
  rw [e, e, LinearMap.baseChange_pow, roots_charpoly_pow]

/-! ### Traces of powers -/

/-- `ι Tr(φ^m) = ∑_j ι(β_j)^m`, the sum over the eigenvalues of `φ` with multiplicity. -/
theorem map_trace_pow_eq_sum_roots (ι : K →+* ℂ) (φ : Module.End K V) (m : ℕ) :
    ι (LinearMap.trace K V (φ ^ m)) = ((φ.charpoly.map ι).roots.map (· ^ m)).sum := by
  -- Base change to `ℂ` along `ι`, where the trace is the sum of the eigenvalues.
  let : Algebra K ℂ := ι.toAlgebra
  have h₁ : ι (LinearMap.trace K V (φ ^ m)) = LinearMap.trace ℂ _ ((φ ^ m).baseChange ℂ) :=
    (LinearMap.trace_baseChange (φ ^ m) ℂ).symm
  have h₂ : ((φ ^ m).baseChange ℂ).charpoly = (φ ^ m).charpoly.map ι :=
    LinearMap.charpoly_baseChange (φ ^ m) ℂ
  rw [h₁, Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _), h₂,
    roots_map_charpoly_pow]

/-- The transition from traces to eigenvalues in the proof of **Lemma 2.1**: if
`|ι Tr(φ^m)| ≤ C (q^m)^{w/2}` for all `m ≥ 1`, then `φ` has weights `≤ w`. -/
theorem hasWeightsLE_of_norm_trace_pow_le {ι : K →+* ℂ} {q w C : ℝ} (hq : 0 < q)
    {φ : Module.End K V}
    (h : ∀ m : ℕ, 1 ≤ m → ‖ι (LinearMap.trace K V (φ ^ m))‖ ≤ C * (q ^ m) ^ (w / 2)) :
    HasWeightsLE ι q w φ := by
  intro z hz
  -- List the eigenvalues `ι(β_j)` with multiplicity; `z` is one of them.
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = (φ.charpoly.map ι).roots :=
    ⟨_, Multiset.coe_toList _⟩
  have hzl : z ∈ l := by
    rw [← Multiset.mem_coe, hl]
    exact (mem_roots (φ.charpoly_monic.map ι).ne_zero).2 hz
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hzl
  -- Apply the power series argument to this family, with `B = q^{w/2}`.
  refine norm_le_of_norm_powerSum_le (fun j : Fin l.length ↦ l[j.1]) (Real.rpow_pos_of_pos hq _)
    (C := C) (fun m hm ↦ ?_) i
  rw [Fin.sum_univ_fun_getElem l (· ^ m), Real.rpow_pow_comm hq.le, ← Multiset.sum_coe,
    ← Multiset.map_coe, hl, ← map_trace_pow_eq_sum_roots]
  exact h m hm

/-! ### Powers of the endomorphism -/

/-- If `ι(β)` is an eigenvalue of `φ` then `ι(β)^d` is an eigenvalue of `φ^d`. -/
theorem isRoot_charpoly_pow {ι : K →+* ℂ} {φ : Module.End K V} {z : ℂ}
    (hz : (φ.charpoly.map ι).IsRoot z) (d : ℕ) : ((φ ^ d).charpoly.map ι).IsRoot (z ^ d) := by
  rw [← mem_roots ((LinearMap.charpoly_monic _).map ι).ne_zero] at hz ⊢
  rw [roots_map_charpoly_pow]
  exact Multiset.mem_map_of_mem _ hz

/-- Passing to a finite extension of the ground field of degree `d` replaces `q` by `q^d` and the
Frobenius `φ` by `φ^d`; a weight bound over the extension gives the same bound over the ground
field. -/
theorem HasWeightsLE.of_pow {ι : K →+* ℂ} {q w : ℝ} (hq : 0 < q) {φ : Module.End K V} {d : ℕ}
    (hd : d ≠ 0) (h : HasWeightsLE ι (q ^ d) w (φ ^ d)) : HasWeightsLE ι q w φ := by
  intro z hz
  have hzd : ‖z‖ ^ d ≤ (q ^ d) ^ (w / 2) := by
    simpa only [norm_pow] using h (z ^ d) (isRoot_charpoly_pow hz d)
  exact le_rpow_of_pow_le_rpow (norm_nonneg z) hq hd hzd

/-- Passing to a finite extension of degree `d`, in the form used for cohomology groups: if
`V → W` is an injective map intertwining `φ ^ d` with `Φ` (in the application an isomorphism
between the cohomology over `𝔽_q` and over `𝔽_{q^d}`), and `Φ` has weights `≤ w` relative to
`q ^ d`, then `φ` has weights `≤ w` relative to `q`. -/
theorem HasWeightsLE.of_pow_of_injective {ι : K →+* ℂ} {q w : ℝ} (hq : 0 < q) {f : V →ₗ[K] W}
    (hf : Function.Injective f) {φ : Module.End K V} {Φ : Module.End K W} {d : ℕ} (hd : d ≠ 0)
    (h : f ∘ₗ φ ^ d = Φ ∘ₗ f) (hΦ : HasWeightsLE ι (q ^ d) w Φ) : HasWeightsLE ι q w φ :=
  (hΦ.of_injective hf h).of_pow hq hd

end ZhangWeilII
