module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# From traces to eigenvalues, and the tensor power limit

This file formalizes the two purely analytic steps of D. Zhang, *On an elementary proof of
Weil II*.

## The power series argument in the proof of Lemma 2.1

Let `β_j` be finitely many complex numbers (in the application: the images under `ι` of the
Frobenius eigenvalues, with multiplicity) such that `|∑_j β_j^m| ≤ C B^m` for all `m ≥ 1`. Then

* the power series `∑_{m ≥ 1} (∑_j β_j^m) T^{m-1}` converges for `|T| < B⁻¹`
  (`summable_powerSum_mul_pow`);
* it is the expansion of `∑_j β_j / (1 - β_j T)` (`hasSum_powerSum_mul_pow`);
* since each `β_j⁻¹` (for `β_j ≠ 0`) is a pole of this rational function, `|β_j| ≤ B`
  (`norm_le_of_norm_powerSum_le`).

In the paper `B = q^{(n(w+1)+3)/2}`.

## Letting `n` tend to infinity (proof that Proposition 1.5 implies Theorem 1.1)

If `x^n ≤ q^{(n(w+1)+3)/2}` then `x ≤ q^{(w+1)/2 + 3/(2n)}` (`le_rpow_add_of_pow_le`); letting
`n → ∞` gives `x ≤ q^{(w+1)/2}` (`le_rpow_of_forall_pow_le`).

## Passing to a finite extension of `𝔽_q`

If the ground field is replaced by its extension of degree `d`, both `q` and the absolute values
of the Frobenius eigenvalues are raised to the `d`-th power; taking `d`-th roots recovers the
bound over `𝔽_q` (`le_rpow_of_pow_le_rpow`).
-/

@[expose] public section

namespace ZhangWeilII

open Finset Filter Topology

/-! ### The power series argument of Lemma 2.1 -/

section PowerSeries

variable {I : Type*} [Fintype I]

/-- The power series `∑_{m ≥ 1} (∑_j β_j^m) T^{m-1}` converges for `|T| < B⁻¹` as soon as
`|∑_j β_j^m| ≤ C B^m` for all `m ≥ 1`. (The summation index is shifted: `m ↦ m + 1`.) -/
theorem summable_powerSum_mul_pow (β : I → ℂ) {B C : ℝ} (hB : 0 < B)
    (h : ∀ m : ℕ, 1 ≤ m → ‖∑ j, β j ^ m‖ ≤ C * B ^ m) {T : ℂ} (hT : ‖T‖ < B⁻¹) :
    Summable fun m : ℕ => (∑ j, β j ^ (m + 1)) * T ^ m := by
  have hBT : B * ‖T‖ < 1 := by
    calc B * ‖T‖ < B * B⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hB.ne'
  have hgeom : Summable fun m : ℕ => C * B * (B * ‖T‖) ^ m :=
    (summable_geometric_of_lt_one (by positivity) hBT).mul_left _
  refine hgeom.of_norm_bounded fun m => ?_
  calc ‖(∑ j, β j ^ (m + 1)) * T ^ m‖ = ‖∑ j, β j ^ (m + 1)‖ * ‖T‖ ^ m := by
        rw [norm_mul, norm_pow]
    _ ≤ C * B ^ (m + 1) * ‖T‖ ^ m := by
        gcongr
        exact h (m + 1) (by omega)
    _ = C * B * (B * ‖T‖) ^ m := by ring

/-- The identity `∑_{m ≥ 1} (∑_j β_j^m) T^{m-1} = ∑_j β_j / (1 - β_j T)`, valid for `T` close
to `0` (precisely: whenever `|β_j T| < 1` for all `j`). -/
theorem hasSum_powerSum_mul_pow (β : I → ℂ) {T : ℂ} (hT : ∀ j, ‖β j * T‖ < 1) :
    HasSum (fun m : ℕ => (∑ j, β j ^ (m + 1)) * T ^ m) (∑ j, β j / (1 - β j * T)) := by
  have hj (j : I) : HasSum (fun m : ℕ => β j ^ (m + 1) * T ^ m) (β j / (1 - β j * T)) := by
    convert (hasSum_geometric_of_norm_lt_one (hT j)).mul_left (β j) using 2 with m
    · ring
    · exact div_eq_mul_inv _ _
  simpa only [Finset.sum_mul] using hasSum_sum fun j _ => hj j

/-- The sum of the power series `∑_{m ≥ 1} (∑_j β_j^m) T^{m-1}` is analytic on the disc
`|T| < B⁻¹`: by `summable_powerSum_mul_pow` its radius of convergence is at least `B⁻¹`. -/
theorem analyticOnNhd_tsum_powerSum_mul_pow (β : I → ℂ) {B C : ℝ} (hB : 0 < B)
    (h : ∀ m : ℕ, 1 ≤ m → ‖∑ j, β j ^ m‖ ≤ C * B ^ m) :
    AnalyticOnNhd ℂ (fun T : ℂ => ∑' m : ℕ, (∑ j, β j ^ (m + 1)) * T ^ m)
      (Metric.ball 0 B⁻¹) := by
  set p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun m : ℕ => ∑ j, β j ^ (m + 1)
  have hrad : ENNReal.ofReal B⁻¹ ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    have hr' : ‖((r : ℝ) : ℂ)‖ < B⁻¹ := by
      rw [Complex.norm_real, NNReal.norm_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hB)).1 (by simpa using hr)
    have hs := (summable_powerSum_mul_pow β hB h hr').tendsto_atTop_zero.norm
    refine p.le_radius_of_tendsto (l := 0) ?_
    simpa [p] using hs
  have hsum : p.sum = fun T : ℂ => ∑' m : ℕ, (∑ j, β j ^ (m + 1)) * T ^ m :=
    funext fun T => FormalMultilinearSeries.ofScalars_sum_eq _ T
  rw [← hsum, ← Metric.eball_ofReal]
  exact p.analyticOnNhd.mono (Metric.eball_subset_eball hrad)

/-- Each `β_j⁻¹` (for `β_j ≠ 0`) is a pole, in fact a simple pole, of the rational function
`∑_i β_i / (1 - β_i T)`. -/
theorem meromorphicOrderAt_sum_div_eq_neg_one (β : I → ℂ) {j : I} (hj : β j ≠ 0) :
    meromorphicOrderAt (fun T : ℂ => ∑ i, β i / (1 - β i * T)) (β j)⁻¹ = -1 := by
  classical
  rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl,
    meromorphicOrderAt_eq_int_iff (by fun_prop)]
  refine ⟨fun T => -(#{i | β i = β j} : ℂ) +
    (T - (β j)⁻¹) * ∑ i with β i ≠ β j, β i / (1 - β i * T), ?_, ?_, ?_⟩
  · refine analyticAt_const.add (.mul (by fun_prop) (Finset.analyticAt_fun_sum _ fun i hi => ?_))
    refine analyticAt_const.div (by fun_prop) ?_
    rw [sub_ne_zero, ne_comm, Ne, mul_inv_eq_one₀ hj]
    exact (Finset.mem_filter.1 hi).2
  · simp
  · filter_upwards [self_mem_nhdsWithin] with T hT
    have hT' : T - (β j)⁻¹ ≠ 0 := sub_ne_zero.2 hT
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => β i = β j)]
    have h1 : ∑ i with β i = β j, β i / (1 - β i * T) =
        (#{i | β i = β j} : ℂ) * (β j / (1 - β j * T)) := by
      rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
        nsmul_eq_mul]
    have h2 : 1 - β j * T = -β j * (T - (β j)⁻¹) := by field_simp; ring
    rw [h1, h2, zpow_neg_one, smul_eq_mul, mul_add, inv_mul_cancel_left₀ hT']
    congr 1
    field_simp

/-- The transition from traces to eigenvalues in the proof of **Lemma 2.1**: if
`|∑_j β_j^m| ≤ C B^m` for all `m ≥ 1`, then `|β_j| ≤ B` for all `j`. -/
theorem norm_le_of_norm_powerSum_le (β : I → ℂ) {B C : ℝ} (hB : 0 < B)
    (h : ∀ m : ℕ, 1 ≤ m → ‖∑ j, β j ^ m‖ ≤ C * B ^ m) (j : I) : ‖β j‖ ≤ B := by
  by_contra! hj
  have hj0 : β j ≠ 0 := norm_pos_iff.1 (hB.trans hj)
  set g : ℂ → ℂ := fun T => ∑' m : ℕ, (∑ j, β j ^ (m + 1)) * T ^ m
  set R : ℂ → ℂ := fun T => ∑ i, β i / (1 - β i * T)
  have hmem : (β j)⁻¹ ∈ Metric.ball (0 : ℂ) B⁻¹ := by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_strictAnti₀ hB hj
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 B⁻¹) := analyticOnNhd_tsum_powerSum_mul_pow β hB h
  have h0 : g =ᶠ[𝓝 0] R := by
    have : ∀ᶠ T : ℂ in 𝓝 0, ∀ i, ‖β i * T‖ < 1 := by
      rw [Filter.eventually_all]
      intro i
      have hc : ContinuousAt (fun T : ℂ => ‖β i * T‖) 0 := by fun_prop
      exact hc.eventually_lt continuousAt_const (by simp)
    filter_upwards [this] with T hT using (hasSum_powerSum_mul_pow β hT).tsum_eq
  have hgR : MeromorphicOn (g - R) (Metric.ball 0 B⁻¹) := hg.meromorphicOn.sub (by fun_prop)
  have htop0 : meromorphicOrderAt (g - R) 0 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.2 <|
      (h0.filter_mono nhdsWithin_le_nhds).mono fun T hT => sub_eq_zero.2 hT
  have htop := hgR.meromorphicOrderAt_eq_top_of_isPreconnected (convex_ball 0 B⁻¹).isPreconnected
    (Metric.mem_ball_self (inv_pos.2 hB)) hmem htop0
  have hcongr : R =ᶠ[𝓝[≠] (β j)⁻¹] g :=
    (meromorphicOrderAt_eq_top_iff.1 htop).mono fun T hT => (sub_eq_zero.1 hT).symm
  have hnonneg := (hg _ hmem).meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr hcongr, meromorphicOrderAt_sum_div_eq_neg_one β hj0] at hnonneg
  exact absurd hnonneg (by decide)

end PowerSeries

/-! ### Letting `n` tend to infinity -/

/-- If `x^n ≤ q^{(n(w+1)+3)/2}` then `x ≤ q^{(w+1)/2 + 3/(2n)}`. -/
theorem le_rpow_add_of_pow_le {x q w : ℝ} (hx : 0 ≤ x) (hq : 0 < q) {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n ≤ q ^ (((n : ℝ) * (w + 1) + 3) / 2)) :
    x ≤ q ^ ((w + 1) / 2 + 3 / (2 * (n : ℝ))) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  calc x = (x ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx hn).symm
    _ ≤ (q ^ (((n : ℝ) * (w + 1) + 3) / 2)) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg hx n) h (by positivity)
    _ = q ^ ((((n : ℝ) * (w + 1) + 3) / 2) * (n : ℝ)⁻¹) := (Real.rpow_mul hq.le _ _).symm
    _ = q ^ ((w + 1) / 2 + 3 / (2 * (n : ℝ))) := by
        congr 1
        field_simp

/-- The tensor power trick: if `x^n ≤ q^{(n(w+1)+3)/2}` for all `n ≥ 2`, then `x ≤ q^{(w+1)/2}`. -/
theorem le_rpow_of_forall_pow_le {x q w : ℝ} (hx : 0 ≤ x) (hq : 0 < q)
    (h : ∀ n : ℕ, 2 ≤ n → x ^ n ≤ q ^ (((n : ℝ) * (w + 1) + 3) / 2)) :
    x ≤ q ^ ((w + 1) / 2) := by
  have hexp : Tendsto (fun n : ℕ => (w + 1) / 2 + 3 / (2 * (n : ℝ))) atTop
      (𝓝 ((w + 1) / 2)) := by
    simpa [div_div] using
      (tendsto_const_div_atTop_nhds_zero_nat (3 / 2 : ℝ)).const_add ((w + 1) / 2)
  have hlim : Tendsto (fun n : ℕ => q ^ ((w + 1) / 2 + 3 / (2 * (n : ℝ)))) atTop
      (𝓝 (q ^ ((w + 1) / 2))) :=
    (Real.continuousAt_const_rpow hq.ne').tendsto.comp hexp
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact le_rpow_add_of_pow_le hx hq (by omega) (h n hn)

/-! ### Passing to a finite extension -/

/-- Taking `d`-th roots: if `x^d ≤ (q^d)^{W/2}` then `x ≤ q^{W/2}`. -/
theorem le_rpow_of_pow_le_rpow {x q W : ℝ} (hx : 0 ≤ x) (hq : 0 < q) {d : ℕ} (hd : d ≠ 0)
    (h : x ^ d ≤ (q ^ d) ^ (W / 2)) : x ≤ q ^ (W / 2) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  calc x = (x ^ d) ^ ((d : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx hd).symm
    _ ≤ ((q ^ d) ^ (W / 2)) ^ ((d : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg hx d) h (by positivity)
    _ = q ^ ((d : ℝ) * (W / 2) * (d : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast_mul hq.le, ← Real.rpow_mul hq.le]
    _ = q ^ (W / 2) := by
        congr 1
        field_simp

end ZhangWeilII
