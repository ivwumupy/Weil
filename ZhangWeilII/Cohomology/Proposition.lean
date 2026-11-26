module

public import ZhangWeilII.Cohomology.GysinSequence
public import ZhangWeilII.Analytic.TraceBound

/-!
# Lemma 2.2 and the proof of Proposition 1.5

This file formalizes, at the level of vector spaces with endomorphisms, **Lemma 2.2** and the
**proof of Proposition 1.5 assuming Lemma 2.6** of D. Zhang, *On an elementary proof of Weil II*.

The setting is a long exact sequence (†), `S : GysinSequence A B FA FB`, attached to a lisse
sheaf `𝒢 = ℰ^{⊠n}` on `𝔸ⁿ` and the smooth hypersurface `Y = {P = 0}` of Construction 2.5, where
`P = sectionFn a c`; recall `A i = H^{n+i}_c(𝔸ⁿ; 𝒢)`, `B i = H^{n-1+i}_c(Y; i^*𝒢(-1))` and
`S.M i = H^{n+i}_c(𝔸ⁿ; Rj_*j^*𝒢)`. The two inputs from the Grothendieck trace formula are
hypotheses of the statements below, for the finite field `k = 𝔽_{q^m}`, the trace function
`t : k → ℂ` of `ℰ` and a nontrivial additive character `ψ` of `k` (in the paper `ψ_m`):

* for `𝔸ⁿ`: `∑_e (-1)^e ι Tr(F^m, H^e_c(𝔸ⁿ; 𝒢)) = ∑_{x ∈ kⁿ} t(x₁) ⋯ t(xₙ)`;
* for `Y`: `∑_e (-1)^e ι Tr(F^m, H^e_c(Y; i^*𝒢(-1))) = q^m ∑_{x ∈ Y(k)} t(x₁) ⋯ t(xₙ)`, the factor
  `q^m = |k|` arising from the Tate twist `(-1)`.

With the indexing of (†), the cohomological degree of `A i` and of `S.M i` is `n + i`, and that
of `B i` is `n - 1 + i`; accordingly the signs are `(-1)^(n+i)` and `(-1)^(n+i+1)`.

## Main results

* `GysinSequence.cayley_trace`: **Lemma 2.2**,
  `∑_e (-1)^e ι Tr(F^m, H^e_c(𝔸ⁿ; Rj_*j^*𝒢)) = - ∑_{h ∈ kˣ} ∑_{x ∈ kⁿ} t(x₁) ⋯ t(xₙ) ψ(h P(x))`.
* `GysinSequence.trace_pow_eq_of_weakLefschetz`: the first display of the proof of
  Proposition 1.5: under weak Lefschetz,
  `ι Tr(F^m, Hⁿ_c(𝔸ⁿ; Rj_*j^*𝒢)) = (-1)^{n+1} ∑_{h ∈ kˣ} ∑_{x ∈ kⁿ} t(x₁) ⋯ t(xₙ) ψ(h P(x))`.
* `GysinSequence.hasWeightsLE_of_weakLefschetz`: **Proposition 1.5** for a hypersurface for which
  weak Lefschetz holds: `Hⁿ_c(𝔸ⁿ; ℰ^{⊠n})` has weights `≤ n(w+1)+3`.
-/

@[expose] public section

namespace ZhangWeilII

open Finset

universe v uk

variable {K : Type*} [Field K]

namespace GysinSequence

variable {A B : ℕ → Type v} [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]
  {FA : ∀ i, Module.End K (A i)} {FB : ∀ i, Module.End K (B i)}
  [∀ i, FiniteDimensional K (A i)] [∀ i, FiniteDimensional K (B i)]

/-- **Lemma 2.2.** Suppose `Y` is the smooth hypersurface in `𝔸ⁿ` defined by `P = 0`. Then

`∑_e (-1)^e ι Tr(F^m, H^e_c(𝔸ⁿ; Rj_*j^*(ℰ^{⊠n}))) = -∑_{h ∈ kˣ} ∑_{x ∈ kⁿ} t(x₁) ⋯ t(xₙ) ψ(h P(x))`,

where `k = 𝔽_{q^m}`. The hypotheses `hA`, `hB` are the Grothendieck trace formula for `𝔸ⁿ` and
for `Y`; the proof combines them with the exact sequence (†) to get equation (2.2.1) and then
uses the orthogonality of characters. -/
theorem cayley_trace (S : GysinSequence A B FA FB) (N : ℕ)
    (hAN : ∀ i, N ≤ i → Subsingleton (A i)) (hBN : ∀ i, N ≤ i → Subsingleton (B i))
    (ι : K →+* ℂ) (m n : ℕ) {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    {ψ : AddChar k ℂ} (hψ : ψ ≠ 1) (a : Fin n → k) (c : k) (t : k → ℂ)
    (hA : ∑ i ∈ range N, (-1 : ℂ) ^ (n + i) * ι (LinearMap.trace K (A i) (FA i ^ m)) =
      ∑ x : Fin n → k, ∏ j, t (x j))
    (hB : ∑ i ∈ range N, (-1 : ℂ) ^ (n + i + 1) * ι (LinearMap.trace K (B i) (FB i ^ m)) =
      (Fintype.card k : ℂ) * ∑ x : Fin n → k with sectionFn a c x = 0, ∏ j, t (x j)) :
    ∑ i ∈ range N, (-1 : ℂ) ^ (n + i) * ι (LinearMap.trace K (S.M i) (S.F i ^ m)) =
      -∑ h : kˣ, ∑ x : Fin n → k, (∏ j, t (x j)) * ψ (h * sectionFn a c x) := by
  -- the exact sequence (†): additivity of the alternating sums of traces, seen through `ι`
  have hι : ∑ i ∈ range N, (-1 : ℂ) ^ i * ι (LinearMap.trace K (S.M i) (S.F i ^ m)) =
      ∑ i ∈ range N, (-1 : ℂ) ^ i * ι (LinearMap.trace K (A i) (FA i ^ m)) +
        ∑ i ∈ range N, (-1 : ℂ) ^ i * ι (LinearMap.trace K (B i) (FB i ^ m)) := by
    simpa only [map_add, map_sum, map_mul, map_pow, map_neg, map_one] using
      congrArg ι (S.sum_trace_pow_eq N hAN hBN m)
  -- equation (2.2.1), by the Grothendieck trace formula for `𝔸ⁿ` and `Y` and the sequence (†)
  have h221 : ∑ i ∈ range N, (-1 : ℂ) ^ (n + i) * ι (LinearMap.trace K (S.M i) (S.F i ^ m)) =
      (∑ x : Fin n → k, ∏ j, t (x j)) -
        (Fintype.card k : ℂ) * ∑ x : Fin n → k with sectionFn a c x = 0, ∏ j, t (x j) := by
    calc ∑ i ∈ range N, (-1 : ℂ) ^ (n + i) * ι (LinearMap.trace K (S.M i) (S.F i ^ m))
      _ = (-1 : ℂ) ^ n *
          ∑ i ∈ range N, (-1 : ℂ) ^ i * ι (LinearMap.trace K (S.M i) (S.F i ^ m)) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by rw [pow_add, mul_assoc]
      -- the exact sequence (†); `B i` sits in degree `n - 1 + i` and `(-1)^(n+i+1) = -(-1)^(n+i)`
      _ = ∑ i ∈ range N, (-1 : ℂ) ^ (n + i) * ι (LinearMap.trace K (A i) (FA i ^ m)) -
          ∑ i ∈ range N, (-1 : ℂ) ^ (n + i + 1) * ι (LinearMap.trace K (B i) (FB i ^ m)) := by
        rw [hι, mul_add, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      -- the Grothendieck trace formula for `𝔸ⁿ` and for `Y`
      _ = (∑ x : Fin n → k, ∏ j, t (x j)) -
          (Fintype.card k : ℂ) * ∑ x : Fin n → k with sectionFn a c x = 0, ∏ j, t (x j) := by
        rw [hA, hB]
  -- orthogonality of characters
  rw [h221]
  exact sum_sub_card_mul_sum_zeroLocus hψ (sectionFn a c) fun x => ∏ j, t (x j)

/-- The first display in the proof of **Proposition 1.5**: if weak Lefschetz holds for
`(Y, ℰ^{⊠n})`, then by Lemma 2.2

`ι Tr(F^m, Hⁿ_c(𝔸ⁿ; Rj_*j^*(ℰ^{⊠n}))) =
  (-1)^{n+1} ∑_{h ∈ kˣ} ∑_{x ∈ kⁿ} t(x₁) ⋯ t(xₙ) ψ(h P(x))`. -/
theorem trace_pow_eq_of_weakLefschetz (S : GysinSequence A B FA FB) (hS : S.WeakLefschetz)
    (N : ℕ) (hAN : ∀ i, N ≤ i → Subsingleton (A i)) (hBN : ∀ i, N ≤ i → Subsingleton (B i))
    (ι : K →+* ℂ) (m n : ℕ) {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    {ψ : AddChar k ℂ} (hψ : ψ ≠ 1) (a : Fin n → k) (c : k) (t : k → ℂ)
    (hA : ∑ i ∈ range N, (-1 : ℂ) ^ (n + i) * ι (LinearMap.trace K (A i) (FA i ^ m)) =
      ∑ x : Fin n → k, ∏ j, t (x j))
    (hB : ∑ i ∈ range N, (-1 : ℂ) ^ (n + i + 1) * ι (LinearMap.trace K (B i) (FB i ^ m)) =
      (Fintype.card k : ℂ) * ∑ x : Fin n → k with sectionFn a c x = 0, ∏ j, t (x j)) :
    ι (LinearMap.trace K (S.M 0) (S.F 0 ^ m)) =
      (-1 : ℂ) ^ (n + 1) *
        ∑ h : kˣ, ∑ x : Fin n → k, (∏ j, t (x j)) * ψ (h * sectionFn a c x) := by
  -- by weak Lefschetz, all terms with `i ≠ 0` of the alternating sum of Lemma 2.2 vanish
  have hsum : ∑ i ∈ range N, (-1 : ℂ) ^ (n + i) * ι (LinearMap.trace K (S.M i) (S.F i ^ m)) =
      (-1 : ℂ) ^ n * ι (LinearMap.trace K (S.M 0) (S.F 0 ^ m)) := by
    refine sum_eq_single 0 (fun i _ hi => ?_) fun hN => ?_
    · have := hS i hi
      rw [Subsingleton.elim (S.F i ^ m) 0, map_zero, map_zero, mul_zero]
    · -- if `N = 0` then `A 0` and `B 0` vanish, hence so does `S.M 0`
      have hN0 : N ≤ 0 := not_lt.1 fun h => hN (mem_range.2 h)
      have := hAN 0 hN0
      have := hBN 0 hN0
      have := S.subsingleton_M 0
      rw [Subsingleton.elim (S.F 0 ^ m) 0, map_zero, map_zero, mul_zero]
  -- Lemma 2.2
  have h := S.cayley_trace N hAN hBN ι m n hψ a c t hA hB
  rw [hsum] at h
  -- `(-1)^n · (-1)^n = 1`
  calc ι (LinearMap.trace K (S.M 0) (S.F 0 ^ m))
    _ = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * ι (LinearMap.trace K (S.M 0) (S.F 0 ^ m))) := by
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = (-1 : ℂ) ^ (n + 1) *
        ∑ h : kˣ, ∑ x : Fin n → k, (∏ j, t (x j)) * ψ (h * sectionFn a c x) := by
      rw [h, pow_succ, mul_neg, mul_neg_one, neg_mul]

/-- **Proposition 1.5**, for a hypersurface `Y = {P = 0}` as in Construction 2.5 for which the
weak Lefschetz theorem holds: `Hⁿ_c(𝔸ⁿ; ℰ^{⊠n})` has weights `≤ n(w+1)+3`.

For every `m ≥ 1` the hypothesis `H` provides the finite field `k = 𝔽_{q^m}`, a nontrivial
additive character of it, the coefficients of `P`, and the trace function `t` of `ℰ` on `k`,
which satisfies `‖t‖_∞ ≤ r q^{mw/2}` (with `r = rk ℰ`) since `ℰ` has pointwise weight `≤ w`,
together with the two instances of the Grothendieck trace formula.

The proof is the one of the paper: by `trace_pow_eq_of_weakLefschetz` and the estimate
`norm_sum_units_le_of_weight` (which rests on Lemma 2.6),
`|ι Tr(F^m, Hⁿ_c(𝔸ⁿ; Rj_*j^*(ℰ^{⊠n})))| ≤ rⁿ q^{m(n(w+1)+3)/2}` for all `m ≥ 1`, and the
proposition follows from Lemma 2.1 (`hasWeightsLE_of_norm_trace_pow_le`). -/
theorem hasWeightsLE_of_weakLefschetz {n : ℕ} (hn : 2 ≤ n) (S : GysinSequence A B FA FB)
    (hS : S.WeakLefschetz) (N : ℕ) (hAN : ∀ i, N ≤ i → Subsingleton (A i))
    (hBN : ∀ i, N ≤ i → Subsingleton (B i)) {ι : K →+* ℂ} {q : ℕ} (hq : 0 < q) (r : ℕ) (w : ℝ)
    (H : ∀ m : ℕ, 1 ≤ m → ∃ (k : Type uk) (_ : Field k) (_ : Fintype k) (_ : DecidableEq k)
      (ψ : AddChar k ℂ) (a : Fin n → k) (c : k) (t : k → ℂ),
      Fintype.card k = q ^ m ∧ ψ ≠ 1 ∧ (∀ x, ‖t x‖ ≤ r * ((q : ℝ) ^ m) ^ (w / 2)) ∧
      ∑ i ∈ range N, (-1 : ℂ) ^ (n + i) * ι (LinearMap.trace K (A i) (FA i ^ m)) =
        ∑ x : Fin n → k, ∏ j, t (x j) ∧
      ∑ i ∈ range N, (-1 : ℂ) ^ (n + i + 1) * ι (LinearMap.trace K (B i) (FB i ^ m)) =
        (Fintype.card k : ℂ) * ∑ x : Fin n → k with sectionFn a c x = 0, ∏ j, t (x j)) :
    HasWeightsLE ι q ((n : ℝ) * (w + 1) + 3) (FA 0) := by
  -- Lemma 2.1 with `C = rⁿ` and `W = n(w+1)+3`
  refine S.hasWeightsLE_of_norm_trace_pow_le (C := (r : ℝ) ^ n) (Nat.cast_pos.2 hq) fun m hm => ?_
  obtain ⟨k, _, _, _, ψ, a, c, t, hk, hψ, ht, hA, hB⟩ := H m hm
  -- `k = 𝔽_{q^m}` has `q^m` elements
  have hcard : (Fintype.card k : ℝ) = (q : ℝ) ^ m := by rw [hk, Nat.cast_pow]
  rw [← hcard] at ht ⊢
  calc ‖ι (LinearMap.trace K (S.M 0) (S.F 0 ^ m))‖
    -- the first display of the proof (weak Lefschetz and Lemma 2.2)
    _ = ‖∑ h : kˣ, ∑ x : Fin n → k, (∏ j, t (x j)) * ψ (h * sectionFn a c x)‖ := by
      rw [S.trace_pow_eq_of_weakLefschetz hS N hAN hBN ι m n hψ a c t hA hB, norm_mul, norm_pow,
        norm_neg, norm_one, one_pow, one_mul]
    -- the estimate of the exponential sum, which rests on Lemma 2.6 (recall `|k| = q^m`)
    _ ≤ (r : ℝ) ^ n * (Fintype.card k : ℝ) ^ (((n : ℝ) * (w + 1) + 3) / 2) :=
      norm_sum_units_le_of_weight hn hψ a c t r w ht

end GysinSequence

end ZhangWeilII
