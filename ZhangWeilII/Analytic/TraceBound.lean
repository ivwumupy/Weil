module

public import ZhangWeilII.Analytic.KeyLemma

/-!
# The exponential sum side of Lemma 2.2 and of the proof of Proposition 1.5

This file formalizes the elementary halves of two steps of D. Zhang, *On an elementary proof of
Weil II*. Throughout, `K` is a finite field (in the application `K = 𝔽_{q^m}`), `ψ` is a nontrivial
additive character of `K` (in the application `ψ_m = ψ ∘ Tr_{𝔽_{q^m}/𝔽_q}`), and
`P = sectionFn a c` is the polynomial function of Construction 2.5.

## Lemma 2.2 (orthogonality of characters)

`∑_{h ∈ K} ψ(h · a) = |K|` if `a = 0` and `= 0` otherwise (`sum_addChar_mul`). Hence, for any
finite set `X`, any `P : X → K` and any `τ : X → ℂ`,

`|K| · ∑_{x, P(x) = 0} τ(x) = ∑_{h ∈ K} ∑_x τ(x) ψ(h P(x))` (`card_mul_sum_zeroLocus`),

and since the term `h = 0` is `∑_x τ(x)`,

`∑_x τ(x) − |K| · ∑_{x, P(x) = 0} τ(x) = − ∑_{h ∈ Kˣ} ∑_x τ(x) ψ(h P(x))`
(`sum_sub_card_mul_sum_zeroLocus`).
The left-hand side is the right-hand side of equation (2.2.1) of the paper.

## Proof of Proposition 1.5 (the estimate)

For fixed `h ∈ Kˣ` set `tᵢ(x) = t(x) ψ(h aᵢ x)`. Then `‖tᵢ‖_∞ ≤ ‖t‖_∞` and the inner sum is
`ψ(hc) · S(t₁, …, tₙ)` formed with the nontrivial additive character `u ↦ ψ(hu)`
(`sum_prod_mul_addChar_sectionFn`). Lemma 2.6 and `|ψ(hc)| = 1` bound the inner sum
(`norm_sum_prod_mul_addChar_sectionFn_le`); summing over `h ∈ Kˣ` gives
`norm_sum_units_le` and, with `‖t‖_∞ ≤ r · |K|^{w/2}`, the bound `norm_sum_units_le_of_weight`
used in the proof of Proposition 1.5.
-/

@[expose] public section

namespace ZhangWeilII

open Finset

variable {K : Type*} [Field K] [Fintype K]

/-! ### Lemma 2.2: orthogonality of characters -/

/-- Orthogonality of characters: `∑_{h ∈ K} ψ(h a)` is `|K|` if `a = 0` and `0` otherwise. -/
theorem sum_addChar_mul [DecidableEq K] {ψ : AddChar K ℂ} (hψ : ψ ≠ 1) (a : K) :
    ∑ h : K, ψ (h * a) = if a = 0 then (Fintype.card K : ℂ) else 0 := by
  -- a nontrivial additive character of a field is primitive
  rw [AddChar.sum_mulShift a (AddChar.IsPrimitive.of_ne_one hψ), Nat.cast_ite, Nat.cast_zero]

/-- `|K| · ∑_{x ∈ Y} τ(x) = ∑_{h ∈ K} ∑_x τ(x) ψ(h P(x))`, where `Y = {P = 0}`. -/
theorem card_mul_sum_zeroLocus [DecidableEq K] {X : Type*} [Fintype X] {ψ : AddChar K ℂ}
    (hψ : ψ ≠ 1) (P : X → K) (τ : X → ℂ) :
    (Fintype.card K : ℂ) * ∑ x with P x = 0, τ x = ∑ h : K, ∑ x, τ x * ψ (h * P x) := by
  calc (Fintype.card K : ℂ) * ∑ x with P x = 0, τ x
    _ = ∑ x, τ x * (if P x = 0 then (Fintype.card K : ℂ) else 0) := by
      rw [mul_sum, sum_filter]
      exact sum_congr rfl fun x _ => by rw [mul_ite, mul_zero, mul_comm]
    -- orthogonality of characters
    _ = ∑ x, τ x * ∑ h : K, ψ (h * P x) := by simp_rw [sum_addChar_mul hψ]
    _ = ∑ x, ∑ h : K, τ x * ψ (h * P x) := by simp_rw [mul_sum]
    _ = ∑ h : K, ∑ x, τ x * ψ (h * P x) := sum_comm

/-- A sum over a finite field splits into the term `h = 0` and the sum over `h ∈ Kˣ`. -/
private theorem sum_eq_add_sum_units [DecidableEq K] {M : Type*} [AddCommMonoid M] (f : K → M) :
    ∑ h : K, f h = f 0 + ∑ h : Kˣ, f h := by
  rw [Fintype.sum_eq_add_sum_subtype_ne f 0, ← unitsEquivNeZero.sum_comp]
  rfl

/-- The elementary half of **Lemma 2.2**: the right-hand side of equation (2.2.1),
`∑_x τ(x) − |K| ∑_{x ∈ Y} τ(x)` with `Y = {P = 0}`, equals `− ∑_{h ∈ Kˣ} ∑_x τ(x) ψ(h P(x))`. -/
theorem sum_sub_card_mul_sum_zeroLocus [DecidableEq K] {X : Type*} [Fintype X]
    {ψ : AddChar K ℂ} (hψ : ψ ≠ 1) (P : X → K) (τ : X → ℂ) :
    (∑ x, τ x) - (Fintype.card K : ℂ) * ∑ x with P x = 0, τ x =
      -∑ h : Kˣ, ∑ x, τ x * ψ (h * P x) := by
  -- the term `h = 0` of the sum over `h ∈ K` is the sum of `τ` over all of `X`
  have h0 : ∑ x, τ x * ψ (0 * P x) = ∑ x, τ x := by
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
  -- split the sum over `h ∈ K` in `card_mul_sum_zeroLocus` into `h = 0` and `h ∈ Kˣ`
  rw [card_mul_sum_zeroLocus hψ P τ, sum_eq_add_sum_units fun h : K => ∑ x, τ x * ψ (h * P x),
    h0, sub_add_cancel_left]

/-! ### Proof of Proposition 1.5: the estimate of the exponential sum -/

omit [Fintype K] in
/-- For `h ∈ Kˣ` the character `u ↦ ψ(hu)` is again nontrivial. -/
theorem mulShift_units_ne_one {ψ : AddChar K ℂ} (hψ : ψ ≠ 1) (h : Kˣ) :
    ψ.mulShift (h : K) ≠ 1 := by
  -- a nontrivial additive character of a field is primitive, and `h ≠ 0`
  exact AddChar.IsPrimitive.of_ne_one hψ h.ne_zero

/-- An additive character maps finite sums to finite products. -/
private theorem addChar_sum_eq_prod {A M ι : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (g : ι → A) : ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty, AddChar.map_zero_eq_one]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

/-- With `tᵢ(x) = t(x) ψ(h aᵢ x)`, the inner sum of Lemma 2.2 is
`ψ(hc) ∑_x t₁(x₁) ⋯ tₙ(xₙ) ψ(h (x₁x₂ + ⋯ + x_{n-1}xₙ))`. -/
theorem sum_prod_mul_addChar_sectionFn (ψ : AddChar K ℂ) (h : K) {n : ℕ} (a : Fin n → K) (c : K)
    (t : K → ℂ) :
    ∑ x : Fin n → K, (∏ i, t (x i)) * ψ (h * sectionFn a c x) =
      ψ (h * c) * expSum (ψ.mulShift h) (fun i x => t x * ψ (h * a i * x)) := by
  rw [expSum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  -- `ψ(h P(x)) = ψ(h (x₁x₂ + ⋯ + x_{n-1}xₙ)) · ∏ᵢ ψ(h aᵢ xᵢ) · ψ(hc)`
  have hP : ψ (h * sectionFn a c x) =
      ψ (h * pathForm x) * (∏ i, ψ (h * a i * x i)) * ψ (h * c) := by
    simp only [sectionFn, mul_add, mul_sum, AddChar.map_add_eq_mul, addChar_sum_eq_prod, mul_assoc]
  rw [hP, prod_mul_distrib, AddChar.mulShift_apply]
  ring

/-- The bound for the inner sum: for `h ∈ Kˣ`,
`|∑_x t(x₁) ⋯ t(xₙ) ψ(h P(x))| ≤ |K|^{(n+1)/2} Mⁿ` whenever `|t| ≤ M`. -/
theorem norm_sum_prod_mul_addChar_sectionFn_le {n : ℕ} (hn : 2 ≤ n) {ψ : AddChar K ℂ}
    (hψ : ψ ≠ 1) (h : Kˣ) (a : Fin n → K) (c : K) (t : K → ℂ) {M : ℝ} (hM : ∀ x, ‖t x‖ ≤ M) :
    ‖∑ x : Fin n → K, (∏ i, t (x i)) * ψ (h * sectionFn a c x)‖ ≤
      (Fintype.card K : ℝ) ^ (((n : ℝ) + 1) / 2) * M ^ n := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- `‖tᵢ‖_∞ ≤ M` for `tᵢ(x) = t(x) ψ(h aᵢ x)`, because `|ψ(h aᵢ x)| = 1`
  have hti : ∀ i : Fin n, ‖fun x => t x * ψ (h * a i * x)‖ ≤ M := fun i =>
    (pi_norm_le_iff_of_nonneg hM0).2 fun x => by
      rw [norm_mul, AddChar.norm_apply, mul_one]
      exact hM x
  calc ‖∑ x : Fin n → K, (∏ i, t (x i)) * ψ (h * sectionFn a c x)‖
    -- the inner sum is `ψ(hc) · S(t₁, …, tₙ)`, and `|ψ(hc)| = 1`
    _ = ‖expSum (ψ.mulShift h) (fun i x => t x * ψ (h * a i * x))‖ := by
      rw [sum_prod_mul_addChar_sectionFn, norm_mul, AddChar.norm_apply, one_mul]
    -- Lemma 2.6 for the nontrivial additive character `u ↦ ψ(hu)`
    _ ≤ (Fintype.card K : ℝ) ^ (((n : ℝ) + 1) / 2) *
        ∏ i : Fin n, ‖fun x => t x * ψ (h * a i * x)‖ :=
      norm_expSum_le hn (mulShift_units_ne_one hψ h) fun i x => t x * ψ (h * a i * x)
    _ ≤ (Fintype.card K : ℝ) ^ (((n : ℝ) + 1) / 2) * ∏ _i : Fin n, M := by
      gcongr with i
      exact hti i
    _ = (Fintype.card K : ℝ) ^ (((n : ℝ) + 1) / 2) * M ^ n := by rw [Fin.prod_const]

/-- Summing the bound of the inner sums over `h ∈ Kˣ`:
`|∑_{h ∈ Kˣ} ∑_x t(x₁) ⋯ t(xₙ) ψ(h P(x))| ≤ |K|^{(n+3)/2} Mⁿ` whenever `|t| ≤ M`. -/
theorem norm_sum_units_le [DecidableEq K] {n : ℕ} (hn : 2 ≤ n) {ψ : AddChar K ℂ} (hψ : ψ ≠ 1)
    (a : Fin n → K) (c : K) (t : K → ℂ) {M : ℝ} (hM : ∀ x, ‖t x‖ ≤ M) :
    ‖∑ h : Kˣ, ∑ x : Fin n → K, (∏ i, t (x i)) * ψ (h * sectionFn a c x)‖ ≤
      (Fintype.card K : ℝ) ^ (((n : ℝ) + 3) / 2) * M ^ n := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  calc ‖∑ h : Kˣ, ∑ x : Fin n → K, (∏ i, t (x i)) * ψ (h * sectionFn a c x)‖
    _ ≤ ∑ h : Kˣ, ‖∑ x : Fin n → K, (∏ i, t (x i)) * ψ (h * sectionFn a c x)‖ :=
      norm_sum_le _ _
    -- the bound for the inner sum, for each `h ∈ Kˣ`
    _ ≤ ∑ _h : Kˣ, (Fintype.card K : ℝ) ^ (((n : ℝ) + 1) / 2) * M ^ n :=
      sum_le_sum fun h _ => norm_sum_prod_mul_addChar_sectionFn_le hn hψ h a c t hM
    -- there are `|K| - 1` elements `h ∈ Kˣ`
    _ = ((Fintype.card K - 1 : ℕ) : ℝ) * ((Fintype.card K : ℝ) ^ (((n : ℝ) + 1) / 2) * M ^ n) := by
      rw [sum_const, card_univ, Fintype.card_units, nsmul_eq_mul]
    _ ≤ (Fintype.card K : ℝ) * ((Fintype.card K : ℝ) ^ (((n : ℝ) + 1) / 2) * M ^ n) := by
      gcongr
      exact Nat.sub_le _ _
    -- `(n + 3) / 2 = 1 + (n + 1) / 2`
    _ = (Fintype.card K : ℝ) ^ (((n : ℝ) + 3) / 2) * M ^ n := by
      rw [← mul_assoc, ← Real.rpow_one_add' hq.le (by positivity)]
      congr 2
      ring

/-- The estimate in the proof of **Proposition 1.5**: if `|t(x)| ≤ r |K|^{w/2}` for all `x`
(in the application `|K| = q^m`, `r = rk ℰ`, so this is `‖t‖_∞ ≤ r q^{mw/2}`), then
`|∑_{h ∈ Kˣ} ∑_x t(x₁) ⋯ t(xₙ) ψ(h P(x))| ≤ rⁿ |K|^{(n(w+1)+3)/2}`. -/
theorem norm_sum_units_le_of_weight [DecidableEq K] {n : ℕ} (hn : 2 ≤ n) {ψ : AddChar K ℂ}
    (hψ : ψ ≠ 1)
    (a : Fin n → K) (c : K) (t : K → ℂ) (r : ℕ) (w : ℝ)
    (ht : ∀ x, ‖t x‖ ≤ r * (Fintype.card K : ℝ) ^ (w / 2)) :
    ‖∑ h : Kˣ, ∑ x : Fin n → K, (∏ i, t (x i)) * ψ (h * sectionFn a c x)‖ ≤
      (r : ℝ) ^ n * (Fintype.card K : ℝ) ^ (((n : ℝ) * (w + 1) + 3) / 2) := by
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  calc ‖∑ h : Kˣ, ∑ x : Fin n → K, (∏ i, t (x i)) * ψ (h * sectionFn a c x)‖
    -- `norm_sum_units_le` with `M = r |K|^{w/2}`
    _ ≤ (Fintype.card K : ℝ) ^ (((n : ℝ) + 3) / 2) *
        (r * (Fintype.card K : ℝ) ^ (w / 2)) ^ n :=
      norm_sum_units_le hn hψ a c t ht
    -- `(n + 3) / 2 + (w / 2) n = (n (w + 1) + 3) / 2`
    _ = (r : ℝ) ^ n * (Fintype.card K : ℝ) ^ (((n : ℝ) * (w + 1) + 3) / 2) := by
      rw [mul_pow, ← Real.rpow_natCast (_ ^ (w / 2)) n, ← Real.rpow_mul hq.le, mul_left_comm,
        ← Real.rpow_add hq]
      congr 2
      ring

end ZhangWeilII
