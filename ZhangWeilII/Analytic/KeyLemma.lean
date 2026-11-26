module

public import ZhangWeilII.Analytic.PathSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

/-!
# Lemma 2.6: the key exponential sum estimate

This file formalizes Lemma 2.6 of D. Zhang, *On an elementary proof of Weil II* (Lemma 3 of the
Hexagon note), following the proof given there step by step.

Let `F` be a finite field with `q` elements, `ψ` a nontrivial additive character of `F`, and
`t₁, …, tₙ : F → ℂ` arbitrary functions, `n ≥ 2`. Then
`|S(t₁, …, tₙ)| ≤ q^{(n+1)/2} ∏ᵢ ‖tᵢ‖_∞`.

## The proof in the paper

On functions `F → ℂ` consider the counting inner product `⟨f, g⟩ = ∑ₓ f(x) \overline{g(x)}`
(`l2Inner`) with its norm `‖f‖₂` (`l2Norm`), the unnormalized Fourier transform
`FT_ψ(f)(y) = ∑ₓ f(x) ψ(xy)` (`fourierTransform`) and the multiplication operators `T_g f = g f`
(`mulOp`). Then

* Plancherel: `‖FT_ψ f‖₂ = q^{1/2} ‖f‖₂` (`l2Norm_fourierTransform`);
* `‖T_g f‖₂ ≤ ‖g‖_∞ ‖f‖₂` (`l2Norm_mulOp_le`);
* with `f₁ = FT_ψ(t₁)` and `f_{i+1} = (FT_ψ ∘ T_{t_{i+1}})(f_i)` (`iterFT`), one has
  `S(t₁, …, tₙ) = ⟨f_{n-1}, \overline{tₙ}⟩` (`expSum_eq_l2Inner`) and
  `‖f_i‖₂ ≤ q^{i/2} ‖t₁‖₂ ∏_{j=2}^{i} ‖t_j‖_∞` (`l2Norm_iterFT_le`);
* Cauchy–Schwarz (`norm_l2Inner_le`) and `‖t‖₂ ≤ q^{1/2} ‖t‖_∞` (`l2Norm_le`) finish the proof
  (`norm_expSum_le`).

## Conventions

`‖t‖` for `t : F → ℂ` is Mathlib's sup norm on a finite product, i.e. `‖t‖_∞ = max_x |t(x)|`
(see `norm_apply_le_supNorm`). Indices are `0`-based.
-/

@[expose] public section

namespace ZhangWeilII

open Finset
open scoped ComplexConjugate

variable {F : Type*} [Field F] [Fintype F]

/-! ### The sup norm -/

omit [Field F] in
/-- `|t(x)| ≤ ‖t‖_∞`. -/
theorem norm_apply_le_supNorm (t : F → ℂ) (x : F) : ‖t x‖ ≤ ‖t‖ := norm_le_pi_norm t x

/-! ### The counting inner product and the `L²`-norm -/

/-- The counting inner product `⟨f, g⟩ = ∑_{x ∈ F} f(x) \overline{g(x)}`. -/
noncomputable def l2Inner (f g : F → ℂ) : ℂ := ∑ x, f x * conj (g x)

/-- The `L²`-norm `‖f‖₂ = ⟨f, f⟩^{1/2}` for the counting inner product. -/
noncomputable def l2Norm (f : F → ℂ) : ℝ := √(∑ x, ‖f x‖ ^ 2)

omit [Field F] in
/-- `‖f‖₂ ≥ 0`. -/
theorem l2Norm_nonneg (f : F → ℂ) : 0 ≤ l2Norm f := Real.sqrt_nonneg _

omit [Field F] in
/-- `‖\overline{f}‖₂ = ‖f‖₂`. -/
theorem l2Norm_conj (f : F → ℂ) : l2Norm (fun x => conj (f x)) = l2Norm f := by
  simp only [l2Norm, RCLike.norm_conj]

omit [Field F] in
/-- The Cauchy–Schwarz inequality `|⟨f, g⟩| ≤ ‖f‖₂ ‖g‖₂`. -/
theorem norm_l2Inner_le (f g : F → ℂ) : ‖l2Inner f g‖ ≤ l2Norm f * l2Norm g := by
  calc ‖l2Inner f g‖ ≤ ∑ x, ‖f x * conj (g x)‖ := norm_sum_le _ _
    _ = ∑ x, ‖f x‖ * ‖g x‖ := by simp only [norm_mul, RCLike.norm_conj]
    _ ≤ l2Norm f * l2Norm g := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

omit [Field F] in
/-- `‖t‖₂ ≤ q^{1/2} ‖t‖_∞`. -/
theorem l2Norm_le (t : F → ℂ) : l2Norm t ≤ (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * ‖t‖ := by
  have h : ∑ x, ‖t x‖ ^ 2 ≤ (Fintype.card F : ℝ) * ‖t‖ ^ 2 :=
    calc ∑ x, ‖t x‖ ^ 2 ≤ ∑ _x : F, ‖t‖ ^ 2 :=
          sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_supNorm t x) 2
      _ = (Fintype.card F : ℝ) * ‖t‖ ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
  calc l2Norm t ≤ √((Fintype.card F : ℝ) * ‖t‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * ‖t‖ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg t), Real.sqrt_eq_rpow]

/-! ### The two operators -/

/-- The (unnormalized) Fourier transform `FT_ψ(f)(y) = ∑_{x ∈ F} f(x) ψ(xy)`. -/
noncomputable def fourierTransform (ψ : AddChar F ℂ) (f : F → ℂ) : F → ℂ :=
  fun y => ∑ x, f x * ψ (x * y)

/-- Multiplication by a function `g`: the operator `T_g : f ↦ g f`. -/
def mulOp (g f : F → ℂ) : F → ℂ := fun x => g x * f x

omit [Fintype F] in
/-- `ψ(ay) \overline{ψ(by)} = ψ(y(a - b))`. -/
theorem addChar_mul_conj_addChar [Finite F] (ψ : AddChar F ℂ) (a b y : F) :
    ψ (a * y) * conj (ψ (b * y)) = ψ (y * (a - b)) := by
  rw [← ψ.map_neg_eq_conj, ← ψ.map_add_eq_mul]
  congr 1
  ring

/-- `|FT_ψ(f)(y)|² = ∑_{x, z} f(x) \overline{f(z)} ψ(y(x - z))`. -/
theorem sq_norm_fourierTransform_apply (ψ : AddChar F ℂ) (f : F → ℂ) (y : F) :
    ((‖fourierTransform ψ f y‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ z, f x * conj (f z) * ψ (y * (x - z)) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [fourierTransform]
  rw [map_sum, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  rw [map_mul (starRingEnd ℂ), ← addChar_mul_conj_addChar]
  ring

/-- **Plancherel's identity** `‖FT_ψ(f)‖₂ = q^{1/2} ‖f‖₂`. -/
theorem l2Norm_fourierTransform {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (f : F → ℂ) :
    l2Norm (fourierTransform ψ f) = (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * l2Norm f := by
  classical
  have h : ∑ y, ‖fourierTransform ψ f y‖ ^ 2 = (Fintype.card F : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
    apply Complex.ofReal_injective
    calc ((∑ y, ‖fourierTransform ψ f y‖ ^ 2 : ℝ) : ℂ)
        = ∑ y, ∑ x, ∑ z, f x * conj (f z) * ψ (y * (x - z)) := by
          rw [Complex.ofReal_sum]
          exact sum_congr rfl fun y _ => sq_norm_fourierTransform_apply ψ f y
      _ = ∑ x, ∑ z, f x * conj (f z) * ∑ y, ψ (y * (x - z)) := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun z _ => (mul_sum _ _ _).symm
      _ = ∑ x, f x * conj (f x) * (Fintype.card F : ℂ) := by
          refine sum_congr rfl fun x _ => ?_
          simp [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ), sub_eq_zero]
      _ = ∑ x, (((Fintype.card F : ℝ) * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
          refine sum_congr rfl fun x _ => ?_
          rw [Complex.mul_conj']
          push_cast
          ring
      _ = (((Fintype.card F : ℝ) * ∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_sum, Complex.ofReal_sum]
  rw [l2Norm, h, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow (Fintype.card F : ℝ),
    l2Norm]

omit [Field F] in
/-- `‖T_g(f)‖₂ = ‖g f‖₂ ≤ ‖g‖_∞ ‖f‖₂`. -/
theorem l2Norm_mulOp_le (g f : F → ℂ) : l2Norm (mulOp g f) ≤ ‖g‖ * l2Norm f := by
  have h : ∑ x, ‖mulOp g f x‖ ^ 2 ≤ ‖g‖ ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mulOp, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_supNorm g x) 2) (sq_nonneg _)
  calc l2Norm (mulOp g f) ≤ √(‖g‖ ^ 2 * ∑ x, ‖f x‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = ‖g‖ * l2Norm f := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg g), l2Norm]

/-! ### Splitting off the last variable -/

omit [Field F] in
/-- A sum over `F^{m+1}` is computed by summing over the first `m` coordinates and then over
the last one. -/
theorem sum_univ_snoc {M : Type*} [AddCommMonoid M] {m : ℕ} (g : (Fin (m + 1) → F) → M) :
    ∑ x, g x = ∑ z : F, ∑ x : Fin m → F, g (Fin.snoc x z) := by
  rw [← (Fin.snocEquiv fun _ => F).sum_comp, Fintype.sum_prod_type]
  rfl

omit [Field F] [Fintype F] in
/-- The product `∏ᵢ tᵢ(xᵢ)` at the tuple `(x₁, …, x_m, z)` splits off the factor `t_{m+1}(z)`. -/
theorem prod_apply_snoc {m : ℕ} (t : Fin (m + 1) → F → ℂ) (x : Fin m → F) (z : F) :
    ∏ i, t i ((Fin.snoc x z : Fin (m + 1) → F) i) =
      (∏ i, Fin.init t i (x i)) * t (Fin.last m) z := by
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.init]

/-- Adjoining a last variable `z` to `x₁, …, x_{m+1}` adds the monomial `x_{m+1} z` to the
quadratic form: one gets `x₁x₂ + ⋯ + x_m x_{m+1} + x_{m+1} z`. -/
theorem pathForm_snoc {R : Type*} [CommSemiring R] {m : ℕ} (x : Fin (m + 1) → R) (z : R) :
    pathForm (Fin.snoc x z : Fin (m + 2) → R) = pathForm x + x (Fin.last m) * z := by
  rw [pathForm_succ, pathForm_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]

/-! ### The functions `f₁, …, f_{n-1}` -/

/-- The functions `f_i` of the proof of Lemma 2.6: for `t = (t₁, …, t_{m+1})`,
`iterFT ψ t` is `f_{m+1}`, where `f₁ = FT_ψ(t₁)` and `f_{i+1} = (FT_ψ ∘ T_{t_{i+1}})(f_i)`.
(Note that `f_i` only depends on `t₁, …, t_i`.) -/
noncomputable def iterFT (ψ : AddChar F ℂ) : {m : ℕ} → (Fin (m + 1) → F → ℂ) → F → ℂ
  | 0, t => fourierTransform ψ (t 0)
  | m + 1, t => fourierTransform ψ (mulOp (t (Fin.last (m + 1))) (iterFT ψ (Fin.init t)))

@[simp] theorem iterFT_zero (ψ : AddChar F ℂ) (t : Fin 1 → F → ℂ) :
    iterFT ψ t = fourierTransform ψ (t 0) := rfl

@[simp] theorem iterFT_succ (ψ : AddChar F ℂ) {m : ℕ} (t : Fin (m + 2) → F → ℂ) :
    iterFT ψ t = fourierTransform ψ (mulOp (t (Fin.last (m + 1))) (iterFT ψ (Fin.init t))) := rfl

/-- The explicit formula for `f_{m+1}`: it is the sum over the first `m + 1` variables with the
last variable linked to the argument `y`,
`f_{m+1}(y) = ∑_{x ∈ F^{m+1}} t₁(x₁) ⋯ t_{m+1}(x_{m+1}) ψ(x₁x₂ + ⋯ + x_m x_{m+1} + x_{m+1} y)`. -/
theorem iterFT_apply (ψ : AddChar F ℂ) {m : ℕ} (t : Fin (m + 1) → F → ℂ) (y : F) :
    iterFT ψ t y =
      ∑ x : Fin (m + 1) → F, (∏ i, t i (x i)) * ψ (pathForm x + x (Fin.last m) * y) := by
  induction m generalizing y with
  | zero =>
    -- `f₁(y) = FT_ψ(t₁)(y) = ∑_z t₁(z) ψ(zy)`.
    rw [iterFT_zero, sum_univ_snoc]
    simp [fourierTransform, pathForm_succ, Fin.snoc_zero]
  | succ m ih =>
    -- `f_{m+2}(y) = ∑_z t_{m+2}(z) f_{m+1}(z) ψ(zy)`, and `f_{m+1}(z)` is known by induction.
    rw [iterFT_succ, sum_univ_snoc]
    simp only [fourierTransform, mulOp, ih, mul_sum, sum_mul]
    refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
    rw [prod_apply_snoc, pathForm_snoc, Fin.snoc_last, ψ.map_add_eq_mul _ (z * y)]
    ring

/-- `S(t₁, …, tₙ) = ⟨f_{n-1}, \overline{tₙ}⟩`, here with `n = m + 2`. -/
theorem expSum_eq_l2Inner (ψ : AddChar F ℂ) {m : ℕ} (t : Fin (m + 2) → F → ℂ) :
    expSum ψ t =
      l2Inner (iterFT ψ (Fin.init t)) (fun x => conj (t (Fin.last (m + 1)) x)) := by
  -- Both sides are `∑_z ∑_{x ∈ F^{m+1}} t₁(x₁) ⋯ t_{m+1}(x_{m+1}) t_{m+2}(z) ψ(⋯ + x_{m+1} z)`.
  rw [expSum, l2Inner, sum_univ_snoc]
  refine sum_congr rfl fun z _ => ?_
  rw [iterFT_apply, Complex.conj_conj, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_apply_snoc, pathForm_snoc]
  ring

/-- `‖f_i‖₂ ≤ q^{i/2} ‖t₁‖₂ ∏_{j=2}^{i} ‖t_j‖_∞`, here with `i = m + 1`. -/
theorem l2Norm_iterFT_le {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {m : ℕ} (t : Fin (m + 1) → F → ℂ) :
    l2Norm (iterFT ψ t) ≤
      (Fintype.card F : ℝ) ^ (((m : ℝ) + 1) / 2) * l2Norm (t 0) * ∏ j : Fin m, ‖t j.succ‖ := by
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  induction m with
  | zero =>
    -- `f₁ = FT_ψ(t₁)`, so `‖f₁‖₂ = q^{1/2} ‖t₁‖₂` by Plancherel.
    rw [iterFT_zero, l2Norm_fourierTransform hψ]
    simp
  | succ m ih =>
    -- `f_{i+1} = FT_ψ(T_{t_{i+1}} f_i)`: Plancherel, the bound for `T_{t_{i+1}}`, and induction.
    calc l2Norm (iterFT ψ t)
        = (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) *
            l2Norm (mulOp (t (Fin.last (m + 1))) (iterFT ψ (Fin.init t))) := by
          rw [iterFT_succ, l2Norm_fourierTransform hψ]
      _ ≤ (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) *
            (‖t (Fin.last (m + 1))‖ * l2Norm (iterFT ψ (Fin.init t))) := by
          gcongr
          exact l2Norm_mulOp_le _ _
      _ ≤ (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * (‖t (Fin.last (m + 1))‖ *
            ((Fintype.card F : ℝ) ^ (((m : ℝ) + 1) / 2) * l2Norm (t 0) *
              ∏ j : Fin m, ‖t j.succ.castSucc‖)) := by
          gcongr
          exact ih (Fin.init t)
      _ = (Fintype.card F : ℝ) ^ ((((m + 1 : ℕ) : ℝ) + 1) / 2) * l2Norm (t 0) *
            ∏ j : Fin (m + 1), ‖t j.succ‖ := by
          have hexp : (((m + 1 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + ((m : ℝ) + 1) / 2 := by
            push_cast
            ring
          rw [Fin.prod_univ_castSucc, hexp, Real.rpow_add hq]
          simp only [Fin.succ_castSucc, Fin.succ_last]
          ring

/-! ### The estimate -/

/-- **Lemma 2.6** (the Hexagon note, Lemma 3). Let `n ≥ 2` and let `ψ` be a nontrivial additive
character of the finite field `F` with `q` elements. For any functions `t₁, …, tₙ : F → ℂ`,
`|S(t₁, …, tₙ)| ≤ q^{(n+1)/2} ∏_{i=1}^{n} ‖tᵢ‖_∞`. -/
theorem norm_expSum_le {n : ℕ} (hn : 2 ≤ n) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (t : Fin n → F → ℂ) :
    ‖expSum ψ t‖ ≤ (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) * ∏ i, ‖t i‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have hexp : (((m + 2 : ℕ) : ℝ) + 1) / 2 = ((m : ℝ) + 1) / 2 + 1 / 2 + 1 / 2 := by
    push_cast
    ring
  -- Here `n = m + 2`, `f_{n-1} = iterFT ψ (Fin.init t)`, `tₙ = t (Fin.last (m + 1))`, and
  -- `t₂, …, t_{n-1}` are the `t j.succ.castSucc` for `j : Fin m`. The chain is that of the paper:
  -- `|S| = |⟨f_{n-1}, \overline{tₙ}⟩| ≤ ‖f_{n-1}‖₂ ‖tₙ‖₂` (Cauchy–Schwarz)
  -- `≤ q^{(n-1)/2} ‖t₁‖₂ ‖tₙ‖₂ ∏_{i=2}^{n-1} ‖tᵢ‖_∞` (the bound for `‖f_{n-1}‖₂`)
  -- `≤ q^{(n+1)/2} ∏_{i=1}^{n} ‖tᵢ‖_∞` (as `‖tᵢ‖₂ ≤ q^{1/2} ‖tᵢ‖_∞` for `i = 1, n`).
  calc ‖expSum ψ t‖
      = ‖l2Inner (iterFT ψ (Fin.init t)) (fun x => conj (t (Fin.last (m + 1)) x))‖ := by
        rw [expSum_eq_l2Inner]
    _ ≤ l2Norm (iterFT ψ (Fin.init t)) * l2Norm (fun x => conj (t (Fin.last (m + 1)) x)) :=
        norm_l2Inner_le _ _
    _ = l2Norm (iterFT ψ (Fin.init t)) * l2Norm (t (Fin.last (m + 1))) := by rw [l2Norm_conj]
    _ ≤ (Fintype.card F : ℝ) ^ (((m : ℝ) + 1) / 2) * l2Norm (t 0) *
          (∏ j : Fin m, ‖t j.succ.castSucc‖) * l2Norm (t (Fin.last (m + 1))) := by
        gcongr
        · exact l2Norm_nonneg _
        · exact l2Norm_iterFT_le hψ (Fin.init t)
    _ ≤ (Fintype.card F : ℝ) ^ (((m : ℝ) + 1) / 2) *
          ((Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * ‖t 0‖) *
          (∏ j : Fin m, ‖t j.succ.castSucc‖) *
          ((Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * ‖t (Fin.last (m + 1))‖) := by
        gcongr
        · exact l2Norm_nonneg _
        · exact l2Norm_le _
        · exact l2Norm_le _
    _ = (Fintype.card F : ℝ) ^ ((((m + 2 : ℕ) : ℝ) + 1) / 2) * ∏ i, ‖t i‖ := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, hexp, Real.rpow_add hq, Real.rpow_add hq]
        simp only [Fin.succ_castSucc, Fin.succ_last]
        ring

end ZhangWeilII
