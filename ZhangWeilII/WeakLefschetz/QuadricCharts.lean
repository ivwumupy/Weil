module

public import ZhangWeilII.WeakLefschetz.QuadricDefs
public import ZhangWeilII.WeakLefschetz.Family

/-!
# The universal family of hyperplane sections: the charts `D₊(zᵢ)`

On the chart `D₊(zᵢ)`, `1 ≤ i ≤ n`, of the universal quadric `𝒳̄` (see
`ZhangWeilII.WeakLefschetz.Quadric`), the function `t = h/zᵢ` (`h` the universal hyperplane) is
`aᵢ + (an expression not involving aᵢ)`, so that `D₊(zᵢ) = Tᵢ ×_Ω 𝔸¹_t`: this is the product
structure near infinity used in the proof of Deligne's weak Lefschetz theorem (Theorem 2.4 of
D. Zhang, *On an elementary proof of Weil II*). This file provides the fields `T`, `πT`, `pT`,
`t`, `D_prod`, `range_Jbar`, `T₀`, `uT`, `ρ`, `σ`, `σ_sq`, `σ_ρ` of
`ZhangWeilII.UniversalFamily`.

## Main definitions

* `chartCoord Ω n i j`, `chartParam Ω n i k`, `chartFn Ω n i`: the functions `u_j = z_j/zᵢ`,
  `a_k` and `t = h/zᵢ` on `D₊(zᵢ)`; `chartMidLift`: ring homomorphisms out of `𝒜_(zᵢ)`.
* `chartShear Ω n i`: the endomorphism `aᵢ ↦ aᵢ - t` of `𝒜_(zᵢ)`, which kills `t`.
* `ChartBase Ω n i = 𝒜_(zᵢ)/(t)`, the coordinate ring of `Tᵢ`, embedded into `𝒜_(zᵢ)` by
  `chartBaseIncl` (induced by `chartShear`), and `chartProdEquiv : 𝒜_(zᵢ) ≃+* Bᵢ[T]`.
* `chartT`, `chartπT`, `chartpT`, `chartt`: the scheme `Tᵢ`, its structure map, the projection
  `D₊(zᵢ) ⟶ Tᵢ` and the function `t : D₊(zᵢ) ⟶ 𝔸¹_Ω`.
* `chartT₀`, `chartuT`, `chartρ`, `chartσ`: the open `Tᵢ° = {u₀ ≠ 0}` of `Tᵢ`, the map
  `x_l = u_l/u₀ : Tᵢ° ⟶ 𝔸ⁿ_Ω` and the projection `𝒳 ×_{𝒳̄} D₊(zᵢ) = D₊(z₀zᵢ) ⟶ Tᵢ°`.

## Main results

* `isPullback_chartpT_chartt`: `D₊(zᵢ) = Tᵢ ×_Ω 𝔸¹_t`.
* `dMid_mem_range_Jbar_iff`: `D₊(zᵢh) = {t ≠ 0}`.
* `isPullback_chartσ`: `D₊(zᵢz₀)` is the preimage of `Tᵢ°`.
* `chartσ_comp_chartρ`: on `D₊(zᵢz₀)` the projection `pr_x` factors through `Tᵢ°`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization MvPolynomial
open Stacks.RingTheory.HomogeneousQuotient Stacks.EtaleCohomology

universe u

namespace ZhangWeilII

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Ring homomorphisms out of the chart rings -/

section AwayHom

variable {R : Type u} [CommRing R] {σ : Type} {I : HomogeneousIdeal (homogeneousSubmodule σ R)}
  {s : MvPolynomial σ R ⧸ I.toIdeal} (hs : s ∈ gr I 1)

include hs in
/-- Two ring homomorphisms out of the chart ring `Away (gr I) s` are equal as soon as they agree
on the constants and on the fractions `z_j / s`. -/
theorem away_ringHom_ext {T : Type*} [Semiring T] {φ ψ : Away (gr I) s →+* T}
    (h1 : ∀ r : R, φ (algebraMap R _ r) = ψ (algebraMap R _ r))
    (h2 : ∀ j, φ (frac hs (cls I (X j)) (cls_mem I (isHomogeneous_X R j))) =
      ψ (frac hs (cls I (X j)) (cls_mem I (isHomogeneous_X R j)))) : φ = ψ := by
  ext z
  have hz : z ∈ Algebra.adjoin R (Set.range fun j =>
      frac hs (cls I (X j)) (cls_mem I (isHomogeneous_X R j))) := by
    rw [adjoin_frac_eq_top]
    trivial
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact h2 j
  | algebraMap r => exact h1 r
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

end AwayHom

/-! ### Fractions on the intersection of two charts -/

section FracMul

variable {R : Type u} [CommRing R] {σ : Type} {I : HomogeneousIdeal (homogeneousSubmodule σ R)}
  {f g a x : MvPolynomial σ R ⧸ I.toIdeal} (hf : f ∈ gr I 1) (hg : g ∈ gr I 1) (ha : a ∈ gr I 1)
  (hx : x = f * g)

/-- `(a / f) · (f / g) = a / g` on `D₊(fg)`. -/
theorem awayMap_frac_mul :
    awayMap (gr I) hg hx (frac hf a ha) *
        awayMap (gr I) hf (hx.trans (mul_comm _ _)) (frac hg f hf) =
      awayMap (gr I) hf (hx.trans (mul_comm _ _)) (frac hg a ha) := by
  apply val_injective
  rw [val_mul, frac, frac, frac, awayMap_mk, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk,
    Away.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  subst hx
  simp only [OneMemClass.coe_one, one_mul, pow_one, Submonoid.coe_mul]
  ring

/-- `f / g` is invertible on `D₊(fg)`. -/
theorem isUnit_awayMap_frac :
    IsUnit (awayMap (gr I) hf (hx.trans (mul_comm _ _)) (frac hg f hf)) := by
  have h := awayMap_frac_mul hf hg hg hx
  rw [frac_self, map_one] at h
  exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans h)

/-- The restriction maps `𝒜_(f) → 𝒜_(fg)` between the chart rings are `R`-linear. -/
theorem awayMap_algebraMap (r : R) :
    awayMap (gr I) hg hx (algebraMap R (Away (gr I) f) r) = algebraMap R _ r :=
  awayMap_fromZeroRingHom (gr I) hg hx (algebraMap R (gr I 0) r)

end FracMul

/-! ### Coordinates on the charts of the quadric -/

section Coord

variable {R : Type u} [CommRing R] {n : ℕ} {Q : MvPolynomial (Fin n) R} (hQ : Q.IsHomogeneous 2)

/-- The coordinate function `z_j / z_{j₀}` on the chart `D₊(z_{j₀})` of the quadric. -/
def quadricCoord (j₀ j : QC n) : Away (gr (quadricIdeal hQ)) (cls _ (X j₀)) :=
  frac (cls_mem _ (isHomogeneous_X R j₀)) (cls _ (X j)) (cls_mem _ (isHomogeneous_X R j))

/-- The coordinate function `z_{j₀} / z_{j₀}` is `1`. -/
theorem quadricCoord_self (j₀ : QC n) : quadricCoord hQ j₀ j₀ = 1 := frac_self _

/-- The coordinate functions on the chart `D₊(z_{j₀})` satisfy the equation of the quadric. -/
theorem quadricCoord_rel (j₀ : QC n) :
    quadricCoord hQ j₀ .z0 * quadricCoord hQ j₀ .last =
      aeval (fun l => quadricCoord hQ j₀ (.mid l)) Q := by
  have hz : cls (quadricIdeal hQ) (quadric R Q) = 0 := cls_quadric hQ
  have h := congrArg val (aeval_frac (cls_mem (quadricIdeal hQ) (isHomogeneous_X R j₀))
    (quadric R Q) (quadric_isHomogeneous hQ))
  rw [Away.val_mk, hz, Localization.mk_zero] at h
  have h' := val_injective _ (h.trans val_zero.symm)
  rw [quadric, map_sub, map_mul, aeval_X, aeval_X, aeval_rename, sub_eq_zero] at h'
  exact h'

/-- Two ring homomorphisms out of the chart ring of the quadric are equal as soon as they agree
on the constants and on the coordinate functions. -/
theorem chart_ringHom_ext {j₀ : QC n} {T : Type*} [Semiring T]
    {φ ψ : Away (gr (quadricIdeal hQ)) (cls _ (X j₀)) →+* T}
    (h1 : ∀ r : R, φ (algebraMap R _ r) = ψ (algebraMap R _ r))
    (h2 : ∀ j, φ (quadricCoord hQ j₀ j) = ψ (quadricCoord hQ j₀ j)) : φ = ψ :=
  away_ringHom_ext (cls_mem _ (isHomogeneous_X R j₀)) h1 h2

end Coord

/-! ### Ring homomorphisms out of the charts of the quadric -/

section QuadricLift

variable {R : Type u} [CommRing R] {n : ℕ} {Q : MvPolynomial (Fin n) R} (hQ : Q.IsHomogeneous 2)
  {T : Type u} [CommRing T] (f : R →+* T) (g : QC n → T)
  (hrel : g .z0 * g .last = eval₂ f (g ∘ QC.mid) Q)

/-- The ring homomorphism `R[z]/(z₀ z_last - Q) → T` given by `f` on the coefficients and by
`z_j ↦ g j`, for values `g j` satisfying the equation of the quadric. -/
def quadricLift : (MvPolynomial (QC n) R ⧸ (quadricIdeal hQ).toIdeal) →+* T :=
  Ideal.Quotient.lift _ (eval₂Hom f g) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have h : eval₂Hom f g (quadric R Q) = 0 := by
      rw [quadric, map_sub, map_mul, eval₂Hom_X', eval₂Hom_X', coe_eval₂Hom, eval₂_rename, hrel,
        sub_self]
    rw [map_mul, h, mul_zero]

/-- The homomorphism `quadricLift` on the class of a polynomial. -/
theorem quadricLift_cls (p : MvPolynomial (QC n) R) :
    quadricLift hQ f g hrel (cls _ p) = eval₂ f g p := rfl

variable {j₀ : QC n} (h1 : g j₀ = 1)

open Stacks.FiniteMorphismProjective in
/-- The ring homomorphism from the chart ring `𝒜_(z_{j₀})` of the quadric to `T` given by `f` on
the coefficients and by `z_j / z_{j₀} ↦ g j`, for values `g j` satisfying the equation of the
quadric and `g j₀ = 1`. -/
def chartLift : Away (gr (quadricIdeal hQ)) (cls _ (X j₀)) →+* T :=
  awayEvalOfEqOne (gr (quadricIdeal hQ)) (quadricLift hQ f g hrel)
    (by rw [quadricLift_cls, eval₂_X, h1])

open Stacks.FiniteMorphismProjective in
/-- The homomorphism `chartLift` sends `z_j / z_{j₀}` to `g j`. -/
theorem chartLift_coord (j : QC n) : chartLift hQ f g hrel h1 (quadricCoord hQ j₀ j) = g j := by
  rw [chartLift, quadricCoord, frac, awayEvalOfEqOne_mk, quadricLift_cls, eval₂_X]

open Stacks.FiniteMorphismProjective in
/-- The homomorphism `chartLift` is `f` on the constants. -/
theorem chartLift_algebraMap (r : R) :
    chartLift hQ f g hrel h1 (algebraMap R _ r) = f r := by
  refine (awayEvalOfEqOne_fromZeroRingHom _ _ _ _).trans ?_
  rw [SetLike.GradeZero.coe_algebraMap, ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
  exact (quadricLift_cls hQ f g hrel (C r)).trans (eval₂_C f g r)

end QuadricLift

/-! ### The chart `D₊(zᵢ)` of the universal family: coordinates and ring homomorphisms -/

section FamilyChart

variable (Ω : Type u) [Field Ω] (n : ℕ) (i : Fin n)

/-- The coordinate function `z_j / zᵢ` on the chart `D₊(zᵢ)` of the universal family. -/
def chartCoord (j : QC n) : ChartRingMid Ω n i :=
  quadricCoord (quadForm_isHomogeneous Ω n) (.mid i) j

/-- The parameter `a_k` (`c` for `k = Fin.last n`) as a function on the chart `D₊(zᵢ)`. -/
def chartParam (k : Fin (n + 1)) : ChartRingMid Ω n i :=
  algebraMap (ParamRing Ω n) (ChartRingMid Ω n i) (X k)

/-- The structure map `Ω → 𝒜_(zᵢ)` of the chart `D₊(zᵢ)`. -/
def chartScalar : Ω →+* ChartRingMid Ω n i :=
  (algebraMap (ParamRing Ω n) (ChartRingMid Ω n i)).comp C

/-- The coordinate function `zᵢ / zᵢ` is `1`. -/
theorem chartCoord_self : chartCoord Ω n i (.mid i) = 1 :=
  quadricCoord_self (quadForm_isHomogeneous Ω n) (.mid i)

/-- Two ring homomorphisms out of the chart ring `𝒜_(zᵢ)` are equal as soon as they agree on the
scalars, on the parameters and on the coordinate functions. -/
theorem chartRingMid_hom_ext {T : Type*} [Semiring T] {φ ψ : ChartRingMid Ω n i →+* T}
    (h0 : ∀ ω, φ (chartScalar Ω n i ω) = ψ (chartScalar Ω n i ω))
    (h1 : ∀ k, φ (chartParam Ω n i k) = ψ (chartParam Ω n i k))
    (h2 : ∀ j, φ (chartCoord Ω n i j) = ψ (chartCoord Ω n i j)) : φ = ψ := by
  refine chart_ringHom_ext (quadForm_isHomogeneous Ω n) (fun r => ?_) h2
  have h : (φ.comp (algebraMap (ParamRing Ω n) (ChartRingMid Ω n i))) =
      ψ.comp (algebraMap (ParamRing Ω n) (ChartRingMid Ω n i)) :=
    MvPolynomial.ringHom_ext h0 h1
  exact RingHom.congr_fun h r

section Lift

variable {Ω n i} {T : Type u} [CommRing T] (f₀ : Ω →+* T) (a : Fin (n + 1) → T) (g : QC n → T)
  (hrel : g .z0 * g .last = pathForm (g ∘ QC.mid)) (h1 : g (.mid i) = 1)

/-- The ring homomorphism `𝒜_(zᵢ) → T` given by `f₀` on the scalars, by `a_k ↦ a k` on the
parameters and by `z_j / zᵢ ↦ g j` on the coordinate functions, for values `g j` satisfying the
equation of the quadric and `g (mid i) = 1`. -/
def chartMidLift : ChartRingMid Ω n i →+* T :=
  chartLift (quadForm_isHomogeneous Ω n) (eval₂Hom f₀ a) g
    (by
      rw [hrel, quadForm_eq, ← coe_eval₂Hom, map_pathForm]
      exact congrArg pathForm (funext fun l => (eval₂Hom_X' _ _ l).symm)) h1

/-- The homomorphism `chartMidLift` on the coordinate functions. -/
theorem chartMidLift_coord (j : QC n) :
    chartMidLift f₀ a g hrel h1 (chartCoord Ω n i j) = g j :=
  chartLift_coord _ _ _ _ _ j

/-- The homomorphism `chartMidLift` on the parameters. -/
theorem chartMidLift_param (k : Fin (n + 1)) :
    chartMidLift f₀ a g hrel h1 (chartParam Ω n i k) = a k :=
  (chartLift_algebraMap _ _ _ _ _ (X k)).trans (eval₂Hom_X' _ _ k)

/-- The homomorphism `chartMidLift` on the scalars. -/
theorem chartMidLift_scalar (ω : Ω) :
    chartMidLift f₀ a g hrel h1 (chartScalar Ω n i ω) = f₀ ω :=
  (chartLift_algebraMap _ _ _ _ _ (C ω)).trans (eval₂Hom_C _ _ ω)

end Lift

/-- The coordinate functions on `D₊(zᵢ)` satisfy the equation of the quadric. -/
theorem chartCoord_rel : chartCoord Ω n i .z0 * chartCoord Ω n i .last =
    pathForm (chartCoord Ω n i ∘ QC.mid) := by
  have h2 : aeval (fun l => chartCoord Ω n i (.mid l)) (quadForm Ω n) =
      pathForm (chartCoord Ω n i ∘ QC.mid) := by
    rw [quadForm_eq, map_pathForm]
    exact congrArg pathForm (funext fun l => aeval_X _ l)
  exact (quadricCoord_rel (quadForm_isHomogeneous Ω n) (.mid i)).trans h2

/-- The function `t = h / zᵢ` on the chart `D₊(zᵢ)`, `h` the universal hyperplane. -/
def chartFn : ChartRingMid Ω n i :=
  frac (zMid_mem Ω n i) (hyperplane Ω n) (hyperplane_mem Ω n)

/-- The function `t = h / zᵢ` in terms of the coordinate functions and the parameters:
`t = u_last + ∑ a_l u_l + c u₀`. -/
theorem chartFn_eq : chartFn Ω n i = chartCoord Ω n i .last +
    ∑ l : Fin n, chartParam Ω n i l.castSucc * chartCoord Ω n i (.mid l) +
      chartParam Ω n i (Fin.last n) * chartCoord Ω n i .z0 := by
  have h := aeval_frac (zMid_mem Ω n i) (hyperplanePoly Ω n) (hyperplanePoly_isHomogeneous Ω n)
  have h' : chartFn Ω n i = aeval (fun j => chartCoord Ω n i j) (hyperplanePoly Ω n) := h.symm
  rw [h', hyperplanePoly, map_add, map_add, map_sum, aeval_X, map_mul, aeval_C, aeval_X]
  simp only [map_mul, aeval_C, aeval_X]
  rfl

/-! ### The substitution `aᵢ ↦ aᵢ - t` and the ring `Bᵢ = 𝒜_(zᵢ) / (t)` -/

/-- The values `a_k - δ_{k,i} t` of the parameters under the substitution `aᵢ ↦ aᵢ - t`. -/
def shearParam (k : Fin (n + 1)) : ChartRingMid Ω n i :=
  chartParam Ω n i k - if k = i.castSucc then chartFn Ω n i else 0

/-- The endomorphism `θ` of `𝒜_(zᵢ)` substituting `aᵢ ↦ aᵢ - t`, where `t = h / zᵢ`. -/
def chartShear : ChartRingMid Ω n i →+* ChartRingMid Ω n i :=
  chartMidLift (chartScalar Ω n i) (shearParam Ω n i) (chartCoord Ω n i)
    (chartCoord_rel Ω n i) (chartCoord_self Ω n i)

/-- The substitution `aᵢ ↦ aᵢ - t` kills `t`. -/
theorem chartShear_chartFn : chartShear Ω n i (chartFn Ω n i) = 0 := by
  have h : chartShear Ω n i (chartFn Ω n i) = chartCoord Ω n i .last +
      ∑ l : Fin n, shearParam Ω n i l.castSucc * chartCoord Ω n i (.mid l) +
        shearParam Ω n i (Fin.last n) * chartCoord Ω n i .z0 := by
    conv_lhs => rw [chartFn_eq]
    simp only [map_add, map_sum, map_mul, chartShear, chartMidLift_coord, chartMidLift_param]
  have hl : shearParam Ω n i (Fin.last n) = chartParam Ω n i (Fin.last n) := by
    simp [shearParam, Fin.castSucc_ne_last, eq_comm]
  have hs : ∑ l : Fin n, shearParam Ω n i l.castSucc * chartCoord Ω n i (.mid l) =
      ∑ l : Fin n, chartParam Ω n i l.castSucc * chartCoord Ω n i (.mid l) - chartFn Ω n i := by
    simp only [shearParam, sub_mul, Finset.sum_sub_distrib, Fin.castSucc_inj, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, chartCoord_self, mul_one]
  rw [h, hl, hs]
  linear_combination (-1 : ChartRingMid Ω n i) * chartFn_eq Ω n i

/-- The coordinate ring `Bᵢ = 𝒜_(zᵢ) / (t)` of the scheme `Tᵢ`, where `t = h / zᵢ`. -/
def ChartBase : Type u := ChartRingMid Ω n i ⧸ Ideal.span {chartFn Ω n i}

/-- The ring structure of `Bᵢ`. -/
instance commRing_chartBase : CommRing (ChartBase Ω n i) := Ideal.Quotient.commRing _

/-- The quotient map `𝒜_(zᵢ) → Bᵢ`. -/
def chartBaseMk : ChartRingMid Ω n i →+* ChartBase Ω n i := Ideal.Quotient.mk _

/-- The quotient map `𝒜_(zᵢ) → Bᵢ` is surjective. -/
theorem chartBaseMk_surjective : Function.Surjective (chartBaseMk Ω n i) :=
  Ideal.Quotient.mk_surjective

/-- The function `t` vanishes in `Bᵢ`. -/
theorem chartBaseMk_chartFn : chartBaseMk Ω n i (chartFn Ω n i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

/-- The `Ω`-algebra structure of `Bᵢ`. -/
instance algebra_chartBase : Algebra Ω (ChartBase Ω n i) :=
  ((chartBaseMk Ω n i).comp (chartScalar Ω n i)).toAlgebra

/-- The section `θ̄ : Bᵢ → 𝒜_(zᵢ)` of the quotient map induced by the substitution
`aᵢ ↦ aᵢ - t`. -/
def chartBaseIncl : ChartBase Ω n i →+* ChartRingMid Ω n i :=
  Ideal.Quotient.lift _ (chartShear Ω n i) fun x hx => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, chartShear_chartFn, mul_zero]

/-- The section `θ̄` on the class of a function is the substitution `aᵢ ↦ aᵢ - t`. -/
theorem chartBaseIncl_mk (x : ChartRingMid Ω n i) :
    chartBaseIncl Ω n i (chartBaseMk Ω n i x) = chartShear Ω n i x := rfl

/-! ### The isomorphism `𝒜_(zᵢ) ≃ Bᵢ[T]` -/

/-- The polynomial ring `Bᵢ[T]` in one variable over `Bᵢ` (in the model of the affine line used
by the library). -/
abbrev ChartProd : Type u := MvPolynomial (ULift.{u} (Fin 1)) (ChartBase Ω n i)

/-- The inclusion of the constants `𝒜_(zᵢ) → Bᵢ → Bᵢ[T]`. -/
def chartConst : ChartRingMid Ω n i →+* ChartProd Ω n i :=
  (C : ChartBase Ω n i →+* ChartProd Ω n i).comp (chartBaseMk Ω n i)

/-- The values `a_k + δ_{k,i} T` of the parameters in `Bᵢ[T]`. -/
def prodParam (k : Fin (n + 1)) : ChartProd Ω n i :=
  chartConst Ω n i (chartParam Ω n i k) + if k = i.castSucc then X ⟨0⟩ else 0

/-- The homomorphism `ψ : 𝒜_(zᵢ) → Bᵢ[T]` with `aᵢ ↦ aᵢ + T`, which is the identity on the other
parameters and on the coordinate functions. -/
def chartToProd : ChartRingMid Ω n i →+* ChartProd Ω n i :=
  chartMidLift ((chartConst Ω n i).comp (chartScalar Ω n i)) (prodParam Ω n i)
    (fun j => chartConst Ω n i (chartCoord Ω n i j))
    (by
      have h := congrArg (chartConst Ω n i) (chartCoord_rel Ω n i)
      rw [map_mul, map_pathForm] at h
      exact h)
    (by rw [chartCoord_self, map_one])

/-- The constants kill `t`. -/
theorem chartConst_chartFn : chartConst Ω n i (chartFn Ω n i) = 0 := by
  rw [chartConst, RingHom.comp_apply, chartBaseMk_chartFn, map_zero]

/-- The homomorphism `ψ` sends `t` to the variable `T`. -/
theorem chartToProd_chartFn : chartToProd Ω n i (chartFn Ω n i) = X ⟨0⟩ := by
  have h : chartToProd Ω n i (chartFn Ω n i) = chartConst Ω n i (chartCoord Ω n i .last) +
      ∑ l : Fin n, prodParam Ω n i l.castSucc * chartConst Ω n i (chartCoord Ω n i (.mid l)) +
        prodParam Ω n i (Fin.last n) * chartConst Ω n i (chartCoord Ω n i .z0) := by
    conv_lhs => rw [chartFn_eq]
    simp only [map_add, map_sum, map_mul, chartToProd, chartMidLift_coord, chartMidLift_param]
  have hl : prodParam Ω n i (Fin.last n) = chartConst Ω n i (chartParam Ω n i (Fin.last n)) := by
    simp [prodParam, Fin.castSucc_ne_last, eq_comm]
  have hs : ∑ l : Fin n, prodParam Ω n i l.castSucc *
      chartConst Ω n i (chartCoord Ω n i (.mid l)) =
      ∑ l : Fin n, chartConst Ω n i (chartParam Ω n i l.castSucc) *
        chartConst Ω n i (chartCoord Ω n i (.mid l)) + X ⟨0⟩ := by
    simp only [prodParam, add_mul, Finset.sum_add_distrib, Fin.castSucc_inj, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, chartCoord_self, map_one, mul_one]
  have h0 := congrArg (chartConst Ω n i) (chartFn_eq Ω n i)
  rw [chartConst_chartFn] at h0
  simp only [map_add, map_sum, map_mul] at h0
  rw [h, hl, hs]
  linear_combination (-1 : ChartProd Ω n i) * h0

/-- The homomorphism `φ : Bᵢ[T] → 𝒜_(zᵢ)`, `T ↦ t`, which is the section `θ̄` on `Bᵢ`. -/
def chartOfProd : ChartProd Ω n i →+* ChartRingMid Ω n i :=
  eval₂Hom (chartBaseIncl Ω n i) fun _ => chartFn Ω n i

/-- The homomorphism `φ` on the constants. -/
theorem chartOfProd_chartConst (x : ChartRingMid Ω n i) :
    chartOfProd Ω n i (chartConst Ω n i x) = chartShear Ω n i x :=
  eval₂Hom_C _ _ _

/-- The substitution `aᵢ ↦ aᵢ - t` followed by `ψ` is the inclusion of the constants. -/
theorem chartToProd_comp_chartShear :
    (chartToProd Ω n i).comp (chartShear Ω n i) = chartConst Ω n i := by
  refine chartRingMid_hom_ext Ω n i (fun ω => ?_) (fun k => ?_) (fun j => ?_)
  · rw [RingHom.comp_apply, chartShear, chartMidLift_scalar, chartToProd, chartMidLift_scalar]
    rfl
  · rw [RingHom.comp_apply, chartShear, chartMidLift_param, shearParam, map_sub,
      apply_ite (chartToProd Ω n i), chartToProd_chartFn, map_zero, chartToProd,
      chartMidLift_param, prodParam]
    ring
  · rw [RingHom.comp_apply, chartShear, chartMidLift_coord, chartToProd, chartMidLift_coord]

/-- `φ ∘ ψ` is the identity of `𝒜_(zᵢ)`. -/
theorem chartOfProd_comp_chartToProd :
    (chartOfProd Ω n i).comp (chartToProd Ω n i) = RingHom.id _ := by
  refine chartRingMid_hom_ext Ω n i (fun ω => ?_) (fun k => ?_) (fun j => ?_)
  · rw [RingHom.comp_apply, chartToProd, chartMidLift_scalar, RingHom.comp_apply,
      chartOfProd_chartConst, chartShear, chartMidLift_scalar, RingHom.id_apply]
  · rw [RingHom.comp_apply, chartToProd, chartMidLift_param, prodParam, map_add,
      chartOfProd_chartConst, apply_ite (chartOfProd Ω n i), map_zero, chartShear,
      chartMidLift_param, shearParam, RingHom.id_apply]
    have hX : chartOfProd Ω n i (X ⟨0⟩) = chartFn Ω n i := eval₂Hom_X' _ _ _
    rw [hX]
    ring
  · rw [RingHom.comp_apply, chartToProd, chartMidLift_coord, chartOfProd_chartConst, chartShear,
      chartMidLift_coord, RingHom.id_apply]

/-- `ψ ∘ φ` is the identity of `Bᵢ[T]`. -/
theorem chartToProd_comp_chartOfProd :
    (chartToProd Ω n i).comp (chartOfProd Ω n i) = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun b => ?_) (fun l => ?_)
  · obtain ⟨x, rfl⟩ := chartBaseMk_surjective Ω n i b
    have h := RingHom.congr_fun (chartToProd_comp_chartShear Ω n i) x
    rw [RingHom.comp_apply] at h
    rw [RingHom.comp_apply, RingHom.id_apply]
    exact (congrArg (chartToProd Ω n i) (chartOfProd_chartConst Ω n i x)).trans h
  · have hX : chartOfProd Ω n i (X l) = chartFn Ω n i := eval₂Hom_X' _ _ _
    have hl : l = ⟨0⟩ := Subsingleton.elim _ _
    rw [RingHom.comp_apply, hX, chartToProd_chartFn, RingHom.id_apply, hl]

/-- **The product structure of the chart `D₊(zᵢ)`**: `𝒜_(zᵢ) ≃ Bᵢ[T]`, with `t = h / zᵢ ↦ T`. -/
def chartProdEquiv : ChartRingMid Ω n i ≃+* ChartProd Ω n i :=
  RingEquiv.ofRingHom (chartToProd Ω n i) (chartOfProd Ω n i)
    (chartToProd_comp_chartOfProd Ω n i) (chartOfProd_comp_chartToProd Ω n i)

/-! ### The scheme `Tᵢ` and the product structure `D₊(zᵢ) = Tᵢ ×_Ω 𝔸¹_t` -/

/-- The chart ring `𝒜_(zᵢ)` is of finite type over the parameter ring. -/
instance finiteType_chartRingMid : Algebra.FiniteType (ParamRing Ω n) (ChartRingMid Ω n i) :=
  ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, adjoin_frac_eq_top (zMid_mem Ω n i)⟩⟩

/-- The structure map `Ω → Bᵢ` is of finite type. -/
theorem finiteType_algebraMap_chartBase : (algebraMap Ω (ChartBase Ω n i)).FiniteType := by
  have h1 : (C : Ω →+* ParamRing Ω n).FiniteType :=
    RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType Ω (ParamRing Ω n))
  have h2 : (algebraMap (ParamRing Ω n) (ChartRingMid Ω n i)).FiniteType :=
    RingHom.finiteType_algebraMap.2 inferInstance
  exact (RingHom.FiniteType.of_surjective _ (chartBaseMk_surjective Ω n i)).comp (h2.comp h1)

/-- The scheme `Tᵢ = Spec Bᵢ`, for which `D₊(zᵢ) = Tᵢ ×_Ω 𝔸¹_t`. -/
abbrev chartT : Scheme.{u} := Spec (.of (ChartBase Ω n i))

/-- The structure map `Tᵢ ⟶ Spec Ω`. -/
def chartπT : chartT Ω n i ⟶ Spec (.of Ω) :=
  Spec.map (CommRingCat.ofHom (algebraMap Ω (ChartBase Ω n i)))

/-- `Tᵢ` is locally of finite type over `Ω`. -/
instance locallyOfFiniteType_chartπT : LocallyOfFiniteType (chartπT Ω n i) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (finiteType_algebraMap_chartBase Ω n i)

/-- `Tᵢ` is quasi-compact over `Ω`. -/
instance quasiCompact_chartπT : QuasiCompact (chartπT Ω n i) := by
  unfold chartπT
  infer_instance

/-- The projection `D₊(zᵢ) ⟶ Tᵢ`. -/
def chartpT : Spec (.of (ChartRingMid Ω n i)) ⟶ chartT Ω n i :=
  Spec.map (CommRingCat.ofHom (chartBaseIncl Ω n i))

/-- The homomorphism `Ω[T] → 𝒜_(zᵢ)`, `T ↦ t = h / zᵢ`. -/
def chartFnHom : MvPolynomial (ULift.{u} (Fin 1)) Ω →+* ChartRingMid Ω n i :=
  eval₂Hom (chartScalar Ω n i) fun _ => chartFn Ω n i

/-- The function `t = h / zᵢ : D₊(zᵢ) ⟶ 𝔸¹_Ω`. -/
def chartt : Spec (.of (ChartRingMid Ω n i)) ⟶ Purity.affineLine Ω :=
  Spec.map (CommRingCat.ofHom (chartFnHom Ω n i)) ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of Ω)).inv

/-- `ψ ∘ θ̄` is the inclusion of the constants `Bᵢ → Bᵢ[T]`. -/
theorem chartToProd_comp_chartBaseIncl :
    (chartToProd Ω n i).comp (chartBaseIncl Ω n i) = C := by
  refine RingHom.ext fun b => ?_
  obtain ⟨x, rfl⟩ := chartBaseMk_surjective Ω n i b
  exact RingHom.congr_fun (chartToProd_comp_chartShear Ω n i) x

/-- `ψ ∘ (T ↦ t)` is the base change `Ω[T] → Bᵢ[T]`. -/
theorem chartToProd_comp_chartFnHom :
    (chartToProd Ω n i).comp (chartFnHom Ω n i) = MvPolynomial.map (algebraMap Ω _) := by
  refine MvPolynomial.ringHom_ext (fun ω => ?_) (fun l => ?_)
  · rw [RingHom.comp_apply, chartFnHom, eval₂Hom_C, chartToProd, chartMidLift_scalar, map_C]
    rfl
  · have hl : l = ⟨0⟩ := Subsingleton.elim _ _
    rw [RingHom.comp_apply, chartFnHom, eval₂Hom_X', chartToProd_chartFn, map_X, hl]

/-- The isomorphism `Spec Bᵢ[T] ≅ D₊(zᵢ)`. -/
def chartProdIso : Spec (.of (ChartProd Ω n i)) ≅ Spec (.of (ChartRingMid Ω n i)) :=
  Scheme.Spec.mapIso (chartProdEquiv Ω n i).toCommRingCatIso.op

/-- The isomorphism `Spec Bᵢ[T] ≅ D₊(zᵢ)` is induced by `ψ`. -/
theorem chartProdIso_hom :
    (chartProdIso Ω n i).hom = Spec.map (CommRingCat.ofHom (chartToProd Ω n i)) := rfl

/-- **The product structure of the chart `D₊(zᵢ)`**: `D₊(zᵢ) = Tᵢ ×_Ω 𝔸¹_t`, `t = h / zᵢ`. -/
theorem isPullback_chartpT_chartt :
    IsPullback (chartpT Ω n i) (chartt Ω n i) (chartπT Ω n i)
      (Purity.affineLine Ω ↘ Spec (.of Ω)) := by
  refine (isPullback_mvPolynomial Ω (ChartBase Ω n i) (ULift.{u} (Fin 1))).of_iso
    (chartProdIso Ω n i) (Iso.refl _) (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of Ω)).symm
    (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id, chartProdIso_hom, chartpT, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, chartToProd_comp_chartBaseIncl]
    rfl
  · rw [chartProdIso_hom, chartt, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      chartToProd_comp_chartFnHom]
    rfl
  · rw [Iso.refl_hom, Category.comp_id, Iso.refl_hom, Category.id_comp]
    rfl
  · rw [Iso.refl_hom, Category.comp_id]
    exact (AffineSpace.SpecIso_inv_over (n := ULift.{u} (Fin 1)) (.of Ω)).symm

/-! ### The open `D₊(zᵢh) = {t ≠ 0}` -/

/-- The element by which Mathlib cuts out `D₊(zᵢ g)` inside `D₊(zᵢ)` is the fraction `g / zᵢ`. -/
theorem isLocalizationElem_zMid {g : FamilyRing Ω n} (hg : g ∈ familyGrading Ω n 1) :
    Away.isLocalizationElem (zMid_mem Ω n i) hg = frac (zMid_mem Ω n i) g hg := by
  simp only [Away.isLocalizationElem, frac, pow_one]

/-- The preimage of `𝒰̄ = D₊(h)` in the chart `D₊(zᵢ)` is `{t ≠ 0}`. -/
theorem dMid_preimage_opensRange_Jbar :
    dMid Ω n i ⁻¹ᵁ (Jbar Ω n).opensRange = (Spec (.of (ChartRingMid Ω n i))).basicOpen
      ((Scheme.ΓSpecIso (.of (ChartRingMid Ω n i))).inv (chartFn Ω n i)) := by
  rw [Proj.opensRange_awayι, Proj.awayι_preimage_basicOpen _ (zMid_mem Ω n i) Nat.one_pos
    (hyperplane_mem Ω n) Nat.one_pos, isLocalizationElem_zMid, basicOpen_eq_of_affine]
  rfl

/-- The preimage of the punctured line under `t : D₊(zᵢ) ⟶ 𝔸¹_Ω` is `{t ≠ 0}`. -/
theorem chartt_preimage_punctured :
    chartt Ω n i ⁻¹ᵁ Purity.punctured Ω = (Spec (.of (ChartRingMid Ω n i))).basicOpen
      ((Scheme.ΓSpecIso (.of (ChartRingMid Ω n i))).inv (chartFn Ω n i)) := by
  rw [Purity.punctured, Scheme.preimage_basicOpen_top]
  congr 1
  rw [chartt, Scheme.Hom.comp_appTop, Purity.coordinate, CommRingCat.comp_apply,
    AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  congr 1
  exact eval₂Hom_X' _ _ _

/-- **`D₊(zᵢ h) = Tᵢ × 𝔾_m`**: a point of the chart `D₊(zᵢ)` lies in `𝒰̄ = D₊(h)` if and only if
`t ≠ 0` there. -/
theorem dMid_mem_range_Jbar_iff (x : ↥(Spec (.of (ChartRingMid Ω n i)))) :
    (dMid Ω n i).base x ∈ Set.range (Jbar Ω n).base ↔
      (chartt Ω n i).base x ∈ (Purity.punctured Ω : Set (Purity.affineLine Ω)) := by
  have h1 : (dMid Ω n i).base x ∈ Set.range (Jbar Ω n).base ↔
      x ∈ dMid Ω n i ⁻¹ᵁ (Jbar Ω n).opensRange := Iff.rfl
  have h2 : (chartt Ω n i).base x ∈ (Purity.punctured Ω : Set (Purity.affineLine Ω)) ↔
      x ∈ chartt Ω n i ⁻¹ᵁ Purity.punctured Ω := Iff.rfl
  rw [h1, h2, dMid_preimage_opensRange_Jbar, chartt_preimage_punctured]

/-! ### The intersection `D₊(z₀) ∩ D₊(zᵢ)` -/

/-- The coordinate ring `𝒜_(z₀zᵢ)` of `D₊(z₀) ∩ D₊(zᵢ)`. -/
abbrev ChartRingZeroMid : Type u := Away (familyGrading Ω n) (zZero Ω n * zMid Ω n i)

/-- The restriction `𝒜_(z₀) → 𝒜_(z₀zᵢ)`. -/
def resZero : ChartRingZero Ω n →+* ChartRingZeroMid Ω n i :=
  awayMap (familyGrading Ω n) (zMid_mem Ω n i) rfl

/-- The restriction `𝒜_(zᵢ) → 𝒜_(z₀zᵢ)`. -/
def resMid : ChartRingMid Ω n i →+* ChartRingZeroMid Ω n i :=
  awayMap (familyGrading Ω n) (zZero_mem Ω n) (mul_comm (zZero Ω n) (zMid Ω n i))

/-- `D₊(z₀zᵢ) = 𝒳 ∩ D₊(zᵢ)`, as a pullback square of affine schemes. -/
theorem isPullback_familyK_dMid :
    IsPullback (Spec.map (CommRingCat.ofHom ((resZero Ω n i).comp (chartZero Ω n).toRingHom)))
      (Spec.map (CommRingCat.ofHom (resMid Ω n i))) (familyK Ω n) (dMid Ω n i) := by
  have h := isPullback_awayι (familyGrading Ω n) (zZero_mem Ω n) Nat.one_pos (zMid_mem Ω n i)
    Nat.one_pos (rfl : zZero Ω n * zMid Ω n i = zZero Ω n * zMid Ω n i)
  refine h.of_iso (Iso.refl _) (Scheme.Spec.mapIso (chartZero Ω n).toCommRingCatIso.op)
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, CommRingCat.ofHom_comp, Spec.map_comp]
    rfl
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  · have h2 : (Scheme.Spec.mapIso (chartZero Ω n).toCommRingCatIso.op).hom ≫
        Spec.map (CommRingCat.ofHom (chartZero Ω n).symm.toRingHom) = 𝟙 _ := by
      change Spec.map (CommRingCat.ofHom (chartZero Ω n).toRingHom) ≫ _ = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      simp
    rw [Iso.refl_hom, Category.comp_id, familyK, ← Category.assoc, h2]
    exact (Category.id_comp _).symm
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]

/-- The isomorphism `D₊(z₀zᵢ) ≅ 𝒳 ×_{𝒳̄} D₊(zᵢ)`. -/
def chartZeroMidIso :
    Spec (.of (ChartRingZeroMid Ω n i)) ≅ pullback (familyK Ω n) (dMid Ω n i) :=
  (isPullback_familyK_dMid Ω n i).isoPullback

/-- The first projection of `𝒳 ×_{𝒳̄} D₊(zᵢ)` on `D₊(z₀zᵢ)`. -/
theorem chartZeroMidIso_hom_fst : (chartZeroMidIso Ω n i).hom ≫ pullback.fst _ _ =
    Spec.map (CommRingCat.ofHom ((resZero Ω n i).comp (chartZero Ω n).toRingHom)) :=
  IsPullback.isoPullback_hom_fst _

/-- The second projection of `𝒳 ×_{𝒳̄} D₊(zᵢ)` on `D₊(z₀zᵢ)`. -/
theorem chartZeroMidIso_hom_snd : (chartZeroMidIso Ω n i).hom ≫ pullback.snd _ _ =
    Spec.map (CommRingCat.ofHom (resMid Ω n i)) :=
  IsPullback.isoPullback_hom_snd _

/-! ### The open `Tᵢ° = {u₀ ≠ 0}` and `D₊(zᵢz₀) = Tᵢ° × 𝔸¹` -/

/-- The function `u₀ = z₀ / zᵢ` on `Tᵢ`. -/
def chartU₀ : ChartBase Ω n i := chartBaseMk Ω n i (chartCoord Ω n i .z0)

/-- The section `θ̄` sends `u₀` to `z₀ / zᵢ`. -/
theorem chartBaseIncl_chartU₀ :
    chartBaseIncl Ω n i (chartU₀ Ω n i) = chartCoord Ω n i .z0 := by
  rw [chartU₀, chartBaseIncl_mk, chartShear, chartMidLift_coord]

/-- The function `z₀ / zᵢ` is invertible on `D₊(z₀zᵢ)`. -/
theorem isUnit_resMid_chartCoord_z0 : IsUnit (resMid Ω n i (chartCoord Ω n i .z0)) :=
  isUnit_awayMap_frac (zZero_mem Ω n) (zMid_mem Ω n i) rfl

/-- The open subscheme `Tᵢ° = {u₀ ≠ 0}` of `Tᵢ`. -/
abbrev chartT₀ : Scheme.{u} := Spec (.of (Localization.Away (chartU₀ Ω n i)))

/-- The open immersion `Tᵢ° ⟶ Tᵢ`. -/
def chartuT : chartT₀ Ω n i ⟶ chartT Ω n i :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (ChartBase Ω n i) (Localization.Away (chartU₀ Ω n i))))

/-- `Tᵢ° ⟶ Tᵢ` is an open immersion. -/
instance isOpenImmersion_chartuT : IsOpenImmersion (chartuT Ω n i) := by
  unfold chartuT
  infer_instance

/-- The homomorphism `Bᵢ[1/u₀] → 𝒜_(z₀zᵢ)` induced by the section `θ̄ : Bᵢ → 𝒜_(zᵢ)`. -/
def chartBase₀Incl : Localization.Away (chartU₀ Ω n i) →+* ChartRingZeroMid Ω n i :=
  IsLocalization.Away.lift (chartU₀ Ω n i) (g := (resMid Ω n i).comp (chartBaseIncl Ω n i))
    (by
      rw [RingHom.comp_apply, chartBaseIncl_chartU₀]
      exact isUnit_resMid_chartCoord_z0 Ω n i)

/-- The homomorphism `Bᵢ[1/u₀] → 𝒜_(z₀zᵢ)` restricts to `θ̄` on `Bᵢ`. -/
theorem chartBase₀Incl_comp :
    (chartBase₀Incl Ω n i).comp (algebraMap (ChartBase Ω n i) _) =
      (resMid Ω n i).comp (chartBaseIncl Ω n i) :=
  IsLocalization.Away.lift_comp _ _

/-- The projection `σ : 𝒳 ×_{𝒳̄} D₊(zᵢ) = D₊(z₀zᵢ) ⟶ Tᵢ°`. -/
def chartσ : pullback (familyK Ω n) (dMid Ω n i) ⟶ chartT₀ Ω n i :=
  (chartZeroMidIso Ω n i).inv ≫ Spec.map (CommRingCat.ofHom (chartBase₀Incl Ω n i))

/-- The square of `σ` and the projection `D₊(zᵢ) ⟶ Tᵢ` commutes. -/
theorem chartσ_comp_chartuT : chartσ Ω n i ≫ chartuT Ω n i =
    pullback.snd (familyK Ω n) (dMid Ω n i) ≫ chartpT Ω n i := by
  rw [← cancel_epi (chartZeroMidIso Ω n i).hom, chartσ, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, chartZeroMidIso_hom_snd, chartuT, chartpT, ← Spec.map_comp,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, chartBase₀Incl_comp]

/-- The preimage of `Tᵢ°` in `D₊(zᵢ)` is `{z₀ / zᵢ ≠ 0}`. -/
theorem chartpT_preimage_opensRange_chartuT :
    chartpT Ω n i ⁻¹ᵁ (chartuT Ω n i).opensRange = (Spec (.of (ChartRingMid Ω n i))).basicOpen
      ((Scheme.ΓSpecIso (.of (ChartRingMid Ω n i))).inv (chartCoord Ω n i .z0)) := by
  have h : (chartuT Ω n i).opensRange = (Spec (.of (ChartBase Ω n i))).basicOpen
      ((Scheme.ΓSpecIso (.of (ChartBase Ω n i))).inv (chartU₀ Ω n i)) := by
    rw [basicOpen_eq_of_affine]
    exact Scheme.Hom.opensRange_localizationAway (R := .of (ChartBase Ω n i)) (chartU₀ Ω n i)
  rw [h, Scheme.preimage_basicOpen_top]
  congr 1
  rw [chartpT, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.comp_apply]
  congr 1
  exact chartBaseIncl_chartU₀ Ω n i

/-- The image of `𝒳 ×_{𝒳̄} D₊(zᵢ)` in `D₊(zᵢ)` is `{z₀ / zᵢ ≠ 0}`. -/
theorem opensRange_pullbackSnd_familyK_dMid :
    (pullback.snd (familyK Ω n) (dMid Ω n i)).opensRange =
      (Spec (.of (ChartRingMid Ω n i))).basicOpen
        ((Scheme.ΓSpecIso (.of (ChartRingMid Ω n i))).inv (chartCoord Ω n i .z0)) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (chartZero Ω n).symm.toRingHom)) :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso (chartZero Ω n).symm.toCommRingCatIso.op).hom)
  have hK : (familyK Ω n).opensRange = (ιZero Ω n).opensRange :=
    Scheme.Hom.opensRange_comp_of_isIso _ _
  rw [Scheme.Hom.opensRange_pullbackSnd, hK, Proj.opensRange_awayι,
    Proj.awayι_preimage_basicOpen _ (zMid_mem Ω n i) Nat.one_pos (zZero_mem Ω n) Nat.one_pos,
    isLocalizationElem_zMid, basicOpen_eq_of_affine]
  rfl

/-- **`D₊(zᵢz₀) = Tᵢ° × 𝔸¹`**: the open `𝒳 ×_{𝒳̄} D₊(zᵢ)` of `D₊(zᵢ)` is the preimage of
`Tᵢ° ⊆ Tᵢ`. -/
theorem isPullback_chartσ :
    IsPullback (chartσ Ω n i) (pullback.snd (familyK Ω n) (dMid Ω n i)) (chartuT Ω n i)
      (chartpT Ω n i) :=
  IsOpenImmersion.isPullback _ _ _ _ (chartσ_comp_chartuT Ω n i).symm
    ((chartpT_preimage_opensRange_chartuT Ω n i).trans
      (opensRange_pullbackSnd_familyK_dMid Ω n i).symm)

/-! ### The projection `pr_x` on `D₊(zᵢz₀)` -/

/-- The homomorphism `Ω[x₁, …, xₙ] → Bᵢ[1/u₀]`, `x_l ↦ u_l / u₀` (where `u_i = 1`). -/
def chartρHom : MvPolynomial (Fin n) Ω →+* Localization.Away (chartU₀ Ω n i) :=
  eval₂Hom ((algebraMap (ChartBase Ω n i) _).comp (algebraMap Ω (ChartBase Ω n i)))
    fun l => algebraMap (ChartBase Ω n i) _ (chartBaseMk Ω n i (chartCoord Ω n i (.mid l))) *
      IsLocalization.Away.invSelf (chartU₀ Ω n i)

/-- The morphism `ρ : Tᵢ° ⟶ 𝔸ⁿ_Ω`, `x_l = u_l / u₀`: the projection `pr_x` on `D₊(zᵢz₀)`. -/
def chartρ : chartT₀ Ω n i ⟶ Spec (.of (MvPolynomial (Fin n) Ω)) :=
  Spec.map (CommRingCat.ofHom (chartρHom Ω n i))

/-- The homomorphism `Bᵢ[1/u₀] → 𝒜_(z₀zᵢ)` on `Bᵢ`. -/
theorem chartBase₀Incl_algebraMap (b : ChartBase Ω n i) :
    chartBase₀Incl Ω n i (algebraMap _ _ b) = resMid Ω n i (chartBaseIncl Ω n i b) :=
  RingHom.congr_fun (chartBase₀Incl_comp Ω n i) b

/-- The image of `1 / u₀` in `𝒜_(z₀zᵢ)` is the inverse of `z₀ / zᵢ`. -/
theorem resMid_chartCoord_z0_mul : resMid Ω n i (chartCoord Ω n i .z0) *
    chartBase₀Incl Ω n i (IsLocalization.Away.invSelf (chartU₀ Ω n i)) = 1 := by
  rw [← chartBaseIncl_chartU₀, ← chartBase₀Incl_algebraMap, ← map_mul,
    IsLocalization.Away.mul_invSelf, map_one]

/-- `(z_l / z₀) · (z₀ / zᵢ) = z_l / zᵢ` on `D₊(z₀zᵢ)`. -/
theorem resZero_mul_resMid (l : Fin n) :
    resZero Ω n i (chartZero Ω n (X l)) * resMid Ω n i (chartCoord Ω n i .z0) =
      resMid Ω n i (chartCoord Ω n i (.mid l)) := by
  have h : chartZero Ω n (X l) = frac (zZero_mem Ω n) (zMid Ω n l) (zMid_mem Ω n l) :=
    chart₀_X (quadForm_isHomogeneous Ω n) l
  rw [h]
  exact awayMap_frac_mul (zZero_mem Ω n) (zMid_mem Ω n i) (zMid_mem Ω n l) rfl

/-- On `D₊(z₀zᵢ)`, the coordinates `x_l = z_l / z₀` are the functions `u_l / u₀` of `Tᵢ°`. -/
theorem chartBase₀Incl_comp_chartρHom :
    (chartBase₀Incl Ω n i).comp (chartρHom Ω n i) =
      ((resZero Ω n i).comp (chartZero Ω n).toRingHom).comp
        (MvPolynomial.map (algebraMap Ω (ParamRing Ω n))) := by
  refine MvPolynomial.ringHom_ext (fun ω => ?_) (fun l => ?_)
  · have h1 : chartBase₀Incl Ω n i (chartρHom Ω n i (C ω)) =
        algebraMap (ParamRing Ω n) _ (C ω) := by
      rw [chartρHom, eval₂Hom_C, RingHom.comp_apply, chartBase₀Incl_algebraMap]
      have h : chartBaseIncl Ω n i (algebraMap Ω (ChartBase Ω n i) ω) =
          algebraMap (ParamRing Ω n) _ (C ω) :=
        (chartBaseIncl_mk Ω n i _).trans (chartMidLift_scalar _ _ _ _ _ ω)
      rw [h]
      exact awayMap_algebraMap (zZero_mem Ω n) (mul_comm (zZero Ω n) (zMid Ω n i)) (C ω)
    have h2 : resZero Ω n i (chartZero Ω n
        (MvPolynomial.map (algebraMap Ω (ParamRing Ω n)) (C ω))) =
        algebraMap (ParamRing Ω n) _ (C ω) := by
      have h : chartZero Ω n (MvPolynomial.map (algebraMap Ω (ParamRing Ω n)) (C ω)) =
          algebraMap (ParamRing Ω n) _ (C ω) :=
        (congrArg (chartZero Ω n) (map_C _ ω)).trans (chart₀_C (quadForm_isHomogeneous Ω n) _)
      rw [h]
      exact awayMap_algebraMap (zMid_mem Ω n i) rfl (C ω)
    exact h1.trans h2.symm
  · have h1 : chartBase₀Incl Ω n i (chartρHom Ω n i (X l)) =
        resMid Ω n i (chartCoord Ω n i (.mid l)) *
          chartBase₀Incl Ω n i (IsLocalization.Away.invSelf (chartU₀ Ω n i)) := by
      rw [chartρHom, eval₂Hom_X', map_mul, chartBase₀Incl_algebraMap, chartBaseIncl_mk,
        chartShear, chartMidLift_coord]
    have h2 : resZero Ω n i (chartZero Ω n
        (MvPolynomial.map (algebraMap Ω (ParamRing Ω n)) (X l))) =
        resZero Ω n i (chartZero Ω n (X l)) :=
      congrArg (fun p => resZero Ω n i (chartZero Ω n p)) (map_X _ l)
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [← resZero_mul_resMid, mul_assoc, resMid_chartCoord_z0_mul, mul_one]

/-- **`pr_x` factors through `Tᵢ°` on `D₊(zᵢz₀)`**: there `x_l = u_l / u₀`. -/
theorem chartσ_comp_chartρ : chartσ Ω n i ≫ chartρ Ω n i =
    pullback.fst (familyK Ω n) (dMid Ω n i) ≫ familyPrx Ω n := by
  rw [← cancel_epi (chartZeroMidIso Ω n i).hom, chartσ, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, chartZeroMidIso_hom_fst, chartρ, familyPrx, ← Spec.map_comp,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    chartBase₀Incl_comp_chartρHom]

end FamilyChart

end ZhangWeilII
