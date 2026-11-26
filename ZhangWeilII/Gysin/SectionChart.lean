module

public import ZhangWeilII.Geometry.AffineSpace
public import ZhangWeilII.Geometry.Hyperplane
public import ZhangWeilII.Gysin.Chart

/-!
# The chart of the hyperplane section `Y ⊂ 𝔸ⁿ_{k'}`

In D. Zhang, *On an elementary proof of Weil II* (Construction 2.5), `Y = {P = 0} ⊂ 𝔸ⁿ_{k'}` is a
smooth hypersurface, and relative purity is applied to the closed embedding `i : Y → 𝔸ⁿ_{k'}`. The
proofs of purity use the pair `(𝔸ⁿ_{k'}, Y)` through a *chart*: a smooth morphism to the affine
line whose fibre over the origin is `Y` (`ZhangWeilII.HasSmoothLocalEquations`). This file
constructs the chart: the polynomial `P` itself, seen as a morphism `P : 𝔸ⁿ_{k'} ⟶ 𝔸¹_{k'}`.

* Its fibre over the origin is `Y`, because `k'[x]/(P) = k'[x] ⊗_{k'[t]} k'[t]/(t)`
  (`isPushout_aeval_constantCoeff`, `isPullback_specMap_mk_polynomialMap`,
  `isPullback_hypersurfaceLift_sectionChartMap`).
* It is smooth on the open set `V = ⋃ⱼ D(∂ⱼP)` where some partial derivative of `P` is
  invertible: on `D(∂ⱼP)` the ring map `k'[t] → k'[x][1/∂ⱼP]`, `t ↦ P`, is standard smooth, being
  presented by the variables `x₁, …, xₙ, y` and the relations `P(x) - t`, `y · ∂ⱼP - 1`, with
  Jacobian `∂ⱼP · ∂ⱼP` (`isStandardSmoothOfRelativeDimension_aeval_away`,
  `smooth_jacobianOpen_ι_comp_polynomialMap`, `smooth_sectionChartOpen_ι_comp_sectionChartMap`).
* `V` contains `Y` when `P` and its partial derivatives generate the unit ideal
  (`range_hypersurfaceLift_subset_sectionChartOpen`).

## Main definitions

* `ZhangWeilII.graphEquiv P hP`: the graph presentation `k[t][x]/(P(x) - t) ≃ k[x]`.
* `ZhangWeilII.polynomialMap k P`: the morphism `P : Spec k[x₁, …, xₙ] ⟶ 𝔸¹_k`.
* `ZhangWeilII.jacobianOpen k P`: the open set `⋃ⱼ D(∂ⱼP)` of `Spec k[x₁, …, xₙ]`.
* `ZhangWeilII.affineSpaceExtIso k k' n`: the isomorphism `Spec k'[x₁, …, xₙ] ≅ 𝔸ⁿ_k ×_k k'`.
* `ZhangWeilII.sectionChartMap k k' n P`, `ZhangWeilII.sectionChartOpen k k' n P`: the morphism
  `P : 𝔸ⁿ_{k'} ⟶ 𝔸¹_{k'}` and the open set `V` on the model `𝔸ⁿ_k ×_k k'` of `𝔸ⁿ_{k'}`.

## Main results

* `ZhangWeilII.exists_global_smooth_chart_of_isPullback`: a global equation, smooth on an open
  neighbourhood of its zero locus, gives a global chart.
* `ZhangWeilII.exists_global_smooth_chart_hypersurfaceι`: a single chart `(V, φ)` with `Y ⊆ V`,
  `φ : V ⟶ 𝔸¹_{k'}` smooth and `Y = φ⁻¹(0)`.
* `ZhangWeilII.hasSmoothLocalEquations_hypersurfaceι`: the inclusion `Y ↪ 𝔸ⁿ_{k'}` of a smooth
  hypersurface has smooth local equations.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.Frobenius Stacks.EtaleCohomology.Purity

universe u

namespace ZhangWeilII

/-! ### A hypersurface with an invertible partial derivative is standard smooth -/

/-- **Standard smoothness of a localized hypersurface.** Let `Q ∈ R[x₁, …, xₙ]`, let `S` be an
`R`-algebra isomorphic to `R[x₁, …, xₙ]/(Q)`, and let `T` be the localization of `S` at the
element `g` corresponding to the class of the partial derivative `∂ⱼQ`. Then `T` is standard
smooth of relative dimension `n - 1` over `R`: it is presented by the `n + 1` variables
`x₁, …, xₙ, y` and the two relations `Q`, `y · ∂ⱼQ - 1`, with invertible Jacobian `∂ⱼQ · ∂ⱼQ`. -/
theorem isStandardSmoothOfRelativeDimension_of_quotientEquiv_away {R S T : Type*} [CommRing R]
    [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    {n : ℕ} (Q : MvPolynomial (Fin n) R)
    (e : (MvPolynomial (Fin n) R ⧸ Ideal.span {Q}) ≃ₐ[R] S) (j : Fin n) (g : S)
    (hg : e (Ideal.Quotient.mk _ (MvPolynomial.pderiv j Q)) = g) [IsLocalization.Away g T] :
    Algebra.IsStandardSmoothOfRelativeDimension (n - 1) R T := by
  classical
  let pres : Algebra.PreSubmersivePresentation R S (Fin n) (Fin 1) :=
    (Algebra.PreSubmersivePresentation.naive (v := fun _ : Fin 1 => Q) (fun _ => j)
      (Function.injective_of_subsingleton _)).ofAlgEquiv
      ((Ideal.quotientEquivAlgOfEq R (by rw [Set.range_const])).trans e)
  have hj : pres.jacobian = g := by
    dsimp only [pres]
    rw [Algebra.PreSubmersivePresentation.jacobian_ofAlgEquiv,
      Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique,
      Algebra.PreSubmersivePresentation.jacobiMatrix_naive, ← hg]
    rfl
  let sub : Algebra.SubmersivePresentation R T (Unit ⊕ Fin n) (Unit ⊕ Fin 1) :=
    { (Algebra.PreSubmersivePresentation.localizationAway T g).comp pres with
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.PreSubmersivePresentation.localizationAway_jacobian, hj, Algebra.smul_def]
        exact (IsLocalization.Away.algebraMap_isUnit g).mul
          (IsLocalization.Away.algebraMap_isUnit g) }
  refine sub.isStandardSmoothOfRelativeDimension ?_
  simp only [Algebra.Presentation.dimension, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_fin]
  omega

/-! ### The graph presentation of `k[t] → k[x₁, …, xₙ]`, `t ↦ P`

Let `k[x] = k[x₁, …, xₙ]` be a `k[t]`-algebra through a `k`-algebra map `t ↦ P`. Then
`k[x] = k[t][x]/(P(x) - t)`: this is the presentation of `𝔸ⁿ` over `𝔸¹` as the graph of `P`. -/

section Graph

open MvPolynomial

variable {k : Type*} [CommRing k] {n : ℕ} {τ : Type*}
  [Algebra (MvPolynomial τ k) (MvPolynomial (Fin n) k)]
  [IsScalarTower k (MvPolynomial τ k) (MvPolynomial (Fin n) k)]

/-- A `k`-algebra map `k[t] → k[x₁, …, xₙ]` is the identity on the constants. -/
theorem algebraMap_mvPolynomial_C (c : k) :
    algebraMap (MvPolynomial τ k) (MvPolynomial (Fin n) k) (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, MvPolynomial.algebraMap_eq]

/-- The `k[t]`-algebra map `k[t][x] → k[x]`, `xᵢ ↦ xᵢ`, is a retraction of the inclusion
`k[x] → k[t][x]`. -/
theorem aeval_X_map_C (p : MvPolynomial (Fin n) k) :
    aeval (R := MvPolynomial τ k) (X : Fin n → MvPolynomial (Fin n) k) (map C p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [map_C, algHom_C, algebraMap_mvPolynomial_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, map_X, hp, aeval_X]

/-- The equation `P(x) - t ∈ k[t][x₁, …, xₙ]` of the graph of `P`; here `t` is the variable of
the polynomial ring `k[t]`, indexed by a one-element type `τ`. -/
def graphEquation (P : MvPolynomial (Fin n) k) (τ : Type*) [Unique τ] :
    MvPolynomial (Fin n) (MvPolynomial τ k) :=
  map C P - C (X default)

variable [Unique τ] (P : MvPolynomial (Fin n) k)

/-- The equation `P(x) - t` of the graph vanishes in `k[x]`, where `t` acts as `P`. -/
theorem aeval_X_graphEquation
    (hP : algebraMap (MvPolynomial τ k) (MvPolynomial (Fin n) k) (X default) = P) :
    aeval (R := MvPolynomial τ k) (X : Fin n → MvPolynomial (Fin n) k) (graphEquation P τ) = 0 := by
  rw [graphEquation, map_sub, aeval_X_map_C, aeval_C, hP, sub_self]

/-- Modulo the equation `P(x) - t` of the graph, every element `f` of `k[t][x]` is congruent to
its image in `k[x]` (where `t` acts as `P`), seen in `k[t][x]`. -/
theorem mk_map_C_aeval_X
    (hP : algebraMap (MvPolynomial τ k) (MvPolynomial (Fin n) k) (X default) = P)
    (f : MvPolynomial (Fin n) (MvPolynomial τ k)) :
    Ideal.Quotient.mk (Ideal.span {graphEquation P τ}) (map C
      (aeval (R := MvPolynomial τ k) (X : Fin n → MvPolynomial (Fin n) k) f)) =
      Ideal.Quotient.mk (Ideal.span {graphEquation P τ}) f := by
  have key : (Ideal.Quotient.mk (Ideal.span {graphEquation P τ})).comp
      ((map C).comp
        (aeval (R := MvPolynomial τ k) (X : Fin n → MvPolynomial (Fin n) k)).toRingHom) =
      Ideal.Quotient.mk (Ideal.span {graphEquation P τ}) := by
    refine MvPolynomial.ringHom_ext' (MvPolynomial.ringHom_ext (fun c => ?_) fun t => ?_)
      fun i => ?_
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        algHom_C, algebraMap_mvPolynomial_C, map_C]
    · rw [Subsingleton.elim t default]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, hP]
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span rfl
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        aeval_X, map_X]
  exact congrArg (fun φ => φ f) key

/-- The kernel of the `k[t]`-algebra map `k[t][x] → k[x]`, `xᵢ ↦ xᵢ`, where `t` acts on `k[x]` as
`P`, is generated by the equation `P(x) - t` of the graph. -/
theorem ker_aeval_X_eq_span_graphEquation
    (hP : algebraMap (MvPolynomial τ k) (MvPolynomial (Fin n) k) (X default) = P) :
    RingHom.ker (aeval (R := MvPolynomial τ k) (X : Fin n → MvPolynomial (Fin n) k)) =
      Ideal.span {graphEquation P τ} := by
  refine le_antisymm (fun f hf => ?_) ?_
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← mk_map_C_aeval_X P hP f, RingHom.mem_ker.1 hf,
      map_zero, map_zero]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact aeval_X_graphEquation P hP

/-- **The graph presentation.** If `t` acts on `k[x] = k[x₁, …, xₙ]` as the polynomial `P`, then
`k[t][x]/(P(x) - t) ≃ k[x]` as `k[t]`-algebras, by `xᵢ ↦ xᵢ`. -/
def graphEquiv (hP : algebraMap (MvPolynomial τ k) (MvPolynomial (Fin n) k) (X default) = P) :
    (MvPolynomial (Fin n) (MvPolynomial τ k) ⧸ Ideal.span {graphEquation P τ}) ≃ₐ[MvPolynomial τ k]
      MvPolynomial (Fin n) k :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ (Ideal.span {graphEquation P τ})
      (aeval (R := MvPolynomial τ k) (X : Fin n → MvPolynomial (Fin n) k))
      fun f hf => by
        rw [← ker_aeval_X_eq_span_graphEquation P hP] at hf
        exact hf)
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.Quotient.eq_zero_iff_mem, ← ker_aeval_X_eq_span_graphEquation P hP]
      exact hx,
     fun p => ⟨Ideal.Quotient.mk _ (map C p), aeval_X_map_C p⟩⟩

/-- The graph presentation `k[t][x]/(P(x) - t) ≃ k[x]` sends the class of `f` to its image under
`xᵢ ↦ xᵢ`, `t ↦ P`. -/
theorem graphEquiv_mk
    (hP : algebraMap (MvPolynomial τ k) (MvPolynomial (Fin n) k) (X default) = P)
    (f : MvPolynomial (Fin n) (MvPolynomial τ k)) :
    graphEquiv P hP (Ideal.Quotient.mk _ f) = aeval X f :=
  rfl

/-- The graph presentation `k[t][x]/(P(x) - t) ≃ k[x]` sends the class of the partial derivative
`∂ⱼ(P(x) - t)` to `∂ⱼP`. -/
theorem graphEquiv_mk_pderiv
    (hP : algebraMap (MvPolynomial τ k) (MvPolynomial (Fin n) k) (X default) = P) (j : Fin n) :
    graphEquiv P hP (Ideal.Quotient.mk _ (pderiv j (graphEquation P τ))) = pderiv j P := by
  rw [graphEquiv_mk, graphEquation, map_sub, pderiv_C, sub_zero, pderiv_map, aeval_X_map_C]

end Graph

/-! ### The ring map `k[t] → k[x₁, …, xₙ]`, `t ↦ P` -/

section PolynomialRingHom

variable {k : Type*} [CommRing k] {n : ℕ} (P : MvPolynomial (Fin n) k) (τ : Type*) [Unique τ]

/-- **The polynomial `P`, as a map `k[t] → k[x₁, …, xₙ][1/∂ⱼP]`, `t ↦ P`, is standard smooth of
relative dimension `n - 1`.** Indeed `k[x] = k[t][x]/(P(x) - t)` (`graphEquiv`), and the partial
derivative `∂ⱼ(P(x) - t) = ∂ⱼP` becomes invertible. -/
theorem isStandardSmoothOfRelativeDimension_aeval_away (j : Fin n) :
    ((algebraMap (MvPolynomial (Fin n) k) (Localization.Away (MvPolynomial.pderiv j P))).comp
      (MvPolynomial.aeval (R := k) fun _ : τ => P).toRingHom).IsStandardSmoothOfRelativeDimension
        (n - 1) := by
  let : Algebra (MvPolynomial τ k) (MvPolynomial (Fin n) k) :=
    (MvPolynomial.aeval (R := k) fun _ : τ => P).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial τ k) (MvPolynomial (Fin n) k) :=
    IsScalarTower.of_algebraMap_eq'
      (MvPolynomial.aeval (R := k) fun _ : τ => P).comp_algebraMap.symm
  have hP : algebraMap (MvPolynomial τ k) (MvPolynomial (Fin n) k) (MvPolynomial.X default) = P :=
    MvPolynomial.aeval_X _ _
  have h := isStandardSmoothOfRelativeDimension_of_quotientEquiv_away
    (T := Localization.Away (MvPolynomial.pderiv j P)) (graphEquation P τ)
    (graphEquiv P hP) j _ (graphEquiv_mk_pderiv P hP j)
  rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap,
    IsScalarTower.algebraMap_eq (MvPolynomial τ k) (MvPolynomial (Fin n) k)] at h
  exact h

/-- The polynomial `P`, as a map `k[t] → k[x₁, …, xₙ][1/∂ⱼP]`, `t ↦ P`, is smooth. -/
theorem smooth_aeval_away (j : Fin n) :
    ((algebraMap (MvPolynomial (Fin n) k) (Localization.Away (MvPolynomial.pderiv j P))).comp
      (MvPolynomial.aeval (R := k) fun _ : τ => P).toRingHom).Smooth :=
  ((isStandardSmoothOfRelativeDimension_aeval_away P τ j).isStandardSmooth _).smooth

end PolynomialRingHom

/-! ### The hypersurface `{P = 0}` is the fibre of `P` over the origin: rings -/

section Pushout

variable {k : Type u} [CommRing k] {n : ℕ} (P : MvPolynomial (Fin n) k) (τ : Type u)

/-- The square of ring maps `k[t] → k[x]` (`t ↦ P`), `k[t] → k` (`t ↦ 0`), `k[x] → k[x]/(P)`,
`k → k[x]/(P)` commutes. -/
theorem mk_comp_aeval_eq_algebraMap_comp_constantCoeff :
    (Ideal.Quotient.mk (Ideal.span {P})).comp
        (MvPolynomial.aeval (R := k) fun _ : τ => P).toRingHom =
      (algebraMap k (MvPolynomial (Fin n) k ⧸ Ideal.span {P})).comp
        (MvPolynomial.constantCoeff : MvPolynomial τ k →+* k) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun t => ?_
  · rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.constantCoeff_C,
      ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
    exact congrArg _ (MvPolynomial.algHom_C _ c)
  · rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.constantCoeff_X, map_zero]
    exact (congrArg _ (MvPolynomial.aeval_X _ t)).trans
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self P))

variable [Unique τ]

/-- **`k[x]/(P) = k[x] ⊗_{k[t]} k`**, where `t` acts on `k[x] = k[x₁, …, xₙ]` as `P` and on `k`
as `0`: the square of ring maps `k[t] → k[x]`, `k[t] → k`, `k[x] → k[x]/(P)`, `k → k[x]/(P)` is a
pushout of commutative rings. -/
theorem isPushout_aeval_constantCoeff :
    IsPushout (CommRingCat.ofHom (MvPolynomial.aeval (R := k) fun _ : τ => P).toRingHom)
      (CommRingCat.ofHom (MvPolynomial.constantCoeff : MvPolynomial τ k →+* k))
      (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {P})))
      (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k ⧸ Ideal.span {P}))) := by
  have hw : CommRingCat.ofHom (MvPolynomial.aeval (R := k) fun _ : τ => P).toRingHom ≫
      CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {P})) =
      CommRingCat.ofHom (MvPolynomial.constantCoeff : MvPolynomial τ k →+* k) ≫
        CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k ⧸ Ideal.span {P})) :=
    CommRingCat.hom_ext (mk_comp_aeval_eq_algebraMap_comp_constantCoeff P τ)
  -- a cocone `(a : k[x] → S, b : k → S)` satisfies `a (r(P)) = b (r(0))` for `r ∈ k[t]`
  have hs (s : PushoutCocone
      (CommRingCat.ofHom (MvPolynomial.aeval (R := k) fun _ : τ => P).toRingHom)
      (CommRingCat.ofHom (MvPolynomial.constantCoeff : MvPolynomial τ k →+* k)))
      (r : MvPolynomial τ k) :
      s.inl.hom (MvPolynomial.aeval (R := k) (fun _ : τ => P) r) =
        s.inr.hom (MvPolynomial.constantCoeff r) :=
    congrArg (fun φ => φ.hom r) s.condition
  have hP0 (s : PushoutCocone
      (CommRingCat.ofHom (MvPolynomial.aeval (R := k) fun _ : τ => P).toRingHom)
      (CommRingCat.ofHom (MvPolynomial.constantCoeff : MvPolynomial τ k →+* k))) :
      s.inl.hom P = 0 := by
    have h := hs s (MvPolynomial.X default)
    rw [MvPolynomial.aeval_X, MvPolynomial.constantCoeff_X, map_zero] at h
    exact h
  have hC (s : PushoutCocone
      (CommRingCat.ofHom (MvPolynomial.aeval (R := k) fun _ : τ => P).toRingHom)
      (CommRingCat.ofHom (MvPolynomial.constantCoeff : MvPolynomial τ k →+* k))) (c : k) :
      s.inl.hom (MvPolynomial.C c) = s.inr.hom c := by
    have h := hs s (MvPolynomial.C c)
    rw [MvPolynomial.aeval_C, MvPolynomial.constantCoeff_C, MvPolynomial.algebraMap_eq] at h
    exact h
  have hle (s : PushoutCocone
      (CommRingCat.ofHom (MvPolynomial.aeval (R := k) fun _ : τ => P).toRingHom)
      (CommRingCat.ofHom (MvPolynomial.constantCoeff : MvPolynomial τ k →+* k))) :
      ∀ a ∈ Ideal.span {P}, s.inl.hom a = 0 := fun a ha =>
    (Ideal.span_singleton_le_iff_mem (I := RingHom.ker s.inl.hom)).2 (hP0 s) ha
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk hw
    (fun s => CommRingCat.ofHom (Ideal.Quotient.lift (Ideal.span {P}) s.inl.hom (hle s)))
    (fun s => ?_) (fun s => ?_) (fun s m h₁ h₂ => ?_)⟩⟩
  · refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    exact Ideal.Quotient.lift_mk (Ideal.span {P}) s.inl.hom (hle s)
  · refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    exact (Ideal.Quotient.lift_mk (Ideal.span {P}) s.inl.hom (hle s)).trans (hC s c)
  · refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun a => ?_))
    have h := congrArg (fun φ => φ.hom a) h₁
    exact h.trans (Ideal.Quotient.lift_mk (Ideal.span {P}) s.inl.hom (hle s)).symm

end Pushout

/-! ### The morphism `P : 𝔸ⁿ_k ⟶ 𝔸¹_k` -/

section PolynomialMap

variable (k : Type u) [Field k] {n : ℕ} (P : MvPolynomial (Fin n) k)

/-- The morphism `P : Spec k[x₁, …, xₙ] ⟶ 𝔸¹_k` defined by a polynomial `P`: on coordinate rings
it is `k[t] → k[x₁, …, xₙ]`, `t ↦ P`. Here `𝔸¹_k` is the model
`𝔸(ULift (Fin 1); Spec k)` of the affine line used by the Stacks Project library. -/
def polynomialMap :
    Spec (.of (MvPolynomial (Fin n) k)) ⟶ 𝔸(ULift.{u} (Fin (0 + 1)); Spec (.of k)) :=
  Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval (R := k) fun _ : ULift.{u} (Fin 1) => P).toRingHom) ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).inv

/-- **The hypersurface `{P = 0}` is the fibre over the origin of `P : Spec k[x₁, …, xₙ] ⟶ 𝔸¹_k`**:
a pullback square of affine schemes. -/
theorem isPullback_specMap_mk_polynomialMap :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {P}))))
      (hypersurfaceMap k n P) (polynomialMap k P) (origin k) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (isPushout_aeval_constantCoeff P (ULift.{u} (Fin 1)))).of_iso (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).symm
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by rw [Iso.refl_hom, Category.id_comp]; rfl) (by rw [Iso.refl_hom, Category.id_comp]; rfl)

end PolynomialMap

/-! ### Smoothness of `P` where a partial derivative is invertible -/

section SmoothLocus

/-- A morphism `Spec A ⟶ Spec R` is smooth on the principal open `D(g)` as soon as the ring map
`R → A[1/g]` is smooth. -/
theorem smooth_basicOpen_ι_comp_specMap {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (g : A) (h : ((algebraMap A (Localization.Away g)).comp f).Smooth) :
    Smooth (Scheme.Opens.ι (X := Spec (.of A)) (PrimeSpectrum.basicOpen g) ≫
      Spec.map (CommRingCat.ofHom f)) := by
  have hι := basicOpenIsoSpecAway_hom_SpecMap (R := .of A) g
  rw [← hι, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have : Smooth (Spec.map (CommRingCat.ofHom ((algebraMap A (Localization.Away g)).comp f))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).2 h
  infer_instance

/-- A morphism which is smooth on each member of a family of open sets is smooth on their
union. -/
theorem smooth_iSup_ι_comp {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*} (V : ι → X.Opens)
    (h : ∀ j, Smooth ((V j).ι ≫ f)) : Smooth ((⨆ j, V j).ι ≫ f) := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth) (Q := RingHom.Smooth)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth)
    (fun j => (⨆ j, V j).ι ⁻¹ᵁ V j) ?_ fun j => ?_
  · rw [← Scheme.Hom.preimage_iSup, Scheme.Opens.ι_preimage_self]
  · rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
    have := h j
    infer_instance

variable (k : Type u) [Field k] {n : ℕ} (P : MvPolynomial (Fin n) k)

/-- The open set `⋃ⱼ D(∂ⱼP)` of `Spec k[x₁, …, xₙ]` where some partial derivative of `P` is
invertible. -/
def jacobianOpen : (Spec (.of (MvPolynomial (Fin n) k))).Opens :=
  ⨆ j : Fin n, (PrimeSpectrum.basicOpen (MvPolynomial.pderiv j P) :
    (Spec (.of (MvPolynomial (Fin n) k))).Opens)

/-- **The morphism `P : Spec k[x₁, …, xₙ] ⟶ 𝔸¹_k` is smooth on the open set `⋃ⱼ D(∂ⱼP)`.** -/
theorem smooth_jacobianOpen_ι_comp_polynomialMap :
    Smooth ((jacobianOpen k P).ι ≫ polynomialMap k P) := by
  refine smooth_iSup_ι_comp (polynomialMap k P) _ fun j => ?_
  rw [polynomialMap, ← Category.assoc]
  have := smooth_basicOpen_ι_comp_specMap
    (MvPolynomial.aeval (R := k) fun _ : ULift.{u} (Fin 1) => P).toRingHom
    (MvPolynomial.pderiv j P) (smooth_aeval_away P _ j)
  infer_instance

/-- **A smooth hypersurface `{P = 0}` is contained in the open set `⋃ⱼ D(∂ⱼP)`**: a prime of
`k[x₁, …, xₙ]` containing `P` and all its partial derivatives would contain the unit ideal. -/
theorem range_specMap_mk_subset_jacobianOpen (hP : IsSmoothHypersurface P) :
    Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {P})))).base ⊆
      (jacobianOpen k P : Set (Spec (.of (MvPolynomial (Fin n) k)))) := by
  rintro _ ⟨y, rfl⟩
  set x : PrimeSpectrum (MvPolynomial (Fin n) k) :=
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {P})))).base y
  by_contra hy
  have hd (j : Fin n) : MvPolynomial.pderiv j P ∈ x.asIdeal := by
    by_contra hj
    exact hy (TopologicalSpace.Opens.mem_iSup.2 ⟨j, hj⟩)
  have h0 : P ∈ x.asIdeal := by
    change Ideal.Quotient.mk (Ideal.span {P}) P ∈ y.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self P)]
    exact zero_mem _
  refine x.isPrime.ne_top (top_le_iff.1 ?_)
  rw [← hP]
  refine Ideal.span_le.2 ?_
  rintro _ (rfl | ⟨j, rfl⟩)
  · exact h0
  · exact hd j

end SmoothLocus

/-! ### The affine space over the extension field -/

section Ext

variable (k : Type u) [Field k] (k' : Type u) [Field k'] [Algebra k k'] (n : ℕ)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- **`𝔸ⁿ_{k'} = 𝔸ⁿ_k ×_k k'`**: the square `Spec k'[x] ⟶ Spec k[x]`, `Spec k'[x] ⟶ Spec k'` over
`Spec k` is a pullback square, because `k'[x₁, …, xₙ] = k[x₁, …, xₙ] ⊗_k k'`. -/
theorem isPullback_affineSpaceMap_specAlgebraMap :
    IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) (algebraMap k k'))))
      (affineSpaceMap k' n) (affineSpaceMap k n) (specAlgebraMap k k') :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout k (MvPolynomial (Fin n) k) k' (MvPolynomial (Fin n) k'))

/-- The identification `Spec k'[x₁, …, xₙ] ≅ 𝔸ⁿ_k ×_k k'` of the affine space over `k'` with the
base change of the affine space over `k`. -/
def affineSpaceExtIso :
    Spec (.of (MvPolynomial (Fin n) k')) ≅ pullback (affineSpaceMap k n) (specAlgebraMap k k') :=
  (isPullback_affineSpaceMap_specAlgebraMap k k' n).isoPullback

/-- The identification `Spec k'[x] ≅ 𝔸ⁿ_k ×_k k'` followed by the projection to `𝔸ⁿ_k`. -/
@[reassoc (attr := simp)]
theorem affineSpaceExtIso_hom_fst :
    (affineSpaceExtIso k k' n).hom ≫ pullback.fst (affineSpaceMap k n) (specAlgebraMap k k') =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) (algebraMap k k'))) :=
  (isPullback_affineSpaceMap_specAlgebraMap k k' n).isoPullback_hom_fst

/-- The identification `Spec k'[x] ≅ 𝔸ⁿ_k ×_k k'` is a morphism over `Spec k'`. -/
@[reassoc (attr := simp)]
theorem affineSpaceExtIso_hom_snd :
    (affineSpaceExtIso k k' n).hom ≫ affineSpaceExtMap k k' n = affineSpaceMap k' n :=
  (isPullback_affineSpaceMap_specAlgebraMap k k' n).isoPullback_hom_snd

end Ext

/-! ### The chart on `𝔸ⁿ_{k'} = 𝔸ⁿ_k ×_k k'` -/

section Chart

variable (k : Type u) [Field k] (k' : Type u) [Field k'] [Algebra k k'] (n : ℕ)
  (P : MvPolynomial (Fin n) k')

/-- Under the identification `Spec k'[x] ≅ 𝔸ⁿ_k ×_k k'`, the morphism `Y ⟶ 𝔸ⁿ_k ×_k k'`
underlying the inclusion of the hypersurface `Y = {P = 0}` is `Spec` of the quotient map
`k'[x] → k'[x]/(P)`. -/
theorem specMap_mk_comp_affineSpaceExtIso_hom :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {P}))) ≫
        (affineSpaceExtIso k k' n).hom =
      pullback.lift (hypersurfaceToAffineSpace k k' n P) (hypersurfaceMap k' n P)
        (hypersurfaceToAffineSpace_comp k k' n P) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, affineSpaceExtIso_hom_fst, pullback.lift_fst, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    rfl
  · rw [Category.assoc, pullback.lift_snd, affineSpaceExtIso_hom_snd, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]

/-- The morphism `P : 𝔸ⁿ_{k'} ⟶ 𝔸¹_{k'}` defined by a polynomial `P` over `k'`, on the model
`𝔸ⁿ_k ×_k k'` of the affine space over `k'`. -/
def sectionChartMap :
    pullback (affineSpaceMap k n) (specAlgebraMap k k') ⟶
      𝔸(ULift.{u} (Fin (0 + 1)); Spec (.of k')) :=
  (affineSpaceExtIso k k' n).inv ≫ polynomialMap k' P

/-- The open set of `𝔸ⁿ_{k'} = 𝔸ⁿ_k ×_k k'` where some partial derivative of `P` is
invertible. -/
def sectionChartOpen : (pullback (affineSpaceMap k n) (specAlgebraMap k k')).Opens :=
  (affineSpaceExtIso k k' n).inv ⁻¹ᵁ jacobianOpen k' P

/-- **The hypersurface `Y = {P = 0}` is the fibre over the origin of `P : 𝔸ⁿ_{k'} ⟶ 𝔸¹_{k'}`.** -/
theorem isPullback_hypersurfaceLift_sectionChartMap :
    IsPullback (pullback.lift (hypersurfaceToAffineSpace k k' n P) (hypersurfaceMap k' n P)
        (hypersurfaceToAffineSpace_comp k k' n P))
      (hypersurfaceMap k' n P) (sectionChartMap k k' n P) (origin k') := by
  rw [← specMap_mk_comp_affineSpaceExtIso_hom]
  exact (isPullback_specMap_mk_polynomialMap k' P).of_iso (Iso.refl _)
    (affineSpaceExtIso k k' n) (Iso.refl _) (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.comp_id, sectionChartMap, Iso.hom_inv_id_assoc])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])

/-- **The morphism `P : 𝔸ⁿ_{k'} ⟶ 𝔸¹_{k'}` is smooth on the open set where some partial derivative
of `P` is invertible.** -/
theorem smooth_sectionChartOpen_ι_comp_sectionChartMap :
    Smooth ((sectionChartOpen k k' n P).ι ≫ sectionChartMap k k' n P) := by
  change Smooth (((affineSpaceExtIso k k' n).inv ⁻¹ᵁ jacobianOpen k' P).ι ≫
    (affineSpaceExtIso k k' n).inv ≫ polynomialMap k' P)
  rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
  have := smooth_jacobianOpen_ι_comp_polynomialMap k' P
  infer_instance

/-- **A smooth hypersurface `Y = {P = 0} ⊂ 𝔸ⁿ_{k'}` is contained in the open set where some
partial derivative of `P` is invertible.** -/
theorem range_hypersurfaceLift_subset_sectionChartOpen (hP : IsSmoothHypersurface P) :
    Set.range (pullback.lift (hypersurfaceToAffineSpace k k' n P) (hypersurfaceMap k' n P)
        (hypersurfaceToAffineSpace_comp k k' n P)).base ⊆
      (sectionChartOpen k k' n P : Set ↥(pullback (affineSpaceMap k n) (specAlgebraMap k k'))) := by
  rw [← specMap_mk_comp_affineSpaceExtIso_hom]
  rintro _ ⟨y, rfl⟩
  have hy := range_specMap_mk_subset_jacobianOpen k' P hP ⟨y, rfl⟩
  change (affineSpaceExtIso k k' n).inv.base ((Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk (Ideal.span {P}))) ≫ (affineSpaceExtIso k k' n).hom).base y) ∈
      jacobianOpen k' P
  rw [← Scheme.Hom.comp_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact hy

end Chart

/-! ### Global charts -/

section GlobalChart

variable (k : Type u) [Field k] {U Z : Scheme.{u}} {i : Z ⟶ U}

/-- **A global equation gives a global chart.** Let `Φ : U ⟶ 𝔸¹_k` be a morphism whose fibre over
the origin is `i : Z ⟶ U`, and let `V` be an open set of `U` containing the image of `Z` on which
`Φ` is smooth. Then `(V, Φ|_V)` is a chart: `Φ|_V : V ⟶ 𝔸¹_k` is smooth and its fibre over the
origin is `Z = Z ∩ V`. -/
theorem exists_global_smooth_chart_of_isPullback {ψ : Z ⟶ Spec (.of k)}
    {Φ : U ⟶ 𝔸(ULift.{u} (Fin (0 + 1)); Spec (.of k))} (hpb : IsPullback i ψ Φ (origin k))
    (V : U.Opens) (hV : Set.range i.base ⊆ V) (hΦ : Smooth (V.ι ≫ Φ)) :
    ∃ (V : U.Opens) (φ : V.toScheme ⟶ 𝔸(ULift.{u} (Fin (0 + 1)); Spec (.of k)))
      (ψ : (i ⁻¹ᵁ V).toScheme ⟶ Spec (.of k)),
      Set.range i.base ⊆ V ∧ Smooth φ ∧ IsPullback (i ∣_ V) ψ φ (origin k) :=
  ⟨V, V.ι ≫ Φ, (i ⁻¹ᵁ V).ι ≫ ψ, hV, hΦ, (isPullback_morphismRestrict i V).paste_vert hpb⟩

/-- A morphism with a global chart (a single open neighbourhood `V` of the image, with a smooth
`φ : V ⟶ 𝔸¹_k` whose fibre over the origin is the source) has smooth local equations. -/
theorem HasSmoothLocalEquations.of_global_chart
    (h : ∃ (V : U.Opens) (φ : V.toScheme ⟶ 𝔸(ULift.{u} (Fin (0 + 1)); Spec (.of k)))
      (ψ : (i ⁻¹ᵁ V).toScheme ⟶ Spec (.of k)),
      Set.range i.base ⊆ V ∧ Smooth φ ∧ IsPullback (i ∣_ V) ψ φ (origin k)) :
    HasSmoothLocalEquations k i := by
  obtain ⟨V, φ, ψ, hV, hφ, hpb⟩ := h
  exact fun z => ⟨V, hV ⟨z, rfl⟩, φ, ψ, hφ, hpb⟩

end GlobalChart

/-! ### The chart of the hyperplane section -/

section Main

variable (B : BigEtaleSite.{u}) (k : Type u) [Field k] (k' : Type u) [Field k'] [Algebra k k']
  (n : ℕ) (P : MvPolynomial (Fin n) k')

/-- **The global chart of a smooth hypersurface**, for the morphism `Y ⟶ 𝔸ⁿ_k ×_k k'` underlying
the inclusion of `Y = {P = 0}`: the open set `V` where some partial derivative of `P` is
invertible contains `Y`, the morphism `P : V ⟶ 𝔸¹_{k'}` is smooth, and its fibre over the origin
is `Y`. -/
theorem exists_global_smooth_chart_hypersurfaceLift (hP : IsSmoothHypersurface P) :
    ∃ (V : (pullback (affineSpaceMap k n) (specAlgebraMap k k')).Opens)
      (φ : V.toScheme ⟶ 𝔸(ULift.{u} (Fin (0 + 1)); Spec (.of k')))
      (ψ : ((pullback.lift (hypersurfaceToAffineSpace k k' n P) (hypersurfaceMap k' n P)
        (hypersurfaceToAffineSpace_comp k k' n P)) ⁻¹ᵁ V).toScheme ⟶ Spec (.of k')),
      Set.range (pullback.lift (hypersurfaceToAffineSpace k k' n P) (hypersurfaceMap k' n P)
        (hypersurfaceToAffineSpace_comp k k' n P)).base ⊆ V ∧ Smooth φ ∧
        IsPullback ((pullback.lift (hypersurfaceToAffineSpace k k' n P) (hypersurfaceMap k' n P)
          (hypersurfaceToAffineSpace_comp k k' n P)) ∣_ V) ψ φ (origin k') :=
  exists_global_smooth_chart_of_isPullback k'
    (isPullback_hypersurfaceLift_sectionChartMap k k' n P) (sectionChartOpen k k' n P)
    (range_hypersurfaceLift_subset_sectionChartOpen k k' n P hP)
    (smooth_sectionChartOpen_ι_comp_sectionChartMap k k' n P)

variable [Countable k] [Countable k'] [Module.Finite k k']

/-- **The global chart of the hyperplane section** (Construction 2.5). Let `Y = {P = 0}` be a
smooth hypersurface of `𝔸ⁿ_{k'}` (`P` and its partial derivatives generate the unit ideal). There
are an open set `V` of `𝔸ⁿ_{k'}` containing `Y` and a smooth morphism `φ : V ⟶ 𝔸¹_{k'}` whose
fibre over the origin is `Y`: namely `φ = P`, on the open set where some partial derivative of
`P` is invertible. -/
theorem exists_global_smooth_chart_hypersurfaceι (hP : IsSmoothHypersurface P) :
    ∃ (V : (B.inclusion.obj (affineSpaceExt B k k' n)).Opens)
      (φ : V.toScheme ⟶ 𝔸(ULift.{u} (Fin (0 + 1)); Spec (.of k')))
      (ψ : ((B.inclusion.map (hypersurfaceι B k k' n P)) ⁻¹ᵁ V).toScheme ⟶ Spec (.of k')),
      Set.range (B.inclusion.map (hypersurfaceι B k k' n P)).base ⊆ V ∧ Smooth φ ∧
        IsPullback ((B.inclusion.map (hypersurfaceι B k k' n P)) ∣_ V) ψ φ (origin k') :=
  exists_global_smooth_chart_hypersurfaceLift k k' n P hP

/-- **The inclusion `Y ↪ 𝔸ⁿ_{k'}` of a smooth hypersurface has smooth local equations**
(Construction 2.5): this is the form of the smoothness of the pair `(𝔸ⁿ_{k'}, Y)` used by
cohomological purity. -/
theorem hasSmoothLocalEquations_hypersurfaceι (hP : IsSmoothHypersurface P) :
    HasSmoothLocalEquations k' (B.inclusion.map (hypersurfaceι B k k' n P)) :=
  HasSmoothLocalEquations.of_global_chart k'
    (exists_global_smooth_chart_hypersurfaceι B k k' n P hP)

end Main

end ZhangWeilII
