module

public import ZhangWeilII.Gysin.SectionChart
public import ZhangWeilII.Geometry.Hyperplane
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import StacksFrontier.AlgebraicGeometry.HomogeneousQuotient.Basic
public import StacksFrontier.RingTheory.HomogeneousLocalization.BaseAlgebra
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.HomogeneousRescale
public import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.PushforwardEmbedding

/-!
# The universal family of hyperplane sections: the projective quadric and its charts

In the proof of Deligne's weak Lefschetz theorem (Theorem 2.4 of D. Zhang, *On an elementary proof
of Weil II*) in the situation of Construction 2.5, the affine space `𝔸ⁿ` is embedded into
`𝔸ⁿ⁺¹` as the graph of `Q(x) = x₁x₂ + ⋯ + x_{n-1}xₙ`, and its closure in `ℙⁿ⁺¹` is the quadric
`z₀ z_{n+1} = Q(z₁, …, zₙ)`. This file constructs the constant family of these quadrics over the
space `S = Spec Ω[a₁, …, aₙ, c]` of normalized hyperplanes, together with the universal
hyperplane `h = z_{n+1} + a₁z₁ + ⋯ + aₙzₙ + c z₀`.

## Main definitions

* Toolkit for graded quotients of polynomial rings: `gr I`, `cls I p`, the fractions `frac hs x hx`
  in `Away (gr I) s`, the structure map `toBase I : Proj (gr I) ⟶ Spec R` (proper), the charts
  criterion `chart_criterion`, and the chart `chart₀` of the quadric `z₀ z_last = Q(z_mid)`.
* The product square `isPullback_mvPolynomial`, the intersection square
  `isPullback_awayι` of two charts of `Proj`, and the dimension bound
  `topologicalKrullDim_Spec_le` for a quotient of a polynomial ring over a field.
* The universal family: the parameter ring `ParamRing Ω n = Ω[a₁, …, aₙ, c]`, the quadratic form
  `quadForm Ω n`, the homogeneous coordinate ring `FamilyRing Ω n` with its grading
  `familyGrading Ω n`, the coordinates `zZero`, `zMid i`, `zLast`, the universal hyperplane
  `hyperplane Ω n`, the scheme `Xbar Ω n` with `pbar Ω n : Xbar Ω n ⟶ Spec A`, and the charts
  `ιZero Ω n` (`D₊(z₀)`), `Jbar Ω n` (`D₊(h)`), `dMid Ω n i` (`D₊(zᵢ)`).

## Main results

* `isProper_toBase`, `isProper_pbar`: `Proj (R[z]/I)` is proper over `Spec R`.
* `chart₀`: the chart `z₀ ≠ 0` of the quadric is the affine space, `x_l = z_l / z₀`.
* `cover_Xbar`: the charts `D₊(z₀)`, `D₊(h)` and `D₊(zᵢ)`, `1 ≤ i ≤ n`, cover `𝒳̄`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization MvPolynomial
open Stacks.RingTheory.HomogeneousQuotient Stacks.EtaleCohomology

universe u

namespace ZhangWeilII

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Graded quotients of polynomial rings -/

section GradedQuotient

variable {R : Type u} [CommRing R] {σ : Type} (I : HomogeneousIdeal (homogeneousSubmodule σ R))

/-- The grading of the quotient `R[z_σ]/I` of a polynomial ring by a homogeneous ideal. -/
abbrev gr : ℕ → Submodule R (MvPolynomial σ R ⧸ I.toIdeal) :=
  quotientGrading (homogeneousSubmodule σ R) I

/-- The class of a polynomial in the quotient `R[z_σ]/I`. -/
abbrev cls (p : MvPolynomial σ R) : MvPolynomial σ R ⧸ I.toIdeal := Ideal.Quotient.mk I.toIdeal p

/-- The class of a homogeneous polynomial of degree `n` lies in the degree `n` part. -/
theorem cls_mem {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) : cls I p ∈ gr I n :=
  quotientGrading_mk_mem _ I ((mem_homogeneousSubmodule _ _).2 hp)

/-- The structure map `Proj (R[z_σ]/I) ⟶ Spec R`. -/
def toBase : AlgebraicGeometry.Proj (gr I) ⟶ Spec (.of R) :=
  Proj.toSpecZero (gr I) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (gr I 0)))

/-- The degree zero part of `R[z_σ]/I` is a quotient of `R`. -/
theorem algebraMap_gr_zero_surjective : Function.Surjective (algebraMap R (gr I 0)) := by
  intro x
  obtain ⟨p, hp, hpx⟩ := (mem_quotientGrading_iff _ _).mp x.2
  rw [mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
    totalDegree_eq_zero_iff_eq_C] at hp
  refine ⟨p.coeff 0, Subtype.ext ?_⟩
  rw [← hpx, SetLike.GradeZero.coe_algebraMap]
  conv_rhs => rw [hp]
  rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]

/-- The quotient `R[z_σ]/I` is of finite type over its degree zero part. -/
instance finiteType_gr_zero [Finite σ] :
    Algebra.FiniteType (gr I 0) (MvPolynomial σ R ⧸ I.toIdeal) := by
  rw [← RingHom.finiteType_algebraMap]
  refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap R (gr I 0)) ?_
  have h : (algebraMap (gr I 0) (MvPolynomial σ R ⧸ I.toIdeal)).comp (algebraMap R (gr I 0)) =
      algebraMap R (MvPolynomial σ R ⧸ I.toIdeal) := RingHom.ext fun a => rfl
  rw [h, RingHom.finiteType_algebraMap]
  infer_instance

/-- `Proj (R[z_σ]/I)` is proper over `Spec R`. -/
instance isProper_toBase [Finite σ] : IsProper (toBase I) := by
  have h₂ : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (gr I 0)))) :=
    IsClosedImmersion.spec_of_surjective _ (algebraMap_gr_zero_surjective I)
  unfold toBase
  infer_instance

end GradedQuotient

/-! ### Fractions of degree zero with a denominator of degree one -/

section Fractions

variable {R : Type u} [CommRing R] {σ : Type} {I : HomogeneousIdeal (homogeneousSubmodule σ R)}
  {s : MvPolynomial σ R ⧸ I.toIdeal} (hs : s ∈ gr I 1)

/-- The fraction `x / s` in the chart ring `Away (gr I) s`, for `x` and `s` of degree one. -/
def frac (x : MvPolynomial σ R ⧸ I.toIdeal) (hx : x ∈ gr I 1) : Away (gr I) s :=
  Away.mk (gr I) hs 1 x (by simpa using hx)

/-- The fraction `x / s` in the localization at `s`. -/
theorem val_frac (x : MvPolynomial σ R ⧸ I.toIdeal) (hx : x ∈ gr I 1) :
    (frac hs x hx).val = Localization.mk 1 ⟨s, Submonoid.mem_powers s⟩ *
      algebraMap _ (Localization.Away s) x := by
  rw [frac, Away.val_mk, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
  simp

/-- The fraction `s / s` is `1`. -/
theorem frac_self : frac hs s hs = 1 := by
  apply val_injective
  rw [frac, Away.val_mk, val_one]
  have h := Localization.mk_self (⟨s ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers s)
  simpa only [pow_one] using h

/-- Evaluating a homogeneous polynomial `p` of degree `n` at the fractions `z_j / s` gives the
fraction `p / s ^ n`. -/
theorem aeval_frac (p : MvPolynomial σ R) {n : ℕ} (hp : p.IsHomogeneous n) :
    aeval (fun j => frac hs (cls I (X j)) (cls_mem I (isHomogeneous_X R j))) p =
      Away.mk (gr I) hs n (cls I p) (by simpa using cls_mem I hp) := by
  apply val_injective
  rw [aeval_def, ← HomogeneousLocalization.algebraMap_apply, eval₂_comp_left]
  have h1 : (algebraMap (Away (gr I) s) (Localization.Away s)).comp
      (algebraMap R (Away (gr I) s)) = algebraMap R (Localization.Away s) :=
    RingHom.ext fun r => HomogeneousLocalization.val_algebraMap _ r
  have h2 : (⇑(algebraMap (Away (gr I) s) (Localization.Away s)) ∘ fun j =>
      frac hs (cls I (X j)) (cls_mem I (isHomogeneous_X R j))) = fun j =>
      Localization.mk 1 ⟨s, Submonoid.mem_powers s⟩ *
        algebraMap _ (Localization.Away s) (cls I (X j)) :=
    funext fun j => val_frac hs (cls I (X j)) (cls_mem I (isHomogeneous_X R j))
  rw [h1, h2, hp.eval₂_const_mul, Away.val_mk, Localization.mk_pow, one_pow]
  have h3 : eval₂ (algebraMap R (Localization.Away s))
      (fun j => algebraMap _ (Localization.Away s) (cls I (X j))) p =
      algebraMap _ (Localization.Away s) (cls I p) := by
    have := eval₂_comp_left ((algebraMap (MvPolynomial σ R ⧸ I.toIdeal)
      (Localization.Away s)).comp (Ideal.Quotient.mk I.toIdeal)) C X p
    simp only [eval₂_eta, RingHom.comp_apply] at this
    rw [this]
    congr 1
  rw [h3, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
  simp

/-- The fractions `z_j / s` generate the chart ring `Away (gr I) s` as an `R`-algebra. -/
theorem adjoin_frac_eq_top :
    Algebra.adjoin R (Set.range fun j => frac hs (cls I (X j)) (cls_mem I (isHomogeneous_X R j)))
      = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  refine top_unique fun z _ => ?_
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (gr I) hs z
  obtain ⟨p, hp, rfl⟩ := (mem_quotientGrading_iff _ _).1 ha
  have hp' : p.IsHomogeneous n := by simpa using (mem_homogeneousSubmodule _ _).1 hp
  exact ⟨p, aeval_frac hs p hp'⟩

open Stacks.FiniteMorphismProjective in
/-- **Chart criterion.** Let `μ : R[z_σ]/I → T` be a ring map with `μ s = 1`, and let
`φ : T → Away (gr I) s` be a ring map such that `φ (μ z_j) = z_j / s` for all `j` and
`φ (μ r) = r` for `r : R`. Then `φ` is a left inverse of the map `Away (gr I) s → T`,
`a / s ^ n ↦ μ a`, induced by `μ`. -/
theorem chart_criterion {T : Type u} [CommRing T] (μ : (MvPolynomial σ R ⧸ I.toIdeal) →+* T)
    (hμ : μ s = 1) (φ : T →+* Away (gr I) s)
    (h1 : ∀ j, φ (μ (cls I (X j))) = frac hs (cls I (X j)) (cls_mem I (isHomogeneous_X R j)))
    (h2 : ∀ r, φ (μ (algebraMap R _ r)) = algebraMap R _ r) :
    φ.comp (awayEvalOfEqOne (gr I) μ hμ) = RingHom.id _ := by
  ext z
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (gr I) hs z
  obtain ⟨p, hp, rfl⟩ := (mem_quotientGrading_iff _ _).1 ha
  have hp' : p.IsHomogeneous n := by simpa using (mem_homogeneousSubmodule _ _).1 hp
  rw [RingHom.comp_apply, awayEvalOfEqOne_mk, RingHom.id_apply, ← aeval_frac hs p hp', aeval_def]
  have := eval₂_comp_left ((φ.comp μ).comp (Ideal.Quotient.mk I.toIdeal)) C X p
  simp only [eval₂_eta, RingHom.comp_apply] at this
  rw [this]
  have e1 : (((φ.comp μ).comp (Ideal.Quotient.mk I.toIdeal)).comp C) =
      algebraMap R (Away (gr I) s) := RingHom.ext fun r => h2 r
  have e2 : (fun j => φ (μ (cls I (X j)))) = fun j =>
      frac hs (cls I (X j)) (cls_mem I (isHomogeneous_X R j)) := funext fun j => h1 j
  exact congrArg val (congrArg₂ (fun f g => eval₂ f g p) e1 e2)

end Fractions

/-! ### Intersections of charts of `Proj` -/

section Intersections

variable {σ A : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
  [GradedRing 𝒜] {f g x : A} {m m' : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m) (g_deg : g ∈ 𝒜 m')
  (hm' : 0 < m') (hx : x = f * g)

/-- `D₊(f) ∩ D₊(g) = D₊(fg)` as a pullback square of affine charts of `Proj 𝒜`. -/
theorem isPullback_awayι :
    IsPullback (Spec.map (CommRingCat.ofHom (awayMap 𝒜 g_deg hx)))
      (Spec.map (CommRingCat.ofHom (awayMap 𝒜 f_deg (hx.trans (mul_comm _ _)))))
      (Proj.awayι 𝒜 f f_deg hm) (Proj.awayι 𝒜 g g_deg hm') :=
  (IsPullback.of_hasPullback _ _).of_iso (Proj.pullbackAwayιIso 𝒜 f_deg hm g_deg hm' hx)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

include f_deg hm in
/-- The inclusion `D₊(fg) ⊆ D₊(f)` of charts of `Proj 𝒜` is an open immersion. -/
theorem isOpenImmersion_SpecMap_awayMap :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (awayMap 𝒜 g_deg hx))) := by
  have h := Proj.SpecMap_awayMap_awayι 𝒜 f_deg hm g_deg hx
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (awayMap 𝒜 g_deg hx)) ≫
      Proj.awayι 𝒜 f f_deg hm) := h ▸ inferInstance
  exact IsOpenImmersion.of_comp _ (Proj.awayι 𝒜 f f_deg hm)

end Intersections

/-! ### Product squares for polynomial rings, and a dimension bound -/

section ProductSquares

attribute [local instance] Polynomial.algebra in

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- `Spec B[x_σ] = Spec B ×_{Spec k} Spec k[x_σ]`. -/
theorem isPullback_mvPolynomial (k B σ : Type u) [CommRing k] [CommRing B] [Algebra k B] :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial σ B))))
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial σ k) (MvPolynomial σ B))))
      (Spec.map (CommRingCat.ofHom (algebraMap k B)))
      (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial σ k)))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout k B (MvPolynomial σ k) (MvPolynomial σ B))

/-- A quotient of `k[y₀, …, y_m]` in which a nonzero polynomial dies has Krull dimension
`≤ m`. -/
theorem ringKrullDim_le_of_surjective_of_ne_zero {k S : Type*} [Field k] [CommRing S] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) k →+* S) (hf : Function.Surjective f)
    {q : MvPolynomial (Fin (m + 1)) k} (hq : q ≠ 0) (hq0 : f q = 0) :
    ringKrullDim S ≤ m := by
  have h := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_of_ne_zero hq) hq0
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin, Nat.cast_add, Nat.cast_one] at h
  exact (WithBot.add_le_add_iff_right' (c := 1) WithBot.one_ne_bot
    (WithBot.coe_injective.ne ENat.one_ne_top)).mp h

/-- The spectrum of a quotient of `k[y₀, …, y_m]` in which a nonzero polynomial dies has
dimension `≤ m`. -/
theorem topologicalKrullDim_Spec_le {k : Type*} {S : Type u} [Field k] [CommRing S] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) k →+* S) (hf : Function.Surjective f)
    {q : MvPolynomial (Fin (m + 1)) k} (hq : q ≠ 0) (hq0 : f q = 0) :
    topologicalKrullDim (Spec (.of S)) ≤ m :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim S).trans_le
    (ringKrullDim_le_of_surjective_of_ne_zero f hf hq hq0)

end ProductSquares

/-! ### The quadric `z₀ z_last = Q(z_mid)` -/

/-- The homogeneous coordinates `z₀, z₁, …, zₙ, z_{n+1}` of `ℙⁿ⁺¹`: `z₀` is `QC.z0`, `zᵢ`
(`1 ≤ i ≤ n`) is `QC.mid i` and `z_{n+1}` is `QC.last`. -/
inductive QC (n : ℕ) : Type
  | z0 : QC n
  | mid (l : Fin n) : QC n
  | last : QC n
  deriving DecidableEq, Fintype

section Quadric

variable {R : Type u} [CommRing R]

variable (R) in
/-- The equation `z₀ z_last - Q(z_mid)` of the projective closure of the graph of `Q`. -/
def quadric {n : ℕ} (Q : MvPolynomial (Fin n) R) : MvPolynomial (QC n) R :=
  X .z0 * X .last - rename QC.mid Q

/-- The equation `z₀ z_last - Q(z_mid)` is homogeneous of degree `2`. -/
theorem quadric_isHomogeneous {n : ℕ} {Q : MvPolynomial (Fin n) R} (hQ : Q.IsHomogeneous 2) :
    (quadric R Q).IsHomogeneous 2 :=
  ((isHomogeneous_X R _).mul (isHomogeneous_X R _)).sub
    (hQ.rename_isHomogeneous)

/-- The homogeneous ideal `(z₀ z_last - Q(z_mid))` of `R[z₀, …, z_{n+1}]`. -/
def quadricIdeal {n : ℕ} {Q : MvPolynomial (Fin n) R} (hQ : Q.IsHomogeneous 2) :
    HomogeneousIdeal (homogeneousSubmodule (QC n) R) :=
  ⟨Ideal.span {quadric R Q}, Ideal.homogeneous_span _ _ fun x hx => by
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨2, (mem_homogeneousSubmodule _ _).2 (quadric_isHomogeneous hQ)⟩⟩

/-- The equation of the quadric vanishes in the quotient ring. -/
theorem cls_quadric {n : ℕ} {Q : MvPolynomial (Fin n) R} (hQ : Q.IsHomogeneous 2) :
    cls (quadricIdeal hQ) (quadric R Q) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

end Quadric

/-! ### The chart `z₀ ≠ 0` of the quadric is an affine space -/

section ChartZero

variable {R : Type u} [CommRing R] {n : ℕ} {Q : MvPolynomial (Fin n) R} (hQ : Q.IsHomogeneous 2)

/-- The values `z₀ ↦ 1`, `z_l ↦ x_l`, `z_last ↦ Q(x)` of the homogeneous coordinates on the
chart `z₀ ≠ 0`. -/
def val₀ (Q : MvPolynomial (Fin n) R) : QC n → MvPolynomial (Fin n) R
  | .z0 => 1
  | .mid l => X l
  | .last => Q

/-- The dehomogenization `z₀ ↦ 1`, `z_l ↦ x_l`, `z_last ↦ Q(x)`. -/
def dehom₀ (Q : MvPolynomial (Fin n) R) : MvPolynomial (QC n) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval (val₀ Q)

/-- The dehomogenization kills the equation of the quadric. -/
theorem dehom₀_quadric : dehom₀ Q (quadric R Q) = 0 := by
  have h : val₀ Q ∘ QC.mid = (X : Fin n → MvPolynomial (Fin n) R) := rfl
  rw [dehom₀, quadric, map_sub, map_mul, aeval_X, aeval_X, aeval_rename, h, aeval_X_left]
  simp [val₀]

/-- The retraction `R[z]/(z₀ z_last - Q) → R[x]`, `z₀ ↦ 1`, `z_l ↦ x_l`, `z_last ↦ Q(x)`. -/
def retr₀ : (MvPolynomial (QC n) R ⧸ (quadricIdeal hQ).toIdeal) →+* MvPolynomial (Fin n) R :=
  Ideal.Quotient.lift _ (dehom₀ Q).toRingHom fun a ha => by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp [dehom₀_quadric]

/-- The retraction on the class of a polynomial is the dehomogenization. -/
theorem retr₀_cls (p : MvPolynomial (QC n) R) : retr₀ hQ (cls _ p) = dehom₀ Q p := rfl

/-- The class of `z₀` has degree one. -/
theorem z0_mem : cls (quadricIdeal hQ) (X .z0) ∈ gr (quadricIdeal hQ) 1 :=
  cls_mem _ (isHomogeneous_X R _)

/-- The map `R[x] → 𝒜_(z₀)`, `x_l ↦ z_l / z₀`. -/
def toChart₀ : MvPolynomial (Fin n) R →ₐ[R] Away (gr (quadricIdeal hQ)) (cls _ (X .z0)) :=
  aeval fun l => frac (z0_mem hQ) (cls _ (X (.mid l))) (cls_mem _ (isHomogeneous_X R _))

/-- The map `R[x] → 𝒜_(z₀)` sends `x_l` to `z_l / z₀`. -/
theorem toChart₀_X (l : Fin n) : toChart₀ hQ (X l) =
    frac (z0_mem hQ) (cls _ (X (.mid l))) (cls_mem _ (isHomogeneous_X R _)) := by
  rw [toChart₀, aeval_X]

/-- The map `R[x] → 𝒜_(z₀)` sends the constant `r` to `r`. -/
theorem toChart₀_C (r : R) : toChart₀ hQ (C r) = algebraMap R _ r := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

/-- The relation `Q(z_l / z₀) = z_last / z₀` in the chart `z₀ ≠ 0`, from `aeval_frac` applied to
the equation of the quadric. -/
theorem toChart₀_Q : toChart₀ hQ Q =
    frac (z0_mem hQ) (cls _ (X .last)) (cls_mem _ (isHomogeneous_X R _)) := by
  have hz : cls (quadricIdeal hQ) (quadric R Q) = 0 := cls_quadric hQ
  have h := congrArg val (aeval_frac (z0_mem hQ) (quadric R Q) (quadric_isHomogeneous hQ))
  rw [Away.val_mk, hz, Localization.mk_zero] at h
  have h' := val_injective _ (h.trans val_zero.symm)
  rw [quadric, map_sub, map_mul, aeval_X, aeval_X, aeval_rename, frac_self, one_mul,
    sub_eq_zero] at h'
  exact h'.symm

/-- The retraction sends `z₀` to `1`. -/
theorem retr₀_z0 : retr₀ hQ (cls _ (X .z0)) = 1 := by
  rw [retr₀_cls, dehom₀, aeval_X]; rfl

open Stacks.FiniteMorphismProjective in
/-- The inverse map `𝒜_(z₀) → R[x]`, `a / z₀ⁿ ↦ a(1, x, Q(x))`. -/
def fromChart₀ : Away (gr (quadricIdeal hQ)) (cls _ (X .z0)) →+* MvPolynomial (Fin n) R :=
  awayEvalOfEqOne (gr (quadricIdeal hQ)) (retr₀ hQ) (retr₀_z0 hQ)

/-- The retraction is `R`-linear. -/
theorem retr₀_algebraMap (r : R) : retr₀ hQ (algebraMap R _ r) = C r := by
  rw [← Ideal.Quotient.mk_algebraMap]
  change dehom₀ Q (algebraMap R _ r) = _
  simp

open Stacks.FiniteMorphismProjective in
/-- **The chart `z₀ ≠ 0` of the quadric**: `R[x₁, …, xₙ] ≃ 𝒜_(z₀)`, `x_l ↦ z_l / z₀`, with
inverse `a / z₀ⁿ ↦ a(1, x, Q(x))`. -/
def chart₀ : MvPolynomial (Fin n) R ≃+* Away (gr (quadricIdeal hQ)) (cls _ (X .z0)) :=
  RingEquiv.ofRingHom (toChart₀ hQ).toRingHom (fromChart₀ hQ)
    (chart_criterion (z0_mem hQ) (retr₀ hQ) (retr₀_z0 hQ) (toChart₀ hQ).toRingHom
      (fun j => by
        rw [retr₀_cls, dehom₀, aeval_X]
        cases j with
        | z0 => simpa [val₀] using (frac_self (z0_mem hQ)).symm
        | mid l => simp [val₀, toChart₀]
        | last => simpa [val₀] using toChart₀_Q hQ)
      (fun r => by
        rw [retr₀_algebraMap]
        simp))
    (by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun l => ?_)
      · change fromChart₀ hQ ((toChart₀ hQ) (C r)) = C r
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        exact (awayEvalOfEqOne_fromZeroRingHom _ _ _ _).trans (retr₀_algebraMap hQ r)
      · change fromChart₀ hQ ((toChart₀ hQ) (X l)) = X l
        rw [toChart₀, aeval_X, frac, fromChart₀, awayEvalOfEqOne_mk, retr₀_cls, dehom₀, aeval_X]
        rfl)

/-- The chart `chart₀` is `R`-linear. -/
theorem chart₀_C (r : R) : chart₀ hQ (C r) = algebraMap R _ r :=
  toChart₀_C hQ r

/-- The chart `chart₀` sends `x_l` to `z_l / z₀`. -/
theorem chart₀_X (l : Fin n) : chart₀ hQ (X l) =
    frac (z0_mem hQ) (cls _ (X (.mid l))) (cls_mem _ (isHomogeneous_X R _)) :=
  toChart₀_X hQ l

end ChartZero

/-! ### The universal family of hyperplane sections -/

section UniversalFamily

variable (Ω : Type u) [Field Ω] (n : ℕ)

/-- The parameter ring `A = Ω[a₁, …, aₙ, c]` of the normalized hyperplanes
`z_{n+1} + a₁z₁ + ⋯ + aₙzₙ + c z₀ = 0`: the variable `Fin.castSucc i` is `aᵢ` and `Fin.last n`
is `c`, so the `Ω`-point `(a, c)` is `MvPolynomial.eval (Fin.snoc a c)`. -/
abbrev ParamRing : Type u := MvPolynomial (Fin (n + 1)) Ω

/-- The quadratic form `Q = x₁x₂ + ⋯ + x_{n-1}xₙ` of Construction 2.5, with coefficients in the
parameter ring. -/
def quadForm : MvPolynomial (Fin n) (ParamRing Ω n) := pathForm X

/-- The quadratic form `Q` is `pathForm X`. -/
theorem quadForm_eq : quadForm Ω n = pathForm X := rfl

/-- The quadratic form `Q` is homogeneous of degree `2`. -/
theorem quadForm_isHomogeneous : (quadForm Ω n).IsHomogeneous 2 := by
  unfold quadForm pathForm
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  split_ifs
  · exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
  · exact isHomogeneous_zero _ _ _

/-- The homogeneous ideal `(z₀ z_{n+1} - Q(z₁, …, zₙ))` of `A[z₀, …, z_{n+1}]`. -/
abbrev familyIdeal : HomogeneousIdeal (homogeneousSubmodule (QC n) (ParamRing Ω n)) :=
  quadricIdeal (quadForm_isHomogeneous Ω n)

/-- The homogeneous coordinate ring `A[z₀, …, z_{n+1}]/(z₀ z_{n+1} - Q(z₁, …, zₙ))` of the
universal family. -/
abbrev FamilyRing : Type u := MvPolynomial (QC n) (ParamRing Ω n) ⧸ (familyIdeal Ω n).toIdeal

/-- The grading `𝒜` of the homogeneous coordinate ring of the universal family. -/
abbrev familyGrading : ℕ → Submodule (ParamRing Ω n) (FamilyRing Ω n) :=
  gr (familyIdeal Ω n)

/-- The coordinate `z₀` of the universal family. -/
def zZero : FamilyRing Ω n := cls (familyIdeal Ω n) (X .z0)

/-- The coordinate `zᵢ`, `1 ≤ i ≤ n`, of the universal family (`0`-based index `i : Fin n`). -/
def zMid (i : Fin n) : FamilyRing Ω n := cls (familyIdeal Ω n) (X (.mid i))

/-- The coordinate `z_{n+1}` of the universal family. -/
def zLast : FamilyRing Ω n := cls (familyIdeal Ω n) (X .last)

/-- The coordinate `z₀` has degree one. -/
theorem zZero_mem : zZero Ω n ∈ familyGrading Ω n 1 :=
  cls_mem _ (isHomogeneous_X _ _)

/-- The coordinate `zᵢ` has degree one. -/
theorem zMid_mem (i : Fin n) : zMid Ω n i ∈ familyGrading Ω n 1 :=
  cls_mem _ (isHomogeneous_X _ _)

/-- The coordinate `z_{n+1}` has degree one. -/
theorem zLast_mem : zLast Ω n ∈ familyGrading Ω n 1 :=
  cls_mem _ (isHomogeneous_X _ _)

/-- The linear form `z_{n+1} + a₁z₁ + ⋯ + aₙzₙ + c z₀` in `A[z₀, …, z_{n+1}]`: the equation of
the universal normalized hyperplane. -/
def hyperplanePoly : MvPolynomial (QC n) (ParamRing Ω n) :=
  X .last + ∑ i : Fin n, C (X i.castSucc) * X (.mid i) + C (X (Fin.last n)) * X .z0

/-- The equation of the universal hyperplane is homogeneous of degree one. -/
theorem hyperplanePoly_isHomogeneous : (hyperplanePoly Ω n).IsHomogeneous 1 := by
  unfold hyperplanePoly
  refine ((isHomogeneous_X _ _).add (IsHomogeneous.sum _ _ _ fun i _ => ?_)).add ?_
  · simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  · simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)

/-- The universal hyperplane `h = z_{n+1} + a₁z₁ + ⋯ + aₙzₙ + c z₀`, an element of degree one
of the homogeneous coordinate ring of the universal family. -/
def hyperplane : FamilyRing Ω n := cls (familyIdeal Ω n) (hyperplanePoly Ω n)

/-- The universal hyperplane has degree one. -/
theorem hyperplane_mem : hyperplane Ω n ∈ familyGrading Ω n 1 :=
  cls_mem _ (hyperplanePoly_isHomogeneous Ω n)

/-- The universal hyperplane in terms of the coordinates: `h = z_{n+1} + ∑ aᵢ zᵢ + c z₀`. -/
theorem hyperplane_eq : hyperplane Ω n = zLast Ω n +
    ∑ i : Fin n, (X i.castSucc : ParamRing Ω n) • zMid Ω n i +
      (X (Fin.last n) : ParamRing Ω n) • zZero Ω n := by
  rw [hyperplane, hyperplanePoly, cls, map_add, map_add, map_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)) ?_
  · rw [map_mul]
    exact (Algebra.smul_def (X i.castSucc : ParamRing Ω n) (zMid Ω n i)).symm
  · rw [map_mul]
    exact (Algebra.smul_def (X (Fin.last n) : ParamRing Ω n) (zZero Ω n)).symm

/-- `𝒳̄ = Proj 𝒜`: the universal family of projective quadrics `z₀ z_{n+1} = Q(z₁, …, zₙ)` over
the space of hyperplanes (a constant family). -/
abbrev Xbar : Scheme.{u} := AlgebraicGeometry.Proj (familyGrading Ω n)

/-- The structure map `p̄ : 𝒳̄ ⟶ S = Spec A`. -/
def pbar : Xbar Ω n ⟶ Spec (.of (ParamRing Ω n)) := toBase (familyIdeal Ω n)

/-- The structure map `p̄` is `toSpecZero` followed by `Spec A₀ ⟶ Spec A`. -/
theorem pbar_eq : pbar Ω n = Proj.toSpecZero (familyGrading Ω n) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (ParamRing Ω n) (familyGrading Ω n 0))) := rfl

/-- The universal family of quadrics is proper over the space of hyperplanes. -/
instance isProper_pbar : IsProper (pbar Ω n) :=
  isProper_toBase (familyIdeal Ω n)

/-- The coordinate ring `𝒜_(z₀)` of the chart `D₊(z₀)` of the universal family. -/
abbrev ChartRingZero : Type u := Away (familyGrading Ω n) (zZero Ω n)

/-- The coordinate ring `𝒜_(h)` of the affine open `𝒰̄ = D₊(h)`, the complement of the universal
hyperplane. -/
abbrev ChartRingH : Type u := Away (familyGrading Ω n) (hyperplane Ω n)

/-- The coordinate ring `𝒜_(zᵢ)` of the chart `D₊(zᵢ)`, `1 ≤ i ≤ n`. -/
abbrev ChartRingMid (i : Fin n) : Type u := Away (familyGrading Ω n) (zMid Ω n i)

/-- The open immersion `D₊(z₀) ⟶ 𝒳̄`. -/
abbrev ιZero : Spec (.of (ChartRingZero Ω n)) ⟶ Xbar Ω n :=
  Proj.awayι (familyGrading Ω n) (zZero Ω n) (zZero_mem Ω n) Nat.one_pos

/-- The open immersion `J̄ : 𝒰̄ = D₊(h) ⟶ 𝒳̄`. -/
abbrev Jbar : Spec (.of (ChartRingH Ω n)) ⟶ Xbar Ω n :=
  Proj.awayι (familyGrading Ω n) (hyperplane Ω n) (hyperplane_mem Ω n) Nat.one_pos

/-- The open immersion `dᵢ : D₊(zᵢ) ⟶ 𝒳̄`, `1 ≤ i ≤ n`. -/
abbrev dMid (i : Fin n) : Spec (.of (ChartRingMid Ω n i)) ⟶ Xbar Ω n :=
  Proj.awayι (familyGrading Ω n) (zMid Ω n i) (zMid_mem Ω n i) Nat.one_pos

/-- The sections `z₀, z₁, …, zₙ, h` of `𝒪(1)` whose non-vanishing loci cover `𝒳̄`: `z₀` at
`QC.z0`, `zᵢ` at `QC.mid i` and the universal hyperplane `h` at `QC.last`. -/
def coverSection : QC n → FamilyRing Ω n
  | .z0 => zZero Ω n
  | .mid i => zMid Ω n i
  | .last => hyperplane Ω n

/-- The sections `z₀, z₁, …, zₙ, h` have degree one. -/
theorem coverSection_mem (j : QC n) : coverSection Ω n j ∈ familyGrading Ω n 1 := by
  cases j
  · exact zZero_mem Ω n
  · exact zMid_mem Ω n _
  · exact hyperplane_mem Ω n

/-- The classes of the constants lie in the algebra generated by `z₀, z₁, …, zₙ, h` over the
degree zero part. -/
theorem cls_C_mem_adjoin (a : ParamRing Ω n) :
    cls (familyIdeal Ω n) (C a) ∈
      Algebra.adjoin (familyGrading Ω n 0) (Set.range (coverSection Ω n)) := by
  have h : cls (familyIdeal Ω n) (C a) ∈ familyGrading Ω n 0 := cls_mem _ (isHomogeneous_C _ a)
  exact Subalgebra.algebraMap_mem _ (⟨_, h⟩ : familyGrading Ω n 0)

/-- The algebra generated by `z₀, z₁, …, zₙ, h` over the degree zero part is stable under
multiplication by the parameters. -/
theorem smul_mem_adjoin (a : ParamRing Ω n) {x : FamilyRing Ω n}
    (hx : x ∈ Algebra.adjoin (familyGrading Ω n 0) (Set.range (coverSection Ω n))) :
    a • x ∈ Algebra.adjoin (familyGrading Ω n 0) (Set.range (coverSection Ω n)) := by
  have h : a • x = cls (familyIdeal Ω n) (C a) * x := Algebra.smul_def a x
  rw [h]
  exact Subalgebra.mul_mem _ (cls_C_mem_adjoin Ω n a) hx

/-- The class of `z_{n+1}` in terms of the universal hyperplane. -/
theorem zLast_eq : zLast Ω n = hyperplane Ω n -
    ∑ i : Fin n, (X i.castSucc : ParamRing Ω n) • zMid Ω n i -
      (X (Fin.last n) : ParamRing Ω n) • zZero Ω n := by
  rw [hyperplane_eq]
  ring

/-- The classes of the variables lie in the algebra generated by `z₀, z₁, …, zₙ, h` over the
degree zero part. -/
theorem cls_X_mem_adjoin (j : QC n) :
    cls (familyIdeal Ω n) (X j) ∈
      Algebra.adjoin (familyGrading Ω n 0) (Set.range (coverSection Ω n)) := by
  cases j with
  | z0 => exact Algebra.subset_adjoin ⟨.z0, rfl⟩
  | mid i => exact Algebra.subset_adjoin ⟨.mid i, rfl⟩
  | last =>
    have h0 : zZero Ω n ∈ Algebra.adjoin (familyGrading Ω n 0) (Set.range (coverSection Ω n)) :=
      Algebra.subset_adjoin ⟨.z0, rfl⟩
    have hm : ∀ i, zMid Ω n i ∈ Algebra.adjoin (familyGrading Ω n 0)
        (Set.range (coverSection Ω n)) := fun i => Algebra.subset_adjoin ⟨.mid i, rfl⟩
    have hh : hyperplane Ω n ∈ Algebra.adjoin (familyGrading Ω n 0)
        (Set.range (coverSection Ω n)) := Algebra.subset_adjoin ⟨.last, rfl⟩
    have hneg : ∀ {y : FamilyRing Ω n},
        y ∈ Algebra.adjoin (familyGrading Ω n 0) (Set.range (coverSection Ω n)) →
        -y ∈ Algebra.adjoin (familyGrading Ω n 0) (Set.range (coverSection Ω n)) :=
      fun {y} hy => by
        have h : -y = (-1 : ParamRing Ω n) • y := (neg_one_smul _ y).symm
        rw [h]
        exact smul_mem_adjoin Ω n _ hy
    change zLast Ω n ∈ _
    rw [zLast_eq, sub_eq_add_neg, sub_eq_add_neg]
    exact Subalgebra.add_mem _ (Subalgebra.add_mem _ hh
      (hneg (Subalgebra.sum_mem _ fun i _ => smul_mem_adjoin Ω n _ (hm i))))
      (hneg (smul_mem_adjoin Ω n _ h0))

/-- The sections `z₀, z₁, …, zₙ, h` generate the homogeneous coordinate ring over its degree
zero part. -/
theorem adjoin_coverSection :
    Algebra.adjoin (familyGrading Ω n 0) (Set.range (coverSection Ω n)) = ⊤ := by
  have key : ∀ p : MvPolynomial (QC n) (ParamRing Ω n), cls (familyIdeal Ω n) p ∈
      Algebra.adjoin (familyGrading Ω n 0) (Set.range (coverSection Ω n)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact cls_C_mem_adjoin Ω n a
    | add p q hp hq =>
      have h : cls (familyIdeal Ω n) (p + q) =
          cls (familyIdeal Ω n) p + cls (familyIdeal Ω n) q := map_add _ p q
      rw [h]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p j hp =>
      have h : cls (familyIdeal Ω n) (p * X j) =
          cls (familyIdeal Ω n) p * cls (familyIdeal Ω n) (X j) := map_mul _ p (X j)
      rw [h]
      exact Subalgebra.mul_mem _ hp (cls_X_mem_adjoin Ω n j)
  refine top_unique fun x _ => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact key p

/-- The basic opens `D₊(z₀)`, `D₊(zᵢ)` (`1 ≤ i ≤ n`) and `D₊(h)` cover `𝒳̄`. -/
theorem iSup_basicOpen_coverSection :
    ⨆ j, Proj.basicOpen (familyGrading Ω n) (coverSection Ω n j) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (familyGrading Ω n) (coverSection Ω n)
    (fun j => ⟨1, coverSection_mem Ω n j⟩) (adjoin_coverSection Ω n)

/-- **The cover of `𝒳̄`**: the charts `D₊(z₀)`, `𝒰̄ = D₊(h)` and `D₊(zᵢ)`, `1 ≤ i ≤ n`, cover the
universal family of quadrics. -/
theorem cover_Xbar : Set.range (ιZero Ω n).base ∪ Set.range (Jbar Ω n).base ∪
    ⋃ i, Set.range (dMid Ω n i).base = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  have hx : x ∈ ⨆ j, Proj.basicOpen (familyGrading Ω n) (coverSection Ω n j) := by
    rw [iSup_basicOpen_coverSection]
    trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  cases j with
  | z0 =>
    have h : x ∈ Proj.basicOpen (familyGrading Ω n) (zZero Ω n) := hj
    rw [← Proj.opensRange_awayι _ _ (zZero_mem Ω n) Nat.one_pos] at h
    exact Or.inl (Or.inl h)
  | mid i =>
    have h : x ∈ Proj.basicOpen (familyGrading Ω n) (zMid Ω n i) := hj
    rw [← Proj.opensRange_awayι _ _ (zMid_mem Ω n i) Nat.one_pos] at h
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩)
  | last =>
    have h : x ∈ Proj.basicOpen (familyGrading Ω n) (hyperplane Ω n) := hj
    rw [← Proj.opensRange_awayι _ _ (hyperplane_mem Ω n) Nat.one_pos] at h
    exact Or.inl (Or.inr h)

end UniversalFamily

end ZhangWeilII
