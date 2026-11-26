module

public import ZhangWeilII.Coefficients.TwistStalkNatural

/-! # The Tate factor in the trace function over a finite coefficient field -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology
open Stacks.Frobenius
open scoped TensorProduct

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  ZhangWeilII.isRightAdjoint_sheafPushforwardContinuous ZhangWeilII.hasWeakSheafify_over
  ZhangWeilII.hasWeakSheafify

variable {B : BigEtaleSite.{u}} {X : B.Scheme} [IsNoetherian X.1] {ℓ : ℕ} [Fact ℓ.Prime]
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] (E : Type) [Field E] [Algebra ℚ_[ℓ] E]
  [Algebra O E] [IsLocalization (Submonoid.powers (ℓ : O)) E]
  {k : Type u} [Field k] (fX : X.1 ⟶ Spec (.of k)) [NeZero (ℓ : k)]
  (F : LAdicSheaf.CoefficientSheaf B X ℓ O) (hF : F.toLAdicSheaf.IsLisse)

/-- The integral stalk comparison, extended to rational stalks, is linear over
the coefficient field. -/
def twistRationalStalkEquiv (s : GeometricPoint X.1) :
    letI := (twistNegOne fX F hF).rationalStalkModule s E
    letI := F.rationalStalkModule s E
    LAdicSheaf.rationalStalkLeft B X ℓ (twistNegOne fX F hF).toLAdicSheaf s ≃ₗ[E]
      LAdicSheaf.rationalStalkLeft B X ℓ F.toLAdicSheaf s := by
  let T := twistNegOne fX F hF
  let := T.rationalStalkModule s E
  let := F.rationalStalkModule s E
  let e : LAdicSheaf.rationalStalkLeft B X ℓ T.toLAdicSheaf s ≃ₗ[ℚ_[ℓ]]
      LAdicSheaf.rationalStalkLeft B X ℓ F.toLAdicSheaf s :=
    (LAdicSheaf.twistStalkEquiv fX hF s).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
  have hO (o : O) (v : LAdicSheaf.rationalStalkLeft B X ℓ T.toLAdicSheaf s) :
      e (algebraMap O E o • v) = algebraMap O E o • e v := by
    change e (T.rationalStalkRingHom s E (algebraMap O E o) v) =
      F.rationalStalkRingHom s E (algebraMap O E o) (e v)
    rw [T.rationalStalkRingHom_algebraMap_apply, F.rationalStalkRingHom_algebraMap_apply]
    change e ((LAdicSheaf.stalkMap (T.act o).asHom s).baseChange ℚ_[ℓ] v) =
      (LAdicSheaf.stalkMap (F.act o).asHom s).baseChange ℚ_[ℓ] (e v)
    induction v using TensorProduct.inductionOn with
    | tmul a w =>
      exact congrArg (fun z => a ⊗ₜ[ℤ_[ℓ]] z)
        (twistStalkEquiv_naturality fX hF hF (F.act o).asHom s w)
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  refine LinearEquiv.ofBijective
    { toFun := e, map_add' := e.map_add, map_smul' := ?_ } e.bijective
  intro c v
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (ℓ : O)) c
  apply smul_right_injective _ (IsLocalization.map_units E s).ne_zero
  change algebraMap O E (s : O) • e (c • v) = algebraMap O E (s : O) • (c • e v)
  rw [← hO, smul_smul, smul_smul, mul_comm _ c, hs, hO]

private theorem rationalTwistEquiv_frobenius {G : LAdicSheaf.{u, u + 1} B X ℓ} (hG : G.IsLisse)
    (x : X.1) [Finite (X.1.residueField x)] :
    let e := (LAdicSheaf.twistStalkEquiv fX hG (geometricPointAt X.1 x)).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
    ∀ z, e (LAdicSheaf.rationalStalkEnd B X ℓ (LAdicSheaf.twistNegOne fX hG) (frobeniusPointHom X.1 x) z) =
      Nat.card (X.1.residueField x) • LAdicSheaf.rationalStalkEnd B X ℓ G (frobeniusPointHom X.1 x) (e z) := by
  intro e z
  induction z using TensorProduct.inductionOn with
  | tmul a w =>
    rw [LAdicSheaf.rationalStalkEnd_tmul, LinearEquiv.baseChange_tmul,
      LinearEquiv.baseChange_tmul, LAdicSheaf.rationalStalkEnd_tmul, LAdicSheaf.twistStalkEquiv_stalkEnd,
      TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add, nsmul_add]

omit [Algebra ℚ_[ℓ] E] in
/-- Frobenius on the twisted stalk has the Tate factor in every power trace over `E`. -/
theorem trace_rationalStalkFrobenius_twistNegOne_pow
    (x : X.1) (hx : Finite (X.1.residueField x)) (m : ℕ) :
    letI := (twistNegOne fX F hF).rationalStalkModule (geometricPointAt X.1 x) E
    letI := F.rationalStalkModule (geometricPointAt X.1 x) E
    LinearMap.trace E _ ((twistNegOne fX F hF).rationalStalkFrobenius E x hx ^ m) =
      (Nat.card (X.1.residueField x) : E) ^ m *
        LinearMap.trace E _ (F.rationalStalkFrobenius E x hx ^ m) := by
  let T := twistNegOne fX F hF
  let s := geometricPointAt X.1 x
  let := T.rationalStalkModule s E
  let := F.rationalStalkModule s E
  let e := twistRationalStalkEquiv E fX F hF s
  let q := Nat.card (X.1.residueField x)
  let φ := T.rationalStalkFrobenius E x hx
  let ψ := F.rationalStalkFrobenius E x hx
  have key (z) : e (φ z) = (q : E) • ψ (e z) := by
    rw [Nat.cast_smul_eq_nsmul]
    exact rationalTwistEquiv_frobenius fX hF x z
  have hconj : φ = e.symm.conj ((q : E) • ψ) := by
    apply LinearMap.ext
    intro z
    change φ z = e.symm ((q : E) • ψ (e z))
    rw [← key, LinearEquiv.symm_apply_apply]
  change LinearMap.trace E _ (φ ^ m) = (q : E) ^ m * LinearMap.trace E _ (ψ ^ m)
  rw [hconj, LinearEquiv.conj_pow', LinearMap.trace_conj', smul_pow, map_smul, smul_eq_mul]

omit [Algebra ℚ_[ℓ] E] in
/-- The Tate twist multiplies the `E`-valued trace at a `K`-point by `|K|`. -/
theorem frobeniusTraceAt_twistNegOne {K : Type u} [Field K] [Finite K]
    (y : Spec (.of K) ⟶ X.1) :
    frobeniusTraceAt E (twistNegOne fX F hF) y =
      (Nat.card K : E) * frobeniusTraceAt E F y := by
  have h := trace_rationalStalkFrobenius_twistNegOne_pow E fX F hF (pointOf y)
    (finite_residueField_pointOf y) (frobeniusDegree y)
  rw [← Nat.cast_pow, ← card_eq_pow_frobeniusDegree y] at h
  exact h

end ZhangWeilII.Coefficients
