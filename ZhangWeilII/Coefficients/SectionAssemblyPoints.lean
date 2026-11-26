module

public import ZhangWeilII.Coefficients.TateTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.TwistedFrobeniusPointExtension
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoefficientLevelRing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PadicIntegerRingTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.InverseImageCoefficient

/-! # Finite-coefficient point sums for the hypersurface section -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify

variable {B : BigEtaleSite.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O]
  [Algebra ℤ_[ℓ] O] (E : Type) [Field E] [Algebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
  [Algebra O E] [IsLocalization (Submonoid.powers (ℓ : O)) E] [Algebra ℤ_[ℓ] E]
  [IsScalarTower ℤ_[ℓ] O E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]

section InverseImage

variable {X : B.Scheme} [IsNoetherian X.1] (F : LAdicSheaf.CoefficientSheaf B X ℓ O)
  {K : Type u} [Field K] [Finite K]

private theorem trace_mul_frobeniusTraceAt (y : Spec (.of K) ⟶ X.1) (o : O) :
    Algebra.trace ℚ_[ℓ] E (algebraMap O E o * frobeniusTraceAt E F y) =
      LinearMap.trace ℚ_[ℓ] _
        (LAdicSheaf.rationalStalkMap (F.act o).asHom (geometricPointAt _ (pointOf y)) ∘ₗ
          LAdicSheaf.rationalStalkFrobenius B X ℓ F.toLAdicSheaf (pointOf y)
            (finite_residueField_pointOf y) ^ frobeniusDegree y) := by
  let s := geometricPointAt X.1 (pointOf y)
  let := F.rationalStalkModule s E
  have hOE (c : ℤ_[ℓ]) : algebraMap O E (algebraMap ℤ_[ℓ] O c) = algebraMap ℚ_[ℓ] E c :=
    (IsScalarTower.algebraMap_apply ℤ_[ℓ] O E c).symm.trans
      (IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] E c)
  let := F.rationalStalkModule_isScalarTower s E hOE
  let := finiteDimensional_stalk E F s
  change Algebra.trace ℚ_[ℓ] E (_ * LinearMap.trace E _ (frobeniusAt E F y)) = _
  rw [← trace_restrictScalars_smul_eq]
  congr 1
  apply LinearMap.ext
  intro z
  change F.rationalStalkRingHom s E (algebraMap O E o) (frobeniusAt E F y z) = _
  rw [LAdicSheaf.CoefficientSheaf.rationalStalkRingHom_algebraMap_apply]
  simp only [frobeniusAt, LinearMap.comp_apply, Module.End.pow_apply]
  rfl

set_option maxHeartbeats 600000 in
/-- Pullback preserves the coefficient-valued trace function at a finite-field-valued point. -/
theorem frobeniusTraceAt_inverseImage {Y : B.Scheme} [IsNoetherian Y.1] (g : Y ⟶ X)
    (y : Spec (.of K) ⟶ Y.1) :
    frobeniusTraceAt E (LAdicSheaf.CoefficientSheaf.inverseImage g F) y =
      frobeniusTraceAt E F (y ≫ B.inclusion.map g) := by
  have hy := finite_residueField_pointOf y
  have hx : Finite (X.1.residueField ((B.inclusion.map g).base (pointOf y))) :=
    finite_residueField_pointOf (y ≫ B.inclusion.map g)
  let : Algebra (X.1.residueField ((B.inclusion.map g).base (pointOf y)))
      (Y.1.residueField (pointOf y)) :=
    ((B.inclusion.map g).residueFieldMap (pointOf y)).hom.toAlgebra
  obtain ⟨e, he⟩ := Nat.exists_eq_add_one_of_ne_zero (Module.finrank_pos (R :=
    X.1.residueField ((B.inclusion.map g).base (pointOf y)))
    (M := Y.1.residueField (pointOf y))).ne'
  have hcard : Nat.card (Y.1.residueField (pointOf y)) =
      Nat.card (X.1.residueField ((B.inclusion.map g).base (pointOf y))) ^ (e + 1) := by
    rw [← he]
    exact Module.natCard_eq_pow_finrank
  have hdeg : frobeniusDegree (y ≫ B.inclusion.map g) = (e + 1) * frobeniusDegree y := by
    have h₁ := card_eq_pow_frobeniusDegree y
    have h₂ : Nat.card K = Nat.card (X.1.residueField ((B.inclusion.map g).base (pointOf y))) ^
        frobeniusDegree (y ≫ B.inclusion.map g) := card_eq_pow_frobeniusDegree (y ≫ B.inclusion.map g)
    rw [hcard, ← pow_mul, h₂] at h₁
    exact Nat.pow_right_injective Finite.one_lt_card h₁
  apply eq_of_forall_trace_mul_eq (ℓ := ℓ) (Set.range (algebraMap O E))
  · intro z
    obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (ℓ : O)) z
    obtain ⟨b, hb⟩ := s.2
    refine ⟨(ℓ : ℚ_[ℓ]) ^ b, pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero),
      a, ?_⟩
    rw [← ha, ← hb, Algebra.smul_def, map_pow, map_pow, map_natCast, map_natCast, mul_comm]
  · rintro _ ⟨o, rfl⟩
    rw [trace_mul_frobeniusTraceAt, trace_mul_frobeniusTraceAt]
    exact LAdicSheaf.trace_rationalStalkMap_comp_rationalStalkFrobenius_inverseImage_of_eq B
      g F.toLAdicSheaf (F.act o).asHom (pointOf y) hy hx e hcard _ _ hdeg.symm

end InverseImage

section Points

variable {k : Type u} [Field k] [Fintype k] {n : ℕ}
  (G : LAdicSheaf.CoefficientSheaf B (affineSpace B k n) ℓ O)
  (k' : Type u) [Field k'] [Fintype k'] [Algebra k k']
  (K : Type u) [Field K] [Fintype K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]
  (t : K → E) (hG : ∀ x : Fin n → K, frobeniusTraceAt E G (affineSpacePoint k x) = ∏ i, t (x i))

local notation "Gx" => LAdicSheaf.CoefficientSheaf.inverseImage (affineSpaceExtProj B k k' n) G

include hG in
/-- The sum on the ambient affine space in equation (2.2.1). -/
theorem finsum_frobeniusTraceAt_affineSpaceExt :
    ∑ᶠ y : fieldValuedPoints (affineSpaceExtMap k k' n) K, frobeniusTraceAt E Gx y.1 =
      ∑ x : Fin n → K, ∏ i, t (x i) := by
  rw [finsum_fieldValuedPoints_affineSpaceExt_eq_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [frobeniusTraceAt_inverseImage, affineSpaceExtPoint_comp_proj, hG]

include hG in
/-- The sum on the hypersurface in equation (2.2.1), including the Tate factor. -/
theorem finsum_frobeniusTraceAt_hypersurface (hL : G.toLAdicSheaf.IsLisse) [NeZero (ℓ : k')]
    [DecidableEq K] (a : Fin n → k') (c : k') :
    ∑ᶠ y : fieldValuedPoints (sectionMap B (k := k) k' a c) K,
        frobeniusTraceAt E (twistNegOne (sectionMap B (k := k) k' a c)
          (LAdicSheaf.CoefficientSheaf.inverseImage (hypersurfaceι B k k' n (sectionPoly a c)) Gx)
          ((hL.inverseImage _).inverseImage _)) y.1 =
      (Fintype.card K : E) * ∑ x : Fin n → K with
        sectionFn (fun i => algebraMap k' K (a i)) (algebraMap k' K c) x = 0, ∏ i, t (x i) := by
  rw [finsum_fieldValuedPoints_congr (hypersurfaceι_comp B k k' n (sectionPoly a c)) K,
    Finset.mul_sum]
  refine finsum_fieldValuedPoints_hypersurface_eq_sum_filter k' (sectionPoly a c) _
    (fun x => by rw [aeval_sectionPoly]) _ _ fun x hx => ?_
  refine (frobeniusTraceAt_twistNegOne E (sectionMap B (k := k) k' a c)
    (LAdicSheaf.CoefficientSheaf.inverseImage (hypersurfaceι B k k' n (sectionPoly a c)) Gx)
    ((hL.inverseImage _).inverseImage _) (hypersurfacePoint k' (sectionPoly a c) x hx)).trans ?_
  rw [frobeniusTraceAt_inverseImage, hypersurfacePoint_comp_ι,
    frobeniusTraceAt_inverseImage, affineSpaceExtPoint_comp_proj, hG, Nat.card_eq_fintype_card]

end Points

end ZhangWeilII.Coefficients
