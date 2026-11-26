module

public import ZhangWeilII.Coefficients.ExternalModelBasePoint
public import ZhangWeilII.Coefficients.ExternalModelPoints
public import ZhangWeilII.Coefficients.ExternalModelTrace

/-! # Binary external products of lisse coefficient models -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius Matrix

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify

section Pullback

variable {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y] (π : X ⟶ Y)
  (x : GeometricPoint X) {s : GeometricPoint Y}
  {E : Type*} [Field E] {r : ℕ} (ρ : EtaleFundamentalGroup Y s →* GL (Fin r) E)

theorem continuous_pullbackRep {D : Type*} [Field D] [Algebra D E] {d : ℕ}
    (b : Module.Basis (Fin d) D E) [TopologicalSpace D] [IsTopologicalRing D]
    (hρ : Continuous (restrictScalarsRep b ρ)) :
    Continuous (restrictScalarsRep b (pullbackRep π x ρ)) :=
  (continuous_rebaseRep _ ρ b hρ).comp (etaleFundamentalGroupMap π x).continuous

/-- Frobenius at a finite-field-valued point on a pulled-back representation is
evaluated at the composed point, including its residue extension degree. -/
theorem trace_pullbackRep_point {k K : Type u} [Field k] [Finite k] [Field K] [Finite K]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (h : Y ⟶ Spec (.of k)) [LocallyOfFiniteType h]
    (z : Spec (.of K) ⟶ X) :
    ((pullbackRep π x ρ (geometricFrobeniusFamily f x (closedPointOf f z))).val ^ frobeniusDegree z).trace =
      ((ρ (geometricFrobeniusFamily h s (closedPointOf h (z ≫ π)))).val ^ frobeniusDegree (z ≫ π)).trace := by
  let y := closedPointOf f z
  let t := closedPointOf h (z ≫ π)
  let σ := rebaseRep (x.map π) ρ
  obtain ⟨a, ha⟩ := exists_etaleFundamentalGroupMap_geometricFrobeniusFamily_eq_conj_pow π x y t.2 h f
  have ht : (⟨π.base y.1, t.2⟩ : closedPoints Y) = t := Subtype.ext rfl
  rw [ht] at ha
  rw [frobeniusDegree_comp f z π]
  refine Eq.trans ?_ (trace_rebaseRep_frobenius_pow (x.map π) ρ h t _)
  change ((σ (etaleFundamentalGroupMap π x (geometricFrobeniusFamily f x y))).val ^ _).trace =
    ((σ (geometricFrobeniusFamily h (x.map π) t)).val ^ (residueFieldMapDegree π y * frobeniusDegree z)).trace
  rw [← Units.val_pow_eq_pow_val, ← map_pow, ha, conj_pow, map_mul, map_mul, map_inv, map_pow, map_pow]
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, pow_mul] using Matrix.trace_units_conj
    (σ a) (((σ (geometricFrobeniusFamily h (x.map π) t)).val ^ residueFieldMapDegree π y) ^ frobeniusDegree z)

end Pullback

variable {B : BigEtaleSite.{u}} {X Y Z : B.Scheme}
  [ConnectedSpace X.1] [ConnectedSpace Y.1] [ConnectedSpace Z.1] [IsNoetherian X.1]
  (π : X.1 ⟶ Y.1) (q : X.1 ⟶ Z.1) (x : GeometricPoint X.1)
  {s : GeometricPoint Y.1} {t : GeometricPoint Z.1}
  {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [Algebra ℚ_[ℓ] E] {d r m : ℕ}
  (b : Module.Basis (Fin d) ℚ_[ℓ] E) (ρ : EtaleFundamentalGroup Y.1 s →* GL (Fin r) E)
  (σ : EtaleFundamentalGroup Z.1 t →* GL (Fin m) E)
  (hρ : Continuous (restrictScalarsRep b ρ)) (hσ : Continuous (restrictScalarsRep b σ))

/-- The integral coefficient sheaf of the binary external tensor product over E. -/
abbrev externalTensorModel := restrictScalarsRepCoefficientSheaf B X x b
  (kroneckerRepresentation (pullbackRep π x ρ) (pullbackRep q x σ))
  (continuous_restrictScalarsRep_kroneckerRepresentation b
    (continuous_pullbackRep π x ρ b hρ) (continuous_pullbackRep q x σ b hσ))

/-- The trace of the binary external tensor product, expressed on the two
representations. The factors can have different ranks and integral orders. -/
theorem frobeniusTraceAt_externalTensorModel {k K : Type u} [Field k] [Finite k] [Field K] [Finite K]
    (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f] (g : Y.1 ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    (h : Z.1 ⟶ Spec (.of k)) [LocallyOfFiniteType h] (z : Spec (.of K) ⟶ X.1) :
    frobeniusTraceAt E (externalTensorModel π q x b ρ σ hρ hσ) z =
      ((ρ (geometricFrobeniusFamily g s (closedPointOf g (z ≫ π)))).val ^ frobeniusDegree (z ≫ π)).trace *
      ((σ (geometricFrobeniusFamily h t (closedPointOf h (z ≫ q)))).val ^ frobeniusDegree (z ≫ q)).trace := by
  let y := closedPointOf f z
  let F := geometricFrobeniusFamily f x y
  let ρ' := pullbackRep π x ρ
  let σ' := pullbackRep q x σ
  refine (trace_modelStalkFrobenius_pow B X x b (kroneckerRepresentation ρ' σ') _ f y
    (frobeniusDegree z)).trans ?_
  change ((kroneckerRepresentation ρ' σ' F).val ^ _).trace = _
  rw [← Units.val_pow_eq_pow_val, ← map_pow, trace_kroneckerRepresentation, map_pow, map_pow,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  exact congrArg₂ (· * ·) (trace_pullbackRep_point π x ρ f g z) (trace_pullbackRep_point q x σ f h z)

end ZhangWeilII.Coefficients
