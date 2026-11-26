module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusElementBaseChange
public import ZhangWeilII.Coefficients.SheafTraceFormula

/-! # Representation models at finite-field-valued points -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify

/-- A point valued in a finite field determines a closed point. -/
def closedPointOf {k K : Type u} [Field k] [Field K] [Finite K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (z : Spec (.of K) ⟶ X) :
    closedPoints X :=
  ⟨pointOf z, by
    have := finite_residueField_pointOf z
    exact isClosed_singleton_of_finite_residueField f _⟩

/-- The exponent of geometric Frobenius after composing a finite-field-valued point
with a morphism is multiplied by the degree of the induced residue field extension. -/
theorem frobeniusDegree_comp {k K : Type u} [Field k] [Field K] [Finite K]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (z : Spec (.of K) ⟶ X) (π : X ⟶ Y) :
    frobeniusDegree (z ≫ π) = residueFieldMapDegree π (closedPointOf f z) * frobeniusDegree z := by
  let y := closedPointOf f z
  have := finite_residueField_pointOf z
  have : Finite (Y.residueField (π.base y.1)) := finite_residueField_pointOf (z ≫ π)
  let := (π.residueFieldMap y.1).hom.toAlgebra
  have : Finite (X.residueField y.1) := finite_residueField_pointOf z
  have : Module.Finite (Y.residueField (π.base y.1)) (X.residueField y.1) := Module.Finite.of_finite
  have hκ : Nat.card (X.residueField (pointOf z)) =
      Nat.card (Y.residueField (pointOf (z ≫ π))) ^ residueFieldMapDegree π y :=
    Module.natCard_eq_pow_finrank (K := Y.residueField (π.base y.1)) (V := X.residueField y.1)
  apply Nat.pow_right_injective (a := Nat.card (Y.residueField (π.base y.1))) Finite.one_lt_card
  change Nat.card (Y.residueField (pointOf (z ≫ π))) ^ frobeniusDegree (z ≫ π) =
    Nat.card (Y.residueField (pointOf (z ≫ π))) ^ (residueFieldMapDegree π y * frobeniusDegree z)
  rw [← card_eq_pow_frobeniusDegree, pow_mul]
  exact (card_eq_pow_frobeniusDegree z).trans (congrArg (· ^ frobeniusDegree z) hκ)

variable {B : BigEtaleSite.{u}} {Y : B.Scheme} [IsNoetherian Y.1] [ConnectedSpace Y.1]
  (s : GeometricPoint Y.1) {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O]
  [Algebra ℤ_[ℓ] O] {E : Type} [Field E] [Algebra ℚ_[ℓ] E]
  [Algebra O E] [IsLocalization (Submonoid.powers (ℓ : O)) E]
  [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] O E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]
  {d : ℕ} (b : Module.Basis (Fin d) ℚ_[ℓ] E)
  (F : LAdicSheaf.CoefficientSheaf B Y ℓ O)
  {k : Type u} [Field k] [Finite k] (h : Y.1 ⟶ Spec (.of k)) [LocallyOfFiniteType h]

/-- A single lisse representation model gives both a coefficient-linear isogeny
and the trace function of the original sheaf at every finite-field-valued point. -/
theorem exists_trace_model_of_isLisse (hF : F.toLAdicSheaf.IsLisse) :
    letI := compactSpace_etaleFundamentalGroup Y.1 s
    ∃ (r : ℕ) (ρ : EtaleFundamentalGroup Y.1 s →* GL (Fin r) E)
      (hρ : Continuous (restrictScalarsRep b ρ)),
      let G := restrictScalarsRepCoefficientSheaf B Y s b ρ hρ
      (∃ (α : F.toLAdicSheaf ⟶ G.toLAdicSheaf) (β : G.toLAdicSheaf ⟶ F.toLAdicSheaf) (N : ℕ),
        α ≫ β = (ℓ ^ N) • 𝟙 F.toLAdicSheaf ∧ β ≫ α = (ℓ ^ N) • 𝟙 G.toLAdicSheaf ∧
        ∀ (o : O) (o' : conjIntegralSubring (representationSheafConj B Y s (restrictScalarsRep b ρ) hρ)
            (restrictScalarsScalarAlgHom b r)), algebraMap O E o = algebraMap _ E o' → α ≫ (G.act o').asHom = (F.act o).asHom ≫ α) ∧
      ∀ (K : Type u) [Field K] [Finite K] (z : Spec (.of K) ⟶ Y.1),
        frobeniusTraceAt E F z =
          ((ρ (geometricFrobeniusFamily h s (closedPointOf h z))).val ^ frobeniusDegree z).trace := by
  have := compactSpace_etaleFundamentalGroup Y.1 s
  have hOE (c : ℤ_[ℓ]) : algebraMap O E (algebraMap ℤ_[ℓ] O c) = algebraMap ℚ_[ℓ] E c :=
    (IsScalarTower.algebraMap_apply ℤ_[ℓ] O E c).symm.trans
      (IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] E c)
  obtain ⟨r, σ, hσ, φ, ψ, N, h₁, h₂, m, τ, P, Q, hcont, hPQ, hQP, hα, hτ⟩ :=
    exists_restrictScalarsRep_of_isLisse B Y s F E hOE b hF
  refine ⟨m, τ, hcont, exists_model_isogeny B Y s F σ hσ φ ψ N h₁ h₂ E hOE b τ hcont
    P Q hPQ hQP hα hτ, ?_⟩
  intro K _ _ z
  let := F.rationalStalkModule (geometricPointAt Y.1 (closedPointOf h z).1) E
  let := finiteDimensional_stalk E F (geometricPointAt Y.1 (closedPointOf h z).1)
  exact trace_pow_eq_of_charpoly_eq _ _ (charpoly_rationalStalkFrobenius_eq_restrictScalarsRep_family
    B Y s F σ hσ φ ψ N h₁ h₂ E hOE b h τ P Q hPQ hα hτ hQP (closedPointOf h z)) _

end ZhangWeilII.Coefficients
