module

public import ZhangWeilII.Coefficients.Frobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonAffineLineLinear
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseCoefficientRepresentationFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTracePow

/-! # Stalk traces for the integral model of an E-linear representation -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius Matrix

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over
  hasWeakSheafify

variable (B : BigEtaleSite.{u}) (X : B.Scheme) [ConnectedSpace X.1] [IsNoetherian X.1]
  (x : GeometricPoint X.1) {ℓ : ℕ} [Fact ℓ.Prime]

private theorem matrix_of_intertwiner {r : ℕ}
    {ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℤ_[ℓ]} (hρ : Continuous ρ)
    (A : Matrix (Fin r) (Fin r) ℤ_[ℓ]) (hA : ∀ g, A * (ρ g).val = (ρ g).val * A) :
    representationLAdicSheafHomMatrix B X x hρ hρ (representationLAdicSheafMap B X x
      (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x) hρ hρ A hA) = A := by
  let T := (representationLevelTrivialization B X x ρ hρ (Iso.refl _)).stalkEquiv
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := T.surjective w
  exact (representationLevelTrivialization_stalkEquiv_stalkMap_of_hom B X x hρ hρ
    (Iso.refl _) _ v).symm.trans
      (representationLevelTrivialization_stalkEquiv_stalkMap B X x hρ hρ (Iso.refl _) A hA v)

variable {E : Type} [Field E] [Algebra ℚ_[ℓ] E] {d m : ℕ}
  (b : Module.Basis (Fin d) ℚ_[ℓ] E) (τ : EtaleFundamentalGroup X.1 x →* GL (Fin m) E)
  (hτ : Continuous (restrictScalarsRep b τ)) {k : Type u} [Field k] [Finite k]
  (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f]

/-- The trace over the coefficient field on the stalk of the sheaf associated to a
representation is the matrix trace of the corresponding Frobenius power. -/
theorem trace_modelStalkFrobenius_pow (y : closedPoints X.1) (n : ℕ) :
    let G := restrictScalarsRepCoefficientSheaf B X x b τ hτ
    letI := G.rationalStalkModule (geometricPointAt X.1 y.1) E
    LinearMap.trace E _ (G.rationalStalkFrobenius E y.1 (finite_residueField f y.1 y.2) ^ n) =
      ((τ (geometricFrobeniusFamily f x y)).val ^ n).trace := by
  have := compactSpace_etaleFundamentalGroup X.1 x
  let ρ := restrictScalarsRep b τ
  let D := representationSheafConj B X x ρ hτ
  let α := restrictScalarsScalarAlgHom b m
  let O := conjIntegralSubring D α
  let G := restrictScalarsRepCoefficientSheaf B X x b τ hτ
  let φ : G.toLAdicSheaf ⟶ LAdicSheaf.representationSheaf B X x ρ hτ := 𝟙 _
  let ψ : LAdicSheaf.representationSheaf B X x ρ hτ ⟶ G.toLAdicSheaf := 𝟙 _
  have hφψ : φ ≫ ψ = ℓ ^ 0 • 𝟙 _ := by
    change (𝟙 G.toLAdicSheaf) ≫ 𝟙 G.toLAdicSheaf = ℓ ^ 0 • 𝟙 G.toLAdicSheaf
    simp
  have hψφ : ψ ≫ φ = ℓ ^ 0 • 𝟙 _ := by
    change (𝟙 G.toLAdicSheaf) ≫ 𝟙 G.toLAdicSheaf = ℓ ^ 0 • 𝟙 G.toLAdicSheaf
    simp
  let hOE := algebraMap_conjIntegralSubring_algebraMap D α
  let σ := isogenyCoefficientAlgHom B X x G ρ hτ φ ψ 0 E hφψ hψφ hOE
  have hIntegral (o : O) : σ (algebraMap O E o) = D⁻¹.val * α o * D.val := by
    dsimp only [σ]
    rw [isogenyCoefficientAlgHom_algebraMap, pow_zero, inv_one, one_smul]
    refine Eq.trans (congrArg (PadicInt.Coe.ringHom (p := ℓ)).mapMatrix ?_)
      (mapMatrix_conjIntegralLift D α o)
    change representationLAdicSheafHomMatrix B X x _ _ (𝟙 _ ≫ (G.act o).asHom ≫ 𝟙 _) = _
    have h : (𝟙 G.toLAdicSheaf) ≫ (G.act o).asHom ≫ 𝟙 G.toLAdicSheaf = (G.act o).asHom := by simp
    refine (congrArg (representationLAdicSheafHomMatrix B X x
      (continuous_integralModel ρ hτ) (continuous_integralModel ρ hτ)) h).trans ?_
    exact matrix_of_intertwiner B X x (continuous_integralModel ρ hτ)
      (conjIntegralLift D α o) (conjIntegralLift_mul_integralModel B X x ρ hτ α
        (restrictScalarsScalarAlgHom_commute b τ) o)
  have hScalar (e : E) : D.val * σ e * D⁻¹.val = α e := by
    obtain ⟨a, ha⟩ := exists_pow_mul_mem_conjIntegralSubring D α e
    have h := hIntegral ⟨_, ha⟩
    change σ ((ℓ : E) ^ a * e) = D⁻¹.val * α ((ℓ : E) ^ a * e) * D.val at h
    have he : (ℓ : E) ^ a * e = ((ℓ : ℚ_[ℓ]) ^ a) • e := by simp [Algebra.smul_def]
    rw [he, map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul] at h
    have h' := smul_right_injective _ (pow_ne_zero a
      (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero : (ℓ : ℚ_[ℓ]) ≠ 0)) h
    rw [h', ← Matrix.mul_assoc D.val, ← Matrix.mul_assoc D.val, D.mul_inv, Matrix.one_mul,
      Matrix.mul_assoc, D.mul_inv, Matrix.mul_one]
  have hMon (g : EtaleFundamentalGroup X.1 x) : D.val *
      (Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := ℓ)) (integralModel ρ hτ g)).val *
        D⁻¹.val = (ρ g).val := by
    have h := congrArg Units.val (map_integralModel ρ hτ g)
    change _ = D⁻¹.val * (ρ g).val * D.val at h
    rw [h, ← Matrix.mul_assoc D.val, ← Matrix.mul_assoc D.val, D.mul_inv, Matrix.one_mul,
      Matrix.mul_assoc, D.mul_inv, Matrix.mul_one]
  let s := geometricPointAt X.1 y.1
  let := G.rationalStalkModule s E
  let := G.rationalStalkModule_isScalarTower s E hOE
  let := finite_rationalStalkLeft_of_isogeny B X x G ρ hτ φ ψ 0 hφψ hψφ s
  let : Module.Finite E (LAdicSheaf.rationalStalkLeft B X ℓ G.toLAdicSheaf s) :=
    Module.Finite.of_restrictScalars_finite ℚ_[ℓ] E _
  exact trace_pow_eq_of_charpoly_eq _ _
    (charpoly_rationalStalkFrobenius_eq_restrictScalarsRep_family B X x G ρ hτ φ ψ 0 hφψ hψφ E hOE
      b f τ D⁻¹.val D.val D.inv_mul hScalar hMon D.mul_inv y) n

end ZhangWeilII.Coefficients
