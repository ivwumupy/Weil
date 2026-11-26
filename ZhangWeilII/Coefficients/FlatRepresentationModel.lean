module

public import ZhangWeilII.Coefficients.ExternalModelPoints
public import ZhangWeilII.Coefficients.ExternalModelTrace
public import ZhangWeilII.Kunneth.Flat
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationLevelPowExact

/-! # Flat representation models over a finite coefficient field -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify

variable {B : BigEtaleSite.{u}} {X : B.Scheme} [IsNoetherian X.1] [ConnectedSpace X.1]
  (x : GeometricPoint X.1) {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [Algebra ℚ_[ℓ] E]
  {d : ℕ} (b : Module.Basis (Fin d) ℚ_[ℓ] E)

/-- Each finite level of a representation model is flat, including for a ramified
coefficient field. -/
theorem isFlatLAdic_restrictScalarsRepCoefficientSheaf {r : ℕ}
    (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) E)
    (hρ : Continuous (restrictScalarsRep b ρ)) :
    IsFlatLAdic (restrictScalarsRepCoefficientSheaf B X x b ρ hρ).toLAdicSheaf := by
  let := compactSpace_etaleFundamentalGroup X.1 x
  exact powExact_etaleLevel_representationLAdicSheaf B X x
    (integralModel (restrictScalarsRep b ρ) hρ) (continuous_integralModel (restrictScalarsRep b ρ) hρ)

variable [FiniteDimensional ℚ_[ℓ] E] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  [Algebra O E] [IsLocalization (Submonoid.powers (ℓ : O)) E]
  [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] O E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]
  (F : LAdicSheaf.CoefficientSheaf B X ℓ O)
  {k : Type u} [Field k] [Fintype k]
  (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f]

/-- One flat representation model of a lisse coefficient sheaf computes its trace
function and its compactly supported cohomology with Frobenius, linearly over E. -/
theorem exists_flat_representation_model (hF : F.toLAdicSheaf.IsLisse) :
    letI := compactSpace_etaleFundamentalGroup X.1 x
    ∃ (r : ℕ) (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) E)
        (hρ : Continuous (restrictScalarsRep b ρ)),
      let G := restrictScalarsRepCoefficientSheaf B X x b ρ hρ
      G.toLAdicSheaf.IsLisse ∧ IsFlatLAdic G.toLAdicSheaf ∧
      (∀ (K : Type u) [Field K] [Finite K] (z : Spec (.of K) ⟶ X.1),
        frobeniusTraceAt E F z = frobeniusTraceAt E G z) ∧
      ∀ (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar] (i : ℤ),
        letI := F.rationalCohomologyModule f j kbar i E
        letI := G.rationalCohomologyModule f j kbar i E
        ∃ c : Hc B ℓ X f j kbar F.toLAdicSheaf i ≃ₗ[E] Hc B ℓ X f j kbar G.toLAdicSheaf i,
          ∀ (p e : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ e),
            c.toLinearMap ∘ₗ frobHc E F f j kbar p e hcard i =
              frobHc E G f j kbar p e hcard i ∘ₗ c.toLinearMap := by
  let := compactSpace_etaleFundamentalGroup X.1 x
  obtain ⟨r, ρ, hρ, ⟨α, β, N, h₁, h₂, hα⟩, ht⟩ :=
    exists_trace_model_of_isLisse x b F f hF
  let G := restrictScalarsRepCoefficientSheaf B X x b ρ hρ
  refine ⟨r, ρ, hρ, LAdicSheaf.representationSheaf_isLisse B X x _ _,
    isFlatLAdic_restrictScalarsRepCoefficientSheaf x b ρ hρ, ?_, ?_⟩
  · intro K _ _ z
    exact (ht K z).trans (trace_modelStalkFrobenius_pow B X x b ρ hρ f (closedPointOf f z)
      (frobeniusDegree z)).symm
  · intro j kbar _ _ i
    let := F.rationalCohomologyModule f j kbar i E
    let := G.rationalCohomologyModule f j kbar i E
    refine ⟨LAdicSheaf.CoefficientSheaf.rationalIsogenyLinearEquiv F G f j kbar i E α β N h₁ h₂ hα,
      fun p e _ _ hcard => LinearMap.ext fun v => ?_⟩
    exact LAdicSheaf.CoefficientSheaf.rationalIsogenyLinearEquiv_frobenius F G f j kbar i E α β N
      h₁ h₂ hα p e hcard v

end ZhangWeilII.Coefficients
