module

public import ZhangWeilII.Coefficients.BalancedTensorRep
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RestrictScalarsRepContinuity
public import ZhangWeilII.Main.Instances
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RestrictScalarsRepCohomologyDecomposition

/-! # The separability summand on compactly supported cohomology of representation sheaves -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology TensorProduct Matrix

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  ZhangWeilII.isRightAdjoint_sheafPushforwardContinuous ZhangWeilII.hasWeakSheafify_over
  ZhangWeilII.hasWeakSheafify

variable {ℓ : ℕ} [Fact ℓ.Prime]
    {B : BigEtaleSite.{u}} {X : B.Scheme} [ConnectedSpace X.1] [IsNoetherian X.1]
    (x : GeometricPoint X.1) {k : Type u} [Field k] (f : X.1 ⟶ Spec (.of k))
    (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar] (i : ℤ)
    {r s : ℕ} {ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ]}
    {σ : EtaleFundamentalGroup X.1 x →* GL (Fin s) ℚ_[ℓ]}
    (hρ : Continuous ρ) (hσ : Continuous σ)

/-- The cohomological realization is linear over the whole rational coefficient field. -/
theorem rationalIntertwinerCohomologyMap_smul (c : ℚ_[ℓ]) (A : Matrix (Fin s) (Fin r) ℚ_[ℓ])
    (hA : ∀ g, A * (ρ g).val = (σ g).val * A) :
    rationalIntertwinerCohomologyMap B X x f j kbar i hρ hσ (c • A)
        (fun g => by rw [Matrix.smul_mul, Matrix.mul_smul, hA]) =
      c • rationalIntertwinerCohomologyMap B X x f j kbar i hρ hσ A hA := by
  let α := Algebra.ofId ℚ_[ℓ] (Matrix (Fin s) (Fin s) ℚ_[ℓ])
  have hc (a : ℚ_[ℓ]) (g) : α a * (σ g).val = (σ g).val * α a :=
    Algebra.commutes a _
  let F := representationSheafCommutantCoefficientSheaf B X x σ hσ α hc
  have hmul : α c * A = c • A := by
    change (algebraMap ℚ_[ℓ] _ c) * A = _
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
  have hcoh := F.rationalRingHom_algebraMap f j kbar i ℚ_[ℓ]
    (algebraMap_conjIntegralSubring_algebraMap _ _) c
  apply LinearMap.ext
  intro v
  let w := rationalIntertwinerCohomologyMap B X x f j kbar i hρ hσ A hA v
  refine (rationalIntertwinerCohomologyMap_apply_apply B X x f j kbar i hρ hσ hσ
    A hA (α c) (hc c) (c • A) _ hmul v).symm.trans ?_
  refine (rationalRingHom_representationSheafCommutantCoefficientSheaf B X x f j kbar i
    hσ α hc c w).symm.trans ?_
  exact LinearMap.congr_fun hcoh w

/-- A linear family of rational matrices intertwining two fundamental-group
representations induces a linear family of cohomology maps. -/
def intertwinerCohomologyFamily {D : Type*} [AddCommGroup D] [Module ℚ_[ℓ] D]
    (A : D →ₗ[ℚ_[ℓ]] Matrix (Fin s) (Fin r) ℚ_[ℓ])
    (hA : ∀ z g, A z * (ρ g).val = (σ g).val * A z) :
    D →ₗ[ℚ_[ℓ]]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar
          (LAdicSheaf.representationSheaf B X x ρ hρ) i →ₗ[ℚ_[ℓ]]
        LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar
          (LAdicSheaf.representationSheaf B X x σ hσ) i) where
  toFun z := rationalIntertwinerCohomologyMap B X x f j kbar i hρ hσ (A z) (hA z)
  map_add' z z' :=
    (rationalIntertwinerCohomologyMap_congr B X x f j kbar i hρ hσ (hA _) _
      (A.map_add z z')).trans (rationalIntertwinerCohomologyMap_add B X x f j kbar i hρ hσ
        (A z) (A z') (hA z) (hA z'))
  map_smul' c z :=
    (rationalIntertwinerCohomologyMap_congr B X x f j kbar i hρ hσ (hA _) _
      (A.map_smul c z)).trans (rationalIntertwinerCohomologyMap_smul x f j kbar i hρ hσ
        c (A z) (hA z))

section Kronecker

variable {E : Type} [Field E] [Algebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    {d : ℕ} (b : Module.Basis (Fin d) ℚ_[ℓ] E)
    {ρ₁ : EtaleFundamentalGroup X.1 x →* GL (Fin r) E}
    {ρ₂ : EtaleFundamentalGroup X.1 x →* GL (Fin s) E}
    (h₁ : Continuous (restrictScalarsRep b ρ₁)) (h₂ : Continuous (restrictScalarsRep b ρ₂))

local notation "rawRep" => kroneckerRepresentation (restrictScalarsRep b ρ₁) (restrictScalarsRep b ρ₂)
local notation "rawCont" => continuous_kroneckerRepresentation _ _ h₁ h₂
local notation "smallRep" => restrictScalarsRep b (kroneckerRepresentation ρ₁ ρ₂)
local notation "smallCont" => continuous_restrictScalarsRep_kroneckerRepresentation b h₁ h₂
local notation "rawSheaf" => LAdicSheaf.representationSheaf B X x rawRep rawCont
local notation "smallSheaf" => restrictScalarsRepCoefficientSheaf B X x b
  (kroneckerRepresentation ρ₁ ρ₂) smallCont
local notation "rawHc" => LAdicSheaf.rationalGeometricCompactlySupportedCohomology
  B X ℓ f j kbar rawSheaf i
local notation "smallHc" => LAdicSheaf.rationalGeometricCompactlySupportedCohomology
  B X ℓ f j kbar (LAdicSheaf.CoefficientSheaf.toLAdicSheaf smallSheaf) i

/-- The two coefficient actions on the cohomology of the unbalanced Kronecker representation. -/
def kroneckerCohomologyAction : E ⊗[ℚ_[ℓ]] E →ₗ[ℚ_[ℓ]] Module.End ℚ_[ℓ] rawHc :=
  intertwinerCohomologyFamily x f j kbar i rawCont rawCont (balancedTensorMatrixAction b r s)
    (fun z g => balancedTensorMatrixAction_comm b (ρ₁ g).val (ρ₂ g).val z)

/-- The map on compactly supported cohomology induced by the balanced quotient of representations. -/
def balancedCohomologyProjection : rawHc →ₗ[ℚ_[ℓ]] smallHc :=
  rationalIntertwinerCohomologyMap B X x f j kbar i rawCont smallCont
    (balancedProjectionMatrix b r s) (fun g => balancedProjectionMatrix_natural b (ρ₁ g).val (ρ₂ g).val)

/-- The map on compactly supported cohomology induced by the separability splitting. -/
def balancedCohomologySection : smallHc →ₗ[ℚ_[ℓ]] rawHc :=
  rationalIntertwinerCohomologyMap B X x f j kbar i smallCont rawCont
    (balancedSectionMatrix b r s) (fun g => balancedSectionMatrix_natural b (ρ₁ g).val (ρ₂ g).val)

theorem balancedCohomologySection_projection :
    balancedCohomologySection x f j kbar i b h₁ h₂ ∘ₗ balancedCohomologyProjection x f j kbar i b h₁ h₂ =
      kroneckerCohomologyAction x f j kbar i b h₁ h₂ (coefficientDiagonal ℚ_[ℓ] E) :=
  LinearMap.ext fun v => rationalIntertwinerCohomologyMap_apply_apply B X x f j kbar i rawCont
    smallCont rawCont (balancedProjectionMatrix b r s)
    (fun g => balancedProjectionMatrix_natural b (ρ₁ g).val (ρ₂ g).val) (balancedSectionMatrix b r s)
    (fun g => balancedSectionMatrix_natural b (ρ₁ g).val (ρ₂ g).val) _
    (fun g => balancedTensorMatrixAction_comm b (ρ₁ g).val (ρ₂ g).val _)
    (balancedSectionMatrix_mul_projection b r s) v

omit [FiniteDimensional ℚ_[ℓ] E] in
theorem balancedCohomologyProjection_action (a c : E) (v : rawHc) :
    letI := (smallSheaf).rationalCohomologyModule f j kbar i E
    balancedCohomologyProjection x f j kbar i b h₁ h₂
      (kroneckerCohomologyAction x f j kbar i b h₁ h₂ (a ⊗ₜ[ℚ_[ℓ]] c) v) =
      (a * c) • balancedCohomologyProjection x f j kbar i b h₁ h₂ v := by
  let α := restrictScalarsScalarAlgHom b (r * s)
  have hα := restrictScalarsScalarAlgHom_commute b (kroneckerRepresentation ρ₁ ρ₂)
  let A := balancedTensorMatrixAction b r s (a ⊗ₜ[ℚ_[ℓ]] c)
  let P := balancedProjectionMatrix b r s
  have hA (g) : A * (rawRep g).val = (rawRep g).val * A :=
    balancedTensorMatrixAction_comm b (ρ₁ g).val (ρ₂ g).val _
  have hP (g) : P * (rawRep g).val = (smallRep g).val * P :=
    balancedProjectionMatrix_natural b (ρ₁ g).val (ρ₂ g).val
  have hcomp (g) : (α (a*c) * P) * (rawRep g).val = (smallRep g).val * (α (a*c) * P) := by
    rw [Matrix.mul_assoc, hP, ← Matrix.mul_assoc, hα, Matrix.mul_assoc]
  refine (rationalIntertwinerCohomologyMap_apply_apply B X x f j kbar i rawCont rawCont smallCont
    A hA P hP _ hcomp (balancedProjectionMatrix_scalar b r s a c) v).trans ?_
  refine (LinearMap.congr_fun (rationalIntertwinerCohomologyMap_mul B X x f j kbar i rawCont
    smallCont smallCont P hP _ (hα (a*c))) v).trans ?_
  exact (rationalRingHom_representationSheafCommutantCoefficientSheaf B X x f j kbar i
    smallCont α hα (a*c) _).symm

variable [Fintype k] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

omit [FiniteDimensional ℚ_[ℓ] E] in
theorem balancedCohomologyProjection_frobenius :
    letI := (smallSheaf).rationalCohomologyModule f j kbar i E
    letI := (smallSheaf).rationalCohomologyModule_isScalarTower f j kbar i E
      (algebraMap_conjIntegralSubring_algebraMap _ _)
    balancedCohomologyProjection x f j kbar i b h₁ h₂ ∘ₗ
      (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard rawSheaf i).hom =
      ((smallSheaf).rationalGeometricCompactlySupportedFrobenius f j kbar i E p q hcard).restrictScalars ℚ_[ℓ] ∘ₗ
        balancedCohomologyProjection x f j kbar i b h₁ h₂ :=
  LinearMap.ext fun v => rationalIntertwinerCohomologyMap_frobenius B X x f j kbar i rawCont smallCont
    p q hcard (balancedProjectionMatrix b r s) _ v

/-- A rational Künneth injection equivariant for both coefficient actions and Frobenius
descends to an injection into the cohomology of the external product over the coefficient field. -/
theorem exists_balancedKroneckerCohomology_injection {M N : Type*}
    [AddCommGroup M] [Module ℚ_[ℓ] M] [Module E M] [IsScalarTower ℚ_[ℓ] E M]
    [AddCommGroup N] [Module ℚ_[ℓ] N] [Module E N] [IsScalarTower ℚ_[ℓ] E N]
    (κ : M ⊗[ℚ_[ℓ]] N →ₗ[ℚ_[ℓ]] rawHc) (hκ : Function.Injective κ)
    (hact : ∀ (a c : E) (v : M) (w : N),
      kroneckerCohomologyAction x f j kbar i b h₁ h₂ (a ⊗ₜ[ℚ_[ℓ]] c) (κ (v ⊗ₜ[ℚ_[ℓ]] w)) =
        κ ((a • v) ⊗ₜ[ℚ_[ℓ]] (c • w)))
    (φ : Module.End E M) (ψ : Module.End E N)
    (hfr : κ ∘ₗ TensorProduct.map (φ.restrictScalars ℚ_[ℓ]) (ψ.restrictScalars ℚ_[ℓ]) =
      (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard rawSheaf i).hom ∘ₗ κ) :
    letI := (smallSheaf).rationalCohomologyModule f j kbar i E
    ∃ μ : M ⊗[E] N →ₗ[E] smallHc, Function.Injective μ ∧ μ ∘ₗ TensorProduct.map φ ψ =
      (smallSheaf).rationalGeometricCompactlySupportedFrobenius f j kbar i E p q hcard ∘ₗ μ ∧
      ∀ v w, μ (v ⊗ₜ[E] w) = balancedCohomologyProjection x f j kbar i b h₁ h₂ (κ (v ⊗ₜ[ℚ_[ℓ]] w)) := by
  let := (smallSheaf).rationalCohomologyModule f j kbar i E
  have := (smallSheaf).rationalCohomologyModule_isScalarTower f j kbar i E
    (algebraMap_conjIntegralSubring_algebraMap _ _)
  exact exists_balancedTensor_injection ℚ_[ℓ] κ hκ _ hact _ _
    (balancedCohomologySection_projection x f j kbar i b h₁ h₂)
    (balancedCohomologyProjection_action x f j kbar i b h₁ h₂) φ ψ _ _ hfr
    (balancedCohomologyProjection_frobenius x f j kbar i b h₁ h₂ p q hcard)

end Kronecker

end ZhangWeilII.Coefficients
