module

public import ZhangWeilII.Coefficients.BalancedTensorCohomology
public import ZhangWeilII.Coefficients.BalancedTensorRawConjugacy
public import ZhangWeilII.Coefficients.BalancedTensorRawIsogenyCohomology

/-! # Cohomology of the tensor product of stable lattices -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology TensorProduct Matrix

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  ZhangWeilII.isRightAdjoint_sheafPushforwardContinuous ZhangWeilII.hasWeakSheafify_over
  ZhangWeilII.hasWeakSheafify compactSpace_etaleFundamentalGroup

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [Algebra ℚ_[ℓ] E]
  {d r s : ℕ} (b : Module.Basis (Fin d) ℚ_[ℓ] E)
  {B : BigEtaleSite.{u}} {X : B.Scheme} [ConnectedSpace X.1] [IsNoetherian X.1]
  (x : GeometricPoint X.1) {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar] (i : ℤ)
  {ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) E} {σ : EtaleFundamentalGroup X.1 x →* GL (Fin s) E}
  (hρ : Continuous (restrictScalarsRep b ρ)) (hσ : Continuous (restrictScalarsRep b σ))
  {L : EtaleFundamentalGroup X.1 x →* GL (Fin (r * d)) ℤ_[ℓ]}
  {M : EtaleFundamentalGroup X.1 x →* GL (Fin (s * d)) ℤ_[ℓ]} (hL : Continuous L) (hM : Continuous M)
  (P : GL (Fin (r * d)) ℚ_[ℓ]) (Q : GL (Fin (s * d)) ℚ_[ℓ])
  (hP : ∀ g, (L g).val.map (PadicInt.Coe.ringHom (p := ℓ)) = (P⁻¹ * restrictScalarsRep b ρ g * P).val)
  (hQ : ∀ g, (M g).val.map (PadicInt.Coe.ringHom (p := ℓ)) = (Q⁻¹ * restrictScalarsRep b σ g * Q).val)

local notation "rawRep" => kroneckerRepresentation (restrictScalarsRep b ρ) (restrictScalarsRep b σ)
local notation "rawCont" => continuous_kroneckerRepresentation _ _ hρ hσ
local notation "rawSheaf" => LAdicSheaf.representationSheaf B X x rawRep rawCont
local notation "latticeRep" => kroneckerRepresentation L M
local notation "latticeCont" => continuous_kroneckerRepresentation L M hL hM
local notation "latticeSheaf" => representationLAdicSheaf B X x
  (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x) latticeRep latticeCont
local notation "HC" => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar
local notation "actL" => conjIntegralLift P (restrictScalarsScalarAlgHom b r)
local notation "actM" => conjIntegralLift Q (restrictScalarsScalarAlgHom b s)

omit [AlgebraicGeometry.IsNoetherian X.1] in
include hP hQ in
/-- The integral coefficient endomorphisms on both factors give an endomorphism of
the integral tensor product representation. -/
theorem integralKroneckerScalar_comm
    (a : conjIntegralSubring P (restrictScalarsScalarAlgHom b r))
    (c : conjIntegralSubring Q (restrictScalarsScalarAlgHom b s)) (g : EtaleFundamentalGroup X.1 x) :
    kroneckerMonoidHom (actL a, actM c) * (latticeRep g).val =
      (latticeRep g).val * kroneckerMonoidHom (actL a, actM c) := by
  change kroneckerMonoidHom _ * kroneckerMonoidHom ((L g).val, (M g).val) =
    kroneckerMonoidHom ((L g).val, (M g).val) * kroneckerMonoidHom _
  rw [← map_mul, ← map_mul]
  exact congrArg kroneckerMonoidHom (Prod.ext
    (conjIntegralLift_comm_of_lattice P _ a _ _ (hP g) (restrictScalarsScalarAlgHom_commute b ρ a g))
    (conjIntegralLift_comm_of_lattice Q _ c _ _ (hQ g) (restrictScalarsScalarAlgHom_commute b σ c g)))

/-- The raw tensor product of the two stable lattices realizes the raw rational Kronecker
representation on compactly supported cohomology. The isomorphism intertwines Frobenius
and the action of each pair of integral coefficients with its rational tensor action. -/
theorem exists_kroneckerCohomologyEquiv_of_lattice
    (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q) :
    ∃ e : HC latticeSheaf i ≃ₗ[ℚ_[ℓ]] HC rawSheaf i,
      (∀ v, e ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar
        p q hcard latticeSheaf i).hom v) = (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
          B X ℓ f j kbar p q hcard rawSheaf i).hom (e v)) ∧
      ∀ (a : conjIntegralSubring P (restrictScalarsScalarAlgHom b r))
        (c : conjIntegralSubring Q (restrictScalarsScalarAlgHom b s))
        (v : HC latticeSheaf i),
        e (integralIntertwinerCohomologyMap B X x f j kbar i latticeCont latticeCont
          (kroneckerMonoidHom (actL a, actM c)) (integralKroneckerScalar_comm b x P Q hP hQ a c) v) =
          kroneckerCohomologyAction x f j kbar i b hρ hσ ((a : E) ⊗ₜ[ℚ_[ℓ]] (c : E)) (e v) := by
  obtain ⟨e, he, hcoeff⟩ := exists_cohomologyEquiv_of_integralConjugacy x f j kbar i
    latticeCont rawCont (kroneckerBasisChange (P, Q))
    (map_kroneckerRepresentation_of_lattice _ _ _ _ _ P Q hP hQ) p q hcard
  refine ⟨e, he, fun a c v => ?_⟩
  exact hcoeff _ (integralKroneckerScalar_comm b x P Q hP hQ a c) (balancedTensorMatrixAction b r s ((a : E) ⊗ₜ[ℚ_[ℓ]] (c : E)))
    (fun g => balancedTensorMatrixAction_comm b (ρ g).val (σ g).val _)
    (kroneckerBasisChange_integralAction b P Q a c) v

end ZhangWeilII.Coefficients
