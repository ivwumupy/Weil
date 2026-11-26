module

public import ZhangWeilII.Coefficients.BalancedTensorRawIsogeny
public import ZhangWeilII.Main.Instances

/-! # Rational cohomology and a change of stable lattice

A pair of integral intertwiners whose two composites are multiplication by a power of
`ℓ` induces an isomorphism on rational compactly supported cohomology. The isomorphism
commutes with Frobenius and carries a lattice endomorphism to a rational endomorphism
when their matrices agree under the lattice comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Matrix

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  ZhangWeilII.isRightAdjoint_sheafPushforwardContinuous ZhangWeilII.hasWeakSheafify_over
  ZhangWeilII.hasWeakSheafify compactSpace_etaleFundamentalGroup

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {B : BigEtaleSite.{u}} {X : B.Scheme} [ConnectedSpace X.1] [IsNoetherian X.1]
  (x : GeometricPoint X.1) {k : Type u} [Field k] (f : X.1 ⟶ Spec (.of k))
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar] (i : ℤ)
  {r s : ℕ} {ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℤ_[ℓ]}
  {σ : EtaleFundamentalGroup X.1 x →* GL (Fin s) ℤ_[ℓ]} (hρ : Continuous ρ) (hσ : Continuous σ)

private theorem cohomologyMap_comp_of_smul_one
    (M : Matrix (Fin s) (Fin r) ℤ_[ℓ]) (hM : ∀ g, M * (ρ g).val = (σ g).val * M)
    (N : Matrix (Fin r) (Fin s) ℤ_[ℓ]) (hN : ∀ g, N * (σ g).val = (ρ g).val * N)
    (a : ℕ) (hNM : N * M = a • 1) :
    integralIntertwinerCohomologyMap B X x f j kbar i hσ hρ N hN ∘ₗ
      integralIntertwinerCohomologyMap B X x f j kbar i hρ hσ M hM =
        (a : ℚ_[ℓ]) • LinearMap.id := by
  rw [← integralIntertwinerCohomologyMap_mul]
  have h := hNM.trans (Nat.cast_smul_eq_nsmul ℤ_[ℓ] a _).symm
  exact (integralIntertwinerCohomologyMap_congr B X x f j kbar i hρ hρ _ _ h).trans
    ((integralIntertwinerCohomologyMap_natCast_smul B X x f j kbar i hρ hρ a 1
      (fun _ => by rw [Matrix.one_mul, Matrix.mul_one])).trans
      (congrArg ((a : ℚ_[ℓ]) • ·) (integralIntertwinerCohomologyMap_one B X x f j kbar i hρ)))

/-- A lattice isogeny induces a bijection on rational compactly supported cohomology. -/
theorem integralIntertwinerCohomologyMap_bijective_of_isogeny
    (M : Matrix (Fin s) (Fin r) ℤ_[ℓ]) (hM : ∀ g, M * (ρ g).val = (σ g).val * M)
    (N : Matrix (Fin r) (Fin s) ℤ_[ℓ]) (hN : ∀ g, N * (σ g).val = (ρ g).val * N)
    (a : ℕ) (ha : a ≠ 0) (hNM : N * M = a • 1) (hMN : M * N = a • 1) :
    Function.Bijective (integralIntertwinerCohomologyMap B X x f j kbar i hρ hσ M hM) := by
  have left := cohomologyMap_comp_of_smul_one x f j kbar i hρ hσ M hM N hN a hNM
  have right := cohomologyMap_comp_of_smul_one x f j kbar i hσ hρ N hN M hM a hMN
  have ha' : (a : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 ha
  constructor
  · intro v w hv
    have hh := congrArg (integralIntertwinerCohomologyMap B X x f j kbar i hσ hρ N hN) hv
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, left] at hh
    exact (smul_right_injective _ ha') hh
  · intro w
    use (a : ℚ_[ℓ])⁻¹ • integralIntertwinerCohomologyMap B X x f j kbar i hσ hρ N hN w
    rw [map_smul, ← LinearMap.comp_apply, right, LinearMap.smul_apply, LinearMap.id_apply,
      smul_smul, inv_mul_cancel₀ ha', one_smul]

variable {τ : EtaleFundamentalGroup X.1 x →* GL (Fin s) ℚ_[ℓ]} (hτ : Continuous τ)

local notation "coeffMap" => PadicInt.Coe.ringHom (p := ℓ)
local notation "τ₀" => integralModel τ hτ
local notation "hτ₀" => continuous_integralModel τ hτ

/-- An integral intertwiner carries a lattice endomorphism to the specified rational one
whenever the matrices commute after passing to rational coordinates in the target lattice. -/
theorem integralIntertwinerCohomologyMap_comm_rational
    (M : Matrix (Fin s) (Fin r) ℤ_[ℓ]) (hM : ∀ g, M * (ρ g).val = (τ₀ g).val * M)
    (S : Matrix (Fin r) (Fin r) ℤ_[ℓ]) (hS : ∀ g, S * (ρ g).val = (ρ g).val * S)
    (T : Matrix (Fin s) (Fin s) ℚ_[ℓ]) (hT : ∀ g, T * (τ g).val = (τ g).val * T)
    (hcomm : M.map coeffMap * S.map coeffMap =
      rationalIntertwinerConj B X x hτ hτ T * M.map coeffMap) :
    integralIntertwinerCohomologyMap B X x f j kbar i hρ hτ₀ M hM ∘ₗ
      integralIntertwinerCohomologyMap B X x f j kbar i hρ hρ S hS =
    rationalIntertwinerCohomologyMap B X x f j kbar i hτ hτ T hT ∘ₗ
      integralIntertwinerCohomologyMap B X x f j kbar i hρ hτ₀ M hM := by
  let a := rationalIntertwinerExp B X x hτ hτ T
  let L := rationalIntertwinerLift B X x hτ hτ T
  have hLmap := map_rationalIntertwinerLift B X x hτ hτ T
  have hL := intertwines_of_map_eq_pow_smul B X x hτ hτ T hT _ _ hLmap
  have hmat : (((ℓ ^ a : ℕ) : ℤ_[ℓ]) • (M * S)) = L * M := by
    apply Matrix.map_injective (f := coeffMap) (fun _ _ h => PadicInt.ext h)
    change (((ℓ ^ a : ℕ) : ℤ_[ℓ]) • (M * S)).map coeffMap = (L * M).map coeffMap
    change L.map coeffMap = ((ℓ : ℚ_[ℓ]) ^ a) • _ at hLmap
    rw [Matrix.map_mul, hLmap, Matrix.smul_mul, ← hcomm, ← Matrix.map_mul]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast, Nat.cast_pow]
  have hprod (g) : M * S * (ρ g).val = (τ₀ g).val * (M * S) := by
    rw [Matrix.mul_assoc, hS, ← Matrix.mul_assoc, hM, Matrix.mul_assoc]
  have hc := integralIntertwinerCohomologyMap_congr B X x f j kbar i hρ hτ₀
    (fun g => by rw [Matrix.smul_mul, Matrix.mul_smul, hprod])
    (fun g => by rw [Matrix.mul_assoc, hM, ← Matrix.mul_assoc, hL, Matrix.mul_assoc]) hmat
  rw [integralIntertwinerCohomologyMap_natCast_smul B X x f j kbar i hρ hτ₀ (ℓ ^ a) (M * S) hprod, integralIntertwinerCohomologyMap_mul
    B X x f j kbar i hρ hρ hτ₀ S hS M hM, integralIntertwinerCohomologyMap_mul
    B X x f j kbar i hρ hτ₀ hτ₀ M hM L hL,
    integralIntertwinerCohomologyMap_eq_smul_rationalIntertwinerCohomologyMap
      B X x f j kbar i hτ hτ T hT a L hLmap hL, LinearMap.smul_comp, Nat.cast_pow] at hc
  exact eq_of_pow_smul_eq_pow_smul a hc

section Conjugacy

variable [Fintype k] {τ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ]} (hτ : Continuous τ)

local notation "sourceSheaf" => representationLAdicSheaf B X x
  (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x) ρ hρ
local notation "targetSheaf" => LAdicSheaf.representationSheaf B X x τ hτ
local notation "HC" => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar

/-- A rational conjugacy of a stable lattice with a representation induces a single
Frobenius-equivariant cohomology isomorphism for all compatible endomorphisms. -/
theorem exists_cohomologyEquiv_of_integralConjugacy (D : GL (Fin r) ℚ_[ℓ])
    (hD : ∀ g, (ρ g).val.map coeffMap = (D⁻¹ * τ g * D).val)
    (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q) :
    ∃ e : HC sourceSheaf i ≃ₗ[ℚ_[ℓ]] HC targetSheaf i,
      (∀ v, e ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar
        p q hcard sourceSheaf i).hom v) =
          (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar
            p q hcard targetSheaf i).hom (e v)) ∧
      ∀ (S : Matrix (Fin r) (Fin r) ℤ_[ℓ]) (hS : ∀ g, S * (ρ g).val = (ρ g).val * S)
        (T : Matrix (Fin r) (Fin r) ℚ_[ℓ]) (hT : ∀ g, T * (τ g).val = (τ g).val * T),
        D.val * S.map coeffMap = T * D.val →
        ∀ v, e (integralIntertwinerCohomologyMap B X x f j kbar i hρ hρ S hS v) =
          rationalIntertwinerCohomologyMap B X x f j kbar i hτ hτ T hT (e v) := by
  obtain ⟨a, b, M, N, hM, hN, hNM, hMN, hMmap, -⟩ :=
    exists_integralModel_intertwiners_of_conjugacy B X x ρ τ hτ D hD
  let hc := continuous_integralModel τ hτ
  let e := LinearEquiv.ofBijective
    (integralIntertwinerCohomologyMap B X x f j kbar i hρ hc M hM)
    (integralIntertwinerCohomologyMap_bijective_of_isogeny x f j kbar i hρ hc M hM N hN _
      (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero) hNM hMN)
  refine ⟨e, integralIntertwinerCohomologyMap_frobenius B X x f j kbar i hρ hc p q hcard M hM, ?_⟩
  intro S hS T hT hact v
  apply LinearMap.congr_fun (integralIntertwinerCohomologyMap_comm_rational
    x f j kbar i hρ hτ M hM S hS T hT ?_) v
  let P := representationSheafConj B X x τ hτ
  rw [hMmap, Matrix.smul_mul, Matrix.mul_smul]
  change _ • ((P⁻¹.val * D.val) * S.map coeffMap) =
    _ • ((P⁻¹.val * T * P.val) * (P⁻¹.val * D.val))
  rw [Matrix.mul_assoc, hact]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P.val P⁻¹.val, P.mul_inv, Matrix.one_mul]

end Conjugacy

end ZhangWeilII.Coefficients
