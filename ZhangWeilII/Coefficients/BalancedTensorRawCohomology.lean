module

public import ZhangWeilII.Coefficients.BalancedTensorRaw
public import ZhangWeilII.Coefficients.BalancedTensorRawModelCohomology

/-! # Comparing compactly supported cohomology of a geometric tensor and its rational representation -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology TensorProduct Matrix

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify
  compactSpace_etaleFundamentalGroup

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
local notation "rawCont" => continuous_kroneckerRepresentation (restrictScalarsRep b ρ) (restrictScalarsRep b σ) hρ hσ
local notation "rawSheaf" => LAdicSheaf.representationSheaf B X x rawRep rawCont
local notation "latticeRep" => kroneckerRepresentation L M
local notation "latticeCont" => continuous_kroneckerRepresentation L M hL hM
local notation "actL" => conjIntegralLift P (restrictScalarsScalarAlgHom b r)
local notation "actM" => conjIntegralLift Q (restrictScalarsScalarAlgHom b s)

/-- An equivariant isomorphism from a geometric sheaf to the tensor of two integral
representation lattices identifies its compactly supported cohomology with that of
the rational Kronecker representation. The identification commutes with Frobenius
and with the separate scalar actions on the tensor. -/
theorem exists_tensorSheafCohomologyEquiv_of_lattice
    (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
    {F : LAdicSheaf.{u,u+1} B X ℓ}
    (uF : F ≅ integralRepresentationSheaf B X x latticeRep latticeCont)
    (T : conjIntegralSubring P (restrictScalarsScalarAlgHom b r) →
      conjIntegralSubring Q (restrictScalarsScalarAlgHom b s) → (F ⟶ F))
    (hnat : ∀ a c, T a c ≫ uF.hom = uF.hom ≫ integralRepresentationEnd B X x latticeCont
      (kroneckerMonoidHom (actL a, actM c)) (integralKroneckerScalar_comm b x P Q hP hQ a c)) :
    ∃ e : LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i ≃ₗ[ℚ_[ℓ]]
          LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar rawSheaf i,
      (∀ v, e ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard F i).hom v) =
        (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard rawSheaf i).hom (e v)) ∧
      ∀ a c v, e (hcMap f j kbar (T a c) i v) =
        kroneckerCohomologyAction x f j kbar i b hρ hσ ((a : E) ⊗ₜ[ℚ_[ℓ]] (c : E)) (e v) := by
  obtain ⟨e, hfr, hsc⟩ := exists_kroneckerCohomologyEquiv_of_lattice b x f j kbar i hρ hσ hL hM
    P Q hP hQ p q hcard
  let d := LAdicIsogeny.ofIso uF
  let e₀ := d.hcEquiv f j kbar i
  refine ⟨e₀.trans e, fun v => (congrArg e (d.hcEquiv_frobHc_apply f j kbar i p q hcard v)).trans
    (hfr _), fun a c v => ?_⟩
  have h := congrArg (fun t => (rationalLim.{u+1} (ℓ := ℓ)).map
    (LAdicSheaf.geometricCompactlySupportedCohomologySystemMap f j kbar t i)) (hnat a c)
  simp only [LAdicSheaf.geometricCompactlySupportedCohomologySystemMap_comp, Functor.map_comp] at h
  exact (congrArg e (ConcreteCategory.congr_hom h v)).trans (hsc a c (e₀ v))

end ZhangWeilII.Coefficients
