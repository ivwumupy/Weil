module

public import ZhangWeilII.Coefficients.BalancedTensorRawComparison
public import ZhangWeilII.Coefficients.BalancedTensorRawHom
public import ZhangWeilII.Coefficients.BalancedTensorRawTower
public import ZhangWeilII.Coefficients.BalancedTensorRawStalk
public import ZhangWeilII.Coefficients.BalancedTensorRawLevel
public import ZhangWeilII.Coefficients.BalancedTensorRawNaturality

/-! # The geometric tensor sheaf of two integral representations

The tower constructed from the tensor products of sheaves at finite levels is isomorphic
to the integral representation sheaf of the Kronecker product. The same isomorphism
intertwines the integral monodromy commutants of both factors simultaneously.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology

namespace ZhangWeilII.Coefficients

universe u

attribute [local instance] hasSheafify_smallEtaleTopology_moduleCat Sheaf.monoidalCategory
  isMonoidal_W_etaleModules moduleCat_hasLimitsOfSize isRightAdjoint_sheafPushforwardContinuous
  hasWeakSheafify_over hasWeakSheafify

variable (B : BigEtaleSite.{u}) (X : B.Scheme) [ConnectedSpace X.1] [IsNoetherian X.1]
  (x : GeometricPoint X.1) {ℓ : ℕ} [Fact ℓ.Prime] {r s : ℕ}
  (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℤ_[ℓ]) (hρ : Continuous ρ)
  (σ : EtaleFundamentalGroup X.1 x →* GL (Fin s) ℤ_[ℓ]) (hσ : Continuous σ)

local notation "Sh" => integralRepresentationSheaf B X x
local notation "act" => integralRepresentationEnd B X x
local notation "lis" => representationLAdicSheaf_isLisse B X x
  (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x)
local notation "τ" => kroneckerRepresentation ρ σ
local notation "hτ" => continuous_kroneckerRepresentation ρ σ hρ hσ

/-- The geometric tensor sheaf is the Kronecker representation sheaf, compatibly
with every pair of integral endomorphisms of the two representations. -/
theorem exists_tensorSheaf_kroneckerRepresentation_iso :
    ∃ e : tensorSheaf (Sh ρ hρ) (Sh σ hσ) (lis ρ hρ) (lis σ hσ) ≅ Sh τ hτ,
      ∀ (A : Matrix (Fin r) (Fin r) ℤ_[ℓ]) (hA : ∀ g, A * (ρ g).val = (ρ g).val * A)
        (C : Matrix (Fin s) (Fin s) ℤ_[ℓ]) (hC : ∀ g, C * (σ g).val = (σ g).val * C),
        tensorSheafMap (lis ρ hρ) (lis ρ hρ) (lis σ hσ) (lis σ hσ)
          (act hρ A hA) (act hσ C hC) ≫ e.hom =
          e.hom ≫ act hτ (kroneckerMonoidHom (A, C)) (kronecker_commutes ρ σ A hA C hC) := by
  let I := {A : Matrix (Fin r) (Fin r) ℤ_[ℓ] // ∀ g, A * (ρ g).val = (ρ g).val * A} ×
    {C : Matrix (Fin s) (Fin s) ℤ_[ℓ] // ∀ g, C * (σ g).val = (σ g).val * C}
  let F := tensorSheaf (Sh ρ hρ) (Sh σ hσ) (lis ρ hρ) (lis σ hσ)
  let G := Sh τ hτ
  let a (i : I) : F ⟶ F := tensorSheafMap (lis ρ hρ) (lis ρ hρ) (lis σ hσ) (lis σ hσ)
    (act hρ i.1.val i.1.property) (act hσ i.2.val i.2.property)
  let b (i : I) : G ⟶ G := act hτ (kroneckerMonoidHom (i.1.val, i.2.val))
    (kronecker_commutes ρ σ i.1.val i.1.property i.2.val i.2.property)
  have hF : F.IsLisse := isLisse_tensorSheaf _ _ _ _
  obtain ⟨e, he⟩ := exists_towerIso_of_equivariant_levelIso
    (LAdicSheaf.padicTower_isStrict B X ℓ F) (LAdicSheaf.padicTower_isStrict B X ℓ G)
    (fun i => LAdicSheaf.padicTowerMap (a i)) (fun i => LAdicSheaf.padicTowerMap (b i))
    (finite_hom_padicTower_of_isLisse x F G hF (lis τ hτ)) (by
      intro n
      let μ := levelKroneckerPairing.{u+1,u+1} ρ hρ σ hσ (n+1)
      let hμ := levelKroneckerPairing_equivariant.{u+1,u+1} ρ hρ σ hσ (n+1)
      let m := lisseEtaleSheafTensorHom B X x (ZMod (ℓ ^ (n+1))) μ hμ
      have : IsIso m := isIso_lisseEtaleSheafTensorHom_of_bijective B X x _ μ hμ
        (levelKroneckerPairing_bijective ρ hρ σ hσ _)
      refine ⟨rawTensorTowerLevelIso B X x ρ hρ σ hσ τ hτ n (asIso m), fun i => ?_⟩
      apply rawTensorTowerLevelIso_natural B X x ρ hρ σ hσ τ hτ n (asIso m)
        i.1.val i.1.property i.2.val i.2.property
        (kroneckerMonoidHom (i.1.val, i.2.val))
        (kronecker_commutes ρ σ i.1.val i.1.property i.2.val i.2.property)
      exact lisseEtaleSheafTensorHom_natural B X x _ μ hμ _ _ _ μ hμ
        (levelKroneckerPairing_levelModuleHom (n+1) ρ hρ σ hσ i.1.val i.1.property i.2.val i.2.property))
  refine ⟨isoOfPadicTower e, fun A hA C hC => LAdicSheaf.padicTowerMap_injective ?_⟩
  simpa only [LAdicSheaf.padicTowerMap_comp, padicTowerMap_isoOfPadicTower_hom]
    using he (⟨⟨A, hA⟩, ⟨C, hC⟩⟩ : I)

end ZhangWeilII.Coefficients
