module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationTensor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationLevels
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LevelModuleIntertwiner
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The tensor product of finite-level matrix representations

The tensor product of the standard coordinate modules of two integral representations at
level `k` is the level module of their Kronecker representation. The coordinate pairing
intertwines monodromy and reduction.
-/

@[expose] public noncomputable section

open Matrix TensorProduct Module Stacks.EtaleCohomology
open scoped Kronecker

universe u v w

namespace ZhangWeilII.Coefficients

section Coordinates

variable (Λ : Type) [CommRing Λ] {r s : ℕ}

/-- The tensor product of the standard bases in the flattened Kronecker coordinates. -/
def kroneckerCoordinateEquiv (r s : ℕ) :
    ULift.{w} (Fin r → Λ) ⊗[Λ] ULift.{w} (Fin s → Λ) ≃ₗ[Λ]
      ULift.{w} (Fin (r * s) → Λ) :=
  (TensorProduct.congr ULift.moduleEquiv ULift.moduleEquiv).trans <|
    (((Pi.basisFun Λ (Fin r)).tensorProduct (Pi.basisFun Λ (Fin s))).reindex
      finProdFinEquiv).equivFun.trans ULift.moduleEquiv.symm

theorem kroneckerCoordinateEquiv_tmul (a : ULift.{w} (Fin r → Λ))
    (b : ULift.{w} (Fin s → Λ)) (i : Fin r) (j : Fin s) :
    (kroneckerCoordinateEquiv Λ r s (a ⊗ₜ[Λ] b)).down (finProdFinEquiv (i, j)) =
      a.down i * b.down j := by
  simp [kroneckerCoordinateEquiv, Basis.equivFun_apply,
    Basis.tensorProduct_repr_tmul_apply, mul_comm]

/-- Multiplying the two vectors by rectangular matrices acts on their tensor by the
flattened Kronecker product. -/
theorem kroneckerCoordinateEquiv_mulVec {r' s' : ℕ} (A : Matrix (Fin r') (Fin r) Λ)
    (B : Matrix (Fin s') (Fin s) Λ) (a : ULift.{w} (Fin r → Λ)) (b : ULift.{w} (Fin s → Λ)) :
    (kroneckerCoordinateEquiv.{w} Λ r' s'
      (ULift.up (A *ᵥ a.down) ⊗ₜ[Λ] ULift.up (B *ᵥ b.down))).down =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B) *ᵥ
        (kroneckerCoordinateEquiv Λ r s (a ⊗ₜ[Λ] b)).down := by
  funext ij
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective ij
  rw [kroneckerCoordinateEquiv_tmul]
  simp only [Matrix.mulVec, dotProduct]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, kroneckerCoordinateEquiv_tmul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by ac_rfl

end Coordinates

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ℓ : ℕ} [Fact ℓ.Prime] {r s : ℕ} (ρ : G →* GL (Fin r) ℤ_[ℓ])
  (hρ : Continuous ρ) (σ : G →* GL (Fin s) ℤ_[ℓ]) (hσ : Continuous σ) (k : ℕ)

/-- The universal bilinear pairing of the two level modules into their Kronecker module. -/
def levelKroneckerPairing :
    (levelModule.{v,w} ρ hρ k).obj.obj.obj.V →ₗ[ZMod (ℓ ^ k)]
      (levelModule.{v,w} σ hσ k).obj.obj.obj.V →ₗ[ZMod (ℓ ^ k)]
        (levelModule.{v,w} (kroneckerRepresentation ρ σ)
          (continuous_kroneckerRepresentation ρ σ hρ hσ) k).obj.obj.obj.V :=
  TensorProduct.curry (kroneckerCoordinateEquiv.{w} (ZMod (ℓ ^ k)) r s).toLinearMap

theorem levelKroneckerPairing_bijective :
    Function.Bijective (TensorProduct.lift (levelKroneckerPairing.{v,w} ρ hρ σ hσ k)) := by
  have eqv : TensorProduct.lift (levelKroneckerPairing.{v,w} ρ hρ σ hσ k) =
      (kroneckerCoordinateEquiv.{w} (ZMod (ℓ ^ k)) r s).toLinearMap := by ext; rfl
  rw [eqv]
  exact (kroneckerCoordinateEquiv.{w} _ r s).bijective

theorem levelKroneckerPairing_equivariant (g : G) (a b) :
    levelKroneckerPairing.{v,w} ρ hρ σ hσ k
        (((levelModule.{v,w} ρ hρ k).obj.obj.obj.ρ g).asHom.hom a)
        (((levelModule.{v,w} σ hσ k).obj.obj.obj.ρ g).asHom.hom b) =
      ((levelModule.{v,w} (kroneckerRepresentation ρ σ)
        (continuous_kroneckerRepresentation ρ σ hρ hσ) k).obj.obj.obj.ρ g).asHom.hom
          (levelKroneckerPairing ρ hρ σ hσ k a b) := by
  apply ULift.ext
  change (kroneckerCoordinateEquiv _ r s
    (ULift.up (((ρ g).val.map (PadicInt.toZModPow k)) *ᵥ a.down) ⊗ₜ
      ULift.up (((σ g).val.map (PadicInt.toZModPow k)) *ᵥ b.down))).down =
    ((kroneckerRepresentation ρ σ g).val.map (PadicInt.toZModPow k)) *ᵥ
      (kroneckerCoordinateEquiv _ r s (a ⊗ₜ b)).down
  refine (kroneckerCoordinateEquiv_mulVec.{w} _ ((ρ g).val.map (PadicInt.toZModPow k))
    ((σ g).val.map (PadicInt.toZModPow k)) a b).trans ?_
  congr 1
  ext i j
  simp [kroneckerRepresentation_val, Matrix.reindex_apply, Matrix.kroneckerMap_apply]

section CoefficientActions

variable {H : Type (u + 1)} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (α : H →* GL (Fin r) ℤ_[ℓ]) (hα : Continuous α)
  (β : H →* GL (Fin s) ℤ_[ℓ]) (hβ : Continuous β)
  (A : Matrix (Fin r) (Fin r) ℤ_[ℓ]) (hA : ∀ g, A * (α g).val = (α g).val * A)
  (C : Matrix (Fin s) (Fin s) ℤ_[ℓ]) (hC : ∀ g, C * (β g).val = (β g).val * C)

include hA hC in
omit [TopologicalSpace H] [IsTopologicalGroup H] in
theorem kronecker_commutes (g : H) :
    kroneckerMonoidHom (A, C) * (kroneckerRepresentation α β g).val =
      (kroneckerRepresentation α β g).val * kroneckerMonoidHom (A, C) := by
  change kroneckerMonoidHom (A, C) * kroneckerMonoidHom ((α g).val, (β g).val) =
    kroneckerMonoidHom ((α g).val, (β g).val) * kroneckerMonoidHom (A, C)
  rw [← map_mul, ← map_mul]
  exact congrArg kroneckerMonoidHom (Prod.ext (hA g) (hC g))

/-- The comparison at each finite level intertwines endomorphisms in both factors
with the corresponding Kronecker endomorphism. -/
theorem levelKroneckerPairing_levelModuleHom (a b) :
    levelKroneckerPairing α hα β hβ k
        ((levelModuleHom hα hα A hA k).hom.hom.hom.hom a)
        ((levelModuleHom hβ hβ C hC k).hom.hom.hom.hom b) =
      (levelModuleHom (continuous_kroneckerRepresentation α β hα hβ)
        (continuous_kroneckerRepresentation α β hα hβ) (kroneckerMonoidHom (A, C))
        (kronecker_commutes α β A hA C hC) k).hom.hom.hom.hom
          (levelKroneckerPairing α hα β hβ k a b) := by
  apply ULift.ext
  refine (kroneckerCoordinateEquiv_mulVec.{u + 1} _ (A.map (PadicInt.toZModPow k))
    (C.map (PadicInt.toZModPow k)) a b).trans ?_
  change _ = (kroneckerMonoidHom (A, C)).map (PadicInt.toZModPow k) *ᵥ (kroneckerCoordinateEquiv _ r s (a ⊗ₜ b)).down
  congr 1
  ext i j
  simp [kroneckerMonoidHom_apply, Matrix.reindex_apply, Matrix.kroneckerMap_apply]

end CoefficientActions

end ZhangWeilII.Coefficients
