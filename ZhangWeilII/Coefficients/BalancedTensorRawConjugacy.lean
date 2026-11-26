module

public import ZhangWeilII.Coefficients.BalancedTensorRep
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonAffineLineLinear
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.IntegralModel

/-! # Lattice conjugacy for a Kronecker representation

Tensoring the two changes of basis gives the change of basis from the tensor product of the
chosen integral lattices to rational Kronecker coordinates. The same matrix transports the
actions of endomorphisms on either lattice.
-/

@[expose] public noncomputable section

open Stacks.EtaleCohomology Matrix

namespace ZhangWeilII.Coefficients

variable {R S : Type*} [CommRing R] [CommRing S] {r s : ℕ}

/-- The Kronecker product of two changes of basis, in the coordinates of
`kroneckerRepresentation`. -/
def kroneckerBasisChange : GL (Fin r) R × GL (Fin s) R →* GL (Fin (r * s)) R :=
  (Units.map kroneckerMonoidHom).comp MulEquiv.prodUnits.symm.toMonoidHom

theorem map_kroneckerMonoidHom (f : R →+* S) (A : Matrix (Fin r) (Fin r) R)
    (B : Matrix (Fin s) (Fin s) R) :
    (kroneckerMonoidHom (A, B)).map f = kroneckerMonoidHom (A.map f, B.map f) := by
  ext i j
  exact f.map_mul _ _

/-- If a pair of matrices in lattice coordinates intertwines two changes of basis,
their tensor product intertwines the tensor-product change of basis. -/
theorem kroneckerBasisChange_intertwines (f : R →+* S)
    (P : GL (Fin r) S) (Q : GL (Fin s) S)
    (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin s) (Fin s) R)
    (A' : Matrix (Fin r) (Fin r) S) (B' : Matrix (Fin s) (Fin s) S)
    (ha : P.val * A.map f = A' * P.val) (hb : Q.val * B.map f = B' * Q.val) :
    (kroneckerBasisChange (P, Q)).val * (kroneckerMonoidHom (A, B)).map f =
      kroneckerMonoidHom (A', B') * (kroneckerBasisChange (P, Q)).val := by
  change kroneckerMonoidHom (P.val, Q.val) * _ = _ * kroneckerMonoidHom (P.val, Q.val)
  rw [map_kroneckerMonoidHom, ← map_mul, ← map_mul]
  exact congrArg kroneckerMonoidHom (Prod.ext ha hb)

/-- The tensor product of integral models is a lattice in the tensor product of
the rational representations, with the tensor product of the given conjugating matrices.
The two models need not use the lattice picked by `integralModel`. -/
theorem map_kroneckerRepresentation_of_lattice {G : Type*} [Group G]
    (f : R →+* S) (ρ₀ : G →* GL (Fin r) R) (σ₀ : G →* GL (Fin s) R)
    (ρ : G →* GL (Fin r) S) (σ : G →* GL (Fin s) S)
    (P : GL (Fin r) S) (Q : GL (Fin s) S)
    (hP : ∀ g, (ρ₀ g).val.map f = (P⁻¹ * ρ g * P).val)
    (hQ : ∀ g, (σ₀ g).val.map f = (Q⁻¹ * σ g * Q).val) (g : G) :
    ((kroneckerRepresentation ρ₀ σ₀) g).val.map f =
      ((kroneckerBasisChange (P, Q))⁻¹ * kroneckerRepresentation ρ σ g *
        kroneckerBasisChange (P, Q)).val := by
  change (kroneckerMonoidHom ((ρ₀ g).val, (σ₀ g).val)).map f = _
  rw [map_kroneckerMonoidHom, hP, hQ]
  change (kroneckerBasisChange ((P, Q)⁻¹ * (ρ g, σ g) * (P, Q))).val = _
  rw [map_mul, map_mul, map_inv]
  rfl

section Coefficients

open TensorProduct

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [Algebra ℚ_[ℓ] E]
    {d : ℕ} (b : Module.Basis (Fin d) ℚ_[ℓ] E)

/-- Conjugation transports the integral coefficient action to the original rational action. -/
theorem mul_map_conjIntegralLift (P : GL (Fin r) ℚ_[ℓ])
    (α : E →ₐ[ℚ_[ℓ]] Matrix (Fin r) (Fin r) ℚ_[ℓ]) (a : conjIntegralSubring P α) :
    P.val * (conjIntegralLift P α a).map (PadicInt.Coe.ringHom (p := ℓ)) = α a * P.val := by
  rw [show (conjIntegralLift P α a).map (PadicInt.Coe.ringHom (p := ℓ)) = _ from
    mapMatrix_conjIntegralLift P α a, ← Matrix.mul_assoc, ← Matrix.mul_assoc, P.mul_inv,
    Matrix.one_mul]

/-- An element of the integral coefficient ring commutes with the representation
on its stable lattice. -/
theorem conjIntegralLift_comm_of_lattice (P : GL (Fin r) ℚ_[ℓ])
    (α : E →ₐ[ℚ_[ℓ]] Matrix (Fin r) (Fin r) ℚ_[ℓ]) (a : conjIntegralSubring P α)
    (S : Matrix (Fin r) (Fin r) ℤ_[ℓ]) (T : GL (Fin r) ℚ_[ℓ])
    (hS : S.map (PadicInt.Coe.ringHom (p := ℓ)) = (P⁻¹ * T * P).val)
    (hT : α a * T.val = T.val * α a) :
    conjIntegralLift P α a * S = S * conjIntegralLift P α a := by
  apply mapMatrix_padicInt_injective
  rw [map_mul, map_mul, mapMatrix_conjIntegralLift,
    show (PadicInt.Coe.ringHom (p := ℓ)).mapMatrix S = _ from hS]
  simp only [Units.val_mul, conj_mul_conj, hT]

/-- The two integral coefficient actions on the tensor of the chosen lattices become
the action of the pure tensor of scalars on the raw rational representation. -/
theorem kroneckerBasisChange_integralAction
    (P : GL (Fin (r * d)) ℚ_[ℓ]) (Q : GL (Fin (s * d)) ℚ_[ℓ])
    (a : conjIntegralSubring P (restrictScalarsScalarAlgHom b r))
    (c : conjIntegralSubring Q (restrictScalarsScalarAlgHom b s)) :
    (kroneckerBasisChange (P, Q)).val * (kroneckerMonoidHom
      (conjIntegralLift P (restrictScalarsScalarAlgHom b r) a,
       conjIntegralLift Q (restrictScalarsScalarAlgHom b s) c)).map (PadicInt.Coe.ringHom (p := ℓ)) =
    balancedTensorMatrixAction b r s ((a : E) ⊗ₜ[ℚ_[ℓ]] (c : E)) * (kroneckerBasisChange (P, Q)).val := by
  rw [balancedTensorMatrixAction_tmul]
  exact kroneckerBasisChange_intertwines _ _ _ _ _ _ _ (mul_map_conjIntegralLift _ _ a)
    (mul_map_conjIntegralLift _ _ c)

end Coefficients

end ZhangWeilII.Coefficients
