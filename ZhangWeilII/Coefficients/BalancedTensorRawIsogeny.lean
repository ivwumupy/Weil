module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LaumonFourierRepresentationLevelIsogeny
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafRationalIntertwiner

/-! # Isogeny from a specified lattice to the chosen representation sheaf -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology

universe u

namespace ZhangWeilII.Coefficients

variable (B : BigEtaleSite.{u}) (X : B.Scheme) [ConnectedSpace X.1] (x : GeometricPoint X.1)
  {ℓ r : ℕ} [Fact ℓ.Prime]

/-- Clearing denominators of a change of lattice and its inverse gives integral intertwiners.
The formulas for their rational matrices retain the chosen conjugacy. -/
theorem exists_integralModel_intertwiners_of_conjugacy
    (ρ₀ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℤ_[ℓ])
    (τ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ]) (hτ : Continuous τ)
    (D : GL (Fin r) ℚ_[ℓ])
    (hD : ∀ g, (ρ₀ g).val.map (PadicInt.Coe.ringHom (p := ℓ)) = (D⁻¹ * τ g * D).val) :
    letI := compactSpace_etaleFundamentalGroup X.1 x
    let C := (representationSheafConj B X x τ hτ)⁻¹ * D
    ∃ (a b : ℕ) (L T : Matrix (Fin r) (Fin r) ℤ_[ℓ]),
      (∀ g, L * (ρ₀ g).val = (integralModel τ hτ g).val * L) ∧
      (∀ g, T * (integralModel τ hτ g).val = (ρ₀ g).val * T) ∧
      T * L = ℓ ^ (a + b) • 1 ∧ L * T = ℓ ^ (a + b) • 1 ∧
      L.map (PadicInt.Coe.ringHom (p := ℓ)) = ((ℓ : ℚ_[ℓ]) ^ a) • C.val ∧
      T.map (PadicInt.Coe.ringHom (p := ℓ)) = ((ℓ : ℚ_[ℓ]) ^ b) • C⁻¹.val := by
  have := compactSpace_etaleFundamentalGroup X.1 x
  let P := representationSheafConj B X x τ hτ
  let C := P⁻¹ * D
  have hmon (g) : C.val * (ρ₀ g).val.map (PadicInt.Coe.ringHom (p := ℓ)) =
      (integralModel τ hτ g).val.map (PadicInt.Coe.ringHom (p := ℓ)) * C.val := by
    rw [hD, map_integralModel_representationSheafConj B X x]
    exact congrArg Units.val (show C * (D⁻¹ * τ g * D) = (P⁻¹ * τ g * P) * C by
      simp [C, mul_assoc])
  have hinv (g) : C⁻¹.val * (integralModel τ hτ g).val.map (PadicInt.Coe.ringHom (p := ℓ)) =
      (ρ₀ g).val.map (PadicInt.Coe.ringHom (p := ℓ)) * C⁻¹.val := by
    rw [hD, map_integralModel_representationSheafConj B X x]
    exact congrArg Units.val (show C⁻¹ * (P⁻¹ * τ g * P) = (D⁻¹ * τ g * D) * C⁻¹ by
      simp [C, mul_assoc])
  obtain ⟨a, L, hL⟩ := exists_integral_pow_smul C.val
  obtain ⟨b, T, hT⟩ := exists_integral_pow_smul C⁻¹.val
  refine ⟨a, b, L, T, fun g => ?_, fun g => ?_, ?_, ?_, hL, hT⟩
  all_goals apply map_padicIntCoe_injective
  · simp only [Matrix.map_mul, hL, Matrix.smul_mul, Matrix.mul_smul, hmon]
  · simp only [Matrix.map_mul, hT, Matrix.smul_mul, Matrix.mul_smul, hinv]
  · simp only [Matrix.map_mul, map_padicIntCoe_nsmul, hT, hL, Matrix.smul_mul,
      Matrix.mul_smul, C.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), Nat.cast_pow,
      smul_smul, ← pow_add]
  · simp only [Matrix.map_mul, map_padicIntCoe_nsmul, hT, hL, Matrix.smul_mul,
      Matrix.mul_smul, C.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), Nat.cast_pow,
      smul_smul, ← pow_add, add_comm b a]

end ZhangWeilII.Coefficients
