module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LaumonFourierRepresentationLevelIsogeny
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonAffineLineLinear

/-! # Comparing the integral lattices of a descended representation -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale

universe u

namespace Stacks.EtaleCohomology

variable (B : BigEtaleSite.{u}) (X : B.Scheme) [ConnectedSpace X.1] (x : GeometricPoint X.1)
  {ℓ : ℕ} [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.1 X.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian X.1]
  {r : ℕ} {ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ]} (hρ : Continuous ρ)
  {E : Type} [Field E] [Algebra ℚ_[ℓ] E] {d : ℕ} (b : Module.Basis (Fin d) ℚ_[ℓ] E)
  {m : ℕ} {τ : EtaleFundamentalGroup X.1 x →* GL (Fin m) E}
  (hτ : Continuous (restrictScalarsRep b τ))

/-- A rational conjugacy of the integral model of `ρ` with the restriction of scalars of `τ`
induces an isogeny. The forward map intertwines endomorphisms related by a scalar multiple
under this conjugacy. -/
theorem exists_modelLattice_isogeny
    (P : Matrix (Fin r) (Fin (m * d)) ℚ_[ℓ]) (Q : Matrix (Fin (m * d)) (Fin r) ℚ_[ℓ])
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hmonodromy : letI := compactSpace_etaleFundamentalGroup X.1 x
      ∀ g : EtaleFundamentalGroup X.1 x,
        Q * (Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := ℓ))
          (integralModel ρ hρ g)).val * P = (restrictScalarsRep b τ g).val) :
    letI := compactSpace_etaleFundamentalGroup X.1 x
    ∃ (f : LAdicSheaf.representationSheaf B X x ρ hρ ⟶
        (restrictScalarsRepCoefficientSheaf B X x b τ hτ).toLAdicSheaf)
      (g : (restrictScalarsRepCoefficientSheaf B X x b τ hτ).toLAdicSheaf ⟶
        LAdicSheaf.representationSheaf B X x ρ hρ) (M : ℕ),
      f ≫ g = (ℓ ^ M) • 𝟙 _ ∧ g ≫ f = (ℓ ^ M) • 𝟙 _ ∧
      ∀ (θ : LAdicSheaf.representationSheaf B X x ρ hρ ⟶
          LAdicSheaf.representationSheaf B X x ρ hρ)
        (o : conjIntegralSubring (representationSheafConj B X x (restrictScalarsRep b τ) hτ)
          (restrictScalarsScalarAlgHom b m)) (n : ℕ),
        Q * (PadicInt.Coe.ringHom (p := ℓ)).mapMatrix
          (representationLAdicSheafHomMatrix B X x (continuous_integralModel ρ hρ)
            (continuous_integralModel ρ hρ) θ) * P =
          (n : ℚ_[ℓ]) • restrictScalarsScalarAlgHom b m o →
        θ ≫ f = n • (f ≫ ((restrictScalarsRepCoefficientSheaf B X x b τ hτ).act o).asHom) := by
  have := compactSpace_etaleFundamentalGroup X.1 x
  let D := representationSheafConj B X x (restrictScalarsRep b τ) hτ
  let P' := P * D.val
  let Q' := D⁻¹.val * Q
  have hP'Q' : P' * Q' = 1 := by
    dsimp only [P', Q']
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D.val, D.mul_inv, Matrix.one_mul, hPQ]
  have hQ'P' : Q' * P' = 1 := by
    dsimp only [P', Q']
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQP, Matrix.one_mul, D.inv_mul]
  let ρ₀ := integralModel ρ hρ
  let τ₀ := integralModel (restrictScalarsRep b τ) hτ
  have hτ₀ (g : EtaleFundamentalGroup X.1 x) :
      (τ₀ g).val.map (PadicInt.Coe.ringHom (p := ℓ)) =
        D⁻¹.val * (restrictScalarsRep b τ g).val * D.val := by
    have hg := congrArg Units.val (map_integralModel (restrictScalarsRep b τ) hτ g)
    simp only [Units.val_mul] at hg
    exact hg
  have hmon (g : EtaleFundamentalGroup X.1 x) :
      Q' * (ρ₀ g).val.map (PadicInt.Coe.ringHom (p := ℓ)) =
        (τ₀ g).val.map (PadicInt.Coe.ringHom (p := ℓ)) * Q' := by
    have hg := hmonodromy g
    change Q * (ρ₀ g).val.map (PadicInt.Coe.ringHom (p := ℓ)) * P = _ at hg
    rw [hτ₀, ← hg]
    dsimp only [Q']
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc D.val, D.mul_inv, Matrix.one_mul,
      hPQ, Matrix.mul_one]
  have hmon' (g : EtaleFundamentalGroup X.1 x) :
      P' * (τ₀ g).val.map (PadicInt.Coe.ringHom (p := ℓ)) =
        (ρ₀ g).val.map (PadicInt.Coe.ringHom (p := ℓ)) * P' := by
    calc
      _ = P' * ((τ₀ g).val.map (PadicInt.Coe.ringHom (p := ℓ)) * Q') * P' := by
        rw [Matrix.mul_assoc P' _ P', Matrix.mul_assoc _ Q' P', hQ'P', Matrix.mul_one]
      _ = _ := by rw [← hmon, ← Matrix.mul_assoc P', hP'Q', Matrix.one_mul]
  obtain ⟨a, A, hA⟩ := exists_integral_pow_smul Q'
  obtain ⟨c, C, hC⟩ := exists_integral_pow_smul P'
  have hAρ (g : EtaleFundamentalGroup X.1 x) : A * (ρ₀ g).val = (τ₀ g).val * A := by
    apply map_padicIntCoe_injective
    simp only [Matrix.map_mul, hA, Matrix.smul_mul, Matrix.mul_smul, hmon]
  have hCτ (g : EtaleFundamentalGroup X.1 x) : C * (τ₀ g).val = (ρ₀ g).val * C := by
    apply map_padicIntCoe_injective
    simp only [Matrix.map_mul, hC, Matrix.smul_mul, Matrix.mul_smul, hmon']
  have hCA : C * A = ℓ ^ (a + c) • (1 : Matrix (Fin r) (Fin r) ℤ_[ℓ]) := by
    apply map_padicIntCoe_injective
    simp only [Matrix.map_mul, map_padicIntCoe_nsmul, hC, hA, Matrix.smul_mul, Matrix.mul_smul,
      hP'Q', Matrix.map_one _ (map_zero _) (map_one _), Nat.cast_pow, smul_smul, ← pow_add]
  have hAC : A * C = ℓ ^ (a + c) • (1 : Matrix (Fin (m * d)) (Fin (m * d)) ℤ_[ℓ]) := by
    apply map_padicIntCoe_injective
    simp only [Matrix.map_mul, map_padicIntCoe_nsmul, hC, hA, Matrix.smul_mul, Matrix.mul_smul,
      hQ'P', Matrix.map_one _ (map_zero _) (map_one _), Nat.cast_pow, smul_smul, ← pow_add,
      add_comm c a]
  let hρ₀ := continuous_integralModel ρ hρ
  let hτ₀c := continuous_integralModel (restrictScalarsRep b τ) hτ
  let e := canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x
  refine ⟨representationLAdicSheafMap B X x e hρ₀ hτ₀c A hAρ,
    representationLAdicSheafMap B X x e hτ₀c hρ₀ C hCτ, a + c,
    representationLAdicSheafMap_comp_eq_nsmul_id B X x hρ₀ hτ₀c A hAρ C hCτ _ hCA,
    representationLAdicSheafMap_comp_eq_nsmul_id B X x hτ₀c hρ₀ C hCτ A hAρ _ hAC, ?_⟩
  intro θ o n ho
  let α := restrictScalarsScalarAlgHom b m
  let S := conjIntegralLift D α o
  have hS (g : EtaleFundamentalGroup X.1 x) : S * (τ₀ g).val = (τ₀ g).val * S :=
    conjIntegralLift_mul_integralModel B X x (restrictScalarsRep b τ) hτ α
      (restrictScalarsScalarAlgHom_commute b τ) o g
  apply comp_representationLAdicSheafMap_eq_nsmul B X x hρ₀ hτ₀c θ A hAρ S hS n
  apply map_padicIntCoe_injective
  let θ' : representationLAdicSheaf B X x e ρ₀ hρ₀ ⟶
    representationLAdicSheaf B X x e ρ₀ hρ₀ := θ
  let T := representationLAdicSheafHomMatrix B X x hρ₀ hρ₀ θ'
  let R := T.map (PadicInt.Coe.ringHom (p := ℓ))
  have hSmap : S.map (PadicInt.Coe.ringHom (p := ℓ)) = D⁻¹.val * α o * D.val :=
    mapMatrix_conjIntegralLift D α o
  have hR : Q * R = (n : ℚ_[ℓ]) • (α o * Q) := by
    change Q * R * P = (n : ℚ_[ℓ]) • α o at ho
    calc
      _ = (Q * R * P) * Q := by rw [Matrix.mul_assoc (Q * R), hPQ, Matrix.mul_one]
      _ = _ := by rw [ho, Matrix.smul_mul]
  have hR' : Q' * R = (n : ℚ_[ℓ]) • (S.map (PadicInt.Coe.ringHom (p := ℓ)) * Q') := by
    calc
      _ = D⁻¹.val * (Q * R) := Matrix.mul_assoc _ _ _
      _ = (n : ℚ_[ℓ]) • (D⁻¹.val * α o * Q) := by
        rw [hR, Matrix.mul_smul, Matrix.mul_assoc]
      _ = _ := by
        rw [hSmap]
        dsimp only [Q']
        rw [Matrix.mul_assoc (D⁻¹.val * α o), ← Matrix.mul_assoc D.val, D.mul_inv, Matrix.one_mul]
  change (A * T).map (PadicInt.Coe.ringHom (p := ℓ)) =
    (n • (S * A)).map (PadicInt.Coe.ringHom (p := ℓ))
  simp only [Matrix.map_mul, map_padicIntCoe_nsmul, hA, Matrix.smul_mul, Matrix.mul_smul]
  change ((ℓ : ℚ_[ℓ]) ^ a) • (Q' * R) =
    (n : ℚ_[ℓ]) • (((ℓ : ℚ_[ℓ]) ^ a) • (S.map (PadicInt.Coe.ringHom (p := ℓ)) * Q'))
  rw [hR', smul_smul, smul_smul, mul_comm ((ℓ : ℚ_[ℓ]) ^ a)]

end Stacks.EtaleCohomology
