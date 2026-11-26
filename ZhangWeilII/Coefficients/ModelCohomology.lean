module

public import ZhangWeilII.Coefficients.ModelLattice
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseCoefficientRepresentation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationCoefficientLatticeChange

/-! # A coefficient-compatible isogeny to the descended representation sheaf -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology

universe u

namespace ZhangWeilII.Coefficients

section

variable {C : Type*} [Category* C] [Preadditive C] {X Y Z : C}
  {φ : X ⟶ Y} {ψ : Y ⟶ X} {f : Y ⟶ Z} {g : Z ⟶ Y} {ℓ N M : ℕ}

private theorem model_isogeny_composites (hφψ : φ ≫ ψ = (ℓ ^ N) • 𝟙 _)
    (hψφ : ψ ≫ φ = (ℓ ^ N) • 𝟙 _) (hfg : f ≫ g = (ℓ ^ M) • 𝟙 _)
    (hgf : g ≫ f = (ℓ ^ M) • 𝟙 _) :
    ((ℓ ^ N) • (φ ≫ f)) ≫ (g ≫ ψ) = (ℓ ^ (N + M + N)) • 𝟙 _ ∧
      (g ≫ ψ) ≫ ((ℓ ^ N) • (φ ≫ f)) = (ℓ ^ (N + M + N)) • 𝟙 _ := by
  constructor
  · simp only [Preadditive.nsmul_comp, Category.assoc, reassoc_of% hfg,
      Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, hφψ, smul_smul, pow_add,
      mul_assoc]
  · simp only [Preadditive.comp_nsmul, Category.assoc, reassoc_of% hψφ,
      Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, hgf, smul_smul, pow_add,
      mul_comm]

private theorem model_isogeny_intertwines (hφψ : φ ≫ ψ = (ℓ ^ N) • 𝟙 _)
    {a : X ⟶ X} {b : Z ⟶ Z}
    (h : (ψ ≫ a ≫ φ) ≫ f = (ℓ ^ N) • (f ≫ b)) :
    ((ℓ ^ N) • (φ ≫ f)) ≫ b = a ≫ ((ℓ ^ N) • (φ ≫ f)) := by
  have hh := congrArg (φ ≫ ·) h
  simpa only [Category.assoc, reassoc_of% hφψ, Preadditive.nsmul_comp, Category.id_comp,
    Preadditive.comp_nsmul] using hh.symm

end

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
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] (F : LAdicSheaf.CoefficientSheaf B X ℓ O)
  {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ)
  (φ : F.toLAdicSheaf ⟶ LAdicSheaf.representationSheaf B X x ρ hρ)
  (ψ : LAdicSheaf.representationSheaf B X x ρ hρ ⟶ F.toLAdicSheaf)
  (N : ℕ) (hφψ : φ ≫ ψ = (ℓ ^ N) • 𝟙 _) (hψφ : ψ ≫ φ = (ℓ ^ N) • 𝟙 _)
  (E : Type) [Field E] [Algebra ℚ_[ℓ] E] [Algebra O E]
  [IsLocalization (Submonoid.powers (ℓ : O)) E]
  (hOE : ∀ c : ℤ_[ℓ], algebraMap O E (algebraMap ℤ_[ℓ] O c) = algebraMap ℚ_[ℓ] E c)
  {d : ℕ} (b : Module.Basis (Fin d) ℚ_[ℓ] E) {m : ℕ}
  (τ : EtaleFundamentalGroup X.1 x →* GL (Fin m) E) (hcont : Continuous (restrictScalarsRep b τ))

/-- The representation descended from a lisse sheaf yields a coefficient-compatible isogeny.
Its induced maps on rational compactly supported cohomology are thus inverse up to a power
of ℓ and linear over the coefficient field. -/
theorem exists_model_isogeny
    (P : Matrix (Fin r) (Fin (m * d)) ℚ_[ℓ]) (Q : Matrix (Fin (m * d)) (Fin r) ℚ_[ℓ])
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hα : ∀ e : E, Q * isogenyCoefficientAlgHom B X x F ρ hρ φ ψ N E hφψ hψφ hOE e * P =
      restrictScalarsMatrix b (Matrix.scalar (Fin m) e))
    (hτ : haveI := compactSpace_etaleFundamentalGroup X.1 x
      ∀ g : EtaleFundamentalGroup X.1 x,
        Q * (Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := ℓ))
          (integralModel ρ hρ g)).val * P = (restrictScalarsRep b τ g).val) :
    ∃ (f : F.toLAdicSheaf ⟶ (restrictScalarsRepCoefficientSheaf B X x b τ hcont).toLAdicSheaf)
      (g : (restrictScalarsRepCoefficientSheaf B X x b τ hcont).toLAdicSheaf ⟶ F.toLAdicSheaf)
      (M : ℕ), f ≫ g = (ℓ ^ M) • 𝟙 _ ∧ g ≫ f = (ℓ ^ M) • 𝟙 _ ∧
      ∀ (o : O) (o' : conjIntegralSubring
          (representationSheafConj B X x (restrictScalarsRep b τ) hcont)
          (restrictScalarsScalarAlgHom b m)),
        algebraMap O E o = algebraMap _ E o' →
        f ≫ ((restrictScalarsRepCoefficientSheaf B X x b τ hcont).act o').asHom =
          (F.act o).asHom ≫ f := by
  have := compactSpace_etaleFundamentalGroup X.1 x
  obtain ⟨f, g, M, hfg, hgf, hcoef⟩ :=
    exists_modelLattice_isogeny B X x hρ b hcont P Q hPQ hQP hτ
  obtain ⟨h₁, h₂⟩ := model_isogeny_composites hφψ hψφ hfg hgf
  refine ⟨(ℓ ^ N) • (φ ≫ f), g ≫ ψ, N + M + N, h₁, h₂, ?_⟩
  intro o o' ho
  apply model_isogeny_intertwines hφψ
  apply hcoef
  have hmat : (PadicInt.Coe.ringHom (p := ℓ)).mapMatrix
      (representationLAdicSheafHomMatrix B X x (continuous_integralModel ρ hρ)
        (continuous_integralModel ρ hρ) (ψ ≫ (F.act o).asHom ≫ φ)) =
      ((ℓ : ℚ_[ℓ]) ^ N) • isogenyCoefficientAlgHom B X x F ρ hρ φ ψ N E hφψ hψφ hOE
        (algebraMap O E o) := by
    rw [isogenyCoefficientAlgHom_algebraMap,
      smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero))]
    rfl
  refine (congrArg (fun A => Q * A * P) hmat).trans ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hα, Nat.cast_pow, ho]
  rfl

end ZhangWeilII.Coefficients
