module

public import ZhangWeilII.Coefficients.FlatRepresentationModel
public import ZhangWeilII.Coefficients.KunnethPowers

/-! # Transport of the two-factor Künneth formula from representation models -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius TensorProduct

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify

variable {B : BigEtaleSite.{u}} {ℓ : ℕ} [Fact ℓ.Prime]
  {E : Type} [Field E] [Algebra ℚ_[ℓ] E] [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]
  {d : ℕ} (b : Module.Basis (Fin d) ℚ_[ℓ] E)
  {X Y U : B.Scheme} [IsNoetherian X.1] [IsNoetherian Y.1] [IsNoetherian U.1]
  [ConnectedSpace X.1] [ConnectedSpace Y.1]

/-- The integral lattice of a finite-coefficient representation, with its scalar action. -/
def LisseCoefficientModel.ofRepresentation (x : GeometricPoint X.1)
    {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) E)
    (hρ : Continuous (restrictScalarsRep b ρ)) : LisseCoefficientModel B X ℓ E where
  O := conjIntegralSubring (representationSheafConj B X x (restrictScalarsRep b ρ) hρ)
    (restrictScalarsScalarAlgHom b r)
  tower := IsScalarTower.of_algebraMap_eq fun z =>
    (IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] E z).trans
      (algebraMap_conjIntegralSubring_algebraMap _ _ z).symm
  sheaf := restrictScalarsRepCoefficientSheaf B X x b ρ hρ
  isLisse := LAdicSheaf.representationSheaf_isLisse B X x _ _

private theorem transport_tensor_intertwiner {V V' W W' Z : Type*}
    [AddCommGroup V] [Module E V] [AddCommGroup V'] [Module E V'] [AddCommGroup W] [Module E W]
    [AddCommGroup W'] [Module E W'] [AddCommGroup Z] [Module E Z]
    (cx : V ≃ₗ[E] V') (cy : W ≃ₗ[E] W') (μ : V' ⊗[E] W' →ₗ[E] Z)
    {A : Module.End E V} {A' : Module.End E V'} {B : Module.End E W} {B' : Module.End E W'}
    {C : Module.End E Z} (hx : cx.toLinearMap ∘ₗ A = A' ∘ₗ cx.toLinearMap)
    (hy : cy.toLinearMap ∘ₗ B = B' ∘ₗ cy.toLinearMap)
    (hm : μ ∘ₗ TensorProduct.map A' B' = C ∘ₗ μ) :
    (μ ∘ₗ TensorProduct.map cx.toLinearMap cy.toLinearMap) ∘ₗ TensorProduct.map A B =
      C ∘ₗ (μ ∘ₗ TensorProduct.map cx.toLinearMap cy.toLinearMap) := by
  rw [LinearMap.comp_assoc, ← TensorProduct.map_comp, hx, hy, TensorProduct.map_comp,
    ← LinearMap.comp_assoc, hm, LinearMap.comp_assoc]

variable [FiniteDimensional ℚ_[ℓ] E] {k : Type u} [Field k] [Fintype k]
  (kbar : Type u) [Field kbar] [Algebra k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
  (a : X.1 ⟶ Spec (.of k)) (f : Y.1 ⟶ Spec (.of k)) (u : U.1 ⟶ Spec (.of k))
  [LocallyOfFiniteType a] [LocallyOfFiniteType f] (g : U ⟶ X) (h : U ⟶ Y)
  (jX : CompactificationOf (Over.mk a)) (jY : CompactificationOf (Over.mk f))
  (jU : CompactificationOf (Over.mk u)) (i : ℕ) (e : ℤ)

/-- The binary formula for arbitrary lisse coefficient models follows from its
representation-sheaf case at any chosen geometric base points on the two factors. -/
theorem hasBinaryKunneth_of_representationModels (x : GeometricPoint X.1) (y : GeometricPoint Y.1)
    (G : LisseCoefficientModel B X ℓ E) (F : LisseCoefficientModel B Y ℓ E)
    (rep : ∀ {r s : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) E)
      (σ : EtaleFundamentalGroup Y.1 y →* GL (Fin s) E)
      (hρ : Continuous (restrictScalarsRep b ρ)) (hσ : Continuous (restrictScalarsRep b σ)),
      HasBinaryKunneth kbar p q hcard a f u g h (LisseCoefficientModel.ofRepresentation b x ρ hρ)
        (LisseCoefficientModel.ofRepresentation b y σ hσ) jX jY jU i e) :
    HasBinaryKunneth kbar p q hcard a f u g h G F jX jY jU i e := by
  let := compactSpace_etaleFundamentalGroup X.1 x
  let := compactSpace_etaleFundamentalGroup Y.1 y
  obtain ⟨r, ρ, hρ, -, -, hx, ex⟩ := exists_flat_representation_model x b G.sheaf a G.isLisse
  obtain ⟨s, σ, hσ, -, -, hy, ey⟩ := exists_flat_representation_model y b F.sheaf f F.isLisse
  obtain ⟨H, ht, μ, hμ, hμF⟩ := rep ρ σ hρ hσ
  let := (restrictScalarsRepCoefficientSheaf B X x b ρ hρ).rationalCohomologyModule a jX kbar i E
  let := (restrictScalarsRepCoefficientSheaf B Y y b σ hσ).rationalCohomologyModule f jY kbar 1 E
  obtain ⟨cx, hcx⟩ := ex jX kbar i
  obtain ⟨cy, hcy⟩ := ey jY kbar 1
  refine ⟨H, fun K _ _ z => (ht K z).trans (congrArg₂ (· * ·)
    (hx K (z ≫ B.inclusion.map g)).symm (hy K (z ≫ B.inclusion.map h)).symm),
    μ ∘ₗ TensorProduct.map cx.toLinearMap cy.toLinearMap,
    hμ.comp (TensorProduct.congr cx cy).injective, ?_⟩
  exact transport_tensor_intertwiner cx cy μ (hcx p q hcard) (hcy p q hcard) hμF

end ZhangWeilII.Coefficients
