module

public import ZhangWeilII.Coefficients.BalancedTensorExternal
public import ZhangWeilII.Coefficients.BalancedTensorRawCohomology
public import ZhangWeilII.Coefficients.BalancedTensorLocalization
public import ZhangWeilII.Coefficients.ExternalModelProduct
public import ZhangWeilII.Coefficients.KunnethGeometry

/-! # Künneth injection for the external tensor product over a finite coefficient field -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius TensorProduct

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify
  compactSpace_etaleFundamentalGroup

variable {B : BigEtaleSite.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [Algebra ℚ_[ℓ] E]
  [FiniteDimensional ℚ_[ℓ] E] {d r s : ℕ} {X Y U : B.Scheme}
  [ConnectedSpace X.1] [ConnectedSpace Y.1] [ConnectedSpace U.1]
  [IsNoetherian X.1] [IsNoetherian Y.1] [IsNoetherian U.1]

private theorem hcMap_act_eq_smul {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
    [Algebra O E] [IsLocalization (Submonoid.powers (ℓ : O)) E]
    (F : LAdicSheaf.CoefficientSheaf B X ℓ O) {k : Type u} [Field k]
    (a : X.1 ⟶ Spec (.of k)) (ja : CompactificationOf (Over.mk a)) (kbar : Type u)
    [Field kbar] [Algebra k kbar] (i : ℤ) (o : O) (v : Hc B ℓ X a ja kbar F.toLAdicSheaf i) :
    letI := F.rationalCohomologyModule a ja kbar i E
    hcMap a ja kbar (F.act o).asHom i v = algebraMap O E o • v :=
  (LinearMap.congr_fun (F.rationalRingHom_algebraMap_apply a ja kbar i E o) v).symm

variable {k : Type u} [Field k] [Fintype k]
  (a : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a]
  (f : Y.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  [IsAffine Y.1] [Nonempty Y.1] [SmoothOfRelativeDimension 1 f]
  (g : U ⟶ X) (h : U ⟶ Y)
  [LocallyOfFiniteType (B.inclusion.map h)] [QuasiCompact (B.inclusion.map h)]
  [IsSeparated (B.inclusion.map h)]
  (ja : CompactificationOf (Over.mk a)) (jf : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q) (D : ℕ)
  (u : U.1 ⟶ Spec (.of k)) [LocallyOfFiniteType u] [QuasiCompact u] [IsSeparated u]
  (jU : CompactificationOf (Over.mk u))
  (hg : B.inclusion.map g ≫ a = u) (hh : B.inclusion.map h ≫ f = u)
  (sq : IsPullback (B.inclusion.map g) (B.inclusion.map h) a f) (hℓ : ℓ ≠ p)
  (x : GeometricPoint X.1) (y : GeometricPoint Y.1) (z : GeometricPoint U.1)
  (b : Module.Basis (Fin d) ℚ_[ℓ] E)
  (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) E)
  (σ : EtaleFundamentalGroup Y.1 y →* GL (Fin s) E)
  (hρ : Continuous (restrictScalarsRep b ρ)) (hσ : Continuous (restrictScalarsRep b σ))

local notation "Gx" => restrictScalarsRepCoefficientSheaf B X x b ρ hρ
local notation "Gy" => restrictScalarsRepCoefficientSheaf B Y y b σ hσ
local notation "Gu" => externalTensorModel (B.inclusion.map g) (B.inclusion.map h) z b ρ σ hρ hσ

include hg hh sq hℓ in
/-- The two-factor Künneth injection into the cohomology of the actual external tensor
product over E. All three representations may use independently chosen base points. -/
theorem exists_kunneth_representation_injection
    (hV : ∀ (m : ℕ) (i : ℤ), i < D → IsZero
      ((compactSupportSheafCohomology ℤ_[ℓ] a ja kbar i).obj
        ((LAdicSheaf.padicTower B X ℓ (Gx).toLAdicSheaf).obj (op m))))
    (e : ℤ) (he : (D : ℤ) + 1 = e) :
    letI := (Gx).rationalCohomologyModule a ja kbar D E
    letI := (Gy).rationalCohomologyModule f jf kbar 1 E
    letI := (Gu).rationalCohomologyModule u jU kbar e E
    ∃ μ : Hc B ℓ X a ja kbar (Gx).toLAdicSheaf D ⊗[E] Hc B ℓ Y f jf kbar (Gy).toLAdicSheaf 1
          →ₗ[E] Hc B ℓ U u jU kbar (Gu).toLAdicSheaf e,
      Function.Injective μ ∧ μ ∘ₗ TensorProduct.map (frobHc E Gx a ja kbar p q hcard D)
        (frobHc E Gy f jf kbar p q hcard 1) = frobHc E Gu u jU kbar p q hcard e ∘ₗ μ := by
  let := (Gx).rationalCohomologyModule a ja kbar D E
  let := (Gy).rationalCohomologyModule f jf kbar 1 E
  let := (Gu).rationalCohomologyModule u jU kbar e E
  have := (Gx).rationalCohomologyModule_isScalarTower a ja kbar D E
    (algebraMap_conjIntegralSubring_algebraMap _ _)
  have := (Gy).rationalCohomologyModule_isScalarTower f jf kbar 1 E
    (algebraMap_conjIntegralSubring_algebraMap _ _)
  let ρ₀ := integralModel (restrictScalarsRep b ρ) hρ
  let σ₀ := integralModel (restrictScalarsRep b σ) hσ
  let hρ₀ := continuous_integralModel (restrictScalarsRep b ρ) hρ
  let hσ₀ := continuous_integralModel (restrictScalarsRep b σ) hσ
  have hlx := LAdicSheaf.representationSheaf_isLisse B X x (restrictScalarsRep b ρ) hρ
  have hly := LAdicSheaf.representationSheaf_isLisse B Y y (restrictScalarsRep b σ) hσ
  obtain ⟨κ, hκ, hκF, hκact⟩ := exists_kunneth_injection_natural B ℓ a f g h ja jf kbar
    p q hcard (Gx).toLAdicSheaf (Gy).toLAdicSheaf D u jU hg hh sq hℓ hlx
    (isFlatLAdic_representationLattice (x := x) hρ₀) hly (isFlatLAdic_representationLattice (x := y) hσ₀) hV e he
  let tx := (nonempty_finiteEtaleFiberFunctorIso X.1 (z.map g.hom) x).some.symm
  let ty := (nonempty_finiteEtaleFiberFunctorIso Y.1 (z.map h.hom) y).some.symm
  let gx := pullbackGroupMap g z tx
  let hy := pullbackGroupMap h z ty
  let P := representationSheafConj B X x (restrictScalarsRep b ρ) hρ
  let Q := representationSheafConj B Y y (restrictScalarsRep b σ) hσ
  let O₁ := conjIntegralSubring P (restrictScalarsScalarAlgHom b r)
  let O₂ := conjIntegralSubring Q (restrictScalarsScalarAlgHom b s)
  let F := tensorSheaf (LAdicSheaf.inverseImage g (Gx).toLAdicSheaf)
    (LAdicSheaf.inverseImage h (Gy).toLAdicSheaf) (hlx.inverseImage g) (hly.inverseImage h)
  let T (o : O₁) (c : O₂) : F ⟶ F := tensorSheafMap _ _ _ _
    (LAdicSheaf.inverseImageMap g ((Gx).act o).asHom)
    (LAdicSheaf.inverseImageMap h ((Gy).act c).asHom)
  obtain ⟨I, hI⟩ := exists_externalTensor_kroneckerRepresentation_iso g h z tx ty ρ₀ hρ₀ σ₀ hσ₀
  let h₁ := continuous_pullbackRep g.hom z ρ b hρ
  let h₂ := continuous_pullbackRep h.hom z σ b hσ
  obtain ⟨L, hLF, hLact⟩ := exists_tensorSheafCohomologyEquiv_of_lattice b z u jU kbar e
    h₁ h₂ (L := ρ₀.comp gx.toMonoidHom) (M := σ₀.comp hy.toMonoidHom)
    (hρ₀.comp gx.continuous) (hσ₀.comp hy.continuous) P Q
    (fun w => map_integralModel_representationSheafConj B X x (restrictScalarsRep b ρ) hρ (gx w))
    (fun w => map_integralModel_representationSheafConj B Y y (restrictScalarsRep b σ) hσ (hy w))
    p q hcard I T (fun o c => hI (conjIntegralLift _ _ o)
      (conjIntegralLift_mul_integralModel B X x _ hρ _ (restrictScalarsScalarAlgHom_commute b ρ) o)
      (conjIntegralLift _ _ c)
      (conjIntegralLift_mul_integralModel B Y y _ hσ _ (restrictScalarsScalarAlgHom_commute b σ) c))
  let μ := L.toLinearMap ∘ₗ κ
  let act := kroneckerCohomologyAction z u jU kbar e b h₁ h₂
  have hact (o : O₁) (c : O₂) (v : Hc B ℓ X a ja kbar (Gx).toLAdicSheaf D)
      (w : Hc B ℓ Y f jf kbar (Gy).toLAdicSheaf 1) :
      act ((o : E) ⊗ₜ[ℚ_[ℓ]] (c : E)) (μ (v ⊗ₜ[ℚ_[ℓ]] w)) =
        μ (((o : E) • v) ⊗ₜ[ℚ_[ℓ]] ((c : E) • w)) := by
    have hl := hLact o c (κ (v ⊗ₜ[ℚ_[ℓ]] w))
    have hk := LinearMap.congr_fun (hκact ((Gx).act o).asHom ((Gy).act c).asHom)
      (v ⊗ₜ[ℚ_[ℓ]] w)
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at hk
    rw [hcMap_act_eq_smul (E := E), hcMap_act_eq_smul (E := E)] at hk
    exact hl.symm.trans (congrArg L hk.symm)
  obtain ⟨k, hk, hfr, -⟩ := exists_balancedKroneckerCohomology_injection z u jU kbar e b h₁ h₂
    p q hcard μ (L.injective.comp hκ)
    (tensorAction_equivariant_of_integral ℓ (Fact.out : ℓ.Prime).ne_zero O₁ O₂ μ act hact)
    (frobHc E Gx a ja kbar p q hcard D) (frobHc E Gy f jf kbar p q hcard 1)
    (LinearMap.ext fun v => (congrArg L (LinearMap.congr_fun hκF v)).trans (hLF _))
  exact ⟨k, hk, hfr⟩

end ZhangWeilII.Coefficients
