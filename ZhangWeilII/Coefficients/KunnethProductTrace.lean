module

public import ZhangWeilII.Coefficients.BalancedTensorPullback
public import ZhangWeilII.Coefficients.ExternalModelProduct
public import ZhangWeilII.Coefficients.KunnethModelTransport

/-! # Point traces of the representation lattice in the two-factor Künneth formula -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify

variable {B : BigEtaleSite.{u}} {X Y U : B.Scheme}
  [ConnectedSpace X.1] [ConnectedSpace Y.1] [ConnectedSpace U.1]
  (g : U ⟶ X) (h : U ⟶ Y) (z : GeometricPoint U.1)
  {x : GeometricPoint X.1} {y : GeometricPoint Y.1}

/-- Using the inverse of the chosen path gives the same pullback on monodromy
as transporting the pullback lattice to the chosen base point. -/
theorem pullbackRep_eq_comp_pullbackGroupMap {E : Type*} [Field E] {r : ℕ}
    (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) E) :
    pullbackRep g.hom z ρ =
      ρ.comp (pullbackGroupMap g z
        (nonempty_finiteEtaleFiberFunctorIso X.1 (z.map g.hom) x).some.symm).toMonoidHom := by
  ext γ : 1
  rfl

variable [IsNoetherian U.1] [IsNoetherian X.1] [IsNoetherian Y.1]
  {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [Algebra ℚ_[ℓ] E] [Algebra ℤ_[ℓ] E]
  [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E] {d r s : ℕ} (b : Module.Basis (Fin d) ℚ_[ℓ] E)
  (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) E) (σ : EtaleFundamentalGroup Y.1 y →* GL (Fin s) E)
  (hρ : Continuous (restrictScalarsRep b ρ)) (hσ : Continuous (restrictScalarsRep b σ))

/-- The representation on the balanced product has, at each finite-field-valued point,
the product of the two input sheaf traces. The base points here are those of the lattice comparisons. -/
theorem traceAt_kroneckerRepresentation_pullbackGroupMap
    {k K : Type u} [Field k] [Finite k] [Field K] [Finite K]
    (a : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType a] (f : Y.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (u : U.1 ⟶ Spec (.of k)) [LocallyOfFiniteType u] (v : Spec (.of K) ⟶ U.1) :
    let P := ρ.comp (pullbackGroupMap g z
      (nonempty_finiteEtaleFiberFunctorIso X.1 (z.map g.hom) x).some.symm).toMonoidHom
    let Q := σ.comp (pullbackGroupMap h z
      (nonempty_finiteEtaleFiberFunctorIso Y.1 (z.map h.hom) y).some.symm).toMonoidHom
    ∀ hPQ : Continuous (restrictScalarsRep b (kroneckerRepresentation P Q)),
      (LisseCoefficientModel.ofRepresentation b z (kroneckerRepresentation P Q) hPQ).traceAt v =
        (LisseCoefficientModel.ofRepresentation b x ρ hρ).traceAt (v ≫ g.hom) *
        (LisseCoefficientModel.ofRepresentation b y σ hσ).traceAt (v ≫ h.hom) := by
  dsimp only
  rw [← pullbackRep_eq_comp_pullbackGroupMap, ← pullbackRep_eq_comp_pullbackGroupMap]
  intro hPQ
  refine (frobeniusTraceAt_externalTensorModel g.hom h.hom z b ρ σ hρ hσ u a f v).trans ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · exact (trace_modelStalkFrobenius_pow B X x b ρ hρ a (closedPointOf a (v ≫ g.hom))
      (frobeniusDegree (v ≫ g.hom))).symm
  · exact (trace_modelStalkFrobenius_pow B Y y b σ hσ f (closedPointOf f (v ≫ h.hom))
      (frobeniusDegree (v ≫ h.hom))).symm

end ZhangWeilII.Coefficients
