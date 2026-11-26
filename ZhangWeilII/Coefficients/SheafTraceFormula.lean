module

public import ZhangWeilII.Coefficients.TracePoints
public import ZhangWeilII.Coefficients.ModelCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseCoefficientRepresentationFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTracePow

/-! # Comparing the trace function of a lisse coefficient sheaf with a representation

One representation computes the traces at every closed point and over every
finite extension of the ground field.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify

variable {B : BigEtaleSite.{u}} {X : B.Scheme} [IsNoetherian X.1] [ConnectedSpace X.1]
  {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  (E : Type) [Field E] [Algebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
  [Algebra O E] [IsLocalization (Submonoid.powers (ℓ : O)) E]
  [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] O E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]
  (F : LAdicSheaf.CoefficientSheaf B X ℓ O)
  {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [QuasiCompact f]

omit [ConnectedSpace X.1] [Algebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] [Algebra ℤ_[ℓ] E]
  [IsScalarTower ℤ_[ℓ] O E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E] [LocallyOfFiniteType f] [QuasiCompact f] in
/-- A coefficient-compatible isogeny preserves the traces of all Frobenius powers. -/
theorem trace_frobHc_pow_eq_of_isogeny {O' : Type} [CommRing O'] [Algebra ℤ_[ℓ] O']
    [Algebra O' E] [IsLocalization (Submonoid.powers (ℓ : O')) E]
    (G : LAdicSheaf.CoefficientSheaf B X ℓ O') (α : F.toLAdicSheaf ⟶ G.toLAdicSheaf)
    (β : G.toLAdicSheaf ⟶ F.toLAdicSheaf) (a : ℕ)
    (h₁ : α ≫ β = (ℓ ^ a) • 𝟙 _) (h₂ : β ≫ α = (ℓ ^ a) • 𝟙 _)
    (hα : ∀ (o : O) (o' : O'), algebraMap O E o = algebraMap O' E o' →
      α ≫ (G.act o').asHom = (F.act o).asHom ≫ α)
    [IsSeparated f] (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar]
    [Algebra k kbar] (p e : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ e)
    (i : ℤ) (N : ℕ) :
    letI := F.rationalCohomologyModule f j kbar i E
    letI := G.rationalCohomologyModule f j kbar i E
    LinearMap.trace E _ (frobHc E F f j kbar p e hcard i ^ N) =
      LinearMap.trace E _ (frobHc E G f j kbar p e hcard i ^ N) := by
  let := F.rationalCohomologyModule f j kbar i E
  let := G.rationalCohomologyModule f j kbar i E
  let c := LAdicSheaf.CoefficientSheaf.rationalIsogenyLinearEquiv F G f j kbar i E α β a h₁ h₂ hα
  let T := frobHc E F f j kbar p e hcard i
  let S := frobHc E G f j kbar p e hcard i
  have hc : (c.conjAlgEquiv E) T = S := by
    apply LinearMap.ext
    intro w
    change c (T (c.symm w)) = S w
    rw [LAdicSheaf.CoefficientSheaf.rationalIsogenyLinearEquiv_frobenius F G f j kbar i E α β a
      h₁ h₂ hα p e hcard (c.symm w)]
    exact congrArg S (c.apply_symm_apply w)
  change LinearMap.trace E _ (T ^ N) = LinearMap.trace E _ (S ^ N)
  rw [← hc, ← map_pow, LinearMap.trace_map]

/-- The Grothendieck trace formula for a lisse sheaf with arbitrary finite
coefficient field on a smooth geometrically connected scheme of finite type.
Both sides take their traces over `E`. -/
theorem finsum_frobeniusTraceAt_eq (hF : F.toLAdicSheaf.IsLisse) [IsSeparated f]
    (D : ℕ) [SmoothOfRelativeDimension D f] (j : CompactificationOf (Over.mk f))
    (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar]
    [ConnectedSpace ↥(Limits.pullback f (specAlgebraMap k kbar))]
    (p e : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ e) (hℓp : ℓ ≠ p)
    (K : Type u) [Field K] [Finite K] [Algebra k K] :
    ∑ᶠ y : fieldValuedPoints f K, frobeniusTraceAt E F y.1 =
      ∑ᶠ i : ℤ, (if Even i then (1 : E) else -1) *
        (letI := F.rationalCohomologyModule f j kbar i E
         LinearMap.trace E _ (frobHc E F f j kbar p e hcard i ^ Module.finrank k K)) := by
  classical
  have : Nonempty X.1 := ConnectedSpace.toNonempty
  let x := geometricPointAt X.1 (Classical.arbitrary X.1)
  have := compactSpace_etaleFundamentalGroup X.1 x
  let b := Module.finBasis ℚ_[ℓ] E
  have hOE (c : ℤ_[ℓ]) : algebraMap O E (algebraMap ℤ_[ℓ] O c) = algebraMap ℚ_[ℓ] E c :=
    (IsScalarTower.algebraMap_apply ℤ_[ℓ] O E c).symm.trans
      (IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] E c)
  obtain ⟨r, ρ, hρ, φ, ψ, N, h₁, h₂, m, τ, P, Q, hcont, hPQ, hQP, hα, hτ⟩ :=
    exists_restrictScalarsRep_of_isLisse B X x F E hOE b hF
  obtain ⟨α, β, a, hαβ, hβα, hlin⟩ := exists_model_isogeny B X x F ρ hρ φ ψ N h₁ h₂ E hOE b τ
    hcont P Q hPQ hQP hα hτ
  let G := restrictScalarsRepCoefficientSheaf B X x b τ hcont
  rw [finsum_frobeniusTraceAt_eq_finsum_closedPoints E F f K]
  refine Eq.trans ?_ ((traceFormula_finiteCoefficients B X ℓ f D j kbar p e hcard hℓp x E b τ
    hcont (Module.finrank k K) Module.finrank_pos).trans ?_)
  · refine finsum_congr fun y => finsum_congr fun _ => congrArg ((residueDegree f y.1 : E) * ·) ?_
    let := F.rationalStalkModule (geometricPointAt X.1 y.1) E
    let := finiteDimensional_stalk E F (geometricPointAt X.1 y.1)
    exact trace_pow_eq_of_charpoly_eq _ _
      (charpoly_rationalStalkFrobenius_eq_restrictScalarsRep_family B X x F ρ hρ φ ψ N h₁ h₂ E
        hOE b f τ P Q hPQ hα hτ hQP y) _
  · refine finsum_congr fun i => congrArg ((if Even i then (1 : E) else -1) * ·) ?_
    exact (trace_frobHc_pow_eq_of_isogeny E F f G α β a hαβ hβα hlin j kbar p e hcard i _).symm

end ZhangWeilII.Coefficients
