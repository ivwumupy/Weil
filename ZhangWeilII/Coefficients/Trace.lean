module

public import ZhangWeilII.Coefficients.TraceTwist
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveLinearTraceFormula
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal

/-!
# The trace formula over a finite extension of ℚ_ℓ

For a lisse representation over a finite coefficient field extension, the two sides
are determined by their field traces against coefficient scalars. The scalar-twisted
formula on the integral model computes those traces in every dimension.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Module

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-- The `E`-linear trace formula for every positive power of geometric Frobenius on
a geometrically connected smooth separated scheme of finite type over a finite field. -/
theorem traceFormula_finiteCoefficients
    (B : BigEtaleSite.{u}) (U : B.Scheme) (ℓ : ℕ)
    [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
        (SmallEtale.topology B S.1 S.property)
        (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
    [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
      HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B U.1 U.property)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [IsNoetherian U.1] [Fact ℓ.Prime] [ConnectedSpace U.1]
    {k : Type u} [Field k] [Fintype k] (f : U.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (D : ℕ) [SmoothOfRelativeDimension D f]
    (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap k kbar))))]
    (p n : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ n) (hℓp : ℓ ≠ p)
    (x : GeometricPoint U.1)
    (E : Type) [Field E] [Algebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] {d : ℕ}
    (b : Module.Basis (Fin d) ℚ_[ℓ] E) {m : ℕ} (σ : EtaleFundamentalGroup U.1 x →* GL (Fin m) E)
    (hσ : Continuous (restrictScalarsRep b σ)) (N : ℕ) (hN : 0 < N) :
    ∑ᶠ (y : closedPoints U.1) (_ : residueDegree f y.1 ∣ N), (residueDegree f y.1 : E) *
        (((σ (geometricFrobeniusFamily f x y)).val) ^ (N / residueDegree f y.1)).trace =
      ∑ᶠ i : ℤ, (if Even i then (1 : E) else -1) *
        (letI := (restrictScalarsRepCoefficientSheaf B U x b σ hσ).rationalCohomologyModule f j kbar
          i E
        LinearMap.trace E _
          (((restrictScalarsRepCoefficientSheaf
              B U x b σ hσ).rationalGeometricCompactlySupportedFrobenius
            f j kbar i E p n hcard) ^ N)) := by
  classical
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have : CharP kbar p := (Algebra.charP_iff k kbar p).1 inferInstance
  have : Algebra.IsAlgebraic k kbar := IsAlgClosure.isAlgebraic
  have := compactSpace_etaleFundamentalGroup U.1 x
  let := padicIntAlgebraOfRat ℓ E
  have hgc : GeometricallyConnected f :=
    (geometricallyConnected_iff_connectedSpace_baseChange k kbar f).2 ‹_›
  set P := representationSheafConj B U x (restrictScalarsRep b σ) hσ
  set α := restrictScalarsScalarAlgHom b m
  refine eq_of_forall_trace_mul_eq (ℓ := ℓ) {c : E | ∃ c0 : conjIntegralSubring P α,
      ∃ c' : integralClosure ℤ_[ℓ] E, (c0 : E) = c ∧ (c' : E) = c} ?_ _ _ ?_
  · intro e
    obtain ⟨t, ht, h1, h2⟩ := exists_smul_mem_conjIntegralSubring_padicIntegerRing P α e
    exact ⟨t, ht, ⟨t • e, h1⟩, ⟨t • e, h2⟩, rfl, rfl⟩
  rintro c ⟨c0, c', rfl, hc'⟩
  have hT := alternating_trace_coefficientScalar_comp_pow_of_isSeparated (padicIntegerRingBasisOf b) B U x
    (modelRep b σ hσ) (continuous_modelRestrictScalarsRep b σ hσ) f j kbar p n hcard hℓp hgc
    c' N hN.ne'
  have hL : Algebra.trace ℚ_[ℓ] E ((c0 : E) *
      ∑ᶠ (y : closedPoints U.1) (_ : residueDegree f y.1 ∣ N), (residueDegree f y.1 : E) *
        (((σ (geometricFrobeniusFamily f x y)).val) ^ (N / residueDegree f y.1)).trace) =
      ∑ᶠ (y : closedPoints U.1) (_ : residueDegree f y.1 ∣ N), (residueDegree f y.1 : ℚ_[ℓ]) *
        algebraMap ℤ_[ℓ] ℚ_[ℓ] (Algebra.trace ℤ_[ℓ] (integralClosure ℤ_[ℓ] E) (c' *
          ((modelRep b σ hσ (geometricFrobeniusFamily f x y)).val ^
            (N / residueDegree f y.1)).trace)) := by
    refine (map_finsum_residueDegree_dvd f ((Algebra.trace ℚ_[ℓ] E).toAddMonoidHom.comp
      (AddMonoidHom.mulLeft (c0 : E))) _ N hN).trans
      (finsum_congr fun y => finsum_congr fun _ => ?_)
    change Algebra.trace ℚ_[ℓ] E ((c0 : E) * ((residueDegree f y.1 : E) * _)) = _
    rw [algebraMap_trace_padicIntegerRing b, MulMemClass.coe_mul, hc']
    have htr : ((((modelRep b σ hσ (geometricFrobeniusFamily f x y)).val ^
        (N / residueDegree f y.1)).trace : integralClosure ℤ_[ℓ] E) : E) =
        (((σ (geometricFrobeniusFamily f x y)).val) ^ (N / residueDegree f y.1)).trace := by
      rw [← trace_map_modelRep_pow b σ hσ]
      exact AddMonoidHom.map_trace (algebraMap (integralClosure ℤ_[ℓ] E) E) _
    rw [htr, show (residueDegree f y.1 : E) = algebraMap ℚ_[ℓ] E (residueDegree f y.1 : ℚ_[ℓ]) from
      (map_natCast _ _).symm, mul_left_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]
  refine hL.trans (hT.trans ?_)
  let F := restrictScalarsRepCoefficientSheaf B U x b σ hσ
  let term (i : ℤ) : E :=
    letI := F.rationalCohomologyModule f j kbar i E
    (if Even i then (1 : E) else -1) * LinearMap.trace E _
      ((F.rationalGeometricCompactlySupportedFrobenius f j kbar i E p n hcard) ^ N)
  have hs : (Function.support term).Finite := by
    refine (Set.finite_Icc (0 : ℤ) (2 * (D : ℤ))).subset ?_
    intro i hi
    have hnt : Nontrivial (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U ℓ
        f j kbar F.toLAdicSheaf i) := by
      by_contra! h
      apply hi
      let := F.rationalCohomologyModule f j kbar i E
      have hz : (F.rationalGeometricCompactlySupportedFrobenius f j kbar i E p n hcard) ^ N = 0 :=
        Subsingleton.elim _ _
      simp only [term, hz, map_zero, mul_zero]
    obtain ⟨hnonneg, d', hdim', hle⟩ :=
      (LAdicSheaf.traceFormula B U ℓ f j kbar p n hcard hℓp F.toLAdicSheaf).2.1 i hnt
    have : Nonempty U.1 := ConnectedSpace.toNonempty
    have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field D f
    have : d' = D := by exact_mod_cast hdim'.symm.trans hdim
    exact ⟨hnonneg, this ▸ hle⟩
  let L := (Algebra.trace ℚ_[ℓ] E).toAddMonoidHom.comp (AddMonoidHom.mulLeft (c0 : E))
  change _ = L (∑ᶠ i : ℤ, term i)
  rw [L.map_finsum hs]
  refine finsum_congr fun i => ?_
  have hc := (trace_mul_trace_rationalGeometricCompactlySupportedFrobenius_pow F f j kbar i E
    (algebraMap_conjIntegralSubring_algebraMap _ _) p n hcard c0 N).trans
    (trace_rationalIntegralRingHom_restrictScalarsRep_eq_model B U x b σ hσ f j kbar p n
      hcard c0 c' hc'.symm i N)
  by_cases hi : Even i
  · simp only [L, term, hi, ite_true, one_mul, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft,
      LinearMap.toAddMonoidHom_coe]
    exact hc.symm
  · simp only [L, term, hi, ite_false, neg_one_mul, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft,
      LinearMap.toAddMonoidHom_coe, map_neg, neg_inj]
    exact hc.symm

end ZhangWeilII
