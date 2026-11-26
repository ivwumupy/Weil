module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoefficientTwistedTraceFormulaPow
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.TraceFormulaDctfFinal

/-!
# Trace formula with a coefficient endomorphism

We apply the trace formula for a constructible complex of finite Tor dimension on a separated
finite type scheme to the reductions of an integral representation. Restriction of scalars
carries a scalar endomorphism to a twist of the ordinary trace. The comparison of lattices,
local terms and powers follows the coefficient trace formula in Stacks.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.FilteredDerived CategoryTheory.Abelian
  Opposite AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale
  Stacks.ConstantSheaf Stacks.Frobenius Stacks.InverseSystem Stacks.EtaleCohomology

open scoped Matrix

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

section FiniteLevel

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] {d : ℕ}
  (b : Module.Basis (Fin d) ℤ_[ℓ] O) {m : ℕ}
  (B : BigEtaleSite.{u}) (X : B.Scheme) [ConnectedSpace X.1] (x : GeometricPoint X.1)
  (σ : EtaleFundamentalGroup X.1 x →* GL (Fin m) O)
  (hρ : Continuous ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ))
  [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [IsNoetherian X.1]

local notation "e₀" => canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x
variable {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [QuasiCompact f] [IsSeparated f] (J : CompactificationOf (Over.mk f)) (kbar : Type u)
  [Field kbar] [IsAlgClosed kbar] [Algebra k kbar] [Algebra.IsAlgebraic k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] [CharP kbar p] (hcard : Fintype.card k = p ^ q)

/-- The Grothendieck trace formula with a coefficient scalar inserted, at a finite level. -/
public theorem coeffLevel_twistedTraceFormula_of_isSeparated [Module.Free ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    (hℓp : ℓ ≠ p) [Fintype (rationalPoints f)] (n : ℕ)
    (c : O) :
    ∃ (hP : StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
        (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar
          (LAdicSheaf.levelComplex B X ℓ (representationLAdicSheaf B X x e₀
            ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) n))))
      (hKs : HasPerfectStalks (coeffLevelRing ℓ O (n + 1)) (coeffLevelComplex b B X x σ hρ n)),
      Stacks.Trace.commutativeAdditiveCommutatorQuotientEval (ZMod (ℓ ^ (n + 1)))
          (perfectDerivedTrace (ZMod (ℓ ^ (n + 1))) ⟨_, hP⟩ (DerivedCategory.Plus.ι.map
            (canonicalCompactSupportFrobenius.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar p q hcard
                (LAdicSheaf.levelComplex B X ℓ (representationLAdicSheaf B X x e₀
                  ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) n) ≫
              (compactSupportFrobeniusFunctor.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar).map
                (LAdicSheaf.levelComplexMap (representationLAdicSheafMap B X x e₀ hρ hρ
                  (coefficientScalarRingHom b m c)
                  (fun g => coefficientScalarRingHom_commute b m c (σ g).val)) n)))) =
        ∑ y : rationalPoints f, Algebra.trace (ZMod (ℓ ^ (n + 1))) (coeffLevelRing ℓ O (n + 1))
          (coeffLevelRing.of ℓ O (n + 1) c *
            Stacks.Trace.commutativeAdditiveCommutatorQuotientEval (coeffLevelRing ℓ O (n + 1))
              (perfectDerivedTrace (coeffLevelRing ℓ O (n + 1))
                ⟨_, hKs (rationalGeometricPoint kbar y.1)⟩
                (DerivedCategory.Q.map (rationalPointStalkFrobenius.{u, 0}
                  (coeffLevelRing ℓ O (n + 1)) kbar p q hcard y.1
                  (coeffLevelComplex b B X x σ hρ n))))) := by
  have : NeZero (ℓ ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hΛ : (Nat.card (coeffLevelRing ℓ O (n + 1)) : k) ≠ 0 := by
    rw [Nat.card_congr (coeffLevelBasis ℓ b (n + 1)).equivFun.toEquiv, Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow]
    refine pow_ne_zero _ (pow_ne_zero _ ?_)
    rw [Ne, CharP.cast_eq_zero_iff k p]
    intro hdvd
    exact hℓp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).1 hdvd).symm
  obtain ⟨hKs, hperf, htr⟩ :=
    perfectDerivedTrace_canonicalCompactSupportFrobenius_eq_sum_of_isCtf_of_isSeparated
      (kbar := kbar) (hcard := hcard) hΛ f J
      (coeffLevelComplex b B X x σ hρ n) X.2 (isCtf_coeffLevelComplex b B X x σ hρ n)
  obtain ⟨hres, htw⟩ :=
    perfectDerivedTrace_canonicalCompactSupportFrobenius_comp_restrictScalarsEndo
      (algebraMap (ZMod (ℓ ^ (n + 1))) (coeffLevelRing ℓ O (n + 1)))
      (restrictScalarsSMulNatTrans _ (coeffLevelRing.of ℓ O (n + 1) c)) f J kbar p q hcard
      (preservesFiniteProjective_restrictScalars_algebraMap _ _) _ hperf
  let I := (compactSupportFrobeniusFunctor.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar).mapIso
    (coeffLevelComplexRestrictIso b B X x σ hρ n)
  have hP := StacksDraft.Perfect.isPerfect_of_iso (DerivedCategory.Plus.ι.mapIso I).symm hres
  refine ⟨hP, hKs, ?_⟩
  have hcomm : DerivedCategory.Plus.ι.map
        (canonicalCompactSupportFrobenius.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar p q hcard
            ((etaleModuleRestrictScalars (algebraMap (ZMod (ℓ ^ (n + 1)))
              (coeffLevelRing ℓ O (n + 1))) X.1).mapCochainComplexPlus.obj
              (coeffLevelComplex b B X x σ hρ n)) ≫
          (compactSupportFrobeniusFunctor.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar).map
            (etaleModuleRestrictScalarsComplexEndo (algebraMap (ZMod (ℓ ^ (n + 1)))
              (coeffLevelRing ℓ O (n + 1)))
              (restrictScalarsSMulNatTrans _ (coeffLevelRing.of ℓ O (n + 1) c))
              (coeffLevelComplex b B X x σ hρ n))) ≫ (DerivedCategory.Plus.ι.mapIso I).hom =
      (DerivedCategory.Plus.ι.mapIso I).hom ≫ DerivedCategory.Plus.ι.map
        (canonicalCompactSupportFrobenius.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar p q hcard
            (LAdicSheaf.levelComplex B X ℓ (representationLAdicSheaf B X x e₀
              ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) n) ≫
          (compactSupportFrobeniusFunctor.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar).map
            (LAdicSheaf.levelComplexMap (representationLAdicSheafMap B X x e₀ hρ hρ
              (coefficientScalarRingHom b m c)
              (fun g => coefficientScalarRingHom_commute b m c (σ g).val)) n)) := by
    have hπ := (canonicalCompactSupportFrobeniusNatTrans.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar p q
      hcard).naturality (coeffLevelComplexRestrictIso b B X x σ hρ n).hom
    have hψ := congrArg (compactSupportFrobeniusFunctor.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar).map
      (coeffLevelComplexRestrictIso_smul b B X x σ hρ n c)
    rw [Functor.map_comp, Functor.map_comp] at hψ
    simp only [Functor.mapIso_hom, ← Functor.map_comp, I]
    congr 1
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hψ).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hπ.symm).trans (Category.assoc _ _ _))))
  refine (congrArg _ (perfectDerivedTrace_congr _ ⟨_, hres⟩ ⟨_, hP⟩
    (DerivedCategory.Plus.ι.mapIso I) _ _ hcomm).symm).trans ?_
  refine (congrArg _ htw).trans ?_
  refine (congrArg (fun z => Stacks.Trace.commutativeAdditiveCommutatorQuotientEval
    (ZMod (ℓ ^ (n + 1))) (functorTraceMap (ModuleCat.restrictScalars.{u + 1}
      (algebraMap (ZMod (ℓ ^ (n + 1))) (coeffLevelRing ℓ O (n + 1))))
      (restrictScalarsSMulNatTrans _ (coeffLevelRing.of ℓ O (n + 1) c))
      (preservesFiniteProjective_restrictScalars_algebraMap _ _) z)) htr).trans ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact eval_functorTraceMap_restrictScalarsSMulNatTrans _ _ _ _

/-- Evaluation of the local terms in the integral representation. -/
public theorem coeffLevel_twistedTraceFormula_explicit_of_isSeparated [Module.Free ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] (hℓp : ℓ ≠ p)
    [Fintype (rationalPoints f)] (n : ℕ) (c : O) :
    ∃ hP : StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
        (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar
          (LAdicSheaf.levelComplex B X ℓ (representationLAdicSheaf B X x e₀
            ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) n))),
      Stacks.Trace.commutativeAdditiveCommutatorQuotientEval (ZMod (ℓ ^ (n + 1)))
          (perfectDerivedTrace (ZMod (ℓ ^ (n + 1))) ⟨_, hP⟩ (DerivedCategory.Plus.ι.map
            (canonicalCompactSupportFrobenius.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar p q hcard
                (LAdicSheaf.levelComplex B X ℓ (representationLAdicSheaf B X x e₀
                  ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) n) ≫
              (compactSupportFrobeniusFunctor.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar).map
                (LAdicSheaf.levelComplexMap (representationLAdicSheafMap B X x e₀ hρ hρ
                  (coefficientScalarRingHom b m c)
                  (fun g => coefficientScalarRingHom_commute b m c (σ g).val)) n)))) =
        ∑ y : rationalPoints f, PadicInt.toZModPow (n + 1) (Algebra.trace ℤ_[ℓ] O
          (c * (σ (geometricFrobeniusFamily f x
            (rationalPointsEquivDegreeOne f y).1)).val.trace)) := by
  obtain ⟨hP, hKs, h⟩ := coeffLevel_twistedTraceFormula_of_isSeparated b B X x σ hρ f J kbar p q hcard hℓp n c
  refine ⟨hP, h.trans (Finset.sum_congr rfl fun y _ => ?_)⟩
  refine (congrArg (fun t => Algebra.trace (ZMod (ℓ ^ (n + 1))) (coeffLevelRing ℓ O (n + 1))
    (coeffLevelRing.of ℓ O (n + 1) c * t))
    (eval_localTerm_coeffLevelComplex b B X x σ hρ f kbar p q hcard n y
      (hKs (rationalGeometricPoint kbar y.1)))).trans ?_
  rw [← map_mul, algebraTrace_coeffLevelRing_of ℓ b]

end FiniteLevel

section Rational

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] {d : ℕ}
  (b : Module.Basis (Fin d) ℤ_[ℓ] O) {m : ℕ}
  (B : BigEtaleSite.{u}) (X : B.Scheme) [ConnectedSpace X.1] (x : GeometricPoint X.1)
  (σ : EtaleFundamentalGroup X.1 x →* GL (Fin m) O)
  (hρ : Continuous ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ))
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
  {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [QuasiCompact f] [IsSeparated f] (J : CompactificationOf (Over.mk f)) (kbar : Type u)
  [Field kbar] [IsAlgClosed kbar] [Algebra k kbar] [Algebra.IsAlgebraic k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] [CharP kbar p] (hcard : Fintype.card k = p ^ q)

local notation "e₀" => canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x

/-- Alternating cohomological trace of a coefficient scalar times Frobenius. -/
public theorem alternating_trace_coefficientScalar_comp_of_isSeparated [Module.Free ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] (hℓp : ℓ ≠ p)
    [Fintype (rationalPoints f)] (c : O) :
    ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) *
        LinearMap.trace ℚ_[ℓ]
          (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f J kbar
            (representationLAdicSheaf B X x e₀
              ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) i)
          (LinearMap.baseChange ℚ_[ℓ] (limMap
            (LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B X ℓ f J kbar
                (representationLAdicSheaf B X x e₀
                  ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) i
                (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] f J kbar p q hcard) ≫
              LAdicSheaf.geometricCompactlySupportedCohomologySystemMap f J kbar
                (representationLAdicSheafMap B X x e₀ hρ hρ (coefficientScalarRingHom b m c)
                  (fun g => coefficientScalarRingHom_commute b m c (σ g).val)) i)).hom) =
      ((∑ y : rationalPoints f, Algebra.trace ℤ_[ℓ] O
          (c * (σ (geometricFrobeniusFamily f x (rationalPointsEquivDegreeOne f y).1)).val.trace) :
        ℤ_[ℓ]) : ℚ_[ℓ]) := by
  have hF := powExact_etaleLevel_representationLAdicSheaf B X x
    ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ
  have hE := fun n => coeffLevel_twistedTraceFormula_explicit_of_isSeparated b B X x σ hρ f J kbar p q hcard hℓp
    n c
  refine (LAdicSheaf.alternating_trace_comp_of_flat f J kbar p q hcard _ hF (fun n => (hE n).fst)
    _).trans ?_
  refine congrArg _ (eq_of_toZModPow_succ_eq fun n => ?_)
  rw [toZModPow_padicTrace, map_sum]
  exact (hE n).snd

/-- The twisted trace formula, with stalk terms indexed by degree-one closed points. -/
public theorem finsum_trace_coefficientScalar_comp_rationalStalkFrobenius_of_isSeparated [Module.Free ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] (hℓp : ℓ ≠ p) (c : O) :
    ∑ᶠ (y : closedPoints X.1) (_ : residueDegree f y.1 = 1),
        LinearMap.trace ℚ_[ℓ] _
          (LAdicSheaf.rationalStalkMap (representationLAdicSheafMap B X x e₀ hρ hρ
              (coefficientScalarRingHom b m c)
              (fun g => coefficientScalarRingHom_commute b m c (σ g).val))
              (geometricPointAt X.1 y.1) ∘ₗ
            LAdicSheaf.rationalStalkFrobenius B X ℓ (representationLAdicSheaf B X x e₀
              ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) y.1
              (finite_residueField f y.1 y.2) ^ 1) =
      ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] _
        (((ModuleCat.extendScalars.{0, 0, u + 1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map
            (LAdicSheaf.geometricCompactlySupportedCohomologyMap f J kbar
              (representationLAdicSheafMap B X x e₀ hρ hρ (coefficientScalarRingHom b m c)
                (fun g => coefficientScalarRingHom_commute b m c (σ g).val)) i)).hom ∘ₗ
          (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f J kbar p q hcard
            (representationLAdicSheaf B X x e₀
              ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) i).hom) := by
  have : Fintype (rationalPoints f) := @Fintype.ofFinite _ (finite_rationalPoints f)
  have h := alternating_trace_coefficientScalar_comp_of_isSeparated b B X x σ hρ f J kbar p q hcard hℓp c
  refine Eq.trans ?_ ((finsum_congr fun i => congrArg (fun z =>
    (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] _ z)
    (baseChange_limMap_pullback_comp_systemMap B X ℓ f J kbar p q hcard _ _ i)).symm.trans h).symm
  rw [finsum_residueDegree_eq_one_eq_sum f, PadicInt.coe_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [trace_rationalStalkMap_coefficientScalar_comp_rationalStalkFrobenius_pow B X x b σ hρ f c,
    pow_one, PadicInt.algebraMap_apply]

end Rational

section Powers

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] {d : ℕ}
  (b : Module.Basis (Fin d) ℤ_[ℓ] O) {m : ℕ}
  (B : BigEtaleSite.{u}) (X : B.Scheme) [ConnectedSpace X.1] (x : GeometricPoint X.1)
  (σ : EtaleFundamentalGroup X.1 x →* GL (Fin m) O)
  (hρ : Continuous ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ))
  [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [IsNoetherian X.1]
  {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [QuasiCompact f] [IsSeparated f] (J : CompactificationOf (Over.mk f)) (kbar : Type u)
  [Field kbar] [IsAlgClosed kbar] [Algebra k kbar] [Algebra.IsAlgebraic k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] [CharP kbar p] (hcard : Fintype.card k = p ^ q)

local notation "e₀" => canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x

omit [Fintype k] [CharP k p] in
/-- **The twisted trace formula for `ℱ_σ` over every finite extension of `k`**, in the form of the
hypothesis of `Stacks.EtaleCohomology.LAdicSheaf.finsum_trace_comp_pow_eq_of_traceFormula`. -/
public theorem coefficientScalar_traceFormula_fieldExtension_of_isSeparated [Module.Free ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] (hℓp : ℓ ≠ p)
    (hgc : GeometricallyConnected f) (c : O)
    (k' : Type u) [Field k'] [Fintype k'] [Algebra k k'] [Module.Finite k k']
    [Algebra k' kbar] [IsScalarTower k k' kbar] [CharP k' p]
    [IsNoetherian (fieldExtensionScheme B X f k').1] (q' : ℕ)
    (hcard' : Fintype.card k' = p ^ q') :
    ∑ᶠ (y : closedPoints (fieldExtensionScheme B X f k').1)
        (_ : residueDegree (pullback.snd f (specAlgebraMap k k')) y.1 = 1),
        LinearMap.trace ℚ_[ℓ] _
          (LAdicSheaf.rationalStalkMap (LAdicSheaf.inverseImageMap (fieldExtensionProj B X f k')
              (representationLAdicSheafMap B X x e₀ hρ hρ (coefficientScalarRingHom b m c)
                (fun g => coefficientScalarRingHom_commute b m c (σ g).val)))
              (geometricPointAt _ y.1) ∘ₗ
            LAdicSheaf.rationalStalkFrobenius B (fieldExtensionScheme B X f k') ℓ
            (LAdicSheaf.inverseImage (fieldExtensionProj B X f k')
              (representationLAdicSheaf B X x e₀
                ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ)) y.1
            (finite_residueField (pullback.snd f (specAlgebraMap k k')) y.1 y.2) ^ 1) =
      ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] _
        (((ModuleCat.extendScalars.{0, 0, u + 1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map
            (LAdicSheaf.geometricCompactlySupportedCohomologyMap
              (X := fieldExtensionScheme B X f k') (pullback.snd f (specAlgebraMap k k'))
              (compactificationFieldBaseChange f J k') kbar
              (LAdicSheaf.inverseImageMap (fieldExtensionProj B X f k')
                (representationLAdicSheafMap B X x e₀ hρ hρ (coefficientScalarRingHom b m c)
                  (fun g => coefficientScalarRingHom_commute b m c (σ g).val))) i)).hom ∘ₗ
          (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B
            (fieldExtensionScheme B X f k') ℓ (pullback.snd f (specAlgebraMap k k'))
            (compactificationFieldBaseChange f J k') kbar p q' hcard'
            (LAdicSheaf.inverseImage (fieldExtensionProj B X f k')
              (representationLAdicSheaf B X x e₀
                ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ)) i).hom) := by
  have : Algebra.IsAlgebraic k' kbar := Algebra.IsAlgebraic.tower_top (K := k) k'
  let s := specAlgebraMap k k'
  have : ConnectedSpace (fieldExtensionScheme B X f k').1 :=
    hgc.geometrically_connectedSpace s (pullback.fst f s) (pullback.snd f s)
      (IsPullback.of_hasPullback f s)
  obtain ⟨x', rfl⟩ := exists_geometricPoint_map_pullback_fst f k' x
  let g := fieldExtensionProj B X f k'
  let ρ := (Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ
  let φ := (etaleFundamentalGroupMap g.hom x').toMonoidHom
  let σ' := σ.comp φ
  have hρ' : Continuous ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ') :=
    hρ.comp (etaleFundamentalGroupMap g.hom x').continuous
  let β := (nonempty_pullback_inverse_iso B g x').some
  let Φ := asIso (representationLAdicSheafInverseImageHom B g x' β ρ hρ)
  have hΦ := representationLAdicSheafInverseImageHom_naturality B g x' β ρ hρ hρ
    (coefficientScalarRingHom b m c) (fun g => coefficientScalarRingHom_commute b m c (σ g).val)
  have h2 := finsum_trace_coefficientScalar_comp_rationalStalkFrobenius_of_isSeparated b B
    (fieldExtensionScheme B X f k') x' σ' hρ' (pullback.snd f (specAlgebraMap k k'))
    (compactificationFieldBaseChange f J k') kbar p q' hcard' hℓp c
  refine Eq.trans (finsum_congr fun y => finsum_congr fun _ =>
    LAdicSheaf.trace_rationalStalkMap_comp_rationalStalkFrobenius_of_iso Φ _ _ hΦ y.1 _ 1)
    (h2.trans (finsum_congr fun i => congrArg (fun z => (if Even i then (1 : ℚ_[ℓ]) else -1) * z)
      ?_))
  have h3 := LAdicSheaf.trace_rationalMap_comp_rationalFrobenius_pow_of_iso
    (pullback.snd f (specAlgebraMap k k')) (compactificationFieldBaseChange f J k') kbar p q' hcard'
    Φ _ _ hΦ i 1
  rw [pow_one, pow_one] at h3
  exact h3.symm

/-- **The twisted trace formula for `c ∘ (π_X^*)^N` on the sheaf of `σ : π₁ → GL_m(O)`**: for `X`
geometrically connected over `k`, `ℓ ≠ p`, `c ∈ O` and `N ≥ 1`,
`∑_{deg x ∣ N} deg x · Tr_{O/ℤ_ℓ}(c · tr σ(F_x)^{N / deg x}) =
∑ᵢ (-1)ⁱ Tr(c ∘ (π_X^*)^N | Hⁱ_c(X_k̄, ℱ_σ) ⊗ ℚ_ℓ)`. -/
public theorem alternating_trace_coefficientScalar_comp_pow_of_isSeparated [Module.Free ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] (hℓp : ℓ ≠ p)
    (hgc : GeometricallyConnected f) (c : O) (N : ℕ) (hN : N ≠ 0) :
    ∑ᶠ (y : closedPoints X.1) (_ : residueDegree f y.1 ∣ N), (residueDegree f y.1 : ℚ_[ℓ]) *
        algebraMap ℤ_[ℓ] ℚ_[ℓ] (Algebra.trace ℤ_[ℓ] O
          (c * ((σ (geometricFrobeniusFamily f x y)).val ^ (N / residueDegree f y.1)).trace)) =
      ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] _
        (((ModuleCat.extendScalars.{0, 0, u + 1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map
            (LAdicSheaf.geometricCompactlySupportedCohomologyMap f J kbar
              (representationLAdicSheafMap B X x e₀ hρ hρ (coefficientScalarRingHom b m c)
                (fun g => coefficientScalarRingHom_commute b m c (σ g).val)) i)).hom ∘ₗ
          (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f J kbar p q hcard
            (representationLAdicSheaf B X x e₀
              ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) i).hom ^ N) := by
  refine Eq.trans (finsum_congr fun y => finsum_congr fun _ => congrArg (fun z =>
    (residueDegree f y.1 : ℚ_[ℓ]) * z)
    (trace_rationalStalkMap_coefficientScalar_comp_rationalStalkFrobenius_pow B X x b σ hρ f c y
      (N / residueDegree f y.1)).symm) ?_
  exact LAdicSheaf.finsum_trace_comp_pow_eq_of_traceFormula B X ℓ f J kbar p q hcard _ _
    (fun k' _ _ _ _ _ _ _ _ q' hcard' => coefficientScalar_traceFormula_fieldExtension_of_isSeparated b B X x σ hρ
      f J kbar p hℓp hgc c k' q' hcard') N hN

end Powers

end ZhangWeilII
