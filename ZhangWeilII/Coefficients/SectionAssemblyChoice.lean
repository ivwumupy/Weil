module

public import ZhangWeilII.Coefficients.ConnectedSection
public import ZhangWeilII.Coefficients.FieldExtension
public import ZhangWeilII.Coefficients.GysinSequence
public import ZhangWeilII.Coefficients.SectionAssembly
public import ZhangWeilII.Coefficients.SectionAssemblyPoints
public import ZhangWeilII.Gysin.Section
public import ZhangWeilII.WeakLefschetz.UpperVanishing

/-! # The finite field and hyperplane of Construction 2.5 -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius TensorProduct

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify

variable {B : BigEtaleSite.{u}} {k : Type u} [Field k] [Fintype k]
  {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  (E : Type) [Field E] [Algebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
  [Algebra O E] [IsLocalization (Submonoid.powers (ℓ : O)) E]
  [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] O E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]
  (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q) (hℓ : ℓ ≠ p)
  {n : ℕ} (G : LAdicSheaf.CoefficientSheaf B (affineSpace B k n) ℓ O)
  (hG : G.toLAdicSheaf.IsLisse) (j : CompactificationOf (Over.mk (affineSpaceMap k n)))
  {V : Type (u + 1)} [AddCommGroup V] [Module E V] (φ : Module.End E V)
  (t : ∀ (K : Type u) [Field K] [Fintype K] [Algebra k K], K → E)

set_option maxHeartbeats 2000000 in
include hℓ hG in
/-- Construction 2.5 and equation (2.2.1) for an external power with coefficients in `E`.
A smooth, geometrically connected hyperplane in the weak Lefschetz open supplies the
section after a finite extension of the ground field. -/
theorem exists_sectionData_of_externalPower (hn : 2 ≤ n)
    (ht : ∀ (K : Type u) [Field K] [Fintype K] [Algebra k K] (x : Fin n → K),
      frobeniusTraceAt E G (affineSpacePoint k x) = ∏ i, t K (x i))
    (hκ : letI := G.rationalCohomologyModule (affineSpaceMap k n) j kbar n E
      ∃ κ : (⨂[E] _ : Fin n, V) →ₗ[E] LAdicSheaf.rationalGeometricCompactlySupportedCohomology
          B (affineSpace B k n) ℓ (affineSpaceMap k n) j kbar G.toLAdicSheaf n,
        Function.Injective κ ∧ κ ∘ₗ PiTensorProduct.map (fun _ : Fin n => φ) =
          frobHc E G (affineSpaceMap k n) j kbar p q hcard n ∘ₗ κ) :
    Nonempty (SectionData φ t n) := by
  have hunit : (ℓ : k) ≠ 0 := fun h => hℓ ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1
    ((CharP.cast_eq_zero_iff k p ℓ).1 h)).symm
  obtain ⟨D, hD, hvan⟩ :=
    exists_ne_zero_forall_subsingleton_standardOpenPushforwardCohomology B ℓ kbar hunit hG j
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic k kbar := IsAlgClosure.isAlgebraic
  obtain ⟨k', hfin, a, c, hDa, hsm, hgc⟩ :=
    exists_smooth_geometricallyConnected_section k kbar n hn D hD
  have : Finite k' := Module.finite_of_finite k
  let : Fintype k' := Fintype.ofFinite k'
  have : CharP k' p := charP_of_injective_algebraMap (algebraMap k k').injective p
  have : NeZero (ℓ : k') := ⟨by rw [← map_natCast (algebraMap k k')]; exact (map_ne_zero _).2 hunit⟩
  have : IsAlgClosure k' kbar := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) k'⟩
  obtain ⟨m, -, hcard'⟩ := exists_card_intermediateField hcard k'
  let X := affineSpaceExt B k k' n
  let fX := affineSpaceExtMap k k' n
  let G' := LAdicSheaf.CoefficientSheaf.inverseImage (affineSpaceExtProj B k k' n) G
  have hG' : G'.toLAdicSheaf.IsLisse := hG.inverseImage _
  let P := sectionPoly a c
  let i := hypersurfaceι B k k' n P
  let jX := compactificationFieldBaseChange (affineSpaceMap k n) j k'
  let jY := jX.restrictClosed (B.inclusion.map i)
  let jU := (hypersurfaceComplement B k k' P).ι
  have hM := hvan k' a c hDa hsm jU (etaleInjectiveResolution ℤ_[ℓ] _)
    (etaleInjectiveResolutionUnit ℤ_[ℓ] _) (quasiIso_etaleInjectiveResolutionUnit_app ℤ_[ℓ] _)
    (injective_etaleInjectiveResolution_obj_X ℤ_[ℓ] _) (range_hypersurfaceComplement_ι B k' P)
  have hzero := subsingleton_Hc_hypersurface_of_lt B ℓ k' kbar P hsm jY _
    (LAdicSheaf.isLisse_twistNegOne (B.inclusion.map i ≫ fX) (hG'.inverseImage i))
    ((n : ℤ) - 2) (by omega)
  let := G.rationalCohomologyModule (affineSpaceMap k n) j kbar n E
  obtain ⟨κ, hκinj, hκF⟩ := hκ
  have hext := exists_injective_fieldExtension E G (affineSpaceMap k n) j k'
    kbar n (PiTensorProduct.map (fun _ : Fin n => φ)) p q hcard m hcard' κ hκinj hκF
  let H := twistNegOne (B.inclusion.map i ≫ fX) (LAdicSheaf.CoefficientSheaf.inverseImage i G')
    (hG'.inverseImage i)
  obtain ⟨S, hS⟩ := exists_weakLefschetz_of_open_vanishing E G' hG' fX i jX kbar
    p (q * (m + 1)) hcard' hℓ jU (etaleInjectiveResolution ℤ_[ℓ] _)
    (etaleInjectiveResolutionUnit ℤ_[ℓ] _) (quasiIso_etaleInjectiveResolutionUnit_app ℤ_[ℓ] _)
    (injective_etaleInjectiveResolution_obj_X ℤ_[ℓ] _)
    (hasSmoothLocalEquations_hypersurfaceι B k k' n P hsm)
    (range_hypersurfaceComplement_ι B k' P) n hzero hM
  have hκ' (b : ℤ) (hb : b = n) :
      letI := G'.rationalCohomologyModule fX jX kbar b E
      ∃ κ' : (⨂[E] _ : Fin n, V) →ₗ[E] Hc B ℓ X fX jX kbar G'.toLAdicSheaf b,
        Function.Injective κ' ∧ κ' ∘ₗ (PiTensorProduct.map (fun _ : Fin n => φ)) ^ (m + 1) =
          frobHc E G' fX jX kbar p (q * (m + 1)) hcard' b ∘ₗ κ' := by
    subst b
    exact hext
  obtain ⟨κ', hκinj', hκF'⟩ := hκ' ((n : ℤ) + (0 : ℕ)) (by simp)
  have := locallyOfFiniteType_sectionMap B (k := k) k' a c
  have := smoothOfRelativeDimension_sectionMap B (k := k) k' a c hsm
  have : GeometricallyConnected (sectionMap B (k := k) k' a c) := by
    rw [sectionMap, hypersurfaceι_comp]; exact hgc
  have : ConnectedSpace (hypersurface B k' n P).1 :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := sectionMap B (k := k) k' a c)
  have : ConnectedSpace X.1 := connectedSpace_affineSpace_baseChange k k' n
  have : ConnectedSpace ↥(pullback fX (specAlgebraMap k' kbar)) :=
    connectedSpace_affineSpaceExt_baseChange k k' kbar n
  have : ConnectedSpace ↥(pullback (sectionMap B (k := k) k' a c) (specAlgebraMap k' kbar)) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (IsPullback.of_hasPullback _ _)
  exact sectionData_of_weakLefschetz E kbar p (q * (m + 1)) hcard' hℓ a c G' H jX jY φ t
    hG' (LAdicSheaf.isLisse_twistNegOne (B.inclusion.map i ≫ fX) (hG'.inverseImage i)) (m + 1) m.succ_ne_zero
    (by rw [hcard', hcard, pow_mul])
    (fun K _ _ _ _ _ => finsum_frobeniusTraceAt_affineSpaceExt E G k' K (t K) (ht K))
    (fun K _ _ _ _ _ _ => finsum_frobeniusTraceAt_hypersurface E G k' K (t K) (ht K) hG a c)
    S hS κ' hκinj' hκF'

end ZhangWeilII.Coefficients
