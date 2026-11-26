module

public import ZhangWeilII.Geometry.FrobeniusAt
public import ZhangWeilII.LinearAlgebra.Weights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PointwiseMixedInverseImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldValuedPointSum
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldExtensionPointTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTraceFormulaPow
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.TwistNegOneTrace
public import StacksFrontier.AlgebraicGeometry.TwistedSheaf.Dimension

/-!
# Degrees of finite-field points and the cohomological cutoff

For a point over a finite field, its residue degree determines the power of Frobenius
that enters the trace formula. Compactly supported cohomology vanishes in sufficiently
large degrees, so the alternating sum has finite support.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII

/-! ### The degree of a point with values in a finite field -/

section Point

variable {X : Scheme.{u}} {K : Type u} [Field K] [Finite K]

/-- The cardinality of a finite field `K` is the power `|κ(x)| ^ [K : κ(x)]` of the cardinality
of the residue field of the point `x` underlying a `K`-valued point `y`. -/
theorem card_eq_pow_frobeniusDegree (y : Spec (.of K) ⟶ X) :
    Nat.card K = Nat.card (X.residueField (pointOf y)) ^ frobeniusDegree y := by
  have := finite_residueField_pointOf y
  let : Algebra (X.residueField (pointOf y)) K := (Scheme.SpecToEquivOfField K X y).2.hom.toAlgebra
  have h : Nat.card K = Nat.card (X.residueField (pointOf y)) ^
      Module.finrank (X.residueField (pointOf y)) K := Module.natCard_eq_pow_finrank
  rw [frobeniusDegree, h, Nat.log_pow Finite.one_lt_card]

end Point

section Degree

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {K : Type u} [Field K] [Algebra k K] [Finite K]

/-- For a point `y` of `X` with values in a finite extension `K` of the finite field `k`, lying
over `x ∈ X`, we have `[K : k] = deg x · [K : κ(x)]`. -/
theorem finrank_eq_residueDegree_mul_frobeniusDegree (y : Spec (.of K) ⟶ X) :
    Module.finrank k K = residueDegree f (pointOf y) * frobeniusDegree y := by
  have := finite_residueField_pointOf y
  have := Fintype.ofFinite k
  have h1 : Nat.card K = Fintype.card k ^ Module.finrank k K := by
    rw [Module.natCard_eq_pow_finrank (K := k) (V := K), Nat.card_eq_fintype_card]
  rw [card_eq_pow_frobeniusDegree y, natCard_residueField_eq_pow_residueDegree f, ← pow_mul] at h1
  exact (Nat.pow_right_injective Fintype.one_lt_card h1).symm

/-- The degree `[K : κ(x)]` of a `K`-valued point over `x` is `[K : k] / deg x`. -/
theorem frobeniusDegree_eq_div (y : Spec (.of K) ⟶ X) :
    frobeniusDegree y = Module.finrank k K / residueDegree f (pointOf y) := by
  have h := finrank_eq_residueDegree_mul_frobeniusDegree f y
  have hpos : 0 < Module.finrank k K := Module.finrank_pos
  rw [h, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero fun h0 => by simp [h, h0] at hpos)]

end Degree

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian X.1]

/-! ### Cohomological bounds -/

section Vanishing

variable {k : Type u} [Field k] (f : X.1 ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar] (F : LAdicSheaf.{u, u + 1} B X ℓ)

/-- **Vanishing in large degrees**: for `X` of finite type over a finite field `k`, there is `N`
such that `Hⁱ_c(X_{k̄}; F) = 0` for all `i ≥ N`. One can take `N = 2 dim X + 1`, by the upper half
`LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_two_mul_lt` of the degree
bound of Stacks Tag 03V2. -/
theorem exists_forall_subsingleton_rationalGeometricCompactlySupportedCohomology [Finite k]
    [LocallyOfFiniteType f] [QuasiCompact f] [IsAlgClosure k kbar] :
    ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ i → Subsingleton
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) := by
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  obtain ⟨D, hD⟩ :=
    exists_natCast_le_of_ne_top (topologicalKrullDim_ne_top_of_locallyOfFiniteType k f)
  refine ⟨2 * D + 1, fun i hi => ModuleCat.subsingleton_of_isZero
    (LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_two_mul_lt B X ℓ f j kbar
      F D hD i (by push_cast at hi; omega))⟩

end Vanishing

end ZhangWeilII
