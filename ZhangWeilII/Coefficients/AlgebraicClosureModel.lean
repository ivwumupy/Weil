module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PadicIntegerRingValuation
public import ZhangWeilII.Coefficients.Frobenius

/-! # Lisse sheaves with algebraic closure coefficients

A finite model consists of a finite subextension `E ⊆ ℚ̄_ℓ` and a lisse sheaf with an action of
its ring of integers. The stalks and compactly supported cohomology over `ℚ̄_ℓ` are obtained by
extending scalars from `E` along its given inclusion.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII

attribute [local instance] padicIntAlgebraOfRat HasDerivedCategory.standard
  moduleCat_hasLimitsOfSize isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over
  hasWeakSheafify

/-- The fraction field of the ring of integers of a finite extension of `ℚ_ℓ`
is obtained by inverting `ℓ`. -/
instance isLocalization_powers_padicIntegerRing (ℓ : ℕ) [Fact ℓ.Prime] (E : Type)
    [Field E] [Algebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] :
    IsLocalization (Submonoid.powers (ℓ : integralClosure ℤ_[ℓ] E)) E := by
  let O := integralClosure ℤ_[ℓ] E
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors
    (natCast_ne_zero_padicIntegerRing ℓ (E' := E))
  apply (IsLocalization.iff_of_le_of_exists_dvd (Submonoid.powers (ℓ : O))
    (nonZeroDivisors O) hle ?_).mpr
  · exact integralClosure.isFractionRing_of_finite_extension ℚ_[ℓ] E
  · intro x hx
    obtain ⟨n, hn⟩ := exists_dvd_natCast_pow_padicIntegerRing ℓ
      (mem_nonZeroDivisors_iff_ne_zero.mp hx)
    exact ⟨(ℓ : O) ^ n, ⟨n, rfl⟩, hn⟩

/-- A lisse `ℚ̄_ℓ`-sheaf presented by a finite field of definition and an integral model. -/
structure LisseQbarSheaf (B : BigEtaleSite.{u}) (X : B.Scheme) [IsNoetherian X.1]
    (ℓ : ℕ) [Fact ℓ.Prime] where
  /-- The finite subextension in which the sheaf is defined. -/
  E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])
  [finite : FiniteDimensional ℚ_[ℓ] E]
  /-- The integral model over the ring of integers of the coefficient field. -/
  lattice : LAdicSheaf.CoefficientSheaf B X ℓ (integralClosure ℤ_[ℓ] E)
  isLisse : lattice.toLAdicSheaf.IsLisse

namespace LisseQbarSheaf

attribute [instance] finite

variable {B : BigEtaleSite.{u}} {X : B.Scheme} [IsNoetherian X.1] {ℓ : ℕ} [Fact ℓ.Prime]
  (F : LisseQbarSheaf B X ℓ)

/-- Geometric Frobenius on the `ℚ̄_ℓ`-stalk at a finite-field point. -/
abbrev frobeniusAt {K : Type u} [Field K] [Finite K] (y : Spec (.of K) ⟶ X.1) :=
  letI := F.lattice.rationalStalkModule (geometricPointAt _ (pointOf y)) F.E
  (Coefficients.frobeniusAt F.E F.lattice y).baseChange (AlgebraicClosure ℚ_[ℓ])

/-- The pointwise weight bound measured by the specified embedding of `ℚ̄_ℓ`. -/
def HasPointwiseWeightLE (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) (w : ℝ) : Prop :=
  ∀ (K : Type u) [Field K] [Finite K] (y : Spec (.of K) ⟶ X.1) (γ : AlgebraicClosure ℚ_[ℓ]),
    Module.End.HasEigenvalue (F.frobeniusAt y) γ → ‖ι γ‖ ≤ (Nat.card K : ℝ) ^ (w / 2)

/-- Geometric Frobenius on compactly supported cohomology with `ℚ̄_ℓ` coefficients. -/
abbrev frobHc {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
    (p e : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ e) (i : ℤ) :=
  letI := F.lattice.rationalCohomologyModule f j kbar i F.E
  (Coefficients.frobHc F.E F.lattice f j kbar p e hcard i).baseChange (AlgebraicClosure ℚ_[ℓ])

end LisseQbarSheaf
end ZhangWeilII
