module

public import ZhangWeilII.Cohomology.GysinSequence
public import ZhangWeilII.Geometry.AffineSpace
public import ZhangWeilII.Geometry.FrobeniusAt
public import ZhangWeilII.Geometry.Hyperplane
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.TwistNegOne
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.IotaRealizableSheaf
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-! # Rational compactly supported cohomology, Frobenius and the Gysin sequence

These definitions describe the underlying `ℚ_ℓ`-spaces for the vanishing and purity
theorems used in the proof of Proposition 1.5. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius TensorProduct

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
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

/-! ### Cohomology with compact support and its Frobenius -/

section Cohomology

variable (X : B.Scheme) [IsNoetherian X.1] {k : Type u} [Field k] [Fintype k]
  (f : X.1 ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
  (F : LAdicSheaf.{u, u + 1} B X ℓ) (i : ℤ)

/-- The cohomology group `Hⁱ_c(X_{k̄}; F)` (with `ℚ_ℓ`-coefficients) of an `ℓ`-adic sheaf `F` on a
scheme `X` over the finite field `k`; here `j` is a compactification of `X` over `k`. -/
abbrev Hc : Type (u + 1) :=
  LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i

/-- The geometric Frobenius `F` (relative to the finite field `k` with `p ^ q` elements) acting on
`Hⁱ_c(X_{k̄}; F)`. -/
abbrev frobHc : Module.End ℚ_[ℓ] (Hc B ℓ X f j kbar F i) :=
  (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard F i).hom

end Cohomology

/-! ### Artin's vanishing theorem and Poincaré duality -/

/-- **Artin's vanishing theorem and Poincaré duality**, in the form used in the paper: for a
lisse sheaf `F` on a smooth affine scheme `X` of relative dimension `d` over a finite field `k`,
`H^e_c(X_{k̄}; F) = 0` for `e < d`. ("The exact sequence (†) begins at `Hⁿ_c` thanks to Artin's
vanishing theorem and Poincaré duality.") -/
def VanishingBelowDimension : Prop :=
  ∀ (X : B.Scheme) [IsNoetherian X.1] (k : Type u) [Field k] [Fintype k]
    (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar] [IsAffine X.1] (d : ℕ) [SmoothOfRelativeDimension d f],
    (ℓ : k) ≠ 0 → ∀ F : LAdicSheaf.{u, u + 1} B X ℓ, F.IsLisse →
      ∀ e : ℤ, e < d → Subsingleton (Hc B ℓ X f j kbar F e)

/-! ### The exact sequence (†) and the weak Lefschetz theorem -/

section Pair

variable (X Y : B.Scheme) [IsNoetherian X.1] [IsNoetherian Y.1] {k : Type u} [Field k]
  [Fintype k] (fX : X.1 ⟶ Spec (.of k)) (i : Y ⟶ X)
  (jX : CompactificationOf (Over.mk fX))
  (jY : CompactificationOf (Over.mk (B.inclusion.map i ≫ fX)))
  (kbar : Type u) [Field kbar] [Algebra k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q) [NeZero (ℓ : k)]
  {F : LAdicSheaf.{u, u + 1} B X ℓ} (hF : F.IsLisse) (d : ℕ)

/-- The type of long exact sequences (†),

`0 → H^d_c(X; F) → H^d_c(X; Rj_*j^*F) → H^{d-1}_c(Y; i^*F(-1)) → H^{d+1}_c(X; F) → ⋯`,

for a closed subscheme `i : Y → X` and a lisse sheaf `F` on `X`, with Frobenius-equivariant
maps: the outer terms are the cohomology groups of `F` on `X` and of the Tate twist `i^*F(-1)` on
`Y`, with their geometric Frobenius endomorphisms; the middle terms (the groups
`H^e_c(X; Rj_*j^*F)` for the inclusion `j` of the complement of `Y`) are part of the data. In the
paper `X = 𝔸ⁿ`, `d = n` and `Y` is a smooth hypersurface. -/
abbrev GysinSequenceOf : Type (u + 2) :=
  GysinSequence (K := ℚ_[ℓ])
    (fun e : ℕ => Hc B ℓ X fX jX kbar F ((d : ℤ) + e))
    (fun e : ℕ => Hc B ℓ Y (B.inclusion.map i ≫ fX) jY kbar
      (LAdicSheaf.twistNegOne (B.inclusion.map i ≫ fX) (hF.inverseImage i)) ((d : ℤ) - 1 + e))
    (fun e : ℕ => frobHc B ℓ X fX jX kbar p q hcard F ((d : ℤ) + e))
    (fun e : ℕ => frobHc B ℓ Y (B.inclusion.map i ≫ fX) jY kbar p q hcard
      (LAdicSheaf.twistNegOne (B.inclusion.map i ≫ fX) (hF.inverseImage i)) ((d : ℤ) - 1 + e))

end Pair

end ZhangWeilII
