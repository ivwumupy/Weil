module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LFunctionRationalSheaf
public import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# The geometric Frobenius at a point with values in a finite field

In D. Zhang, *On an elementary proof of Weil II*, for a lisse sheaf `ℰ` on `𝔸¹_{𝔽_q}` and a point
`x ∈ 𝔽_{q^m}` one considers the geometric Frobenius `F_x` at the `𝔽_{q^m}`-point `x`, acting on the
stalk `ℰ_{x̄}`, and the trace function `t(x) = ι Tr(F_x, ℰ_{x̄})`.

Here `X` is a (Noetherian) scheme of a big étale site `B`, `F` is an ℓ-adic sheaf on `X` in the
sense of the Stacks Project (`AlgebraicGeometry.SmallEtale.LAdicSheaf`), `K` is a finite field,
and a `K`-valued point of `X` is a morphism `y : Spec K ⟶ X`. If `x ∈ X` is the image of `y`,
then `κ(x) ⊆ K` and the geometric Frobenius at `y` is `π_x ^ [K : κ(x)]`, where `π_x` is the
geometric Frobenius at `x` acting on the rational stalk `F_{x̄} ⊗ ℚ_ℓ`
(`Stacks.EtaleCohomology.LAdicSheaf.rationalStalkFrobenius`).

## Main definitions

* `ZhangWeilII.pointOf y`: the point of `X` underlying `y : Spec K ⟶ X`.
* `ZhangWeilII.frobeniusDegree y`: the degree `[K : κ(x)]`.
* `ZhangWeilII.frobeniusAt B X ℓ F y`: the geometric Frobenius `F_y` at the `K`-valued point `y`,
  an endomorphism of the rational stalk of `F`.
* `ZhangWeilII.frobeniusTraceAt B X ℓ F y`: its trace `Tr(F_y, F_{ȳ}) ∈ ℚ_ℓ`.
* `ZhangWeilII.HasPointwiseWeightLE B X ℓ F ι w`: `F` has *pointwise weight `≤ w`* for
  `ι : ℚ_ℓ → ℂ`: for every finite field `K`, every `K`-valued point `y` and every eigenvalue `γ`
  of `F_y`, one has `|ι(γ)| ≤ |K|^{w/2}`. (For `K = 𝔽_{q^m}` this is the bound `q^{mw/2}` of the
  paper.)

## Implementation notes

As everywhere in the Stacks Project in Lean, statements about ℓ-adic sheaves on the schemes of a
big étale site `B` carry three families of instance hypotheses (existence of sheafification and
of the inverse image functors for sheaves of `ℤ/ℓⁿ⁺¹`-modules on the small étale sites). They
hold for every `B` and are discharged once and for all in the final statements of
`ZhangWeilII.Main`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology
  Stacks.Frobenius

universe u

namespace ZhangWeilII

section Point

variable {X : Scheme.{u}} {K : Type u} [Field K]

/-- The point of `X` underlying a `K`-valued point `y : Spec K ⟶ X`. -/
def pointOf (y : Spec (.of K) ⟶ X) : X := (Scheme.SpecToEquivOfField K X y).1

/-- The residue field of the point underlying a point with values in a finite field is finite. -/
theorem finite_residueField_pointOf [Finite K] (y : Spec (.of K) ⟶ X) :
    Finite (X.residueField (pointOf y)) :=
  Finite.of_injective (Scheme.SpecToEquivOfField K X y).2.hom
    (Scheme.SpecToEquivOfField K X y).2.hom.injective

/-- The degree `[K : κ(x)]` of a `K`-valued point `y` over its underlying point `x`, for a finite
field `K`: the exponent `e` with `|K| = |κ(x)|^e`. -/
def frobeniusDegree (y : Spec (.of K) ⟶ X) : ℕ :=
  Nat.log (Nat.card (X.residueField (pointOf y))) (Nat.card K)

end Point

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
  [IsNoetherian X.1] (F : LAdicSheaf.{u, u + 1} B X ℓ) {K : Type u} [Field K] [Finite K]

/-- The geometric Frobenius `F_y` at a point `y : Spec K ⟶ X` with values in a finite field `K`,
acting on the rational stalk of the ℓ-adic sheaf `F` at a geometric point over `y`: the power
`π_x ^ [K : κ(x)]` of the geometric Frobenius at the underlying point `x`. -/
def frobeniusAt (y : Spec (.of K) ⟶ X.1) :
    Module.End ℚ_[ℓ] (LAdicSheaf.rationalStalkLeft B X ℓ F (geometricPointAt X.1 (pointOf y))) :=
  LAdicSheaf.rationalStalkFrobenius B X ℓ F (pointOf y) (finite_residueField_pointOf y) ^
    frobeniusDegree y

/-- The trace `Tr(F_y, F_{ȳ}) ∈ ℚ_ℓ` of the geometric Frobenius at a point `y` with values in a
finite field. For a sheaf `ℰ` on the affine line, `t(x) = ι (frobeniusTraceAt ℰ x)` is the trace
function of the paper. -/
def frobeniusTraceAt (y : Spec (.of K) ⟶ X.1) : ℚ_[ℓ] :=
  LinearMap.trace ℚ_[ℓ] _ (frobeniusAt B X ℓ F y)

/-- The ℓ-adic sheaf `F` has *pointwise weight `≤ w`* for `ι : ℚ_ℓ → ℂ` if for every finite field
`K`, every `K`-valued point `y` of `X` and every eigenvalue `γ` of the geometric Frobenius `F_y`
at `y`, we have `|ι(γ)| ≤ |K|^{w/2}`. The numbers `ι(γ)` are the complex roots of the image under
`ι` of the characteristic polynomial of `F_y`. -/
def HasPointwiseWeightLE (ι : ℚ_[ℓ] →+* ℂ) (w : ℝ) : Prop :=
  ∀ (K : Type u) [Field K] [Finite K] (y : Spec (.of K) ⟶ X.1) (z : ℂ),
    ((frobeniusAt B X ℓ F y).charpoly.map ι).IsRoot z → ‖z‖ ≤ (Nat.card K : ℝ) ^ (w / 2)

end ZhangWeilII
