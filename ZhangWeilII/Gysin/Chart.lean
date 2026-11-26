module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurveChart

/-!
# Smooth divisors given by local equations

In D. Zhang, *On an elementary proof of Weil II*, the relative purity theorem is applied to the
closed embedding `i : Y → 𝔸ⁿ` of a smooth hypersurface. The form of smoothness of the pair
`(𝔸ⁿ, Y)` which the proofs of cohomological purity use is the existence of a local equation which
is a smooth function: every point of `Y` has an open neighbourhood `V` in the ambient scheme with
a smooth morphism `φ : V → 𝔸¹_k` whose fibre over the origin is `Y ∩ V`.

## Main definitions

* `ZhangWeilII.HasSmoothLocalEquations k i`: the closed immersion `i : Z → U` of `k`-schemes is,
  locally on `U`, the fibre over the origin of a smooth morphism to the affine line over `k`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology.Purity

universe u

namespace ZhangWeilII

/-- The morphism `i : Z → U` of schemes over a field `k` has *smooth local equations*: every
point of `Z` has an open neighbourhood `V` in `U` with a smooth morphism `φ : V → 𝔸¹_k` whose
fibre over the origin is `Z ∩ V`. For a closed immersion `i`, this says that `Z` is a smooth
divisor of `U` in the sense used in cohomological purity (SGA 4 XVI 3.7). -/
def HasSmoothLocalEquations (k : Type u) [Field k] {U Z : Scheme.{u}} (i : Z ⟶ U) : Prop :=
  ∀ z : Z, ∃ (V : U.Opens) (_ : i.base z ∈ V)
    (φ : V.toScheme ⟶ 𝔸(ULift.{u} (Fin (0 + 1)); Spec (.of k)))
    (ψ : (i ⁻¹ᵁ V).toScheme ⟶ Spec (.of k)),
    Smooth φ ∧ IsPullback (i ∣_ V) ψ φ (origin k)

end ZhangWeilII
