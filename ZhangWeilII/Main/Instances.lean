module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesCtf
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafHom

/-!
# The standing instance hypotheses of the `ℓ`-adic formalism

In the Stacks Project in Lean, statements about `ℓ`-adic sheaves on the schemes of a big étale
site `B` carry three families of instance hypotheses: the direct image functors of sheaves of
`ℤ/ℓⁿ⁺¹`-modules between small étale sites are right adjoints (i.e. the inverse image functors
exist), and (weak) sheafification of presheaves of `ℤ/ℓⁿ⁺¹`-modules exists on the small étale
sites and on their localizations. They hold for every `B` and every `ℓ`; this file records the
three facts, in the form in which the statements of `ZhangWeilII` carry them, so that the final
theorems can be stated without them.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale

universe u

namespace ZhangWeilII

variable (B : BigEtaleSite.{u}) (ℓ : ℕ)

/-- The direct image of sheaves of `ℤ/ℓⁿ⁺¹`-modules between small étale sites is a right adjoint:
the inverse image functor exists. -/
theorem isRightAdjoint_sheafPushforwardContinuous (n : ℕ) (S T : B.Scheme) (g : T ⟶ S) :
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint :=
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring.{u, 0}
    (B := B) (Λ := ZMod (ℓ ^ (n + 1))) S T g

/-- Weak sheafification of presheaves of `ℤ/ℓⁿ⁺¹`-modules exists on the localizations of the
small étale sites. -/
theorem hasWeakSheafify_over (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property) :
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) :=
  SmallEtale.hasWeakSheafify_over_moduleCat_ring.{u, 0} (B := B) (Λ := ZMod (ℓ ^ (n + 1))) T V

/-- Weak sheafification of presheaves of `ℤ/ℓⁿ⁺¹`-modules exists on the small étale sites. -/
theorem hasWeakSheafify (n : ℕ) (T : B.Scheme) :
    HasWeakSheafify (SmallEtale.topology B T.obj T.property)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) := by
  have : HasSheafify (SmallEtale.topology B T.obj T.property)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) :=
    Stacks.ConstantSheaf.hasSheafify_moduleCat_of_univLE.{u + 1, u, 0, u + 1}
      (SmallEtale.topology B T.obj T.property) (ZMod (ℓ ^ (n + 1)))
  infer_instance

end ZhangWeilII
