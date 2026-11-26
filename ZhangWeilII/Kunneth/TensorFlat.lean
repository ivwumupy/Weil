module

public import ZhangWeilII.Kunneth.Tensor
public import ZhangWeilII.Kunneth.Flat
public import ZhangWeilII.Kunneth.Bridge
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LocallyFreeProjectionFormula

/-! # Change of coefficients for the finite level of an ℓ-adic sheaf -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CategoryTheory.LAdicTower
open AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology

universe u

namespace ZhangWeilII

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules

variable {B : BigEtaleSite.{u}} {X : B.Scheme} {ℓ : ℕ} [Fact ℓ.Prime]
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

/-- **The level `𝓕ₙ` of an ℓ-adic sheaf, as a sheaf of `ℤ_ℓ`-modules, is the restriction of
scalars along `ℤ_ℓ → ℤ/ℓⁿ⁺¹` of the level `Fₙ`**, both read on Mathlib's small étale site. -/
def restrictScalarsEtaleLevelIso (F : LAdicSheaf.{u, u + 1} B X ℓ) (n : ℕ) :
    (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (n + 1)) X.1).obj
        (LAdicSheaf.etaleLevel B X ℓ F n) ≅ towerObj (LAdicSheaf.padicTower B X ℓ F) n :=
  (sheafEquivRestrictScalarsIso B X.1 X.property (PadicInt.toZModPow (p := ℓ) (n + 1))).app
    (F.level n)

end ZhangWeilII
