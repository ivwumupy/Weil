module

public import ZhangWeilII.Kunneth.LatticeLimit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriekEnd

/-!
# Coefficient endomorphisms on the Künneth lattice

An endomorphism of a flat sheaf acts on the stable images of the transitions in
its tower of higher direct images with proper support. The action descends to
the finite coefficient forms and to their geometric cohomology over a point.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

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
  [IsNoetherian X.1] {k : Type u} [Field k] [Fintype k]
  (a : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a]
  (ja : CompactificationOf (Over.mk a)) (G : LAdicSheaf.{u, u + 1} B X ℓ)

variable (hG : IsFlatLAdic G) (d : ℕ)

/-- The action of a sheaf endomorphism on the Künneth lattice. -/
def latticeEnd (φ : G ⟶ G) : lattice B X ℓ a ja G hG d ⟶ lattice B X ℓ a ja G hG d :=
  haveI := isNoetherianObject_lowerShriekLevelTower B X ℓ a ja G (d + 1) 0
  (latticeLES B X ℓ a ja G hG d).stableImageMap
    (Functor.whiskerRight (LAdicSheaf.padicTowerMap φ) (lowerShriekHomology ℤ_[ℓ] a ja d))

/-- The lattice inclusion intertwines the action and the endomorphism on the ambient tower. -/
@[reassoc]
theorem latticeEnd_ι (φ : G ⟶ G) :
    latticeEnd B X ℓ a ja G hG d φ ≫ latticeι B X ℓ a ja G hG d =
      latticeι B X ℓ a ja G hG d ≫
        Functor.whiskerRight (LAdicSheaf.padicTowerMap φ) (lowerShriekHomology ℤ_[ℓ] a ja d) :=
  haveI := isNoetherianObject_lowerShriekLevelTower B X ℓ a ja G (d + 1) 0
  (latticeLES B X ℓ a ja G hG d).stableImageMap_ι _

variable (j₀ : CompactificationOf (Over.mk (𝟙 (Spec (.of k)))))
  (kbar : Type u) [Field kbar] [Algebra k kbar]

/-- The induced action on the geometric cohomology of the lattice at the base point. -/
abbrev latticeModuleTowerEnd (φ : G ⟶ G) :
    latticeModuleTower B X ℓ a ja kbar G hG d j₀ ⟶ latticeModuleTower B X ℓ a ja kbar G hG d j₀ :=
  Functor.whiskerRight (latticeEnd B X ℓ a ja G hG d φ)
    (compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0)

end ZhangWeilII.Coefficients
