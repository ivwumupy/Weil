module

public import ZhangWeilII.Kunneth.Lattice
public import ZhangWeilII.Kunneth.Tensor
public import ZhangWeilII.Kunneth.TowerAlgebra
public import ZhangWeilII.Main.Inputs

/-!
# The Künneth step: notation

The Künneth formula for the external tensor powers `ℰ^{⊠n}` (D. Zhang, *On an elementary proof of
Weil II*, proof that Proposition 1.5 implies Theorem 1.1) is proved in this project by induction
on `n`, through a *two-factor step*: for `U = X ×_k Y` with `Y` a smooth affine curve, lisse flat
sheaves `G` on `X` and `E'` on `Y`, and `d` such that `H^i_c(X_k̄; 𝓖_m) = 0` for `i < d` on all
levels, there is a Frobenius-equivariant injection

`H^d_c(X_k̄; G) ⊗ H¹_c(Y_k̄; E') → H^{d+1}_c(U_k̄; g^*G ⊗ h^*E')`.

It is obtained at finite levels (Leray spectral sequence along `h : U → Y`, projection formula,
base change, and a lattice `𝓛 ⊂ R^d a_! 𝓖` on `Spec k`), and then in the limit. This file fixes the
notation for the towers of cohomology groups which occur in the statements.

## Main definitions

* `cohomologyTower`: the tower `m ↦ H^i_c(X_k̄; 𝓣_m)` of a tower `𝓣` of sheaves, with its Frobenius
  `cohomologyTowerFrobenius`.
* `latticeModuleTower`: the tower `Ω_m = H⁰_c(Spec k̄; 𝓛_m)` of the lattice, with its Frobenius
  `latticeModuleTowerFrobenius`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII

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
  (a : X.1 ⟶ Spec (.of k)) (ja : CompactificationOf (Over.mk a))
  (kbar : Type u) [Field kbar] [Algebra k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- **The tower `m ↦ H^i_c(X_k̄; 𝓣_m)`** of the compactly supported cohomology groups of a tower
`𝓣` of sheaves of `ℤ_ℓ`-modules on `X`. -/
abbrev cohomologyTower (𝓣 : ℕᵒᵖ ⥤ EtaleModules.{u, 0} ℤ_[ℓ] X.1) (i : ℤ) :
    ℕᵒᵖ ⥤ ModuleCat.{u + 1} ℤ_[ℓ] :=
  𝓣 ⋙ compactSupportSheafCohomology ℤ_[ℓ] a ja kbar i

/-- **The geometric Frobenius on the tower `m ↦ H^i_c(X_k̄; 𝓣_m)`.** -/
abbrev cohomologyTowerFrobenius (𝓣 : ℕᵒᵖ ⥤ EtaleModules.{u, 0} ℤ_[ℓ] X.1) (i : ℤ) :
    cohomologyTower B X ℓ a ja kbar 𝓣 i ⟶ cohomologyTower B X ℓ a ja kbar 𝓣 i :=
  Functor.whiskerLeft 𝓣 (compactSupportSheafFrobenius ℤ_[ℓ] a ja kbar p q hcard i)

variable [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a]
  (G : LAdicSheaf.{u, u + 1} B X ℓ) (hG : IsFlatLAdic G) (d : ℕ)
  (j₀ : CompactificationOf (Over.mk (𝟙 (Spec (.of k)))))

/-- **The tower `Ω_m = H⁰_c(Spec k̄; 𝓛_m)`** of `ℤ_ℓ`-modules of the lattice `𝓛 ⊂ R^d a_! 𝓖`: the
stalks of the sheaves `𝓛_m` at the geometric point of `Spec k`, with the action of the Frobenius
(`ZhangWeilII.latticeModuleTowerFrobenius`). -/
abbrev latticeModuleTower : ℕᵒᵖ ⥤ ModuleCat.{u + 1} ℤ_[ℓ] :=
  lattice B X ℓ a ja G hG d ⋙
    compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0

/-- **The geometric Frobenius on the tower `Ω_m = H⁰_c(Spec k̄; 𝓛_m)`.** -/
abbrev latticeModuleTowerFrobenius :
    latticeModuleTower B X ℓ a ja kbar G hG d j₀ ⟶ latticeModuleTower B X ℓ a ja kbar G hG d j₀ :=
  Functor.whiskerLeft (lattice B X ℓ a ja G hG d)
    (compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar p q hcard 0)

end ZhangWeilII
