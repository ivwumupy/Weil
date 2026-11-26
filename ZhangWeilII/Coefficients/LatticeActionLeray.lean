module

public import ZhangWeilII.Kunneth.Lattice
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.HigherDirectImageStalkTowerNatural

/-! # Naturality in coefficients of the Leray comparison over a point -/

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

variable (jk : CompactificationOf (Over.mk (𝟙 (Spec (.of k)))))
  (kbar : Type u) [Field kbar] [IsAlgClosed kbar] [Algebra k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)


/-- The point comparison on the tower simultaneously intertwines geometric Frobenius
and every endomorphism of the integral coefficient sheaf. -/
theorem exists_padicTower_pointComparison_natural (r : ℕ) :
    ∃ Θ : lowerShriekLevelTower B X ℓ a ja G r ⋙
          compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) jk kbar 0 ≅
        LAdicSheaf.padicTower B X ℓ G ⋙ compactSupportSheafCohomology ℤ_[ℓ] a ja kbar r,
      (Functor.whiskerLeft (lowerShriekLevelTower B X ℓ a ja G r)
          (compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) jk kbar p q hcard 0) ≫ Θ.hom =
        Θ.hom ≫ Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ G)
          (compactSupportSheafFrobenius ℤ_[ℓ] a ja kbar p q hcard r)) ∧
      ∀ φ : G ⟶ G, Functor.whiskerRight (Functor.whiskerRight (LAdicSheaf.padicTowerMap φ)
          (lowerShriekHomology ℤ_[ℓ] a ja r))
          (compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) jk kbar 0) ≫ Θ.hom =
        Θ.hom ≫ Functor.whiskerRight (LAdicSheaf.padicTowerMap φ)
          (compactSupportSheafCohomology ℤ_[ℓ] a ja kbar r) := by
  obtain ⟨Ψ, hΨ⟩ := exists_lowerShriekHomology_pointCohomology_iso B ℓ a ja ja jk kbar p q hcard r
  let L := padicTowerTorsionLift B X ℓ G
  refine ⟨NatIso.ofComponents (fun n => Ψ.app (L.obj n))
    (fun {n n'} f => Ψ.hom.naturality (L.map f)), ?_, ?_⟩
  · exact NatTrans.ext (funext fun n => NatTrans.congr_app hΨ (L.obj n))
  · intro φ
    refine NatTrans.ext (funext fun n => ?_)
    let x : L.obj n ⟶ L.obj n := ObjectProperty.homMk ((LAdicSheaf.padicTowerMap φ).app n)
    exact Ψ.hom.naturality x

end ZhangWeilII.Coefficients
