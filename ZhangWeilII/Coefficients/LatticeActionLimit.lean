module

public import ZhangWeilII.Coefficients.LatticeAction
public import ZhangWeilII.Coefficients.LatticeActionLeray
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.HigherDirectImageStalkTowerNatural

/-! # The rational Künneth lattice with its coefficient action -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

private theorem paste {D : Type*} [Category* D] {A B C : D}
    {a : A ⟶ A} {b : B ⟶ B} {c : C ⟶ C} {f : A ⟶ B} {g : B ⟶ C}
    (h : a ≫ f = f ≫ b) (h' : b ≫ g = g ≫ c) : a ≫ f ≫ g = (f ≫ g) ≫ c := by
  rw [reassoc_of% h, h', Category.assoc]

private theorem map_square {C D : Type*} [Category* C] [Category* D] (T : C ⥤ D)
    {X Y : C} {a : X ⟶ X} {b : Y ⟶ Y} {f : X ⟶ Y} (h : a ≫ f = f ≫ b) :
    T.map a ≫ T.map f = T.map f ≫ T.map b := by rw [← T.map_comp, h, T.map_comp]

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

variable (hG : IsFlatLAdic G) (d : ℕ) (j₀ : CompactificationOf (Over.mk (𝟙 (Spec (.of k)))))
  (kbar : Type u) [Field kbar] [IsAlgClosed kbar] [Algebra k kbar]

variable (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- A single comparison between the rational lattice and compactly supported cohomology
intertwines geometric Frobenius and every endomorphism of the coefficient sheaf. -/
theorem exists_rationalLim_latticeModuleTower_equiv_natural :
    ∃ e : (rationalLim.{u + 1} (ℓ := ℓ)).obj
          (latticeModuleTower B X ℓ a ja kbar G hG d j₀) ≃ₗ[ℚ_[ℓ]] Hc B ℓ X a ja kbar G d,
      (∀ x, e (((rationalLim.{u + 1} (ℓ := ℓ)).map
          (latticeModuleTowerFrobenius B X ℓ a ja kbar p q hcard G hG d j₀)).hom x) =
        frobHc B ℓ X a ja kbar p q hcard G d (e x)) ∧
      ∀ (φ : G ⟶ G) x, e (((rationalLim.{u + 1} (ℓ := ℓ)).map
          (latticeModuleTowerEnd B X ℓ a ja G hG d j₀ kbar φ)).hom x) =
        ((rationalLim.{u + 1} (ℓ := ℓ)).map
          (LAdicSheaf.geometricCompactlySupportedCohomologySystemMap a ja kbar φ d)).hom (e x) := by
  have := isNoetherianObject_lowerShriekLevelTower B X ℓ a ja G (d + 1) 0
  let Φ := compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0
  let Fr := compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar p q hcard 0
  let L := latticeLES B X ℓ a ja G hG d
  let ι := Functor.whiskerRight L.stableImageι Φ
  let R := rationalLim.{u + 1} (ℓ := ℓ)
  have := L.isIso_limMap_whiskerRight_stableImageι Φ
  have : IsIso (R.map ι) := inferInstanceAs (IsIso
    ((ModuleCat.extendScalars.{0, 0, u + 1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map (limMap ι)))
  obtain ⟨Θ, hΘ, hΘEnd⟩ := exists_padicTower_pointComparison_natural B X ℓ a ja G j₀ kbar
    p q hcard d
  let γ := LAdicSheaf.padicTowerCohomologyIso B X ℓ a ja kbar G d
  let e := asIso (R.map ι) ≪≫ R.mapIso (Θ ≪≫ γ)
  refine ⟨e.toLinearEquiv, ?_, ?_⟩
  · have hι : Functor.whiskerLeft L.stableImageTower Fr ≫ ι =
        ι ≫ Functor.whiskerLeft _ Fr :=
      NatTrans.ext (funext fun n => (Fr.naturality (L.stableImageι.app n)).symm)
    have hγ := paste hΘ
      (LAdicSheaf.padicTowerCohomologyIso_hom_frobenius B X ℓ a ja kbar p q hcard G d)
    exact fun x => ConcreteCategory.congr_hom (paste (map_square R hι) (map_square R hγ)) x
  · intro φ
    have hι : latticeModuleTowerEnd B X ℓ a ja G hG d j₀ kbar φ ≫ ι =
        ι ≫ Functor.whiskerRight (Functor.whiskerRight (LAdicSheaf.padicTowerMap φ)
          (lowerShriekHomology ℤ_[ℓ] a ja d)) Φ := by
      refine NatTrans.ext (funext fun n => ?_)
      exact map_square Φ (NatTrans.congr_app (latticeEnd_ι B X ℓ a ja G hG d φ) n)
    have hγ := paste (hΘEnd φ)
      (LAdicSheaf.padicTowerCohomologyIso_hom_naturality B ℓ a ja kbar φ d)
    exact fun x => ConcreteCategory.congr_hom (paste (map_square R hι) (map_square R hγ)) x

end ZhangWeilII.Coefficients
