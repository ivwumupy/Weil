module

public import ZhangWeilII.Coefficients.LatticeAction
public import ZhangWeilII.Coefficients.Projection
public import ZhangWeilII.Kunneth.StepLevelSheaf

/-! # Functoriality of the Künneth comparison with a point -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius
  TensorProduct

universe u

namespace ZhangWeilII.Coefficients

set_option maxRecDepth 16000

open Bridge

attribute [local instance] hasSheafify_smallEtaleTopology_moduleCat
  Sheaf.monoidalCategory isMonoidal_W_etaleModules HasDerivedCategory.standard
  moduleCat_hasLimitsOfSize

section Point

variable (ℓ : ℕ) [Fact ℓ.Prime] {Y : Scheme.{u}} {k : Type u} [Field k] [Fintype k]
  (f : Y ⟶ Spec (.of k)) (jf : CompactificationOf (Over.mk f))
  (j₀ : CompactificationOf (Over.mk (𝟙 (Spec (.of k)))))
  (kbar : Type u) [Field kbar] [IsAlgClosed kbar] [Algebra k kbar] (r M : ℕ)
  {N : EtaleModules.{u, 0} (ZMod (ℓ ^ (M + 1))) (Spec (.of k))}
  (hN : IsLocallyFreeEtaleModule _ N) {L : EtaleModules.{u, 0} ℤ_[ℓ] (Spec (.of k))}
  (e : (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) (Spec (.of k))).obj
    N ≅ L) {K : EtaleModules.{u, 0} ℤ_[ℓ] Y} (hK : killedByPow ℓ Y M K)

private theorem pointProjectionEquiv_natural_pair (a : K ⟶ K) (b : L ⟶ L)
    (z : TensorProduct ℤ_[ℓ]
      ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).obj
        ((lowerShriekHomology ℤ_[ℓ] f jf r).obj K))
      ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).obj L)) :
    ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map
      ((lowerShriekHomology ℤ_[ℓ] f jf r).map
        (a ⊗ₘ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).map b))).hom
      (pointProjectionEquiv ℓ f jf j₀ kbar r M hN e hK z) =
      pointProjectionEquiv ℓ f jf j₀ kbar r M hN e hK
        (TensorProduct.map
          ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map
            ((lowerShriekHomology ℤ_[ℓ] f jf r).map a)).hom
          ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map b).hom z) := by
  let H := lowerShriekHomology ℤ_[ℓ] f jf r
  let I := etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f
  let C := compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0
  let P := padicProjectionIsoApp ℓ f jf M e hN r hK
  have left : H.map (a ▷ I.obj L) ≫ P.hom = P.hom ≫ H.map a ▷ L :=
    padicProjectionIsoApp_hom_naturality ℓ f jf M e hN r hK hK a
  have right : H.map (K ◁ I.map b) ≫ P.hom = P.hom ≫ H.obj K ◁ b :=
    padicProjectionIsoApp_hom_naturality_right ℓ f jf M r e e hN hN hK b
  have sq : P.inv ≫ H.map (a ⊗ₘ I.map b) = (H.map a ⊗ₘ b) ≫ P.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    simpa only [MonoidalCategory.tensorHom_def, Functor.map_comp, Category.assoc] using
      (CommSq.horiz_comp (CommSq.mk left) (CommSq.mk right)).w
  have h := congrArg C.map sq
  simp only [Functor.map_comp] at h
  have hpt := pointCohomologyTensorEquiv_naturality ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar
    (H.map a) b z
  change (C.map (H.map (a ⊗ₘ I.map b))).hom
      ((C.map P.inv).hom (pointCohomologyTensorEquiv _ _ _ _ _ _ z)) =
    (C.map P.inv).hom (pointCohomologyTensorEquiv _ _ _ _ _ _ _)
  rw [← hpt]
  exact ConcreteCategory.congr_hom h _

/-- The finite-level Künneth equivalence intertwines endomorphisms on both factors. -/
theorem kunnethPointEquiv_natural_pair
    (Ψ : (IsLPowerTorsion ℓ Y).ι ⋙ lowerShriekHomology ℤ_[ℓ] f jf r ⋙
        compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0 ≅
      (IsLPowerTorsion ℓ Y).ι ⋙ compactSupportSheafCohomology ℤ_[ℓ] f jf kbar r)
    (a : K ⟶ K) (b : L ⟶ L)
    (z : TensorProduct ℤ_[ℓ]
      ((compactSupportSheafCohomology ℤ_[ℓ] f jf kbar r).obj K)
      ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).obj L)) :
    ((compactSupportSheafCohomology ℤ_[ℓ] f jf kbar r).map
      (a ⊗ₘ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).map b)).hom
      (kunnethPointEquiv ℓ f jf j₀ kbar r Ψ M hN e hK z) =
      kunnethPointEquiv ℓ f jf j₀ kbar r Ψ M hN e hK
        (TensorProduct.map ((compactSupportSheafCohomology ℤ_[ℓ] f jf kbar r).map a).hom
          ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map b).hom z) :=
  tensorCongr_trans_symm_apply_comm _ _ _ _ _ _ _ _ _ _ _
    ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map
      ((lowerShriekHomology ℤ_[ℓ] f jf r).map a)).hom
    ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map b).hom
    ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map
      ((lowerShriekHomology ℤ_[ℓ] f jf r).map
        (a ⊗ₘ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).map b))).hom
    (pointComparisonEquiv_naturality ℓ f jf j₀ kbar r Ψ _ _ a) (fun _ => rfl)
    (pointComparisonEquiv_naturality ℓ f jf j₀ kbar r Ψ _ _ _)
    (pointProjectionEquiv_natural_pair ℓ f jf j₀ kbar r M hN e hK a b) z

end Point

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
  {X Y U : B.Scheme} [IsNoetherian X.1] [IsNoetherian Y.1] [IsNoetherian U.1]
  {k : Type u} [Field k] [Fintype k]
  (a : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a]
  (f : Y.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  [IsAffine Y.1] [Nonempty Y.1] [SmoothOfRelativeDimension 1 f]
  (g : U ⟶ X) (h : U ⟶ Y)
  [LocallyOfFiniteType (B.inclusion.map h)] [QuasiCompact (B.inclusion.map h)]
  [IsSeparated (B.inclusion.map h)]
  (ja : CompactificationOf (Over.mk a)) (jf : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
  (G : LAdicSheaf.{u, u + 1} B X ℓ) (E' : LAdicSheaf.{u, u + 1} B Y ℓ) (d : ℕ)
  (u : U.1 ⟶ Spec (.of k)) [LocallyOfFiniteType u] [QuasiCompact u] [IsSeparated u]
  (jU : CompactificationOf (Over.mk u))
  (j₀ : CompactificationOf (Over.mk (𝟙 (Spec (.of k)))))

omit [AlgebraicGeometry.IsAffine Y.1] [Nonempty Y.1] [SmoothOfRelativeDimension 1 f] in
/-- At a fixed truncation the Künneth comparison with the point intertwines both sheaf actions. -/
theorem exists_isTruncatedTowerHom_kunnethPoint_natural (hGfl : IsFlatLAdic G)
    (hV : ∀ (m : ℕ) (i : ℤ), i < d → IsZero
      ((compactSupportSheafCohomology ℤ_[ℓ] a ja kbar i).obj
        ((LAdicSheaf.padicTower B X ℓ G).obj (op m)))) (M : ℕ) :
    ∃ ϑ : ∀ m : ℕ, m ≤ M →
        ((tensorTower ((Functor.const ℕᵒᵖ).obj
              ((latticeModuleTower B X ℓ a ja kbar G hGfl d j₀).obj (op M)))
            (cohomologyTower B Y ℓ f jf kbar (LAdicSheaf.padicTower B Y ℓ E') 1)).obj (op m) ⟶
          (cohomologyTower B Y ℓ f jf kbar (LAdicSheaf.padicTower B Y ℓ E' ⋙
            tensorRight ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj
              ((lattice B X ℓ a ja G hGfl d).obj (op M)))) 1).obj (op m)),
      IsTruncatedTowerHom
        (tensorTowerMap ((Functor.const ℕᵒᵖ).map
            ((latticeModuleTowerFrobenius B X ℓ a ja kbar p q hcard G hGfl d j₀).app (op M)))
          (cohomologyTowerFrobenius B Y ℓ f jf kbar p q hcard
            (LAdicSheaf.padicTower B Y ℓ E') 1))
        (cohomologyTowerFrobenius B Y ℓ f jf kbar p q hcard (LAdicSheaf.padicTower B Y ℓ E' ⋙
            tensorRight ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj
              ((lattice B X ℓ a ja G hGfl d).obj (op M)))) 1) M ϑ ∧ ∀ m hm (φ : G ⟶ G) (ψ : E' ⟶ E'),
        (tensorTowerMap ((Functor.const ℕᵒᵖ).map
            ((latticeModuleTowerEnd B X ℓ a ja G hGfl d j₀ kbar φ).app (op M)))
          (Functor.whiskerRight (LAdicSheaf.padicTowerMap ψ)
            (compactSupportSheafCohomology ℤ_[ℓ] f jf kbar 1))).app (op m) ≫ ϑ m hm =
        ϑ m hm ≫ (compactSupportSheafCohomology ℤ_[ℓ] f jf kbar 1).map
          ((LAdicSheaf.padicTowerMap ψ).app (op m) ⊗ₘ
            (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).map
              ((latticeEnd B X ℓ a ja G hGfl d φ).app (op M))) := by
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  obtain ⟨Ψ, hΨ⟩ :=
    exists_lowerShriekHomology_pointCohomology_iso B ℓ f jf jf j₀ kbar p q hcard 1
  let hL := isLocallyFreeEtaleModule_latticeForm B X ℓ a ja G hGfl d kbar hV M
  let eL := latticeFormIso B X ℓ a ja G hGfl d M
  let Φ (m : ℕ) (hm : m ≤ M) := kunnethPointEquiv ℓ f jf j₀ kbar 1 Ψ M hL eL
    (killedByPow_padicTower_of_le B ℓ E' hm)
  refine ⟨_, isTruncatedTowerHom_comp_comm _ M _ _ (fun m hm => (Φ m hm).toLinearMap)
    (fun m hm => (Φ m hm).injective) ?_ ?_, ?_⟩
  · intro m hm z
    exact kunnethPointEquiv_naturality ℓ f jf j₀ kbar 1 Ψ M hL eL _ _ _ z
  · intro m hm z
    exact kunnethPointEquiv_frobenius ℓ f jf j₀ kbar p q hcard 1 Ψ M hL eL hΨ _ z
  · intro m hm φ ψ
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    exact (kunnethPointEquiv_natural_pair ℓ f jf j₀ kbar 1 M hL eL
      (killedByPow_padicTower_of_le B ℓ E' hm) Ψ
      ((LAdicSheaf.padicTowerMap ψ).app (op m))
      ((latticeEnd B X ℓ a ja G hGfl d φ).app (op M)) (y ⊗ₜ[ℤ_[ℓ]] x)).symm

end ZhangWeilII.Coefficients
