module

public import ZhangWeilII.Kunneth.StepLevelSheaf
public import ZhangWeilII.Coefficients.LatticeAction
public import ZhangWeilII.Coefficients.KunnethLevelNatural

/-! # Endomorphisms on the sheaf map in the lowest-degree Künneth formula -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] hasSheafify_smallEtaleTopology_moduleCat Sheaf.monoidalCategory
  isMonoidal_W_etaleModules HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-- The comparison of the two quotients of the tensor product by the same power of
the prime commutes with an endomorphism of each strict tower. -/
theorem towerSwapIso_end_naturality {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive]
    [∀ Z : C, PreservesFiniteColimits (tensorRight Z)]
    [∀ Z : C, PreservesFiniteColimits (tensorLeft Z)]
    {P Q : ℕᵒᵖ ⥤ C} {r : ℕ} (hP : IsStrict P r) (hQ : IsStrict Q r)
    (α : P ⟶ P) (β : Q ⟶ Q) {m M : ℕ} (h : m ≤ M) :
    (α.app (op m) ⊗ₘ β.app (op M)) ≫ (towerSwapIso hP hQ h).hom =
      (towerSwapIso hP hQ h).hom ≫ (α.app (op M) ⊗ₘ β.app (op m)) := by
  have := hP.towerMap_epi h
  have : Epi (towerMap P h ▷ towerObj Q M) := (tensorRight (towerObj Q M)).map_epi _
  have hα : towerMap P h ≫ α.app (op m) = α.app (op M) ≫ towerMap P h :=
    α.naturality (homOfLE h).op
  have hβ : towerMap Q h ≫ β.app (op m) = β.app (op M) ≫ towerMap Q h :=
    β.naturality (homOfLE h).op
  have h₁ : towerMap P h ▷ towerObj Q M ≫ (α.app (op m) ⊗ₘ β.app (op M)) =
      (α.app (op M) ⊗ₘ β.app (op M)) ≫ towerMap P h ▷ towerObj Q M := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, hα]
  have h₂ : (α.app (op M) ⊗ₘ β.app (op M)) ≫ towerObj P M ◁ towerMap Q h =
      towerObj P M ◁ towerMap Q h ≫ (α.app (op M) ⊗ₘ β.app (op m)) := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, hβ]
  rw [← cancel_epi (towerMap P h ▷ towerObj Q M), reassoc_of% h₁,
    towerMap_whiskerRight_comp_towerSwapIso_hom, towerMap_whiskerRight_comp_towerSwapIso_hom_assoc, h₂]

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

private theorem tensor_whisker_square {C : Type*} [Category* C] [MonoidalCategory C]
    {P P' Q : C} (a : P ⟶ P) (b : P' ⟶ P') (c : Q ⟶ Q) (i : P ⟶ P')
    (hi : a ≫ i = i ≫ b) :
    (a ⊗ₘ c) ≫ i ▷ Q = i ▷ Q ≫ (b ⊗ₘ c) := by
  simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, hi]

variable (jh : CompactificationOf (Over.mk (B.inclusion.map h)))
  (sq : IsPullback (B.inclusion.map g) (B.inclusion.map h) a f)
  (hE' : E'.IsLisse) (hE'fl : IsFlatLAdic E')

omit [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [AlgebraicGeometry.IsAffine Y.1]
  [Nonempty Y.1] [SmoothOfRelativeDimension 1 f] in
attribute [local instance] Sheaf.braidedCategory in
/-- Both coefficient endomorphisms commute with the sheaf map from the Künneth
lattice to the relative cohomology with compact support. -/
theorem stepSheafMap_end_naturality (hGfl : IsFlatLAdic G)
    {m M : ℕ} (hm : m ≤ M) (φ : G ⟶ G) (ψ : E' ⟶ E') :
    ((LAdicSheaf.padicTowerMap ψ).app (op m) ⊗ₘ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).map
        ((latticeEnd B X ℓ a ja G hGfl d φ).app (op M))) ≫
        stepSheafMap B ℓ g h G E' a f ja jh (lattice B X ℓ a ja G hGfl d)
          (lattice_isStrict B X ℓ a ja G hGfl d) d (latticeι B X ℓ a ja G hGfl d) sq hE' hE'fl hm =
      stepSheafMap B ℓ g h G E' a f ja jh (lattice B X ℓ a ja G hGfl d)
          (lattice_isStrict B X ℓ a ja G hGfl d) d (latticeι B X ℓ a ja G hGfl d) sq hE' hE'fl hm ≫
        (lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh d).map
          ((towerTensorMap (LAdicSheaf.padicTowerMap (LAdicSheaf.inverseImageMap g φ))
              (LAdicSheaf.padicTowerMap (LAdicSheaf.inverseImageMap h ψ))).app (op m)) := by
  have := additive_tensorRight_etaleModules ℤ_[ℓ] (S := Y.1)
  have := additive_tensorLeft_etaleModules ℤ_[ℓ] (S := Y.1)
  have := preservesFiniteColimits_tensorRight_etaleModules ℤ_[ℓ] (S := Y.1)
  have := preservesFiniteColimits_tensorLeft_etaleModules ℤ_[ℓ] (S := Y.1)
  have hlevel := stepLevelIso_hom_naturality_coeff B ℓ g h G E' a f ja jh sq hE' hE'fl d hm φ ψ
  let I := etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f
  let L := latticeEnd B X ℓ a ja G hGfl d φ
  have h₁ := towerSwapIso_end_naturality (LAdicSheaf.padicTower_isStrict B Y ℓ E')
    (isStrict_comp_inverseImage ℤ_[ℓ] f (lattice_isStrict B X ℓ a ja G hGfl d))
    (LAdicSheaf.padicTowerMap ψ) (Functor.whiskerRight L I) hm
  have h₂ := BraidedCategory.braiding_naturality ((LAdicSheaf.padicTowerMap ψ).app (op M))
    (I.map (L.app (op m)))
  have hι := (I.map_commSq (CommSq.mk (NatTrans.congr_app (latticeEnd_ι B X ℓ a ja G hGfl d φ)
    (op m)))).w
  have h₃ := tensor_whisker_square _ _ ((LAdicSheaf.padicTowerMap ψ).app (op M)) _ hι
  exact (CommSq.vert_comp ⟨h₁⟩ (CommSq.vert_comp ⟨h₂⟩ (CommSq.vert_comp ⟨h₃⟩
    (CommSq.vert_inv (CommSq.mk hlevel))))).w

set_option maxHeartbeats 900000 in
/-- In each truncation the middle Künneth injection on compactly supported
cohomology commutes simultaneously with every pair of coefficient endomorphisms. -/
theorem exists_isTruncatedTowerHom_stepSheafMap_natural
    (jh : CompactificationOf (Over.mk (B.inclusion.map h)))
    (sq : IsPullback (B.inclusion.map g) (B.inclusion.map h) a f) (hℓ : ℓ ≠ p)
    (hG : G.IsLisse) (hGfl : IsFlatLAdic G) (hE' : E'.IsLisse) (hE'fl : IsFlatLAdic E')
    (hV : ∀ (m : ℕ) (i : ℤ), i < d → IsZero
      ((compactSupportSheafCohomology ℤ_[ℓ] a ja kbar i).obj
        ((LAdicSheaf.padicTower B X ℓ G).obj (op m)))) (M : ℕ) :
    ∃ ϑ : ∀ m : ℕ, m ≤ M →
        ((cohomologyTower B Y ℓ f jf kbar (LAdicSheaf.padicTower B Y ℓ E' ⋙
            tensorRight ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj
              ((lattice B X ℓ a ja G hGfl d).obj (op M)))) 1).obj (op m) ⟶
          (cohomologyTower B Y ℓ f jf kbar
            (tensorSheafTower (LAdicSheaf.inverseImage g G) (LAdicSheaf.inverseImage h E') ⋙
              lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh d) 1).obj (op m)),
      IsTruncatedTowerHom
        (cohomologyTowerFrobenius B Y ℓ f jf kbar p q hcard (LAdicSheaf.padicTower B Y ℓ E' ⋙
            tensorRight ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj
              ((lattice B X ℓ a ja G hGfl d).obj (op M)))) 1)
        (cohomologyTowerFrobenius B Y ℓ f jf kbar p q hcard
          (tensorSheafTower (LAdicSheaf.inverseImage g G) (LAdicSheaf.inverseImage h E') ⋙
            lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh d) 1) M ϑ ∧
      ∀ m hm (φ : G ⟶ G) (ψ : E' ⟶ E'),
        (compactSupportSheafCohomology ℤ_[ℓ] f jf kbar 1).map
          ((LAdicSheaf.padicTowerMap ψ).app (op m) ⊗ₘ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).map
            ((latticeEnd B X ℓ a ja G hGfl d φ).app (op M))) ≫ ϑ m hm =
          ϑ m hm ≫ (compactSupportSheafCohomology ℤ_[ℓ] f jf kbar 1).map
            ((lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh d).map
              ((towerTensorMap (LAdicSheaf.padicTowerMap (LAdicSheaf.inverseImageMap g φ))
                (LAdicSheaf.padicTowerMap (LAdicSheaf.inverseImageMap h ψ))).app (op m))) := by
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  let L := lattice B X ℓ a ja G hGfl d
  let ι := latticeι B X ℓ a ja G hGfl d
  let μ (m : ℕ) (hm : m ≤ M) := stepSheafMap B ℓ g h G E' a f ja jh L
    (lattice_isStrict B X ℓ a ja G hGfl d) d ι sq hE' hE'fl hm
  let H := compactSupportSheafCohomology ℤ_[ℓ] f jf kbar 1
  refine ⟨fun m hm => H.map (μ m hm), ?_, ?_⟩
  · refine isTruncatedTowerHom_compactSupportSheafCohomology_map ℤ_[ℓ] f jf kbar p q hcard
      (P := LAdicSheaf.padicTower B Y ℓ E' ⋙ tensorRight ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj
        (L.obj (op M))))
      (Q := tensorSheafTower (LAdicSheaf.inverseImage g G) (LAdicSheaf.inverseImage h E') ⋙
        lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh d) 1 M μ ?_ ?_
    · intro m hm
      have : Mono (μ m hm) := mono_stepSheafMap B ℓ g h G E' a f ja jh _ _ d _ sq hE' hE'fl hm
      apply injective_compactSupportSheafCohomology_map_of_mono ℤ_[ℓ] f jf kbar p q hcard (μ m hm)
        0 1 (zero_add 1)
      exact isZero_compactSupportSheafCohomology_zero_of_isFiniteTypeLocallyConstant ℤ_[ℓ] kbar f jf
        (isFiniteTypeLocallyConstant_cokernel_stepSheafMap B ℓ g h G E' a f ja jh _ _ d _ sq hE'
          hE'fl (isFiniteTypeLocallyConstant_lattice B X ℓ a ja G hGfl d)
          (isFiniteTypeLocallyConstant_lowerShriekLevelTower B X ℓ a ja G d) hm)
    · exact fun m hm => stepSheafMap_naturality B ℓ g h G E' a f ja jh _ _ d _ sq hE' hE'fl hm
  · intro m hm φ ψ
    exact (H.map_commSq ⟨stepSheafMap_end_naturality B ℓ a f g h ja G E' d jh sq hE' hE'fl hGfl
      hm φ ψ⟩).w

end ZhangWeilII.Coefficients
