module

public import ZhangWeilII.Coefficients.KunnethLevelEnds
public import ZhangWeilII.Coefficients.KunnethPointNatural
public import ZhangWeilII.Coefficients.KunnethSheafNatural

/-! # The finite-level Künneth injection with actions on both factors -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius
  TensorProduct

universe u v

namespace ZhangWeilII.Coefficients

attribute [local instance] hasSheafify_smallEtaleTopology_moduleCat

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  HasDerivedCategory.standard moduleCat_hasLimitsOfSize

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

omit [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [AlgebraicGeometry.IsAffine Y.1]
  [Nonempty Y.1] [SmoothOfRelativeDimension 1 f] in
/-- **`Ω_m ⊗ V_m ≅ Ω_M ⊗ V_m` for `m ≤ M`**, compatibly with the transition maps in `m` and with
the Frobenius: the transition `Ω_M ⟶ Ω_m` is surjective with kernel `ℓ^(m+1) Ω_M` (the lattice is
strict and `H⁰_c(Spec k̄; -)` is exact), and `V_m = H¹_c(Y_k̄; 𝓔_m)` is killed by `ℓ^(m+1)`. -/
private theorem exists_isTruncatedTowerHom_latticeConst_natural (hGfl : IsFlatLAdic G) (M : ℕ) :
    ∃ ϑ : ∀ m : ℕ, m ≤ M →
        ((tensorTower (latticeModuleTower B X ℓ a ja kbar G hGfl d j₀)
            (cohomologyTower B Y ℓ f jf kbar (LAdicSheaf.padicTower B Y ℓ E') 1)).obj (op m) ⟶
          (tensorTower ((Functor.const ℕᵒᵖ).obj
              ((latticeModuleTower B X ℓ a ja kbar G hGfl d j₀).obj (op M)))
            (cohomologyTower B Y ℓ f jf kbar (LAdicSheaf.padicTower B Y ℓ E') 1)).obj (op m)),
      IsTruncatedTowerHom
        (tensorTowerMap (latticeModuleTowerFrobenius B X ℓ a ja kbar p q hcard G hGfl d j₀)
          (cohomologyTowerFrobenius B Y ℓ f jf kbar p q hcard
            (LAdicSheaf.padicTower B Y ℓ E') 1))
        (tensorTowerMap ((Functor.const ℕᵒᵖ).map
            ((latticeModuleTowerFrobenius B X ℓ a ja kbar p q hcard G hGfl d j₀).app (op M)))
          (cohomologyTowerFrobenius B Y ℓ f jf kbar p q hcard
            (LAdicSheaf.padicTower B Y ℓ E') 1)) M ϑ ∧
      ∀ m hm (φ : G ⟶ G) (ψ : E' ⟶ E'),
        (tensorTowerMap (latticeModuleTowerEnd B X ℓ a ja G hGfl d j₀ kbar φ)
          (Functor.whiskerRight (LAdicSheaf.padicTowerMap ψ)
            (compactSupportSheafCohomology ℤ_[ℓ] f jf kbar 1))).app (op m) ≫ ϑ m hm =
          ϑ m hm ≫ (tensorTowerMap ((Functor.const ℕᵒᵖ).map
            ((latticeModuleTowerEnd B X ℓ a ja G hGfl d j₀ kbar φ).app (op M)))
          (Functor.whiskerRight (LAdicSheaf.padicTowerMap ψ)
            (compactSupportSheafCohomology ℤ_[ℓ] f jf kbar 1))).app (op m) := by
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have h₁ := preservesFiniteLimits_compactSupportSheafCohomology_zero ℤ_[ℓ]
    (𝟙 (Spec (.of k))) j₀ kbar
  have h₂ := preservesFiniteColimits_compactSupportSheafCohomology_zero ℤ_[ℓ]
    (𝟙 (Spec (.of k))) j₀ kbar
  have hP := lattice_isStrict B X ℓ a ja G hGfl d
  apply (exists_isTruncatedTowerHom_tensorTower_const_natural
    (latticeModuleTowerFrobenius B X ℓ a ja kbar p q hcard G hGfl d j₀)
    (cohomologyTowerFrobenius B Y ℓ f jf kbar p q hcard (LAdicSheaf.padicTower B Y ℓ E') 1)
    M (fun m => ℓ ^ (m + 1)) (fun m hm => ?_) (fun m hm x hx => ?_) (fun m hm v => ?_)).imp
  · rintro ϑ ⟨hf, hn⟩
    exact ⟨hf, fun m hm φ ψ => hn m hm _ _⟩
  · have := epi_lattice_map B X ℓ a ja G hGfl d hm
    exact surjective_map_of_epi
      (compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0) _
  · exact exists_eq_nsmul_of_isStrict
      (compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0) hP hm x hx
  · exact nsmul_eq_zero_of_isStrict (compactSupportSheafCohomology ℤ_[ℓ] f jf kbar 1)
      (LAdicSheaf.padicTower_isStrict B Y ℓ E') m v

omit [LocallyOfFiniteType u] [QuasiCompact u] [IsSeparated u] in
/-- At every truncation a single Künneth injection intertwines Frobenius
and all pairs of endomorphisms of the two sheaves. -/
theorem exists_isTruncatedTowerHom_step_natural
    (hg : B.inclusion.map g ≫ a = u) (hh : B.inclusion.map h ≫ f = u)
    (sq : IsPullback (B.inclusion.map g) (B.inclusion.map h) a f) (hℓ : ℓ ≠ p)
    (hG : G.IsLisse) (hGfl : IsFlatLAdic G) (hE' : E'.IsLisse) (hE'fl : IsFlatLAdic E')
    (hV : ∀ (m : ℕ) (i : ℤ), i < d → IsZero
      ((compactSupportSheafCohomology ℤ_[ℓ] a ja kbar i).obj
        ((LAdicSheaf.padicTower B X ℓ G).obj (op m)))) (e : ℤ) (he : (d : ℤ) + 1 = e) (M : ℕ) :
    ∃ ϑ : ∀ m : ℕ, m ≤ M →
        ((tensorTower (latticeModuleTower B X ℓ a ja kbar G hGfl d j₀)
            (cohomologyTower B Y ℓ f jf kbar (LAdicSheaf.padicTower B Y ℓ E') 1)).obj (op m) ⟶
          (cohomologyTower B U ℓ u jU kbar (tensorSheafTower (LAdicSheaf.inverseImage g G)
            (LAdicSheaf.inverseImage h E')) e).obj (op m)),
      IsTruncatedTowerHom
        (tensorTowerMap (latticeModuleTowerFrobenius B X ℓ a ja kbar p q hcard G hGfl d j₀)
          (cohomologyTowerFrobenius B Y ℓ f jf kbar p q hcard
            (LAdicSheaf.padicTower B Y ℓ E') 1))
        (cohomologyTowerFrobenius B U ℓ u jU kbar p q hcard
          (tensorSheafTower (LAdicSheaf.inverseImage g G) (LAdicSheaf.inverseImage h E')) e)
        M ϑ ∧ ∀ m hm (φ : G ⟶ G) (ψ : E' ⟶ E'),
        (tensorTowerMap (latticeModuleTowerEnd B X ℓ a ja G hGfl d j₀ kbar φ)
          (Functor.whiskerRight (LAdicSheaf.padicTowerMap ψ)
            (compactSupportSheafCohomology ℤ_[ℓ] f jf kbar 1))).app (op m) ≫ ϑ m hm =
          ϑ m hm ≫ (compactSupportSheafCohomology ℤ_[ℓ] u jU kbar e).map
            ((towerTensorMap (LAdicSheaf.padicTowerMap (LAdicSheaf.inverseImageMap g φ))
              (LAdicSheaf.padicTowerMap (LAdicSheaf.inverseImageMap h ψ))).app (op m)) := by
  have _ := hg
  have : CompactSpace (B.inclusion.obj Y) := inferInstanceAs (CompactSpace Y.1)
  have : QuasiSeparatedSpace (B.inclusion.obj Y) := inferInstanceAs (QuasiSeparatedSpace Y.1)
  obtain ⟨jh⟩ : Nonempty (CompactificationOf (Over.mk (B.inclusion.map h))) :=
    IsCofiltered.nonempty
  obtain ⟨ϑ₁, h₁, hn₁⟩ := exists_isTruncatedTowerHom_latticeConst_natural B ℓ a f ja jf kbar
    p q hcard G E' d j₀ hGfl M
  obtain ⟨ϑ₂, h₂, hn₂⟩ := exists_isTruncatedTowerHom_kunnethPoint_natural B ℓ a f ja jf kbar
    p q hcard G E' d j₀ hGfl hV M
  obtain ⟨ϑ₃, h₃, hn₃⟩ := exists_isTruncatedTowerHom_stepSheafMap_natural B ℓ a f g h ja jf
    kbar p q hcard G E' d jh sq hℓ hG hGfl hE' hE'fl hV M
  let T := tensorSheafTower (LAdicSheaf.inverseImage g G) (LAdicSheaf.inverseImage h E')
  have ht (m : ℕ) : IsLPowerTorsion ℓ U.1 (T.obj (op m)) :=
    ⟨m + 1, (tensorSheafTower_isStrict _ _).annihilated m⟩
  have hv (m : ℕ) : LowerShriekHomologyIsZeroBelow B ℓ h jh d ⟨T.obj (op m), ht m⟩ :=
    fun i _ hi => isZero_lowerShriekHomology_tensorSheafTower_of_lt B ℓ a f g h ja kbar p G E' d
      jh sq hℓ hG hGfl hE' hE'fl hV m i hi
  obtain ⟨ϑ₄, h₄, hn₄⟩ := exists_isTruncatedTowerHom_lerayEdge_natural B ℓ f h jf kbar p q
    hcard d u jU jh hh T ht hv e he M
  refine ⟨_, ((h₁.comp h₂).comp h₃).comp h₄, fun m hm φ ψ => ?_⟩
  exact (CommSq.vert_comp
    (CommSq.vert_comp (CommSq.vert_comp ⟨hn₁ m hm φ ψ⟩ ⟨hn₂ m hm φ ψ⟩) ⟨hn₃ m hm φ ψ⟩)
    ⟨hn₄ m hm _⟩).w

end ZhangWeilII.Coefficients
