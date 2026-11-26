module

public import ZhangWeilII.Coefficients.KunnethStep
public import ZhangWeilII.Coefficients.KunnethTruncated

/-! # The geometric two-factor Künneth injection with coefficient endomorphisms -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius
  TensorProduct

universe u v

namespace ZhangWeilII.Coefficients

attribute [local instance] hasSheafify_smallEtaleTopology_moduleCat
  Sheaf.monoidalCategory isMonoidal_W_etaleModules HasDerivedCategory.standard
  moduleCat_hasLimitsOfSize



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

/-- The geometric Künneth injection on rational cohomology intertwines every pair
of endomorphisms of the input sheaves and geometric Frobenius simultaneously. -/
theorem exists_kunneth_injection_natural
    (hg : B.inclusion.map g ≫ a = u) (hh : B.inclusion.map h ≫ f = u)
    (sq : IsPullback (B.inclusion.map g) (B.inclusion.map h) a f) (hℓ : ℓ ≠ p)
    (hG : G.IsLisse) (hGfl : IsFlatLAdic G) (hE' : E'.IsLisse) (hE'fl : IsFlatLAdic E')
    (hV : ∀ (m : ℕ) (i : ℤ), i < d → IsZero
      ((compactSupportSheafCohomology ℤ_[ℓ] a ja kbar i).obj
        ((LAdicSheaf.padicTower B X ℓ G).obj (op m)))) (e : ℤ) (he : (d : ℤ) + 1 = e) :
    ∃ κ : Hc B ℓ X a ja kbar G d ⊗[ℚ_[ℓ]] Hc B ℓ Y f jf kbar E' 1 →ₗ[ℚ_[ℓ]]
        Hc B ℓ U u jU kbar (tensorSheaf (LAdicSheaf.inverseImage g G)
          (LAdicSheaf.inverseImage h E') (hG.inverseImage g) (hE'.inverseImage h)) e,
      Function.Injective κ ∧
        κ ∘ₗ TensorProduct.map (frobHc B ℓ X a ja kbar p q hcard G d)
            (frobHc B ℓ Y f jf kbar p q hcard E' 1) =
          frobHc B ℓ U u jU kbar p q hcard (tensorSheaf (LAdicSheaf.inverseImage g G)
            (LAdicSheaf.inverseImage h E') (hG.inverseImage g) (hE'.inverseImage h)) e ∘ₗ κ ∧
      ∀ (φ : G ⟶ G) (ψ : E' ⟶ E'), κ ∘ₗ TensorProduct.map (hcMap a ja kbar φ d)
        (hcMap f jf kbar ψ 1) = hcMap u jU kbar (tensorSheafMap _ _ _ _
          (LAdicSheaf.inverseImageMap g φ) (LAdicSheaf.inverseImageMap h ψ)) e ∘ₗ κ := by
  obtain ⟨j₀⟩ : Nonempty (CompactificationOf (Over.mk (𝟙 (Spec (.of k))))) :=
    IsCofiltered.nonempty
  exact exists_kunneth_injection_of_truncations B ℓ a f g h ja jf kbar p q hcard G E' d u jU
    hℓ hG hGfl hE' hV e j₀ (exists_isTruncatedTowerHom_step_natural B ℓ a f g h ja jf kbar p q
      hcard G E' d u jU j₀ hg hh sq hℓ hG hGfl hE' hE'fl hV e he)

end ZhangWeilII.Coefficients
