module

public import ZhangWeilII.Coefficients.GysinTwist
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.TwistNegOneTowerInverseImageIso

/-! # Naturality of the comparison between inverse image and Tate twist -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Kummer Stacks.ConstantSheaf

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] neZero_pow_of_fact_prime neZero_natCast_pow moduleCat_hasLimitsOfSize

private lemma paste_two {C : Type*} [Category* C] {A A' B B' D D' : C}
    {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'} {f : A ⟶ B} {f' : A' ⟶ B'}
    {g : B ⟶ D} {g' : B' ⟶ D'} (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ d) :
    a ≫ f' ≫ g' = (f ≫ g) ≫ d := by rw [reassoc_of% hf, hg, Category.assoc]

variable {B : BigEtaleSite.{u}} {ℓ : ℕ} [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S), ((smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) (SmallEtale.topology B S.1 S.property)
    (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) ]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) ]
  {X Y : B.Scheme} [IsNoetherian X.1] [IsNoetherian Y.1]
  (g : Y ⟶ X) {k : Type u} [Field k] (fX : X.1 ⟶ Spec (.of k)) [NeZero (ℓ : k)]
  {F G : LAdicSheaf.{u, u + 1} B X ℓ}

private lemma hom_square {S : Scheme.{u}} {Λ : Type} [CommRing Λ]
    {M M' A A' D D' : EtaleModules.{u, 0} Λ S} (r : M' ⟶ M) {a : A ⟶ A'} {b : D ⟶ D'}
    {f : A ⟶ D} {f' : A' ⟶ D'} (h : a ≫ f' = f ≫ b) :
    moduleSheafHomMap S.smallEtaleTopology Λ (𝟙 M) a ≫ moduleSheafHomMap _ _ r f' =
      moduleSheafHomMap _ _ r f ≫ moduleSheafHomMap _ _ (𝟙 M') b := by
  rw [moduleSheafHomMap_comp_moduleSheafHomMap, moduleSheafHomMap_comp_moduleSheafHomMap,
    Category.comp_id, Category.id_comp, h]

/-- The comparison with the finite level of the pullback is natural in the lattice. -/
theorem etaleLevelInverseImageIso_naturality (φ : F ⟶ G) (n : ℕ) :
    (etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (n+1))) (B.inclusion.map g)).map
        (twistEtaleLevelMap φ n) ≫ (LAdicSheaf.etaleLevelInverseImageIso B g ℓ G n).hom =
      (LAdicSheaf.etaleLevelInverseImageIso B g ℓ F n).hom ≫
        twistEtaleLevelMap (LAdicSheaf.inverseImageMap g φ) n :=
  (sheafEquivPullbackBaseChangeIso B g (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
    (etaleModuleInverseImageAdj.{u,0} (ZMod (ℓ ^ (n + 1))) (B.inclusion.map g))
    ((smallEtaleBaseChange B g).sheafAdjunctionContinuous _ _ _)).hom.naturality (φ.app n)

/-- The inverse-image comparison for the Tate twist commutes with maps of coefficient sheaves. -/
theorem twistNegOneLevelInverseImageIso_naturality (φ : F ⟶ G) (n : ℕ) :
    (etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (n+1))) (B.inclusion.map g)).map
        (twistNegOneModuleMap.{u,0} X.1 _ (twistEtaleLevelMap φ n)) ≫
        (LAdicSheaf.twistNegOneLevelInverseImageIso g fX G n).hom =
      (LAdicSheaf.twistNegOneLevelInverseImageIso g fX F n).hom ≫
        twistNegOneModuleMap.{u,0} Y.1 _ (twistEtaleLevelMap (LAdicSheaf.inverseImageMap g φ) n) := by
  rw [LAdicSheaf.twistNegOneLevelInverseImageIso_hom, LAdicSheaf.twistNegOneLevelInverseImageIso_hom]
  apply paste_two (etaleModuleInverseImageModuleSheafHomComparison_naturality (B.inclusion.map g)
    (rootsOfUnityModule.{u,0} X.1 (ℓ ^ (n+1))) (twistEtaleLevelMap φ n))
  exact hom_square _ (etaleLevelInverseImageIso_naturality g φ n)

/-- The comparison as a morphism of inverse systems commutes with maps of coefficients. -/
theorem twistNegOneTowerInverseImageIso_naturality (φ : F ⟶ G) :
    Functor.whiskerRight (twistTowerMap fX φ) (etaleModuleInverseImage.{u,0} ℤ_[ℓ] (B.inclusion.map g)) ≫
        (LAdicSheaf.twistNegOneTowerInverseImageIso g fX G).hom =
      (LAdicSheaf.twistNegOneTowerInverseImageIso g fX F).hom ≫
        twistTowerMap (B.inclusion.map g ≫ fX) (LAdicSheaf.inverseImageMap g φ) := by
  apply NatTrans.ext
  funext a
  obtain ⟨n⟩ := a
  let ρ := PadicInt.toZModPow (p := ℓ) (n+1)
  let R := etaleModuleRestrictScalars ρ Y.1
  have h₁ := (etaleModuleInverseImageRestrictScalars ρ (B.inclusion.map g)).hom.naturality
    (twistNegOneModuleMap.{u,0} X.1 _ (twistEtaleLevelMap φ n))
  have h₂ := congrArg R.map (twistNegOneLevelInverseImageIso_naturality g fX φ n)
  rw [R.map_comp, R.map_comp] at h₂
  exact paste_two h₁ h₂

end ZhangWeilII.Coefficients
