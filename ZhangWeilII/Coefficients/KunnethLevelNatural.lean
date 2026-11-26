module

public import ZhangWeilII.Kunneth.StepSheaf
public import ZhangWeilII.Coefficients.Projection
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.HigherDirectImageStalkTowerNatural

/-! # Naturality of the finite-level Künneth comparison in its two sheaves -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius
  TensorProduct

universe u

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
  (g : U ⟶ X) (h : U ⟶ Y)
  (G : LAdicSheaf.{u, u + 1} B X ℓ) (E' : LAdicSheaf.{u, u + 1} B Y ℓ)

/-- The comparison with the external tensor of the two level towers intertwines
endomorphisms of both sheaves, including those that act at different truncations. -/
theorem tensorLevelMap_naturality_coeff (φ : G ⟶ G) (ψ : E' ⟶ E') {m M : ℕ} (hm : m ≤ M) :
    ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map g)).map
        ((LAdicSheaf.padicTowerMap φ).app (op m)) ⊗ₘ
      (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map h)).map
        ((LAdicSheaf.padicTowerMap ψ).app (op M))) ≫ tensorLevelMap B ℓ g h G E' hm =
      tensorLevelMap B ℓ g h G E' hm ≫
        (towerTensorMap (LAdicSheaf.padicTowerMap (LAdicSheaf.inverseImageMap g φ))
          (LAdicSheaf.padicTowerMap (LAdicSheaf.inverseImageMap h ψ))).app (op m) := by
  have hg := NatTrans.congr_app (LAdicSheaf.padicTowerInverseImageIso_hom_naturality B ℓ g φ)
    (op m)
  have hh := NatTrans.congr_app (LAdicSheaf.padicTowerInverseImageIso_hom_naturality B ℓ h ψ)
    (op m)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at hg hh
  have ht := congrArg (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map h)).map
    ((LAdicSheaf.padicTowerMap ψ).naturality (homOfLE hm).op)
  simp only [Functor.map_comp] at ht
  simp only [tensorLevelMap, towerTensorMap_app, tensorHom_comp_tensorHom]
  exact congrArg₂ (fun x y => x ⊗ₘ y) hg (CommSq.vert_comp ⟨ht.symm⟩ ⟨hh⟩).w

private theorem tensor_commuting_square {C : Type*} [Category* C] [MonoidalCategory C]
    {A A' B : C} {a : A ⟶ A} {a' : A' ⟶ A'} {e : A ⟶ A'} (b : B ⟶ B)
    (h : a ≫ e = e ≫ a') :
    (a ⊗ₘ b) ≫ e ▷ B = e ▷ B ≫ (a' ⊗ₘ b) := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
    Category.id_comp, Category.comp_id]

private theorem paste_comparison {C : Type*} [Category* C] {T K P Q : C}
    {t : T ⟶ T} {u : K ≅ T} {k : K ⟶ K} {p : K ≅ P} {c : P ⟶ P}
    {b : P ≅ Q} {e : Q ⟶ Q} (h₁ : k ≫ u.hom = u.hom ≫ t)
    (h₂ : k ≫ p.hom = p.hom ≫ c) (h₃ : c ≫ b.hom = b.hom ≫ e) :
    t ≫ (u.symm ≪≫ p ≪≫ b).hom = (u.symm ≪≫ p ≪≫ b).hom ≫ e :=
  (CommSq.vert_comp (CommSq.vert_inv (g := u) (h := u) ⟨h₁⟩)
    (CommSq.vert_comp ⟨h₂⟩ ⟨h₃⟩)).w

variable {k : Type u} [Field k] (a : X.1 ⟶ Spec (.of k)) (f : Y.1 ⟶ Spec (.of k))
  [LocallyOfFiniteType (B.inclusion.map h)] [QuasiCompact (B.inclusion.map h)]
  [IsSeparated (B.inclusion.map h)]
  (ja : CompactificationOf (Over.mk a)) (jh : CompactificationOf (Over.mk (B.inclusion.map h)))

/-- The finite-level Künneth comparison intertwines simultaneous endomorphisms
of the sheaf on each of the two factors of the Cartesian square. -/
theorem stepLevelIso_hom_naturality_coeff
    (sq : IsPullback (B.inclusion.map g) (B.inclusion.map h) a f)
    (hE' : E'.IsLisse) (hE'fl : IsFlatLAdic E') (q : ℤ) {m M : ℕ} (hm : m ≤ M)
    (φ : G ⟶ G) (ψ : E' ⟶ E') :
    (lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh q).map
        ((towerTensorMap (LAdicSheaf.padicTowerMap (LAdicSheaf.inverseImageMap g φ))
          (LAdicSheaf.padicTowerMap (LAdicSheaf.inverseImageMap h ψ))).app (op m)) ≫
        (stepLevelIso B ℓ g h G E' a f ja jh sq hE' hE'fl q hm).hom =
      (stepLevelIso B ℓ g h G E' a f ja jh sq hE' hE'fl q hm).hom ≫
        ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).map ((lowerShriekHomology ℤ_[ℓ] a ja q).map
          ((LAdicSheaf.padicTowerMap φ).app (op m))) ⊗ₘ (LAdicSheaf.padicTowerMap ψ).app (op M)) := by
  let H := lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh q
  let α := (LAdicSheaf.padicTowerMap φ).app (op m)
  let β := (LAdicSheaf.padicTowerMap ψ).app (op M)
  let γ := (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map g)).map α
  let δ := (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map h)).map β
  let P := padicProjectionIsoApp ℓ (B.inclusion.map h) jh M (restrictScalarsEtaleLevelIso E' M)
    (isLocallyFreeEtaleModule_etaleLevel hE' hE'fl M) q (killedByPow_inverseImage_padicTower B ℓ g G hm)
  have ht := congrArg H.map (tensorLevelMap_naturality_coeff B ℓ g h G E' φ ψ hm)
  simp only [Functor.map_comp] at ht
  have hl := padicProjectionIsoApp_hom_naturality ℓ (B.inclusion.map h) jh M
    (restrictScalarsEtaleLevelIso E' M) (isLocallyFreeEtaleModule_etaleLevel hE' hE'fl M) q
    (killedByPow_inverseImage_padicTower B ℓ g G hm) (killedByPow_inverseImage_padicTower B ℓ g G hm) γ
  have hr := padicProjectionIsoApp_hom_naturality_right ℓ (B.inclusion.map h) jh M q
    (restrictScalarsEtaleLevelIso E' M) (restrictScalarsEtaleLevelIso E' M)
    (isLocallyFreeEtaleModule_etaleLevel hE' hE'fl M) (isLocallyFreeEtaleModule_etaleLevel hE' hE'fl M)
    (killedByPow_inverseImage_padicTower B ℓ g G hm) β
  have hp : H.map (γ ⊗ₘ δ) ≫ P.hom = P.hom ≫ (H.map γ ⊗ₘ β) := by
    rw [MonoidalCategory.tensorHom_def, Functor.map_comp, MonoidalCategory.tensorHom_def]
    exact (CommSq.horiz_comp ⟨hl⟩ ⟨hr⟩).w
  have hb := (stepBaseChangeIso B ℓ g h a f ja jh sq M q).hom.naturality
    (ObjectProperty.homMk α :
      (⟨_, killedByPow_padicTower B ℓ G hm⟩ : (Bridge.killedByPow ℓ X.1 M).FullSubcategory) ⟶
        ⟨_, killedByPow_padicTower B ℓ G hm⟩)
  unfold stepLevelIso
  exact paste_comparison ht hp (tensor_commuting_square β hb)

end ZhangWeilII.Coefficients
