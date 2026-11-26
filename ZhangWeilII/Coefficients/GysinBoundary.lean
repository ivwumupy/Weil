module

public import ZhangWeilII.Gysin.Sequence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.HigherDirectImageStalkTowerNatural

/-! # Naturality of the Gysin boundary in the coefficient sheaf -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

section Squares

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

private theorem paste {A B C' A' B' C'' : C} {f : A ⟶ B} {f' : A' ⟶ B'}
    {g : B ⟶ C'} {g' : B' ⟶ C''} {a : A ⟶ A'} {b : B ⟶ B'} {c : C' ⟶ C''}
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c) :
    a ≫ f' ≫ g' = (f ≫ g) ≫ c := by
  rw [reassoc_of% hf, hg, Category.assoc]

private theorem invert_square {A B A' B' : C} (e : A ≅ B) (e' : A' ≅ B')
    {a : A ⟶ A'} {b : B ⟶ B'} (h : a ≫ e'.hom = e.hom ≫ b) :
    b ≫ e'.inv = e.inv ≫ a := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

private theorem map_square {A B A' B' : C} {a : A ⟶ A'} {b : B ⟶ B'}
    {f : A ⟶ B} {g : A' ⟶ B'} (T : C ⥤ D) (h : a ≫ g = f ≫ b) :
    T.map a ≫ T.map g = T.map f ≫ T.map b := by
  rw [← T.map_comp, h, T.map_comp]

end Squares

variable (B : BigEtaleSite.{u}) (X Y : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime]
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
  [IsNoetherian X.1] [IsNoetherian Y.1]
  {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
  [QuasiCompact f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  {U : Scheme.{u}} (jU : U ⟶ X.1) [IsOpenImmersion jU]
  (R : CochainComplex.Plus (EtaleModules.{u, 0} ℤ_[ℓ] U) ⥤
    CochainComplex.Plus (EtaleModules.{u, 0} ℤ_[ℓ] U))
  (α : 𝟭 _ ⟶ R) (hα : ∀ K, QuasiIso (α.app K).hom) (hR : ∀ K n, Injective ((R.obj K).obj.X n))
  (F : LAdicSheaf.{u, u + 1} B X ℓ) (i : Y ⟶ X) [IsClosedImmersion (B.inclusion.map i)]
  (G : LAdicSheaf.{u, u + 1} B Y ℓ)
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
  (hP0 : ∀ a : ℕᵒᵖ, IsIso ((etaleModuleRestrictionDirectImageAdj.{u, 0} ℤ_[ℓ] jU).unit.app
    ((LAdicSheaf.padicTower B X ℓ F).obj a)))
  (hP2 : ∀ (a : ℕᵒᵖ) (r : ℕ), 2 ≤ r →
    IsZero (((etaleModuleDirectImage.{u, 0} ℤ_[ℓ] jU).rightDerived r).obj
      ((etaleModuleRestriction.{u, 0} ℤ_[ℓ] jU).obj ((LAdicSheaf.padicTower B X ℓ F).obj a))))
  (e : LAdicSheaf.padicTower B X ℓ F ⋙ etaleModuleRestriction.{u, 0} ℤ_[ℓ] jU ⋙
      (etaleModuleDirectImage.{u, 0} ℤ_[ℓ] jU).rightDerived 1 ≅
    LAdicSheaf.padicTower B Y ℓ G ⋙ etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i))

variable {F' : LAdicSheaf.{u, u + 1} B X ℓ} {G' : LAdicSheaf.{u, u + 1} B Y ℓ}
  (φ : F ⟶ F') (ψ : G ⟶ G')
  (hP0' : ∀ a : ℕᵒᵖ, IsIso ((etaleModuleRestrictionDirectImageAdj.{u, 0} ℤ_[ℓ] jU).unit.app
    ((LAdicSheaf.padicTower B X ℓ F').obj a)))
  (hP2' : ∀ (a : ℕᵒᵖ) (r : ℕ), 2 ≤ r →
    IsZero (((etaleModuleDirectImage.{u, 0} ℤ_[ℓ] jU).rightDerived r).obj
      ((etaleModuleRestriction.{u, 0} ℤ_[ℓ] jU).obj ((LAdicSheaf.padicTower B X ℓ F').obj a))))
  (e' : LAdicSheaf.padicTower B X ℓ F' ⋙ etaleModuleRestriction.{u, 0} ℤ_[ℓ] jU ⋙
      (etaleModuleDirectImage.{u, 0} ℤ_[ℓ] jU).rightDerived 1 ≅
    LAdicSheaf.padicTower B Y ℓ G' ⋙ etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i))
  (he : Functor.whiskerRight (LAdicSheaf.padicTowerMap φ)
        (etaleModuleRestriction.{u, 0} ℤ_[ℓ] jU ⋙
          (etaleModuleDirectImage.{u, 0} ℤ_[ℓ] jU).rightDerived 1) ≫ e'.hom =
      e.hom ≫ Functor.whiskerRight (LAdicSheaf.padicTowerMap ψ)
        (etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i)))

include he in
set_option maxHeartbeats 800000 in
/-- The Gysin boundary is natural for morphisms of the ambient and divisor towers compatible
with the degree-one purity isomorphisms. -/
theorem gysinTowerγ_naturality (m m' : ℤ) (h : m + 2 = m') :
    LAdicSheaf.geometricCompactlySupportedCohomologySystemMap (B.inclusion.map i ≫ f)
        (j.restrictClosed (B.inclusion.map i)) kbar ψ m ≫
        gysinTowerγ B X Y ℓ f j kbar jU R α hα hR F' i G' p q hcard hP0' hP2' e' m m' h =
      gysinTowerγ B X Y ℓ f j kbar jU R α hα hR F i G p q hcard hP0 hP2 e m m' h ≫
        LAdicSheaf.geometricCompactlySupportedCohomologySystemMap f j kbar φ m' := by
  apply NatTrans.ext
  funext n
  let a := (LAdicSheaf.padicTowerMap φ).app n
  let b := (LAdicSheaf.padicTowerMap ψ).app n
  let c := (openPushforwardComplex ℤ_[ℓ] jU R).map a
  let T := compactSupportSheafCohomology ℤ_[ℓ] f j kbar m
  have hleft := paste (invert_square
    ((LAdicSheaf.padicTowerCohomologyIso B X ℓ f j kbar F m').app n)
    ((LAdicSheaf.padicTowerCohomologyIso B X ℓ f j kbar F' m').app n) (NatTrans.congr_app
    (LAdicSheaf.padicTowerCohomologyIso_hom_naturality B ℓ f j kbar φ m') n))
    ((openPushforwardSheafTruncLEMap ℤ_[ℓ] f j kbar jU R α m').naturality a)
  have hclosed := paste
    ((compactSupportSheafCohomologyRestrictClosedIso ℤ_[ℓ] f j kbar m
      (B.inclusion.map i)).inv.naturality b)
    (NatTrans.congr_app (LAdicSheaf.padicTowerCohomologyIso_hom_naturality B ℓ
      (B.inclusion.map i ≫ f) (j.restrictClosed (B.inclusion.map i)) kbar ψ m) n)
  have hp := NatTrans.congr_app he n
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at hp
  have hhomology := paste
    ((openPushforwardComplexHomologyIso ℤ_[ℓ] jU R α hα hR 1).hom.naturality a)
    hp
  have hgraded1 :=
    ((compactSupportGradedHomologyIso ℤ_[ℓ] f j kbar 1 (m + 1) m (by omega)).hom.naturality c)
  let H := HomologicalComplex.homologyFunctor (EtaleModules.{u, 0} ℤ_[ℓ] X.1) (ComplexShape.up ℤ) 1
  let u := H.map c.hom
  change _ = _ ≫ T.map u at hgraded1
  have hgraded2 := map_square T hhomology
  change T.map u ≫ _ = _ at hgraded2
  have hgraded := paste hgraded1 hgraded2
  have htrunc := invert_square
    ((openPushforwardGradedToTruncIso B X ℓ f j kbar jU R α hα hR F hP2 (m + 1)).app n)
    ((openPushforwardGradedToTruncIso B X ℓ f j kbar jU R α hα hR F' hP2' (m + 1)).app n)
    (a := (compactSupportGradedHomology ℤ_[ℓ] f j kbar 1 (m + 1)).map c)
    (b := (compactSupportTruncHomology ℤ_[ℓ] f j kbar 1 (m + 1)).map c)
    (by exact (compactSupportGradedToTrunc ℤ_[ℓ] f j kbar 1 (m + 1)).naturality c)
  have hright := invert_square
    ((truncGETowerIso B X Y ℓ f j kbar jU R α hα hR F i G hP2 e (m + 1) m rfl).app n)
    ((truncGETowerIso B X Y ℓ f j kbar jU R α hα hR F' i G' hP2' e' (m + 1) m rfl).app n)
    (a := (compactSupportTruncHomology ℤ_[ℓ] f j kbar 1 (m + 1)).map c)
    (b := (LAdicSheaf.geometricCompactlySupportedCohomologySystemMap _ _ kbar ψ m).app n)
    (by exact paste htrunc (paste hgraded hclosed))
  exact paste hright (paste
    ((compactSupportTruncGEδ ℤ_[ℓ] f j kbar p q hcard 0 1 rfl (m + 1) m'
      (h ▸ add_assoc m 1 1)).naturality c)
    (invert_square ((truncLETowerIso B X ℓ f j kbar jU R α hα hR F hP0 m').app n)
      ((truncLETowerIso B X ℓ f j kbar jU R α hα hR F' hP0' m').app n) hleft))

end ZhangWeilII.Coefficients
