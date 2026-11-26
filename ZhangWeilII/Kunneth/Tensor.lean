module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.OfStrictTower
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicLowerShriekTower
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriekLisse
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriekCondition
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LocallyConstantTensor
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.LisseFiniteLocallyConstant
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModelBridges.ZModConstructible
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.RestrictionOfScalarsNoncomm
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.RestrictionOfScalarsReflects
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.SmallEtaleSitePresentation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicExcisionWeights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.IotaRealizableSheaf
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.HigherDirectImageShriekBaseChangeIsogeny
public import StacksFrontier.CategoryTheory.Sites.Modules.SheafTensorDesc

/-! # Tensor products of lisse ℓ-adic sheaves and their finite-level towers -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CategoryTheory.LAdicTower
open AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology

universe u

namespace ZhangWeilII

/-! ### The levelwise tensor product of two towers -/

section Tower

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The levelwise tensor product `n ↦ Pₙ ⊗ Qₙ` of two towers in a monoidal category. -/
@[simps]
abbrev towerTensor (P Q : ℕᵒᵖ ⥤ C) : ℕᵒᵖ ⥤ C where
  obj n := P.obj n ⊗ Q.obj n
  map f := P.map f ⊗ₘ Q.map f

/-- The levelwise tensor product of two morphisms of towers. -/
@[simps]
def towerTensorMap {P P' Q Q' : ℕᵒᵖ ⥤ C} (α : P ⟶ P') (β : Q ⟶ Q') :
    towerTensor P Q ⟶ towerTensor P' Q' where
  app n := α.app n ⊗ₘ β.app n
  naturality X Y f := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      α.naturality, β.naturality]

/-- The levelwise tensor product of the identities is the identity. -/
@[simp]
theorem towerTensorMap_id (P Q : ℕᵒᵖ ⥤ C) : towerTensorMap (𝟙 P) (𝟙 Q) = 𝟙 (towerTensor P Q) := by
  ext n
  exact MonoidalCategory.id_tensorHom_id _ _

/-- The levelwise tensor product of morphisms of towers is compatible with composition. -/
@[reassoc]
theorem towerTensorMap_comp {P P' P'' Q Q' Q'' : ℕᵒᵖ ⥤ C} (α : P ⟶ P') (α' : P' ⟶ P'')
    (β : Q ⟶ Q') (β' : Q' ⟶ Q'') :
    towerTensorMap (α ≫ α') (β ≫ β') = towerTensorMap α β ≫ towerTensorMap α' β' := by
  ext n
  exact (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm

end Tower

/-! ### Strictness of the levelwise tensor product -/

/-- A functor between abelian categories which preserves finite colimits is additive. -/
theorem additive_of_preservesFiniteColimits {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] (F : C ⥤ D) [PreservesFiniteColimits F] : F.Additive := by
  have : PreservesColimitsOfShape (Discrete WalkingPair) F :=
    PreservesFiniteColimits.preservesFiniteColimits _
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

section Strict

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]

/-- Tensoring on the right carries multiplication by `N` to multiplication by `N`. -/
theorem nsmul_id_whiskerRight [∀ Z : C, (tensorRight Z).Additive] (N : ℕ) (X Z : C) :
    (N • 𝟙 X) ▷ Z = N • 𝟙 (X ⊗ Z) := by
  have h := (tensorRight Z).map_nsmul (f := 𝟙 X) (n := N)
  simpa using h

/-- Tensoring on the left carries multiplication by `N` to multiplication by `N`. -/
theorem whiskerLeft_nsmul_id [∀ Z : C, (tensorLeft Z).Additive] (N : ℕ) (Z X : C) :
    Z ◁ (N • 𝟙 X) = N • 𝟙 (Z ⊗ X) := by
  have h := (tensorLeft Z).map_nsmul (f := 𝟙 X) (n := N)
  simpa using h

/-- The levels of a levelwise tensor product are killed by the powers of `ℓ` as soon as those of
the first factor are. -/
theorem towerTensor_annihilated [∀ Z : C, (tensorRight Z).Additive] {P : ℕᵒᵖ ⥤ C}
    (Q : ℕᵒᵖ ⥤ C) {ℓ : ℕ} (hP : ∀ n, ℓ ^ (n + 1) • 𝟙 (towerObj P n) = 0) (n : ℕ) :
    ℓ ^ (n + 1) • 𝟙 (towerObj (towerTensor P Q) n) = 0 := by
  have h := nsmul_id_whiskerRight (ℓ ^ (n + 1)) (towerObj P n) (towerObj Q n)
  rw [hP n] at h
  exact h.symm.trans ((tensorRight (towerObj Q n)).map_zero _ _)

/-- The transition `Pₙ₊₁ ⊗ Qₙ₊₁ ⟶ Pₙ ⊗ Qₙ` of the levelwise tensor product of two strict towers
is the cokernel of `ℓⁿ⁺¹`: it is `Pₙ₊₁ ⊗ Qₙ₊₁ ⟶ Pₙ ⊗ Qₙ₊₁`, the cokernel of `ℓⁿ⁺¹` by right
exactness, followed by `Pₙ ⊗ Qₙ₊₁ ⟶ Pₙ ⊗ Qₙ`, the cokernel of `ℓⁿ⁺¹ = 0`, an isomorphism. -/
def towerTensorIsCokernel [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive]
    [∀ Z : C, PreservesFiniteColimits (tensorRight Z)]
    [∀ Z : C, PreservesFiniteColimits (tensorLeft Z)] {P Q : ℕᵒᵖ ⥤ C} {ℓ : ℕ}
    (hP : IsStrict P ℓ) (hQ : IsStrict Q ℓ) (n : ℕ) :
    IsColimit (CokernelCofork.ofπ (towerMap (towerTensor P Q) (Nat.le_succ n))
      (nsmul_id_comp_eq_zero (towerTensor_annihilated Q hP.annihilated) n)) := by
  have hA := isColimitCoforkMapOfIsColimit' (tensorRight (towerObj Q (n + 1)))
    (nsmul_id_comp_eq_zero hP.annihilated n) (hP.isCokernel n)
  have hA' := isColimitCokernelCoforkOfEq
    (nsmul_id_whiskerRight (ℓ ^ (n + 1)) (towerObj P (n + 1)) (towerObj Q (n + 1))) _ hA
  have hB := isColimitCoforkMapOfIsColimit' (tensorLeft (towerObj P n))
    (nsmul_id_comp_eq_zero hQ.annihilated n) (hQ.isCokernel n)
  have hzero : (tensorLeft (towerObj P n)).map (ℓ ^ (n + 1) • 𝟙 (towerObj Q (n + 1))) = 0 := by
    change towerObj P n ◁ (ℓ ^ (n + 1) • 𝟙 (towerObj Q (n + 1))) = 0
    rw [whiskerLeft_nsmul_id, ← nsmul_id_whiskerRight, hP.annihilated n]
    exact (tensorRight _).map_zero _ _
  have hiso : IsIso (towerObj P n ◁ towerMap Q (Nat.le_succ n)) :=
    CokernelCofork.IsColimit.isIso_π _ hB hzero
  have hC := isColimitCokernelCoforkCompIso _ hA' hiso
  exact isColimitCokernelCoforkOfEqπ (MonoidalCategory.tensorHom_def _ _).symm _ hC

/-- **The levelwise tensor product of two strict ℓ-adic towers is strict**, in an abelian monoidal
category whose tensor product is additive and right exact in each variable. -/
theorem isStrict_towerTensor [∀ Z : C, (tensorRight Z).Additive]
    [∀ Z : C, (tensorLeft Z).Additive] [∀ Z : C, PreservesFiniteColimits (tensorRight Z)]
    [∀ Z : C, PreservesFiniteColimits (tensorLeft Z)] {P Q : ℕᵒᵖ ⥤ C} {ℓ : ℕ}
    (hP : IsStrict P ℓ) (hQ : IsStrict Q ℓ) : IsStrict (towerTensor P Q) ℓ :=
  IsStrict.of_isCokernel (towerTensor_annihilated Q hP.annihilated) (towerTensorIsCokernel hP hQ)

end Strict

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules

/-! ### The tensor product of étale sheaves of modules: right exactness, local constancy -/

section EtaleModules

variable (Λ : Type) [CommRing Λ] {S : Scheme.{u}}

/-- **Tensoring étale sheaves of modules on the right is right exact.** -/
theorem preservesFiniteColimits_tensorRight_etaleModules (N : EtaleModules.{u, 0} Λ S) :
    PreservesFiniteColimits (tensorRight N) := by
  have : PreservesColimitsOfSize.{u, u + 1} (tensorRight N) :=
    Sheaf.preservesColimitsOfSize_tensorRight_moduleCat.{u + 1, u, u + 1, 0} N
  exact PreservesColimitsOfSize.preservesFiniteColimits _

/-- **Tensoring étale sheaves of modules on the left is right exact.** -/
theorem preservesFiniteColimits_tensorLeft_etaleModules (N : EtaleModules.{u, 0} Λ S) :
    PreservesFiniteColimits (tensorLeft N) := by
  have := preservesFiniteColimits_tensorRight_etaleModules Λ N
  let := Sheaf.symmetricCategory S.smallEtaleTopology (ModuleCat.{u + 1} Λ)
  exact preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight N).symm

/-- Tensoring étale sheaves of modules on the right is additive. -/
theorem additive_tensorRight_etaleModules (N : EtaleModules.{u, 0} Λ S) :
    (tensorRight N).Additive :=
  have := preservesFiniteColimits_tensorRight_etaleModules Λ N
  additive_of_preservesFiniteColimits _

/-- Tensoring étale sheaves of modules on the left is additive. -/
theorem additive_tensorLeft_etaleModules (N : EtaleModules.{u, 0} Λ S) :
    (tensorLeft N).Additive :=
  have := preservesFiniteColimits_tensorLeft_etaleModules Λ N
  additive_of_preservesFiniteColimits _

/-- **The levelwise tensor product of two strict ℓ-adic towers of étale sheaves of modules is
strict.** -/
theorem isStrict_towerTensor_etaleModules {P Q : ℕᵒᵖ ⥤ EtaleModules.{u, 0} Λ S} {ℓ : ℕ}
    (hP : IsStrict P ℓ) (hQ : IsStrict Q ℓ) : IsStrict (towerTensor P Q) ℓ := by
  have := additive_tensorRight_etaleModules Λ (S := S)
  have := additive_tensorLeft_etaleModules Λ (S := S)
  have := preservesFiniteColimits_tensorRight_etaleModules Λ (S := S)
  have := preservesFiniteColimits_tensorLeft_etaleModules Λ (S := S)
  exact isStrict_towerTensor hP hQ

/-- **The tensor product of two étale sheaves of modules which are locally constant of finite type
is locally constant of finite type.** -/
theorem isFiniteTypeLocallyConstant_tensorObj {M N : EtaleModules.{u, 0} Λ S}
    (hM : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} Λ S.smallEtaleTopology M)
    (hN : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} Λ S.smallEtaleTopology N) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} Λ S.smallEtaleTopology (M ⊗ N) := by
  intro U
  obtain ⟨I, V, f, hcov, ht⟩ := isLocallyConstantWith_tensor Λ (fun E => ModuleCat.isFG Λ E)
    (fun E => ModuleCat.isFG Λ E) hM hN U
  refine ⟨I, V, f, hcov, fun i => ?_⟩
  obtain ⟨E, ⟨E₁, E₂, hE₁, hE₂, rfl⟩, e⟩ := ht i
  refine ⟨E₁ ⊗ E₂, (ModuleCat.isFG_iff _).2 ?_, e⟩
  have := (ModuleCat.isFG_iff E₁).1 hE₁
  have := (ModuleCat.isFG_iff E₂).1 hE₂
  exact inferInstanceAs (Module.Finite Λ (TensorProduct Λ E₁ E₂))

end EtaleModules

/-! ### The tower `m ↦ 𝓕ₘ ⊗ 𝓖ₘ` -/

variable {B : BigEtaleSite.{u}} {X : B.Scheme} {ℓ : ℕ} [Fact ℓ.Prime]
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
  [IsNoetherian X.1]

/-- **The tower `m ↦ 𝓕ₘ ⊗ 𝓖ₘ`** of the tensor products over `ℤ_ℓ` of the levels of two ℓ-adic
sheaves `F` and `G`, read as sheaves of `ℤ_ℓ`-modules on Mathlib's small étale site. -/
abbrev tensorSheafTower (F G : LAdicSheaf.{u, u + 1} B X ℓ) :
    ℕᵒᵖ ⥤ EtaleModules.{u, 0} ℤ_[ℓ] X.1 :=
  towerTensor (LAdicSheaf.padicTower B X ℓ F) (LAdicSheaf.padicTower B X ℓ G)

/-- **The tower `m ↦ 𝓕ₘ ⊗ 𝓖ₘ` is a strict ℓ-adic tower**: the towers of levels of `F` and `G` are
strict and the tensor product is right exact in each variable. -/
theorem tensorSheafTower_isStrict (F G : LAdicSheaf.{u, u + 1} B X ℓ) :
    IsStrict (tensorSheafTower F G) ℓ :=
  isStrict_towerTensor_etaleModules ℤ_[ℓ] (LAdicSheaf.padicTower_isStrict B X ℓ F)
    (LAdicSheaf.padicTower_isStrict B X ℓ G)

/-! ### Local constancy of the levels -/

/-- **The levels of a lisse ℓ-adic sheaf are locally constant of finite type as sheaves of
`ℤ_ℓ`-modules on Mathlib's small étale site**: a level is finite locally constant, hence locally
constant with finitely generated `ℤ/ℓⁿ⁺¹`-values; restricting the scalars to `ℤ_ℓ` keeps the
values finite, and the condition transports along the equivalence of the two small étale sites. -/
theorem isFiniteTypeLocallyConstant_padicTower_of_isLisse
    (F : LAdicSheaf.{u, u + 1} B X ℓ) (hF : F.IsLisse) (n : ℕ) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} ℤ_[ℓ] X.1.smallEtaleTopology
      (towerObj (LAdicSheaf.padicTower B X ℓ F) n) := by
  let J := SmallEtale.topology B X.1 X.property
  have : J.HasSheafCompose
      (forget₂ (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) AddCommGrpCat.{u + 1}) :=
    Stacks.ModuleSheaf.hasSheafCompose_forget₂.{u + 1} _ _
  have : ∀ V, (J.over V).HasSheafCompose
      (forget₂ (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) AddCommGrpCat.{u + 1}) := fun V =>
    Stacks.ModuleSheaf.hasSheafCompose_forget₂.{u + 1} _ _
  have h₁ : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} (ZMod (ℓ ^ (n + 1))) J
      (F.level n) :=
    Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_of_isFiniteLocallyConstant_forget.{u + 1, u,
      u + 1} J _ _ (LAdicSheaf.isFiniteLocallyConstant_underlyingLAdicLevel_of_isLisse F hF n)
  have h₂ : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} ℤ_[ℓ] J
      (LAdicSheaf.padicLevel B X ℓ F n) :=
    isFiniteTypeLocallyConstant_restrictScalarsSheafNoncomm.{u + 1}
      (PadicInt.toZModPow (n + 1)) J (fun E hE => by
        rw [ModuleCat.isFG_iff] at hE ⊢
        have hE' : Finite E := Module.finite_of_finite (ZMod (ℓ ^ (n + 1)))
        have : Finite ((ModuleCat.restrictScalars.{u + 1} (PadicInt.toZModPow (n + 1))).obj E) :=
          hE'
        exact Module.Finite.of_finite) _ h₁
  exact (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_functor_iff B X ℤ_[ℓ] _).2 h₂

/-- **The levels of the tower `m ↦ 𝓕ₘ ⊗ 𝓖ₘ` of two lisse ℓ-adic sheaves are locally constant of
finite type** as sheaves of `ℤ_ℓ`-modules on Mathlib's small étale site. -/
theorem isFiniteTypeLocallyConstant_tensorSheafTower {F G : LAdicSheaf.{u, u + 1} B X ℓ}
    (hF : F.IsLisse) (hG : G.IsLisse) (n : ℕ) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} ℤ_[ℓ] X.1.smallEtaleTopology
      (towerObj (tensorSheafTower F G) n) :=
  isFiniteTypeLocallyConstant_tensorObj ℤ_[ℓ]
    (isFiniteTypeLocallyConstant_padicTower_of_isLisse F hF n)
    (isFiniteTypeLocallyConstant_padicTower_of_isLisse G hG n)

omit [AlgebraicGeometry.IsNoetherian X.1] in
attribute [local instance] SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring in
/-- **A level of a strict ℓ-adic tower which is locally constant of finite type over `ℤ_ℓ` is a
constructible sheaf of `ℤ/ℓⁿ⁺¹`-modules** on the small étale site of Stacks 021B. -/
theorem isConstructibleModuleSheaf_strictTowerLevel_of_isFiniteTypeLocallyConstant
    (H : ℕᵒᵖ ⥤ EtaleModules.{u, 0} ℤ_[ℓ] X.1) (hH : IsStrict H ℓ) (n : ℕ)
    (hn : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} ℤ_[ℓ] X.1.smallEtaleTopology
      (towerObj H n)) :
    IsConstructibleModuleSheaf B X (ZMod (ℓ ^ (n + 1))) (strictTowerLevel H hH n) := by
  refine isConstructibleModuleSheaf_strictTowerLevel H hH n ?_
  exact isConstructibleModuleSheaf_of_isFiniteTypeLocallyConstant B X ℤ_[ℓ] _
    ((SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B X ℤ_[ℓ] _).2 hn)

/-! ### The tensor product of two lisse ℓ-adic sheaves -/

/-- **The tensor product `F ⊗ G` of two lisse ℓ-adic sheaves**: the ℓ-adic sheaf of the strict
tower `m ↦ 𝓕ₘ ⊗ 𝓖ₘ` of the tensor products over `ℤ_ℓ` of the levels of `F` and `G`. -/
def tensorSheaf (F G : LAdicSheaf.{u, u + 1} B X ℓ) (hF : F.IsLisse) (hG : G.IsLisse) :
    LAdicSheaf.{u, u + 1} B X ℓ :=
  LAdicSheaf.ofStrictTower (tensorSheafTower F G) (tensorSheafTower_isStrict F G) (fun n =>
    isConstructibleModuleSheaf_strictTowerLevel_of_isFiniteTypeLocallyConstant _ _ n
      (isFiniteTypeLocallyConstant_tensorSheafTower hF hG n))

/-- **The tower of levels of `F ⊗ G` is `m ↦ 𝓕ₘ ⊗ 𝓖ₘ`**, as sheaves of `ℤ_ℓ`-modules on Mathlib's
small étale site. -/
def padicTowerTensorSheafIso (F G : LAdicSheaf.{u, u + 1} B X ℓ) (hF : F.IsLisse)
    (hG : G.IsLisse) :
    LAdicSheaf.padicTower B X ℓ (tensorSheaf F G hF hG) ≅ tensorSheafTower F G :=
  LAdicSheaf.padicTowerOfStrictTowerIso _ _ _

/-- **The tensor product of two lisse ℓ-adic sheaves is lisse.** -/
theorem isLisse_tensorSheaf (F G : LAdicSheaf.{u, u + 1} B X ℓ) (hF : F.IsLisse)
    (hG : G.IsLisse) : (tensorSheaf F G hF hG).IsLisse := fun n =>
  isLocallyConstant_strictTowerLevel B X ℓ (tensorSheafTower F G) (tensorSheafTower_isStrict F G) n
    (isFiniteTypeLocallyConstant_tensorSheafTower hF hG n)

/-- **An isomorphism of the towers of levels is an isomorphism of ℓ-adic sheaves.** -/
def isoOfPadicTower {F G : LAdicSheaf.{u, u + 1} B X ℓ}
    (γ : LAdicSheaf.padicTower B X ℓ F ≅ LAdicSheaf.padicTower B X ℓ G) : F ≅ G where
  hom := LAdicSheaf.homOfPadicTower γ.hom
  inv := LAdicSheaf.homOfPadicTower γ.inv
  hom_inv_id := LAdicSheaf.padicTowerMap_injective (by
    rw [LAdicSheaf.padicTowerMap_comp, LAdicSheaf.padicTowerMap_homOfPadicTower,
      LAdicSheaf.padicTowerMap_homOfPadicTower, γ.hom_inv_id, LAdicSheaf.padicTowerMap_id])
  inv_hom_id := LAdicSheaf.padicTowerMap_injective (by
    rw [LAdicSheaf.padicTowerMap_comp, LAdicSheaf.padicTowerMap_homOfPadicTower,
      LAdicSheaf.padicTowerMap_homOfPadicTower, γ.inv_hom_id, LAdicSheaf.padicTowerMap_id])

/-- The map of towers of levels of `isoOfPadicTower γ` is `γ`. -/
@[simp]
theorem padicTowerMap_isoOfPadicTower_hom {F G : LAdicSheaf.{u, u + 1} B X ℓ}
    (γ : LAdicSheaf.padicTower B X ℓ F ≅ LAdicSheaf.padicTower B X ℓ G) :
    LAdicSheaf.padicTowerMap (isoOfPadicTower γ).hom = γ.hom :=
  LAdicSheaf.padicTowerMap_homOfPadicTower γ.hom

end ZhangWeilII
