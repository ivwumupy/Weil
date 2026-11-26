module

public import ZhangWeilII.Kunneth.StepDefs
public import ZhangWeilII.Kunneth.ProjectionFormula
public import ZhangWeilII.Kunneth.LerayEdge
public import ZhangWeilII.Kunneth.Point
public import ZhangWeilII.Kunneth.TensorFlat

/-! # The sheaf maps for the finite-level Künneth injection -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius
  TensorProduct

universe u

namespace ZhangWeilII

attribute [local instance] hasSheafify_smallEtaleTopology_moduleCat

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-! ### Strict towers: the transitions `P_M ⟶ P_m` as cokernels -/

section Tower

variable {C : Type*} [Category* C] [Abelian C]

/-- Multiplication by `r^(m+1)` on `P_M` followed by the transition `P_M ⟶ P_m` of a strict
tower is zero. -/
theorem nsmul_id_comp_towerMap {P : ℕᵒᵖ ⥤ C} {r : ℕ} (hP : IsStrict P r) {m M : ℕ} (h : m ≤ M) :
    (r ^ (m + 1) • 𝟙 (towerObj P M)) ≫ towerMap P h = 0 := by
  rw [Abelian.nsmul_id_comp, hP.annihilated m, comp_zero]

/-- **For `m ≤ M` the transition `P_M ⟶ P_m` of a strict tower identifies `P_m` with
`P_M / r^(m+1) P_M`**: it is a cokernel of the multiplication by `r^(m+1)` on `P_M`. -/
def towerMapIsCokernel {P : ℕᵒᵖ ⥤ C} {r : ℕ} (hP : IsStrict P r) {m M : ℕ} (h : m ≤ M) :
    IsColimit (CokernelCofork.ofπ (towerMap P h) (nsmul_id_comp_towerMap hP h)) := by
  let S := ShortComplex.mk _ _ (nsmul_id_comp_towerMap hP h)
  have hS : S.Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    exact fun _ x hx => hP.towerMap_exact h x hx
  haveI : Epi S.g := hP.towerMap_epi h
  exact hS.gIsCokernel

variable {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- If `n • 𝟙 A ≫ π = 0` then `n • 𝟙 (F A) ≫ F π = 0`, for an additive functor `F`. -/
theorem nsmul_id_comp_map {A A' : C} {n : ℕ} {π : A ⟶ A'} (w : (n • 𝟙 A) ≫ π = 0) :
    (n • 𝟙 (F.obj A)) ≫ F.map π = 0 := by
  rw [← F.map_id, ← F.map_nsmul, ← F.map_comp, w, F.map_zero]

/-- A right exact additive functor carries a cokernel of the multiplication by `n` to a cokernel
of the multiplication by `n`. -/
def mapIsCokernel [PreservesFiniteColimits F] {A A' : C} {n : ℕ} {π : A ⟶ A'}
    (w : (n • 𝟙 A) ≫ π = 0) (hπ : IsColimit (CokernelCofork.ofπ π w)) :
    IsColimit (CokernelCofork.ofπ (F.map π) (nsmul_id_comp_map F w)) :=
  isColimitCokernelCoforkOfEq (by rw [F.map_nsmul, F.map_id]) _
    (isColimitCoforkMapOfIsColimit' F w hπ)

/-- **A right exact additive functor carries strict towers to strict towers.** -/
theorem isStrict_comp [PreservesFiniteColimits F] {P : ℕᵒᵖ ⥤ C} {r : ℕ} (hP : IsStrict P r) :
    IsStrict (P ⋙ F) r :=
  IsStrict.of_isCokernel (towerObj_comp_annihilated P F hP.annihilated)
    (fun n => mapIsCokernel F _ (hP.isCokernel n))

end Tower

/-! ### Right exactness of the tensor product and cokernels of the multiplication by `n` -/

section Monoidal

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive]
  [∀ Z : C, PreservesFiniteColimits (tensorRight Z)]
  [∀ Z : C, PreservesFiniteColimits (tensorLeft Z)]

omit [∀ Z : C, PreservesFiniteColimits (tensorRight Z)] in
/-- **If `A` is killed by `n` and `π : B ⟶ B'` is a cokernel of the multiplication by `n` on `B`,
then `A ◁ π : A ⊗ B ⟶ A ⊗ B'` is an isomorphism**: it is a cokernel of `n = 0` on `A ⊗ B`. -/
theorem isIso_whiskerLeft_of_isCokernel {A B B' : C} {n : ℕ} (hA : n • 𝟙 A = 0) {π : B ⟶ B'}
    (w : (n • 𝟙 B) ≫ π = 0) (hπ : IsColimit (CokernelCofork.ofπ π w)) : IsIso (A ◁ π) := by
  have hB := isColimitCoforkMapOfIsColimit' (tensorLeft A) w hπ
  have hzero : (tensorLeft A).map (n • 𝟙 B) = 0 := by
    change A ◁ (n • 𝟙 B) = 0
    rw [whiskerLeft_nsmul_id, ← nsmul_id_whiskerRight, hA]
    exact (tensorRight _).map_zero _ _
  exact CokernelCofork.IsColimit.isIso_π _ hB hzero

omit [∀ Z : C, (tensorLeft Z).Additive] [∀ Z : C, PreservesFiniteColimits (tensorRight Z)]
  [∀ Z : C, PreservesFiniteColimits (tensorLeft Z)] in
/-- If `n • 𝟙 B ≫ π = 0` then `n • 𝟙 (B ⊗ Z) ≫ π ▷ Z = 0`. -/
theorem nsmul_id_comp_whiskerRight {B B' : C} {n : ℕ} {π : B ⟶ B'} (w : (n • 𝟙 B) ≫ π = 0)
    (Z : C) : (n • 𝟙 (B ⊗ Z)) ≫ π ▷ Z = 0 := by
  rw [← nsmul_id_whiskerRight, ← comp_whiskerRight, w]
  exact (tensorRight Z).map_zero _ _

omit [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, PreservesFiniteColimits (tensorRight Z)]
  [∀ Z : C, PreservesFiniteColimits (tensorLeft Z)] in
/-- If `n • 𝟙 B ≫ π = 0` then `n • 𝟙 (Z ⊗ B) ≫ Z ◁ π = 0`. -/
theorem nsmul_id_comp_whiskerLeft {B B' : C} {n : ℕ} {π : B ⟶ B'} (w : (n • 𝟙 B) ≫ π = 0)
    (Z : C) : (n • 𝟙 (Z ⊗ B)) ≫ Z ◁ π = 0 := by
  rw [← whiskerLeft_nsmul_id, ← MonoidalCategory.whiskerLeft_comp, w]
  exact (tensorLeft Z).map_zero _ _

omit [∀ Z : C, (tensorLeft Z).Additive] [∀ Z : C, PreservesFiniteColimits (tensorLeft Z)] in
/-- If `π : B ⟶ B'` is a cokernel of the multiplication by `n` on `B`, then `π ▷ Z` is a cokernel
of the multiplication by `n` on `B ⊗ Z`. -/
def whiskerRightIsCokernel {B B' : C} {n : ℕ} {π : B ⟶ B'} (w : (n • 𝟙 B) ≫ π = 0)
    (hπ : IsColimit (CokernelCofork.ofπ π w)) (Z : C) :
    IsColimit (CokernelCofork.ofπ (π ▷ Z) (nsmul_id_comp_whiskerRight w Z)) :=
  isColimitCokernelCoforkOfEq (nsmul_id_whiskerRight n B Z) _
    (isColimitCoforkMapOfIsColimit' (tensorRight Z) w hπ)

omit [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, PreservesFiniteColimits (tensorRight Z)] in
/-- If `π : B ⟶ B'` is a cokernel of the multiplication by `n` on `B`, then `Z ◁ π` is a cokernel
of the multiplication by `n` on `Z ⊗ B`. -/
def whiskerLeftIsCokernel {B B' : C} {n : ℕ} {π : B ⟶ B'} (w : (n • 𝟙 B) ≫ π = 0)
    (hπ : IsColimit (CokernelCofork.ofπ π w)) (Z : C) :
    IsColimit (CokernelCofork.ofπ (Z ◁ π) (nsmul_id_comp_whiskerLeft w Z)) :=
  isColimitCokernelCoforkOfEq (whiskerLeft_nsmul_id n Z B) _
    (isColimitCoforkMapOfIsColimit' (tensorLeft Z) w hπ)

/-- **Two quotients of `E ⊗ L` by `n`.** If `πE : E ⟶ E'` and `πL : L ⟶ L'` are cokernels of the
multiplication by `n`, then `E' ⊗ L ≅ E ⊗ L'`: both are cokernels of `n` on `E ⊗ L`. -/
def cokernelSwapIso {E E' L L' : C} {n : ℕ} {πE : E ⟶ E'} (wE : (n • 𝟙 E) ≫ πE = 0)
    (hE : IsColimit (CokernelCofork.ofπ πE wE)) {πL : L ⟶ L'} (wL : (n • 𝟙 L) ≫ πL = 0)
    (hL : IsColimit (CokernelCofork.ofπ πL wL)) : E' ⊗ L ≅ E ⊗ L' :=
  (whiskerRightIsCokernel wE hE L).coconePointUniqueUpToIso (whiskerLeftIsCokernel wL hL E)

/-- The isomorphism `ZhangWeilII.cokernelSwapIso` is compatible with the projections from
`E ⊗ L`. -/
@[reassoc]
theorem whiskerRight_comp_cokernelSwapIso_hom {E E' L L' : C} {n : ℕ} {πE : E ⟶ E'}
    (wE : (n • 𝟙 E) ≫ πE = 0) (hE : IsColimit (CokernelCofork.ofπ πE wE)) {πL : L ⟶ L'}
    (wL : (n • 𝟙 L) ≫ πL = 0) (hL : IsColimit (CokernelCofork.ofπ πL wL)) :
    πE ▷ L ≫ (cokernelSwapIso wE hE wL hL).hom = E ◁ πL :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (whiskerRightIsCokernel wE hE L)
    (whiskerLeftIsCokernel wL hL E) WalkingParallelPair.one

/-- **(f) For two strict towers `P`, `Q` and `m ≤ M`: `P_m ⊗ Q_M ≅ P_M ⊗ Q_m`**, both being the
quotient of `P_M ⊗ Q_M` by `r^(m+1)`. -/
def towerSwapIso {P Q : ℕᵒᵖ ⥤ C} {r : ℕ} (hP : IsStrict P r) (hQ : IsStrict Q r) {m M : ℕ}
    (h : m ≤ M) : towerObj P m ⊗ towerObj Q M ≅ towerObj P M ⊗ towerObj Q m :=
  cokernelSwapIso (nsmul_id_comp_towerMap hP h) (towerMapIsCokernel hP h)
    (nsmul_id_comp_towerMap hQ h) (towerMapIsCokernel hQ h)

/-- The isomorphism `ZhangWeilII.towerSwapIso` is compatible with the projections from
`P_M ⊗ Q_M`. -/
@[reassoc]
theorem towerMap_whiskerRight_comp_towerSwapIso_hom {P Q : ℕᵒᵖ ⥤ C} {r : ℕ} (hP : IsStrict P r)
    (hQ : IsStrict Q r) {m M : ℕ} (h : m ≤ M) :
    towerMap P h ▷ towerObj Q M ≫ (towerSwapIso hP hQ h).hom = towerObj P M ◁ towerMap Q h :=
  whiskerRight_comp_cokernelSwapIso_hom _ _ _ _

/-- **The isomorphisms `P_m ⊗ Q_M ≅ P_M ⊗ Q_m` are compatible with the transitions in `m`.** -/
theorem towerSwapIso_hom_naturality {P Q : ℕᵒᵖ ⥤ C} {r : ℕ} (hP : IsStrict P r)
    (hQ : IsStrict Q r) {m M : ℕ} (h : m + 1 ≤ M) :
    towerMap P (Nat.le_succ m) ▷ towerObj Q M ≫
        (towerSwapIso hP hQ (Nat.le_of_succ_le h)).hom =
      (towerSwapIso hP hQ h).hom ≫ towerObj P M ◁ towerMap Q (Nat.le_succ m) := by
  have := hP.towerMap_epi h
  have : Epi (towerMap P h ▷ towerObj Q M) := (tensorRight (towerObj Q M)).map_epi _
  rw [← cancel_epi (towerMap P h ▷ towerObj Q M), ← comp_whiskerRight_assoc, towerMap_comp,
    towerMap_whiskerRight_comp_towerSwapIso_hom,
    towerMap_whiskerRight_comp_towerSwapIso_hom_assoc, ← MonoidalCategory.whiskerLeft_comp,
    towerMap_comp]

end Monoidal

/-! ### Locally constant sheaves of finite type -/

section LocallyConstant

variable (Λ : Type) [CommRing Λ] {S T : Scheme.{u}}

/-- **The inverse image of a locally constant sheaf of finite type is locally constant of finite
type.** -/
theorem isFiniteTypeLocallyConstant_inverseImage (φ : S ⟶ T) {N : EtaleModules.{u, 0} Λ T}
    (hN : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} Λ T.smallEtaleTopology N) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} Λ S.smallEtaleTopology
      ((etaleModuleInverseImage.{u, 0} Λ φ).obj N) :=
  isLocallyConstantWith_inverseImage Λ (ModuleCat.isFG Λ) φ hN

/-- **The restriction of a locally constant sheaf of finite type to an open subscheme is locally
constant of finite type.** -/
theorem isFiniteTypeLocallyConstant_restriction (e : S ⟶ T) [IsOpenImmersion e]
    {N : EtaleModules.{u, 0} Λ T}
    (hN : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} Λ T.smallEtaleTopology N) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} Λ S.smallEtaleTopology
      ((etaleModuleRestriction.{u, 0} Λ e).obj N) :=
  Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_congr _ Λ
    ((etaleModuleInverseImageRestrictionIso.{u, 0} Λ e).app N)
    (isFiniteTypeLocallyConstant_inverseImage Λ e hN)

/-- **The cokernel of a morphism of locally constant sheaves of finite type of `ℤ_ℓ`-modules is
locally constant of finite type.** -/
theorem isFiniteTypeLocallyConstant_cokernel (ℓ : ℕ) [Fact ℓ.Prime]
    {A A' : EtaleModules.{u, 0} ℤ_[ℓ] S} (φ : A ⟶ A')
    (hA : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} ℤ_[ℓ] S.smallEtaleTopology A)
    (hA' : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} ℤ_[ℓ] S.smallEtaleTopology
      A') :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} ℤ_[ℓ] S.smallEtaleTopology
      (cokernel φ) := by
  let P : ObjectProperty (EtaleModules.{u, 0} ℤ_[ℓ] S) :=
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0}
      S.smallEtaleTopology ℤ_[ℓ]
  exact P.prop_cokernel _ hA hA'

/-- **`H⁰_c(Y_k̄; N) = 0` for a locally constant sheaf `N` of finite type on a smooth affine curve
`Y` over a finite field**: the library's
`Stacks.EtaleCohomology.isZero_compactSupportSheafCohomology_zero_of_smoothOfRelativeDimension`,
whose hypothesis is about the restrictions of `N` to the open and closed subschemes of `Y`. -/
theorem isZero_compactSupportSheafCohomology_zero_of_isFiniteTypeLocallyConstant {k : Type u}
    [Field k] [Finite k] (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosed kbar]
    [AlgebraicGeometry.IsNoetherian T] [Nonempty T] [IsAffine T] (f : T ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (J : CompactificationOf (Over.mk f)) {N : EtaleModules.{u, 0} Λ T}
    (hN : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} Λ T.smallEtaleTopology N) :
    IsZero ((compactSupportSheafCohomology Λ f J kbar 0).obj N) :=
  isZero_compactSupportSheafCohomology_zero_of_smoothOfRelativeDimension Λ kbar f J N
    fun _ e _ _ => isFiniteTypeLocallyConstant_restriction Λ e hN

/-- The inverse image `m ↦ φ⁻¹𝓛_m` of a strict tower `𝓛` of étale sheaves of modules is a strict
tower. -/
theorem isStrict_comp_inverseImage (φ : S ⟶ T) {𝓛 : ℕᵒᵖ ⥤ EtaleModules.{u, 0} Λ T} {r : ℕ}
    (h𝓛 : IsStrict 𝓛 r) : IsStrict (𝓛 ⋙ etaleModuleInverseImage.{u, 0} Λ φ) r :=
  have := etaleModuleInverseImage_preservesFiniteColimits.{u, 0} Λ φ
  isStrict_comp _ h𝓛

end LocallyConstant

/-! ### Pasting commutative squares -/

/-- Naturality of a composite of three isomorphisms, the first used in reverse. -/
private theorem comp_symm_trans_trans_hom {C : Type*} [Category* C] {T T' K K' P P' Q Q' : C}
    {t : T' ⟶ T} {u : K ≅ T} {u' : K' ≅ T'} {k : K' ⟶ K} {p : K ≅ P} {p' : K' ≅ P'}
    {c : P' ⟶ P} {b : P ≅ Q} {b' : P' ≅ Q'} {e : Q' ⟶ Q}
    (h₁ : k ≫ u.hom = u'.hom ≫ t) (h₂ : k ≫ p.hom = p'.hom ≫ c)
    (h₃ : c ≫ b.hom = b'.hom ≫ e) :
    t ≫ (u.symm ≪≫ p ≪≫ b).hom = (u'.symm ≪≫ p' ≪≫ b').hom ≫ e := by
  have h : t ≫ u.inv = u'.inv ≫ k := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, h₁]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, h, Category.assoc, reassoc_of% h₂, h₃]

/-- Pasting four commutative squares, the last of which has invertible horizontal maps. -/
private theorem comp_comp_comp_inv_eq {C : Type*} [Category* C] {A A' S S' Z Z' I I' R R' : C}
    {e : A' ⟶ A} {s : A ⟶ S} {s' : A' ⟶ S'} {c₁ : S' ⟶ S} {b : S ⟶ Z} {b' : S' ⟶ Z'}
    {c₂ : Z' ⟶ Z} {i : Z ⟶ I} {i' : Z' ⟶ I'} {c₃ : I' ⟶ I} {v : R ≅ I} {v' : R' ≅ I'}
    {r : R' ⟶ R} (h₁ : e ≫ s = s' ≫ c₁) (h₂ : c₁ ≫ b = b' ≫ c₂) (h₃ : c₂ ≫ i = i' ≫ c₃)
    (h₄ : r ≫ v.hom = v'.hom ≫ c₃) :
    e ≫ s ≫ b ≫ i ≫ v.inv = (s' ≫ b' ≫ i' ≫ v'.inv) ≫ r := by
  have h₅ : c₃ ≫ v.inv = v'.inv ≫ r := by
    rw [Iso.comp_inv_eq, Category.assoc, h₄, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₅]
  simp only [Category.assoc]

/-! ### The levels of the tensor product on `U = X ×_k Y` -/

section Levels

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

/-- A sheaf of `ℤ_ℓ`-modules killed by `ℓ^(m+1)` is killed by `ℓ^(M+1)` for `m ≤ M`. -/
theorem killedByPow_of_le {S : Scheme.{u}} {m M : ℕ} (hm : m ≤ M)
    {A : EtaleModules.{u, 0} ℤ_[ℓ] S} (hA : Bridge.killedByPow ℓ S m A) :
    Bridge.killedByPow ℓ S M A := by
  change ℓ ^ (M + 1) • 𝟙 A = 0
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show m + c + 1 = c + (m + 1) by omega, pow_add, mul_smul,
    (hA : ℓ ^ (m + 1) • 𝟙 A = 0), smul_zero]

/-- **The comparison `g⁻¹𝓖_m ⊗ h⁻¹𝓔_M ⟶ 𝓣_m`**, `m ≤ M`, to the level `𝓣_m = (g⁻¹G)_m ⊗ (h⁻¹E')_m`
of the tensor product on `U`: the tensor product of `g⁻¹𝓖_m ≅ (g⁻¹G)_m` and of the inverse image
of the transition `𝓔_M ⟶ 𝓔_m` followed by `h⁻¹𝓔_m ≅ (h⁻¹E')_m`. -/
def tensorLevelMap {m M : ℕ} (hm : m ≤ M) :
    (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map g)).obj
          ((LAdicSheaf.padicTower B X ℓ G).obj (op m)) ⊗
        (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map h)).obj
          ((LAdicSheaf.padicTower B Y ℓ E').obj (op M)) ⟶
      (tensorSheafTower (LAdicSheaf.inverseImage g G) (LAdicSheaf.inverseImage h E')).obj
        (op m) :=
  (LAdicSheaf.padicTowerInverseImageIso B ℓ g G).hom.app (op m) ⊗ₘ
    ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map h)).map
        ((LAdicSheaf.padicTower B Y ℓ E').map (homOfLE hm).op) ≫
      (LAdicSheaf.padicTowerInverseImageIso B ℓ h E').hom.app (op m))

/-- **(a) For `m ≤ M` the comparison `g⁻¹𝓖_m ⊗ h⁻¹𝓔_M ⟶ 𝓣_m` is an isomorphism**: the inverse
image of the transition `𝓔_M ⟶ 𝓔_m` is a cokernel of `ℓ^(m+1)`, the tensor product is right
exact and `ℓ^(m+1)` kills `(g⁻¹G)_m`. -/
instance isIso_tensorLevelMap {m M : ℕ} (hm : m ≤ M) :
    IsIso (tensorLevelMap B ℓ g h G E' hm) := by
  have := additive_tensorRight_etaleModules ℤ_[ℓ] (S := U.1)
  have := additive_tensorLeft_etaleModules ℤ_[ℓ] (S := U.1)
  have := preservesFiniteColimits_tensorLeft_etaleModules ℤ_[ℓ] (S := U.1)
  have := etaleModuleInverseImage_preservesFiniteColimits.{u, 0} ℤ_[ℓ] (B.inclusion.map h)
  let F := etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map h)
  have hc := mapIsCokernel F _ (towerMapIsCokernel (LAdicSheaf.padicTower_isStrict B Y ℓ E') hm)
  have h1 : IsIso ((LAdicSheaf.padicTower B U ℓ (LAdicSheaf.inverseImage g G)).obj (op m) ◁
      F.map ((LAdicSheaf.padicTower B Y ℓ E').map (homOfLE hm).op)) :=
    isIso_whiskerLeft_of_isCokernel (LAdicSheaf.padicTower_annihilated B U ℓ _ m) _ hc
  rw [tensorLevelMap, MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp]
  infer_instance

/-- **The comparison `g⁻¹𝓖_m ⊗ h⁻¹𝓔_M ⟶ 𝓣_m` is compatible with the transitions in `m`.** -/
theorem tensorLevelMap_naturality {m M : ℕ} (hm : m + 1 ≤ M) :
    (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map g)).map
          ((LAdicSheaf.padicTower B X ℓ G).map (homOfLE (Nat.le_succ m)).op) ▷ _ ≫
        tensorLevelMap B ℓ g h G E' (Nat.le_of_succ_le hm) =
      tensorLevelMap B ℓ g h G E' hm ≫
        (tensorSheafTower (LAdicSheaf.inverseImage g G) (LAdicSheaf.inverseImage h E')).map
          (homOfLE (Nat.le_succ m)).op := by
  have h1 := (LAdicSheaf.padicTowerInverseImageIso B ℓ g G).hom.naturality
    (homOfLE (Nat.le_succ m)).op
  have h2 := (LAdicSheaf.padicTowerInverseImageIso B ℓ h E').hom.naturality
    (homOfLE (Nat.le_succ m)).op
  have h3 : (LAdicSheaf.padicTower B Y ℓ E').map (homOfLE hm).op ≫
      (LAdicSheaf.padicTower B Y ℓ E').map (homOfLE (Nat.le_succ m)).op =
      (LAdicSheaf.padicTower B Y ℓ E').map (homOfLE (Nat.le_of_succ_le hm)).op := by
    rw [← Functor.map_comp]; rfl
  dsimp only [Functor.comp_map] at h1 h2
  rw [tensorLevelMap, tensorLevelMap, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  change _ = _ ≫ (_ ⊗ₘ _)
  rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, ← h1, ← h2, ← h3,
    Functor.map_comp, Category.assoc]
  rfl

/-- The level `𝓖_m` is killed by `ℓ^(M+1)` for `m ≤ M`. -/
theorem killedByPow_padicTower {m M : ℕ} (hm : m ≤ M) :
    Bridge.killedByPow ℓ X.1 M ((LAdicSheaf.padicTower B X ℓ G).obj (op m)) :=
  killedByPow_of_le ℓ hm (LAdicSheaf.padicTower_annihilated B X ℓ G m)

omit [AlgebraicGeometry.IsNoetherian U.1] in
/-- The inverse image `g⁻¹𝓖_m` is killed by `ℓ^(M+1)` for `m ≤ M`. -/
theorem killedByPow_inverseImage_padicTower {m M : ℕ} (hm : m ≤ M) :
    Bridge.killedByPow ℓ U.1 M ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map g)).obj
      ((LAdicSheaf.padicTower B X ℓ G).obj (op m))) :=
  Bridge.killedByPow_obj_of_additive _ (killedByPow_padicTower B ℓ G hm)

variable {k : Type u} [Field k] (a : X.1 ⟶ Spec (.of k)) (f : Y.1 ⟶ Spec (.of k))
  [LocallyOfFiniteType (B.inclusion.map h)] [QuasiCompact (B.inclusion.map h)]
  [IsSeparated (B.inclusion.map h)]
  (ja : CompactificationOf (Over.mk a)) (jh : CompactificationOf (Over.mk (B.inclusion.map h)))

/-- **(c) Base change for the cartesian square `sq`**: `R^q h_!(g⁻¹K) ≅ f⁻¹R^q a_!(K)`, naturally
in the sheaf `K` of `ℤ_ℓ`-modules on `X` killed by `ℓ^(M+1)`. -/
def stepBaseChangeIso (sq : IsPullback (B.inclusion.map g) (B.inclusion.map h) a f) (M : ℕ)
    (q : ℤ) :
    (Bridge.killedByPow ℓ X.1 M).ι ⋙ etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map g) ⋙
        lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh q ≅
      (Bridge.killedByPow ℓ X.1 M).ι ⋙ lowerShriekHomology ℤ_[ℓ] a ja q ⋙
        etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f :=
  haveI : CompactSpace (B.inclusion.obj Y) := (inferInstance : CompactSpace Y.1)
  haveI : QuasiSeparatedSpace (B.inclusion.obj Y) :=
    @IsLocallyNoetherian.quasiSeparatedSpace Y.1 IsNoetherian.toIsLocallyNoetherian
  lowerShriekHomologyBaseChangeIso ℤ_[ℓ] sq ja jh (Bridge.killedByPow ℓ X.1 M)
    (Bridge.killedByPow_exists_pos ℓ X.1 M) q

/-- **(b), (c), (d) `R^q h_!(𝓣_m) ≅ f⁻¹R^q a_!(𝓖_m) ⊗ 𝓔_M` for `m ≤ M`**: the composite of
`𝓣_m ≅ g⁻¹𝓖_m ⊗ h⁻¹𝓔_M`, of the projection formula for `h` and the sheaf `𝓔_M` with its
étale-locally free `ℤ/ℓ^(M+1)`-form, and of base change for the cartesian square `sq`. -/
def stepLevelIso (sq : IsPullback (B.inclusion.map g) (B.inclusion.map h) a f)
    (hE' : E'.IsLisse) (hE'fl : IsFlatLAdic E') (q : ℤ) {m M : ℕ} (hm : m ≤ M) :
    (lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh q).obj
        ((tensorSheafTower (LAdicSheaf.inverseImage g G) (LAdicSheaf.inverseImage h E')).obj
          (op m)) ≅
      (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj ((lowerShriekHomology ℤ_[ℓ] a ja q).obj
          ((LAdicSheaf.padicTower B X ℓ G).obj (op m))) ⊗
        (LAdicSheaf.padicTower B Y ℓ E').obj (op M) :=
  ((lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh q).mapIso
      (asIso (tensorLevelMap B ℓ g h G E' hm))).symm ≪≫
    padicProjectionIsoApp ℓ (B.inclusion.map h) jh M (restrictScalarsEtaleLevelIso E' M)
      (isLocallyFreeEtaleModule_etaleLevel hE' hE'fl M) q
      (killedByPow_inverseImage_padicTower B ℓ g G hm) ≪≫
    whiskerRightIso ((stepBaseChangeIso B ℓ g h a f ja jh sq M q).app
      ⟨_, killedByPow_padicTower B ℓ G hm⟩) _

/-- **The isomorphisms `R^q h_!(𝓣_m) ≅ f⁻¹R^q a_!(𝓖_m) ⊗ 𝓔_M` are compatible with the transitions
in `m`.** -/
theorem stepLevelIso_hom_naturality (sq : IsPullback (B.inclusion.map g) (B.inclusion.map h) a f)
    (hE' : E'.IsLisse) (hE'fl : IsFlatLAdic E') (q : ℤ) {m M : ℕ} (hm : m + 1 ≤ M) :
    (lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh q).map
          ((tensorSheafTower (LAdicSheaf.inverseImage g G) (LAdicSheaf.inverseImage h E')).map
            (homOfLE (Nat.le_succ m)).op) ≫
        (stepLevelIso B ℓ g h G E' a f ja jh sq hE' hE'fl q (Nat.le_of_succ_le hm)).hom =
      (stepLevelIso B ℓ g h G E' a f ja jh sq hE' hE'fl q hm).hom ≫
        (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).map ((lowerShriekHomology ℤ_[ℓ] a ja q).map
          ((LAdicSheaf.padicTower B X ℓ G).map (homOfLE (Nat.le_succ m)).op)) ▷
            (LAdicSheaf.padicTower B Y ℓ E').obj (op M) := by
  have h1 := congrArg (lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh q).map
    (tensorLevelMap_naturality B ℓ g h G E' hm)
  rw [Functor.map_comp, Functor.map_comp] at h1
  have h2 := padicProjectionIsoApp_hom_naturality ℓ (B.inclusion.map h) jh M
    (restrictScalarsEtaleLevelIso E' M) (isLocallyFreeEtaleModule_etaleLevel hE' hE'fl M) q
    (killedByPow_inverseImage_padicTower B ℓ g G hm)
    (killedByPow_inverseImage_padicTower B ℓ g G (Nat.le_of_succ_le hm))
    ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (B.inclusion.map g)).map
      ((LAdicSheaf.padicTower B X ℓ G).map (homOfLE (Nat.le_succ m)).op))
  have h3 := congrArg (fun φ => φ ▷ (LAdicSheaf.padicTower B Y ℓ E').obj (op M))
    ((stepBaseChangeIso B ℓ g h a f ja jh sq M q).hom.naturality
      (ObjectProperty.homMk ((LAdicSheaf.padicTower B X ℓ G).map (homOfLE (Nat.le_succ m)).op) :
        (⟨_, killedByPow_padicTower B ℓ G hm⟩ : (Bridge.killedByPow ℓ X.1 M).FullSubcategory) ⟶
          ⟨_, killedByPow_padicTower B ℓ G (Nat.le_of_succ_le hm)⟩))
  simp only [comp_whiskerRight] at h3
  unfold stepLevelIso
  apply comp_symm_trans_trans_hom
  · exact h1
  · exact h2
  · exact h3

variable (𝓛 : ℕᵒᵖ ⥤ EtaleModules.{u, 0} ℤ_[ℓ] (Spec (.of k))) (h𝓛 : IsStrict 𝓛 ℓ)

/-- **(f) `𝓔_m ⊗ f⁻¹𝓛_M ≅ 𝓔_M ⊗ f⁻¹𝓛_m` for `m ≤ M`** and a strict tower `𝓛` on `Spec k`: both are
the quotient of `𝓔_M ⊗ f⁻¹𝓛_M` by `ℓ^(m+1)`. -/
def stepSwapIso {m M : ℕ} (hm : m ≤ M) :
    (LAdicSheaf.padicTower B Y ℓ E').obj (op m) ⊗
        (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj (𝓛.obj (op M)) ≅
      (LAdicSheaf.padicTower B Y ℓ E').obj (op M) ⊗
        (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj (𝓛.obj (op m)) :=
  have := additive_tensorRight_etaleModules ℤ_[ℓ] (S := Y.1)
  have := additive_tensorLeft_etaleModules ℤ_[ℓ] (S := Y.1)
  have := preservesFiniteColimits_tensorRight_etaleModules ℤ_[ℓ] (S := Y.1)
  have := preservesFiniteColimits_tensorLeft_etaleModules ℤ_[ℓ] (S := Y.1)
  towerSwapIso (LAdicSheaf.padicTower_isStrict B Y ℓ E') (isStrict_comp_inverseImage ℤ_[ℓ] f h𝓛) hm

/-- **The isomorphisms `𝓔_m ⊗ f⁻¹𝓛_M ≅ 𝓔_M ⊗ f⁻¹𝓛_m` are compatible with the transitions in
`m`.** -/
theorem stepSwapIso_hom_naturality {m M : ℕ} (hm : m + 1 ≤ M) :
    (LAdicSheaf.padicTower B Y ℓ E').map (homOfLE (Nat.le_succ m)).op ▷
          (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj (𝓛.obj (op M)) ≫
        (stepSwapIso B ℓ E' f 𝓛 h𝓛 (Nat.le_of_succ_le hm)).hom =
      (stepSwapIso B ℓ E' f 𝓛 h𝓛 hm).hom ≫ (LAdicSheaf.padicTower B Y ℓ E').obj (op M) ◁
        (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).map (𝓛.map (homOfLE (Nat.le_succ m)).op) := by
  have := additive_tensorRight_etaleModules ℤ_[ℓ] (S := Y.1)
  have := additive_tensorLeft_etaleModules ℤ_[ℓ] (S := Y.1)
  have := preservesFiniteColimits_tensorRight_etaleModules ℤ_[ℓ] (S := Y.1)
  have := preservesFiniteColimits_tensorLeft_etaleModules ℤ_[ℓ] (S := Y.1)
  exact towerSwapIso_hom_naturality (LAdicSheaf.padicTower_isStrict B Y ℓ E')
    (isStrict_comp_inverseImage ℤ_[ℓ] f h𝓛) hm

variable (d : ℕ) (ι : 𝓛 ⟶ LAdicSheaf.padicTower B X ℓ G ⋙ lowerShriekHomology ℤ_[ℓ] a ja d)

attribute [local instance] Sheaf.braidedCategory in
/-- **(g) The map `μ_m : 𝓔_m ⊗ f⁻¹𝓛_M ⟶ R^d h_!(𝓣_m)`**, `m ≤ M`, of a strict tower `𝓛` on `Spec k`
with a morphism `ι : 𝓛 ⟶ 𝓐` to the tower `𝓐_m = R^d a_!(𝓖_m)`: the composite
`𝓔_m ⊗ f⁻¹𝓛_M ≅ 𝓔_M ⊗ f⁻¹𝓛_m ≅ f⁻¹𝓛_m ⊗ 𝓔_M ⟶ f⁻¹𝓐_m ⊗ 𝓔_M ≅ R^d h_!(𝓣_m)`. -/
def stepSheafMap (sq : IsPullback (B.inclusion.map g) (B.inclusion.map h) a f)
    (hE' : E'.IsLisse) (hE'fl : IsFlatLAdic E') {m M : ℕ} (hm : m ≤ M) :
    (LAdicSheaf.padicTower B Y ℓ E').obj (op m) ⊗
        (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj (𝓛.obj (op M)) ⟶
      (lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh d).obj
        ((tensorSheafTower (LAdicSheaf.inverseImage g G) (LAdicSheaf.inverseImage h E')).obj
          (op m)) :=
  (stepSwapIso B ℓ E' f 𝓛 h𝓛 hm).hom ≫ (β_ _ _).hom ≫
    (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).map (ι.app (op m)) ▷
      (LAdicSheaf.padicTower B Y ℓ E').obj (op M) ≫
    (stepLevelIso B ℓ g h G E' a f ja jh sq hE' hE'fl d hm).inv

attribute [local instance] Sheaf.braidedCategory in
/-- **The maps `μ_m` are compatible with the transitions in `m`.** -/
theorem stepSheafMap_naturality (sq : IsPullback (B.inclusion.map g) (B.inclusion.map h) a f)
    (hE' : E'.IsLisse) (hE'fl : IsFlatLAdic E') {m M : ℕ} (hm : m + 1 ≤ M) :
    (LAdicSheaf.padicTower B Y ℓ E').map (homOfLE (Nat.le_succ m)).op ▷
          (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj (𝓛.obj (op M)) ≫
        stepSheafMap B ℓ g h G E' a f ja jh 𝓛 h𝓛 d ι sq hE' hE'fl (Nat.le_of_succ_le hm) =
      stepSheafMap B ℓ g h G E' a f ja jh 𝓛 h𝓛 d ι sq hE' hE'fl hm ≫
        (lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh d).map
          ((tensorSheafTower (LAdicSheaf.inverseImage g G) (LAdicSheaf.inverseImage h E')).map
            (homOfLE (Nat.le_succ m)).op) := by
  have h₁ := stepSwapIso_hom_naturality B ℓ E' f 𝓛 h𝓛 hm
  have h₂ := BraidedCategory.braiding_naturality_right
    ((LAdicSheaf.padicTower B Y ℓ E').obj (op M))
    ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).map (𝓛.map (homOfLE (Nat.le_succ m)).op))
  have h₃ := congrArg (fun φ => (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).map φ ▷
    (LAdicSheaf.padicTower B Y ℓ E').obj (op M)) (ι.naturality (homOfLE (Nat.le_succ m)).op)
  simp only [Functor.map_comp, comp_whiskerRight] at h₃
  have h₄ := stepLevelIso_hom_naturality B ℓ g h G E' a f ja jh sq hE' hE'fl d hm
  exact comp_comp_comp_inv_eq h₁ h₂ h₃ h₄

attribute [local instance] Sheaf.braidedCategory in
/-- **The maps `μ_m` are monomorphisms** when the components of `ι : 𝓛 ⟶ 𝓐` are: the inverse image
`f⁻¹` is exact, and `- ⊗ 𝓔_M` is exact on the sheaves killed by `ℓ^(M+1)`, the sheaf `𝓔_M` having
an étale-locally free `ℤ/ℓ^(M+1)`-form. -/
theorem mono_stepSheafMap (sq : IsPullback (B.inclusion.map g) (B.inclusion.map h) a f)
    (hE' : E'.IsLisse) (hE'fl : IsFlatLAdic E') [∀ n, Mono (ι.app n)] {m M : ℕ} (hm : m ≤ M) :
    Mono (stepSheafMap B ℓ g h G E' a f ja jh 𝓛 h𝓛 d ι sq hE' hE'fl hm) := by
  have := etaleModuleInverseImage_preservesFiniteLimits.{u, 0} ℤ_[ℓ] f
  have h1 : Mono ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).map (ι.app (op m))) := inferInstance
  have h2 : Mono ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).map (ι.app (op m)) ▷
      (LAdicSheaf.padicTower B Y ℓ E').obj (op M)) :=
    mono_whiskerRight_of_locallyFreeForm (restrictScalarsEtaleLevelIso E' M)
      (isLocallyFreeEtaleModule_etaleLevel hE' hE'fl M)
      (Bridge.killedByPow_obj_of_additive _ (killedByPow_of_le ℓ hm (h𝓛.annihilated m)))
      (Bridge.killedByPow_obj_of_additive _ (Bridge.killedByPow_obj_of_additive
        (lowerShriekHomology ℤ_[ℓ] a ja d) (killedByPow_padicTower B ℓ G hm))) _
  unfold stepSheafMap
  infer_instance

/-- **The cokernel of `μ_m` is locally constant of finite type** on `Y`, when the levels of `𝓛`
and of `𝓐` are locally constant of finite type on `Spec k`: so are `𝓔_m ⊗ f⁻¹𝓛_M` and
`R^d h_!(𝓣_m) ≅ f⁻¹𝓐_m ⊗ 𝓔_M`, the sheaf `E'` being lisse. -/
theorem isFiniteTypeLocallyConstant_cokernel_stepSheafMap
    (sq : IsPullback (B.inclusion.map g) (B.inclusion.map h) a f)
    (hE' : E'.IsLisse) (hE'fl : IsFlatLAdic E')
    (h𝓛lc : ∀ n, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} ℤ_[ℓ]
      (Spec (.of k)).smallEtaleTopology (𝓛.obj (op n)))
    (h𝓐lc : ∀ n, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} ℤ_[ℓ]
      (Spec (.of k)).smallEtaleTopology ((lowerShriekHomology ℤ_[ℓ] a ja d).obj
        ((LAdicSheaf.padicTower B X ℓ G).obj (op n)))) {m M : ℕ} (hm : m ≤ M) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} ℤ_[ℓ] Y.1.smallEtaleTopology
      (cokernel (stepSheafMap B ℓ g h G E' a f ja jh 𝓛 h𝓛 d ι sq hE' hE'fl hm)) := by
  refine isFiniteTypeLocallyConstant_cokernel ℓ _ ?_ ?_
  · exact isFiniteTypeLocallyConstant_tensorObj ℤ_[ℓ]
      (isFiniteTypeLocallyConstant_padicTower_of_isLisse E' hE' m)
      (isFiniteTypeLocallyConstant_inverseImage ℤ_[ℓ] f (h𝓛lc M))
  · exact Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_congr _ ℤ_[ℓ]
      (stepLevelIso B ℓ g h G E' a f ja jh sq hE' hE'fl d hm).symm
      (isFiniteTypeLocallyConstant_tensorObj ℤ_[ℓ]
        (isFiniteTypeLocallyConstant_inverseImage ℤ_[ℓ] f (h𝓐lc m))
        (isFiniteTypeLocallyConstant_padicTower_of_isLisse E' hE' M))

end Levels

/-! ### The two theorems of the Künneth step on the curve -/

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
  (jh : CompactificationOf (Over.mk (B.inclusion.map h)))

/-- **Vanishing of `R^n h_!` below degree `d`**: for the levels `𝓣_m = g⁻¹𝓖_m ⊗ h⁻¹𝓔_m` of the
tensor product on `U = X ×_k Y`, `R^n h_!(𝓣_m) = 0` for `n < d`, if `H^i_c(X_k̄; 𝓖_m) = 0` for
`i < d` (projection formula and base change). -/
theorem isZero_lowerShriekHomology_tensorSheafTower_of_lt
    (sq : IsPullback (B.inclusion.map g) (B.inclusion.map h) a f) (hℓ : ℓ ≠ p)
    (hG : G.IsLisse) (hGfl : IsFlatLAdic G) (hE' : E'.IsLisse) (hE'fl : IsFlatLAdic E')
    (hV : ∀ (m : ℕ) (i : ℤ), i < d → IsZero
      ((compactSupportSheafCohomology ℤ_[ℓ] a ja kbar i).obj
        ((LAdicSheaf.padicTower B X ℓ G).obj (op m)))) (m : ℕ) (n : ℤ) (hn : n < d) :
    IsZero ((lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh n).obj
      ((tensorSheafTower (LAdicSheaf.inverseImage g G) (LAdicSheaf.inverseImage h E')).obj
        (op m))) := by
  have hA : IsZero ((lowerShriekHomology ℤ_[ℓ] a ja n).obj
      ((LAdicSheaf.padicTower B X ℓ G).obj (op m))) := by
    have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
    exact isZero_lowerShriekHomology_of_isZero_compactSupportSheafCohomology B ℓ a ja ja kbar _
      ⟨m + 1, LAdicSheaf.padicTower_annihilated B X ℓ G m⟩ n (hV m n hn)
  have := additive_tensorRight_etaleModules ℤ_[ℓ] ((LAdicSheaf.padicTower B Y ℓ E').obj (op m))
  exact IsZero.of_iso ((tensorRight _).map_isZero
      ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).map_isZero hA))
    (stepLevelIso B ℓ g h G E' a f ja jh sq hE' hE'fl n (le_refl m))

end ZhangWeilII
