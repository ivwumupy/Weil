module

public import ZhangWeilII.Kunneth.Point
public import ZhangWeilII.Kunneth.Flat
public import ZhangWeilII.Kunneth.Bridge
public import ZhangWeilII.Kunneth.TowerAlgebra
public import ZhangWeilII.Kunneth.Geometry
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriekLisse
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriekCondition
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LerayFrobeniusComparisonDischarge
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RelativeAffineLineTopLisse
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportCompactificationIndependence

/-! # The integral lattice in the first nonvanishing higher direct image -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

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

/-! ### The towers `m ↦ R^q a_! 𝓖_m` -/

/-- **The tower `m ↦ R^q a_!(𝓖_m)`** of sheaves of `ℤ_ℓ`-modules on `Spec k`, for the levels
`𝓖_m` of an ℓ-adic sheaf `G` on `X` and `a : X ⟶ Spec k`. For `q = d` this is the tower `𝓐`. -/
abbrev lowerShriekLevelTower (q : ℤ) : ℕᵒᵖ ⥤ EtaleModules.{u, 0} ℤ_[ℓ] (Spec (.of k)) :=
  LAdicSheaf.padicTower B X ℓ G ⋙ lowerShriekHomology ℤ_[ℓ] a ja q

/-- **The sheaves `R^q a_!(𝓖_m)` are constructible** sheaves of `ℤ_ℓ`-modules on `Spec k`
(Stacks 0GL0). -/
theorem isConstructible_lowerShriekLevelTower (q : ℤ) (m : ℕ) :
    IsBigSiteConstructibleEtaleModule.{u, 0} B (specBase B k) ℤ_[ℓ]
      ((lowerShriekLevelTower B X ℓ a ja G q).obj (op m)) :=
  lowerShriekConstructibilityInput B (Y := specBase B k) a ja ℤ_[ℓ] _
    (LAdicSheaf.isConstructibleEtaleModule_padicTower G m)
    (LAdicSheaf.isTorsionEtaleModule_padicTower G m) q

/-- **The sheaves `R^q a_!(𝓖_m)` are Noetherian objects** of the category of sheaves of
`ℤ_ℓ`-modules on `Spec k`. -/
theorem isNoetherianObject_lowerShriekLevelTower (q : ℤ) (m : ℕ) :
    IsNoetherianObject ((lowerShriekLevelTower B X ℓ a ja G q).obj (op m)) :=
  isNoetherianObject_of_isConstructibleEtaleModule B (specBase B k) ℓ _
    (isConstructible_lowerShriekLevelTower B X ℓ a ja G q m)

/-! ### The lattice -/

variable (hG : IsFlatLAdic G) (d : ℕ)

/-- The exact sequences of `R^d a_!` and `R^{d+1} a_!` on the levels of the flat ℓ-adic sheaf
`G`: the library's `LAdicSheaf.lowerShriekLESData`, for the towers `𝓐 = R^d a_! 𝓖` and
`R^{d+1} a_! 𝓖` on `Spec k`. -/
abbrev latticeLES :
    LESData (lowerShriekLevelTower B X ℓ a ja G d) (lowerShriekLevelTower B X ℓ a ja G (d + 1)) ℓ :=
  LAdicSheaf.lowerShriekLESData B X ℓ a ja G hG d

/-- **The lattice `𝓛`**: the tower of stable images `𝓛_m = Im(𝓐_{m+β+1} → 𝓐_m)` of the tower
`𝓐_m = R^d a_!(𝓖_m)` of sheaves of `ℤ_ℓ`-modules on `Spec k`. -/
def lattice : ℕᵒᵖ ⥤ EtaleModules.{u, 0} ℤ_[ℓ] (Spec (.of k)) :=
  haveI := isNoetherianObject_lowerShriekLevelTower B X ℓ a ja G (d + 1) 0
  (latticeLES B X ℓ a ja G hG d).stableImageTower

/-- **The inclusion `ι : 𝓛 ⟶ 𝓐`** of the lattice, a morphism of towers. -/
def latticeι : lattice B X ℓ a ja G hG d ⟶ lowerShriekLevelTower B X ℓ a ja G d :=
  haveI := isNoetherianObject_lowerShriekLevelTower B X ℓ a ja G (d + 1) 0
  (latticeLES B X ℓ a ja G hG d).stableImageι

/-- Each component `𝓛_m ⟶ 𝓐_m` of the inclusion of the lattice is a monomorphism. -/
instance mono_latticeι_app (m : ℕᵒᵖ) : Mono ((latticeι B X ℓ a ja G hG d).app m) :=
  haveI := isNoetherianObject_lowerShriekLevelTower B X ℓ a ja G (d + 1) 0
  inferInstanceAs (Mono ((latticeLES B X ℓ a ja G hG d).stableImageι.app (op m.unop)))

omit [Fintype k] [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a] in
/-- The sheaf `R^q a_!(𝓖_m)` is killed by `ℓ^(m+1)`. -/
theorem lowerShriekLevelTower_annihilated (q : ℤ) (m : ℕ) :
    ℓ ^ (m + 1) • 𝟙 ((lowerShriekLevelTower B X ℓ a ja G q).obj (op m)) = 0 :=
  towerObj_comp_annihilated _ _ (LAdicSheaf.padicTower_annihilated B X ℓ G) m

/-- **The lattice is a strict ℓ-adic tower**: `𝓛_m` is killed by `ℓ^(m+1)` and the transition
`𝓛_{m+1} ⟶ 𝓛_m` is an epimorphism with kernel `ℓ^(m+1) 𝓛_{m+1}`. -/
theorem lattice_isStrict : IsStrict (lattice B X ℓ a ja G hG d) ℓ :=
  haveI := isNoetherianObject_lowerShriekLevelTower B X ℓ a ja G (d + 1) 0
  IsStrict.of_isCokernel
    ((latticeLES B X ℓ a ja G hG d).stableImage_annihilated
      (lowerShriekLevelTower_annihilated B X ℓ a ja G d))
    ((latticeLES B X ℓ a ja G hG d).stableImageTransition_isCokernel
      (lowerShriekLevelTower_annihilated B X ℓ a ja G d))

/-- The sheaf `𝓛_m` is killed by `ℓ^(m+1)`. -/
theorem lattice_annihilated (m : ℕ) :
    ℓ ^ (m + 1) • 𝟙 ((lattice B X ℓ a ja G hG d).obj (op m)) = 0 :=
  (lattice_isStrict B X ℓ a ja G hG d).annihilated m

/-- The sheaf `𝓛_m` is killed by `ℓ^(m+1)`, in the form of `ZhangWeilII.Bridge.killedByPow`. -/
theorem killedByPow_lattice (m : ℕ) :
    Bridge.killedByPow ℓ (Spec (.of k)) m ((lattice B X ℓ a ja G hG d).obj (op m)) :=
  lattice_annihilated B X ℓ a ja G hG d m

/-- Every transition `𝓛_M ⟶ 𝓛_m`, `m ≤ M`, of the lattice is an epimorphism. -/
theorem epi_lattice_map {m M : ℕ} (h : m ≤ M) :
    Epi ((lattice B X ℓ a ja G hG d).map (homOfLE h).op) :=
  (lattice_isStrict B X ℓ a ja G hG d).towerMap_epi h

/-! ### Local constancy on `Spec k` -/

omit [Fintype k] in
/-- **A constructible sheaf on `Spec k` is locally constant of finite type**: it is so on an open
neighbourhood of the generic point, which is the whole spectrum. (The library's
`isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule_specField` is for finite rings of
coefficients; here the ring is Noetherian and constructibility is the one of the big étale
site.) -/
theorem isFiniteTypeLocallyConstant_of_isConstructible_specBase [Countable k] (Λ : Type)
    [CommRing Λ] [IsNoetherianRing Λ] {F : EtaleModules.{u, 0} Λ (Spec (.of k))}
    (hc : IsBigSiteConstructibleEtaleModule B (specBase B k) Λ F) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ (Spec (.of k)).smallEtaleTopology F := by
  have : IsReduced (specBase B k).obj := inferInstanceAs (IsReduced (Spec (.of k)))
  obtain ⟨η, hη⟩ : (genericPoints (Spec (.of k))).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun he => Set.empty_ne_univ <| by
      simpa only [he, closure_empty] using genericPoints.closure (α := Spec (.of k))
  obtain ⟨O, o, ho, ⟨z, -⟩, hFO⟩ :=
    exists_isOpenImmersion_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule B
      (specBase B k) _ hc hη
  let o' : O.obj ⟶ Spec (.of k) := B.inclusion.map o
  have : IsOpenImmersion o' := ho
  have : Surjective o' := ⟨fun x => ⟨z, Subsingleton.elim _ _⟩⟩
  have : IsIso o' := (isIso_iff_isOpenImmersion_and_surjective o').2 ⟨inferInstance, inferInstance⟩
  refine Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_congr _ Λ ?_
    (isLocallyConstantWith_inverseImage Λ (ModuleCat.isFG Λ) (inv o') hFO)
  exact (etaleModuleInverseImageCompObjIso Λ (inv o') o' F).symm ≪≫
    eqToIso (congrArg (fun m => (etaleModuleInverseImage.{u, 0} Λ m).obj F)
      (IsIso.inv_hom_id o')) ≪≫
    (etaleModuleInverseImageIdIso.{u, 0} Λ (Spec (.of k))).app F

/-- **The sheaves `R^q a_!(𝓖_m)` are locally constant of finite type** on `Spec k`: they are
constructible, and every constructible sheaf on the spectrum of a field is locally constant. -/
theorem isFiniteTypeLocallyConstant_lowerShriekLevelTower (q : ℤ) (m : ℕ) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} ℤ_[ℓ]
      (Spec (.of k)).smallEtaleTopology ((lowerShriekLevelTower B X ℓ a ja G q).obj (op m)) :=
  isFiniteTypeLocallyConstant_of_isConstructible_specBase B ℤ_[ℓ]
    (isConstructible_lowerShriekLevelTower B X ℓ a ja G q m)

/-- **The sheaves `𝓛_m` are locally constant of finite type** on `Spec k`. -/
theorem isFiniteTypeLocallyConstant_lattice (m : ℕ) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} ℤ_[ℓ]
      (Spec (.of k)).smallEtaleTopology ((lattice B X ℓ a ja G hG d).obj (op m)) :=
  haveI := isNoetherianObject_lowerShriekLevelTower B X ℓ a ja G (d + 1) 0
  isFiniteTypeLocallyConstant_stableImageTower (latticeLES B X ℓ a ja G hG d)
    (fun n => isFiniteTypeLocallyConstant_lowerShriekLevelTower B X ℓ a ja G d n) m

/-! ### Stalks at geometric points -/

section Stalk

/-- **The stalk of a restriction of scalars is the restriction of scalars of the stalk**, at a
geometric point of a scheme. -/
def sheafFiberRestrictScalarsIso {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (ρ : Λ →+* Λ')
    {Y : Scheme.{u}} (s : GeometricPoint Y) (N : EtaleModules.{u, 0} Λ' Y) :
    ((Scheme.pointSmallEtale s.hom).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj
        ((etaleModuleRestrictScalars ρ Y).obj N) ≅
      (ModuleCat.restrictScalars ρ).obj
        (((Scheme.pointSmallEtale s.hom).sheafFiber (A := ModuleCat.{u + 1} Λ')).obj N) :=
  ((Scheme.pointSmallEtale s.hom).sheafFiberCompIso (ModuleCat.restrictScalars.{u + 1} ρ)).app N

/-- The stalk functor at a geometric point of a scheme is left exact on sheaves of modules. -/
theorem preservesFiniteLimits_sheafFiber_pointSmallEtale (Λ : Type) [CommRing Λ] {Y : Scheme.{u}}
    (s : GeometricPoint Y) :
    PreservesFiniteLimits ((Scheme.pointSmallEtale s.hom).sheafFiber
      (A := ModuleCat.{u + 1} Λ)) := by
  have : AB5OfSize.{u, u} (ModuleCat.{u + 1} Λ) :=
    AB5OfSize_shrink.{u, u, u + 1, u + 1, u + 1, u + 2} (ModuleCat.{u + 1} Λ)
  infer_instance

/-- **The stalks of a locally constant sheaf of finite type are finitely generated.** (The
library's `Stacks.SheafDuality.finite_sheafFiber_of_isFiniteTypeLocallyConstant` is for points
and coefficients in the same universe.) -/
theorem finite_sheafFiber_pointSmallEtale (Λ : Type) [CommRing Λ] {Y : Scheme.{u}}
    {N : EtaleModules.{u, 0} Λ Y}
    (hN : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ Y.smallEtaleTopology N)
    (s : GeometricPoint Y) :
    Module.Finite Λ (((Scheme.pointSmallEtale s.hom).sheafFiber
      (A := ModuleCat.{u + 1} Λ)).obj N) := by
  have : ∀ V' : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over V')
      (ModuleCat.{u + 1} Λ) := fun V' =>
    have := Stacks.ConstantSheaf.hasSheafify_moduleCat.{u + 1, u, 0, u + 1}
      (Y.smallEtaleTopology.over V') Λ
    inferInstance
  have : ∀ V' : Y.Etale, (Y.smallEtaleTopology.over V').WEqualsLocallyBijective
      (ModuleCat.{u + 1} Λ) := fun _ =>
    Stacks.ConstantSheaf.wEqualsLocallyBijective_moduleCat.{u, u + 1, u + 1, 0} _ Λ
  have : PreservesFilteredColimitsOfSize.{u + 1, u + 1} (forget (ModuleCat.{u + 1} Λ)) :=
    comp_preservesFilteredColimits (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})
      (forget AddCommGrpCat.{u + 1})
  obtain ⟨@⟨W, x⟩⟩ : Nonempty (Scheme.pointSmallEtale s.hom).fiber.Elements :=
    IsCofiltered.nonempty
  obtain ⟨I, V, f, hcov, htriv⟩ := hN W
  obtain ⟨Y₀, g, ⟨Z, p, q, ⟨i⟩, rfl⟩, y₀, -⟩ :=
    (Scheme.pointSmallEtale s.hom).jointly_surjective _ hcov x
  obtain ⟨E, hE, ⟨e⟩⟩ := htriv i
  have : Module.Finite Λ E := hE
  exact Module.Finite.equiv (Stacks.ConstantSheaf.sheafFiberIsoOfConstantOver
    (Scheme.pointSmallEtale s.hom) ((Scheme.pointSmallEtale s.hom).fiber.map p y₀) N E
    e).toLinearEquiv.symm

end Stalk

/-! ### Exact functors on strict towers -/

section ExactFunctor

universe w

variable {C : Type*} [Category* C] [Abelian C] {R : Type*} [Ring R] (Φ : C ⥤ ModuleCat.{w} R)
  [Φ.Additive] {P : ℕᵒᵖ ⥤ C} {r : ℕ}

/-- An additive functor to modules carries the multiplication by `n` to the multiplication by
`n`. -/
theorem map_nsmul_id_apply {Y : C} (n : ℕ) (x : Φ.obj Y) : (Φ.map (n • 𝟙 Y)).hom x = n • x := by
  rw [Φ.map_nsmul, Φ.map_id]
  rfl

/-- The image of the level `m` of a strict tower under an additive functor to modules is killed
by `r^(m+1)`. -/
theorem nsmul_eq_zero_of_isStrict (hP : IsStrict P r) (m : ℕ) (x : Φ.obj (P.obj (op m))) :
    r ^ (m + 1) • x = 0 := by
  rw [← map_nsmul_id_apply Φ, hP.annihilated m, Φ.map_zero]
  rfl

variable [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]

omit [Abelian C] [Φ.Additive] [PreservesFiniteLimits Φ] in
/-- A right exact functor to modules carries epimorphisms to surjective maps. -/
theorem surjective_map_of_epi {Y Z : C} (f : Y ⟶ Z) [Epi f] : Function.Surjective (Φ.map f) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

omit [Abelian C] [Φ.Additive] [PreservesFiniteColimits Φ] in
/-- A left exact functor to modules carries monomorphisms to injective maps. -/
theorem injective_map_of_mono {Y Z : C} (f : Y ⟶ Z) [Mono f] : Function.Injective (Φ.map f) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The image under an exact functor to modules of a transition `P_M ⟶ P_m` of a strict tower
has kernel `r^(m+1) Φ(P_M)`. -/
theorem exists_eq_nsmul_of_isStrict (hP : IsStrict P r) {m M : ℕ} (h : m ≤ M)
    (x : Φ.obj (P.obj (op M))) (hx : Φ.map (P.map (homOfLE h).op) x = 0) :
    ∃ y, x = r ^ (m + 1) • y := by
  have w : (r ^ (m + 1) • 𝟙 (P.obj (op M))) ≫ P.map (homOfLE h).op = 0 := by
    rw [Abelian.nsmul_id_comp, hP.annihilated m, comp_zero]
  have hS : (ShortComplex.mk _ _ w).Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    exact fun _ x hx => hP.towerMap_exact h x hx
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hS.map Φ) x hx
  exact ⟨y, hy.symm.trans (map_nsmul_id_apply Φ _ y)⟩

/-- **The stable images of a tower with a monomorphic Verschiebung have free fibres.** Let `L`
be exact sequences `CategoryTheory.LAdicTower.LESData` for towers `T`, `S` with `T_n` killed by
`r^(n+1)` and with monomorphic Verschiebung `T_n ⟶ T_{n+1}`, and let `Φ` be an exact functor to
modules. Then `Φ` of the stable image `H_m` of `T` is free over `ℤ/r^(m+1)`, in the form
`Stacks.ZModPrimePower.IsPowExact`. This is (L2), `isPowExact_of_injective_verschiebung`, for the
towers `Φ(H_m) ⊂ Φ(T_m)`. -/
theorem isPowExact_map_stableImageTower {T S : ℕᵒᵖ ⥤ C} (L : LESData T S r)
    [IsNoetherianObject (towerObj S 0)] (hT : ∀ n, r ^ (n + 1) • 𝟙 (towerObj T n) = 0)
    (hv : ∀ n, Mono (L.vT n)) (m : ℕ) :
    Stacks.ZModPrimePower.IsPowExact r (m + 1) (Φ.obj (L.stableImageTower.obj (op m))) := by
  have hP : IsStrict L.stableImageTower r :=
    IsStrict.of_isCokernel (L.stableImage_annihilated hT) (L.stableImageTransition_isCokernel hT)
  refine isPowExact_of_injective_verschiebung (Ω := L.stableImageTower ⋙ Φ) (A := T ⋙ Φ)
    (fun m => ?_) (fun m x hx => ?_) (Functor.whiskerRight L.stableImageι Φ) (fun m => ?_)
    (fun m => Φ.map (L.vT m)) (fun m => ?_) (fun m => ?_) m
  · have := hP.epi m
    exact surjective_map_of_epi Φ _
  · exact exists_eq_nsmul_of_isStrict Φ hP (Nat.le_succ m) x hx
  · exact injective_map_of_mono Φ _
  · have := hv m
    exact injective_map_of_mono Φ _
  · change Φ.map _ ≫ Φ.map _ = _
    rw [← Φ.map_comp, L.hvT.t_v m, Φ.map_nsmul, Φ.map_id]
    rfl

end ExactFunctor

/-! ### The point comparison -/

section PointComparison

variable (jk : CompactificationOf (Over.mk (𝟙 (Spec (.of k)))))
  (kbar : Type u) [Field kbar] [IsAlgClosed kbar] [Algebra k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

omit [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))] in
/-- The library's point comparison `H⁰_c(Spec k̄; R^r a_! K) ≅ H^r_c(X_k̄; K)`
(`LAdicSheaf.exists_lowerShriekHomology_compactSupportSheafCohomology_iso`) for `a : X ⟶ Spec k`:
natural in the `ℓ`-power torsion sheaf `K` and Frobenius-equivariant, for *some* compactification
of `a ≫ 𝟙`. -/
theorem exists_pointComparison_aux :
    ∃ jU : CompactificationOf (Over.mk (a ≫ 𝟙 (Spec (.of k)))), ∀ r : ℕ,
      ∃ Ψ : (IsLPowerTorsion ℓ X.1).ι ⋙ lowerShriekHomology ℤ_[ℓ] a ja r ⋙
          compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) jk kbar 0 ≅
        (IsLPowerTorsion ℓ X.1).ι ⋙
          compactSupportSheafCohomology ℤ_[ℓ] (a ≫ 𝟙 (Spec (.of k))) jU kbar r,
        Functor.whiskerLeft (IsLPowerTorsion ℓ X.1).ι (Functor.whiskerLeft
            (lowerShriekHomology ℤ_[ℓ] a ja r)
            (compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) jk kbar p q hcard 0)) ≫
            Ψ.hom =
          Ψ.hom ≫ Functor.whiskerLeft (IsLPowerTorsion ℓ X.1).ι
            (compactSupportSheafFrobenius ℤ_[ℓ] (a ≫ 𝟙 (Spec (.of k))) jU kbar p q hcard r) :=
  LAdicSheaf.exists_lowerShriekHomology_compactSupportSheafCohomology_iso B ℓ
    (specBaseHom B k a) ja (𝟙 (Spec (.of k))) jk kbar p q hcard
    (topologicalKrullDim_specBase_le B k)
    (LAdicSheaf.lerayFrobeniusComparison B ℓ (specBaseHom B k a) ja (𝟙 (Spec (.of k))) jk kbar
      p q hcard)

omit [IsAlgClosed kbar] in
/-- **`H^i_c` of the tower of levels does not depend on the compactification**, compatibly with
the Frobenius: two compactifications are dominated by a third one. The structure map `u` is
only propositionally equal to `a`. -/
theorem exists_padicTowerCompactSupportIso {u : X.1 ⟶ Spec (.of k)} (hu : u = a)
    (jU : CompactificationOf (Over.mk u)) (i : ℤ) :
    ∃ e : LAdicSheaf.padicTower B X ℓ G ⋙ compactSupportSheafCohomology ℤ_[ℓ] u jU kbar i ≅
        LAdicSheaf.padicTower B X ℓ G ⋙ compactSupportSheafCohomology ℤ_[ℓ] a ja kbar i,
      Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ G)
          (compactSupportSheafFrobenius ℤ_[ℓ] u jU kbar p q hcard i) ≫ e.hom =
        e.hom ≫ Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ G)
          (compactSupportSheafFrobenius ℤ_[ℓ] a ja kbar p q hcard i) := by
  subst hu
  have h₁ := LAdicSheaf.padicTowerCompactSupportHomIso_hom_frobenius B ℓ u
    (IsCofiltered.minToLeft jU ja) kbar G p q hcard i
  have h₂ := LAdicSheaf.padicTowerCompactSupportHomIso_hom_frobenius B ℓ u
    (IsCofiltered.minToRight jU ja) kbar G p q hcard i
  refine ⟨(LAdicSheaf.padicTowerCompactSupportHomIso B ℓ u (IsCofiltered.minToLeft jU ja) kbar
      G i).symm ≪≫ LAdicSheaf.padicTowerCompactSupportHomIso B ℓ u
      (IsCofiltered.minToRight jU ja) kbar G i, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← h₂, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]

/-- Two commutative squares placed side by side form a commutative rectangle. -/
private theorem comp_eq_comp_of_squares {D : Type*} [Category* D] {A₁ A₂ B₁ B₂ C₁ C₂ : D}
    {f₁ : A₁ ⟶ A₂} {f₂ : B₁ ⟶ B₂} {f₃ : C₁ ⟶ C₂} {g₁ : A₁ ⟶ B₁} {g₂ : A₂ ⟶ B₂}
    {h₁ : B₁ ⟶ C₁} {h₂ : B₂ ⟶ C₂} (s₁ : f₁ ≫ g₂ = g₁ ≫ f₂) (s₂ : f₂ ≫ h₂ = h₁ ≫ f₃) :
    f₁ ≫ g₂ ≫ h₂ = (g₁ ≫ h₁) ≫ f₃ := by
  rw [reassoc_of% s₁, s₂, Category.assoc]

/-- The tower of levels of an ℓ-adic sheaf, as a tower of sheaves killed by a power of `ℓ`. -/
def padicTowerTorsionLift : ℕᵒᵖ ⥤ (IsLPowerTorsion ℓ X.1).FullSubcategory :=
  (IsLPowerTorsion ℓ X.1).lift (LAdicSheaf.padicTower B X ℓ G)
    (fun n => ⟨n.unop + 1, LAdicSheaf.pow_nsmul_id_padicTower_obj B ℓ G n.unop⟩)

/-- **The point comparison for the tower of levels**: the tower
`m ↦ H⁰_c(Spec k̄; R^r a_!(𝓖_m))` is isomorphic to the tower `m ↦ H^r_c(X_k̄; 𝓖_m)`, compatibly
with the geometric Frobenius, for the given compactification `ja` of `X` (used for `R a_!` and for
`H_c`) and every compactification `jk` of `Spec k`. -/
theorem exists_padicTower_pointComparison (r : ℕ) :
    ∃ Θ : lowerShriekLevelTower B X ℓ a ja G r ⋙
          compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) jk kbar 0 ≅
        LAdicSheaf.padicTower B X ℓ G ⋙ compactSupportSheafCohomology ℤ_[ℓ] a ja kbar r,
      Functor.whiskerLeft (lowerShriekLevelTower B X ℓ a ja G r)
          (compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) jk kbar p q hcard 0) ≫ Θ.hom =
        Θ.hom ≫ Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ G)
          (compactSupportSheafFrobenius ℤ_[ℓ] a ja kbar p q hcard r) := by
  obtain ⟨jU, hjU⟩ := exists_pointComparison_aux B X ℓ a ja jk kbar p q hcard
  obtain ⟨Ψ, hΨ⟩ := hjU r
  obtain ⟨e, he⟩ := exists_padicTowerCompactSupportIso B X ℓ a ja G kbar p q hcard
    (Category.comp_id a) jU r
  let L := padicTowerTorsionLift B X ℓ G
  refine ⟨NatIso.ofComponents (fun n => Ψ.app (L.obj n) ≪≫ e.app n)
    (fun {n n'} φ => comp_eq_comp_of_squares (Ψ.hom.naturality (L.map φ))
      (e.hom.naturality φ)), ?_⟩
  refine NatTrans.ext (funext fun n => ?_)
  exact comp_eq_comp_of_squares (congrArg (fun t => t.app (L.obj n)) hΨ)
    (congrArg (fun t => t.app n) he)

end PointComparison

/-! ### (L1) and (L3): the Verschiebung is a monomorphism, the lattice is locally free -/

/-- **The `ℤ/ℓ^(M+1)`-form of `𝓛_M`**: the sheaf of `ℤ/ℓ^(M+1)`-modules on `Spec k` with the same
sections as `𝓛_M` (`ZhangWeilII.Bridge.zmodForm`). -/
def latticeForm (M : ℕ) : EtaleModules.{u, 0} (ZMod (ℓ ^ (M + 1))) (Spec (.of k)) :=
  (Bridge.zmodForm ℓ (Spec (.of k)) M).obj ⟨_, killedByPow_lattice B X ℓ a ja G hG d M⟩

/-- Restricting the scalars of the `ℤ/ℓ^(M+1)`-form of `𝓛_M` to `ℤ_ℓ` gives back `𝓛_M`. -/
def latticeFormIso (M : ℕ) :
    (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) (Spec (.of k))).obj
        (latticeForm B X ℓ a ja G hG d M) ≅ (lattice B X ℓ a ja G hG d).obj (op M) :=
  (Bridge.zmodFormIso ℓ (Spec (.of k)) M).app ⟨_, killedByPow_lattice B X ℓ a ja G hG d M⟩

section Constructible

attribute [local instance] SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

/-- **The sheaves `𝓛_m` are constructible** sheaves of `ℤ_ℓ`-modules on `Spec k`: they are
subsheaves of the constructible sheaves `𝓐_m` (Stacks 09BH). -/
theorem isConstructible_lattice (m : ℕ) :
    IsBigSiteConstructibleEtaleModule.{u, 0} B (specBase B k) ℤ_[ℓ]
      ((lattice B X ℓ a ja G hG d).obj (op m)) := by
  let _ := SmallEtale.hasSheafify_moduleCat.{u, 0, 0} B (specBase B k) ℤ_[ℓ]
  exact isConstructibleModuleSheaf_of_mono' B ℤ_[ℓ] (specBase B k)
    ((etaleModulesToSmallEtale.{u, 0} B (specBase B k) ℤ_[ℓ]).map
      ((latticeι B X ℓ a ja G hG d).app (op m)))
    (isConstructible_lowerShriekLevelTower B X ℓ a ja G d m)

/-- **The `ℤ/ℓ^(M+1)`-form of `𝓛_M` is a constructible** sheaf of `ℤ/ℓ^(M+1)`-modules: restriction
of scalars along `ℤ_ℓ → ℤ/ℓ^(M+1)` reflects constructibility. -/
theorem isConstructible_latticeForm (M : ℕ) :
    IsBigSiteConstructibleEtaleModule.{u, 0} B (specBase B k) (ZMod (ℓ ^ (M + 1)))
      (latticeForm B X ℓ a ja G hG d M) := by
  let _ := SmallEtale.hasSheafify_moduleCat.{u, 0, 0} B (specBase B k) ℤ_[ℓ]
  exact isConstructibleModuleSheaf_of_restrictScalars.{u, u + 1} B (specBase B k) ℤ_[ℓ]
    (ZMod (ℓ ^ (M + 1))) (PadicInt.toZModPow (M + 1)) (ZMod.ringHom_surjective _) _
    (AlgebraicGeometry.isConstructibleModuleSheaf_congr B ℤ_[ℓ] (specBase B k)
      ((etaleModulesToSmallEtale.{u, 0} B (specBase B k) ℤ_[ℓ]).mapIso
        (latticeFormIso B X ℓ a ja G hG d M)).symm
      (isConstructible_lattice B X ℓ a ja G hG d M))

end Constructible

/-- **The `ℤ/ℓ^(M+1)`-form of `𝓛_M` is locally constant of finite type** on `Spec k`. -/
theorem isFiniteTypeLocallyConstant_latticeForm (M : ℕ) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod (ℓ ^ (M + 1)))
      (Spec (.of k)).smallEtaleTopology (latticeForm B X ℓ a ja G hG d M) :=
  isFiniteTypeLocallyConstant_of_isConstructible_specBase B (ZMod (ℓ ^ (M + 1)))
    (isConstructible_latticeForm B X ℓ a ja G hG d M)

variable (kbar : Type u) [Field kbar] [IsAlgClosed kbar] [Algebra k kbar]

/-- Under `(V_d)`, `R^r a_!(𝓖_m) = 0` for natural numbers `r < d`: `H⁰_c(Spec k̄; −)` is
conservative on `Spec k`, and `H⁰_c(Spec k̄; R^r a_!(𝓖_m)) ≅ H^r_c(X_k̄; 𝓖_m) = 0`. -/
theorem isZero_lowerShriekLevelTower_of_nonneg
    (hV : ∀ (m : ℕ) (i : ℤ), i < d → IsZero ((compactSupportSheafCohomology ℤ_[ℓ] a ja kbar i).obj
      ((LAdicSheaf.padicTower B X ℓ G).obj (op m)))) (r : ℕ) (hr : r < d) (m : ℕ) :
    IsZero ((lowerShriekLevelTower B X ℓ a ja G r).obj (op m)) := by
  obtain ⟨p, hp⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  obtain ⟨q, -, hcard⟩ := FiniteField.card k p
  obtain ⟨jk⟩ : Nonempty (CompactificationOf (Over.mk (𝟙 (Spec (.of k))))) :=
    IsCofiltered.nonempty
  obtain ⟨Θ, -⟩ := exists_padicTower_pointComparison B X ℓ a ja G jk kbar p q hcard r
  exact isZero_of_isZero_compactSupportSheafCohomology_zero ℤ_[ℓ] (𝟙 (Spec (.of k))) jk kbar _
    ((hV m r (by exact_mod_cast hr)).of_iso (Θ.app (op m)))

/-- **`R^q f_! K = 0` for `q < 0`**, for a sheaf `K` placed in degree `0`. (Private: another
file of the project has the same statement, in a file which this one does not import.) -/
private theorem isZero_lowerShriekHomology_neg {Λ : Type} [Ring Λ] {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (j : CompactificationOf (Over.mk f)) (K : EtaleModules.{u, 0} Λ Y) (q : ℤ) (hq : q < 0) :
    IsZero ((lowerShriekHomology Λ f j q).obj K) := by
  have h0 : ((DerivedCategory.Plus.Q).obj
      ((singlePlus (EtaleModules.{u, 0} Λ Y)).obj K)).IsGE 0 := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    change (DerivedCategory.Q.obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj K)).IsGE 0
    rw [DerivedCategory.isGE_Q_obj_iff]
    infer_instance
  have := @isGE_derivedLowerShriek_obj _ _ _ _ f j _ 0 h0
  exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 q hq

/-- **Under `(V_d)`, `R^q a_!(𝓖_m) = 0` for `q < d`** (blueprint §3.3). -/
theorem isZero_lowerShriekLevelTower_of_lt
    (hV : ∀ (m : ℕ) (i : ℤ), i < d → IsZero ((compactSupportSheafCohomology ℤ_[ℓ] a ja kbar i).obj
      ((LAdicSheaf.padicTower B X ℓ G).obj (op m)))) (q : ℤ) (hq : q < d) (m : ℕ) :
    IsZero ((lowerShriekLevelTower B X ℓ a ja G q).obj (op m)) := by
  rcases lt_or_ge q 0 with h0 | h0
  · exact isZero_lowerShriekHomology_neg a ja _ q h0
  · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact isZero_lowerShriekLevelTower_of_nonneg B X ℓ a ja G d kbar hV r
      (by exact_mod_cast hq) m

/-- **(L1) Under `(V_d)` the Verschiebung `𝓐_n ⟶ 𝓐_{n+1}` is a monomorphism.** Here `(V_d)` is
the vanishing of `Hⁱ_c(X_k̄, 𝓖_m)` for `i < d` and all `m`. -/
theorem mono_latticeLES_vT
    (hV : ∀ (m : ℕ) (i : ℤ), i < d → IsZero ((compactSupportSheafCohomology ℤ_[ℓ] a ja kbar i).obj
      ((LAdicSheaf.padicTower B X ℓ G).obj (op m)))) (n : ℕ) :
    Mono ((latticeLES B X ℓ a ja G hG d).vT n) := by
  have hZ := isZero_lowerShriekLevelTower_of_lt B X ℓ a ja G d kbar hV (d - 1) (by omega) 0
  have hS := singleHomology_exact₁ (derivedLowerShriek.{u, 0} a ja ℤ_[ℓ])
    (LAdicSheaf.levelSES_shortExact B X ℓ G hG n 0) (d - 1) d (by omega)
  have hm := hS.mono_g (hZ.eq_of_src _ _)
  have e : (LAdicSheaf.levelSES B X ℓ G n 0).f =
      (LAdicSheaf.padicTower_isStrict B X ℓ G).verschiebung n :=
    verschiebungMap_succ _ _ n
  change Mono ((lowerShriekHomology ℤ_[ℓ] a ja d).map
    ((LAdicSheaf.padicTower_isStrict B X ℓ G).verschiebung n))
  rw [← e]
  exact hm

/-- **(L3) Under `(V_d)` the `ℤ/ℓ^(M+1)`-form of `𝓛_M` is étale-locally free of finite rank.** -/
theorem isLocallyFreeEtaleModule_latticeForm
    (hV : ∀ (m : ℕ) (i : ℤ), i < d → IsZero ((compactSupportSheafCohomology ℤ_[ℓ] a ja kbar i).obj
      ((LAdicSheaf.padicTower B X ℓ G).obj (op m)))) (M : ℕ) :
    IsLocallyFreeEtaleModule (ZMod (ℓ ^ (M + 1))) (latticeForm B X ℓ a ja G hG d M) := by
  have hN := isFiniteTypeLocallyConstant_latticeForm B X ℓ a ja G hG d M
  refine isLocallyFreeEtaleModule_of_forall_sheafFiber _ _ hN fun s => ?_
  have hfin := finite_sheafFiber_pointSmallEtale _ hN s
  have : Finite (((Scheme.pointSmallEtale s.hom).sheafFiber
      (A := ModuleCat.{u + 1} (ZMod (ℓ ^ (M + 1))))).obj (latticeForm B X ℓ a ja G hG d M)) :=
    Module.finite_of_finite (ZMod (ℓ ^ (M + 1)))
  refine ⟨free_of_isPowExact ?_, hfin⟩
  have := preservesFiniteLimits_sheafFiber_pointSmallEtale ℤ_[ℓ] s
  have := isNoetherianObject_lowerShriekLevelTower B X ℓ a ja G (d + 1) 0
  have h1 := isPowExact_map_stableImageTower
    ((Scheme.pointSmallEtale s.hom).sheafFiber (A := ModuleCat.{u + 1} ℤ_[ℓ]))
    (latticeLES B X ℓ a ja G hG d) (lowerShriekLevelTower_annihilated B X ℓ a ja G d)
    (fun n => mono_latticeLES_vT B X ℓ a ja G hG d kbar hV n) M
  let e := ((Scheme.pointSmallEtale s.hom).sheafFiber (A := ModuleCat.{u + 1} ℤ_[ℓ])).mapIso
      (latticeFormIso B X ℓ a ja G hG d M).symm ≪≫
    sheafFiberRestrictScalarsIso (PadicInt.toZModPow (p := ℓ) (M + 1)) s
      (latticeForm B X ℓ a ja G hG d M)
  exact h1.of_addEquiv e.toLinearEquiv.toAddEquiv

end ZhangWeilII
