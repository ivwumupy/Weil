module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPartStalkCompactSupport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LerayPointComparison
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LerayFrobeniusComparisonDischarge
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSheafCompactificationIsoNaturality
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtalePointUniverse
public import StacksFrontier.CategoryTheory.Sites.Point.UniverseChangeFiber
public import ZhangWeilII.Kunneth.StalkTensor
public import ZhangWeilII.Kunneth.Geometry

/-! # Stalks, compactly supported cohomology and Frobenius on a geometric point -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-! ### A scheme with one point: the stalk at a geometric point is conservative -/

section Conservative

variable {Λ : Type} [Ring Λ] {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X)

/-- **A morphism of sheaves of modules is an isomorphism as soon as it is one on the stalk at a
geometric point `s` through which every point of the scheme factors** (for instance, any
geometric point of the spectrum of a field). -/
theorem isIso_of_isIso_sheafFiber_map (hs : Set.range s = Set.univ)
    {F G : EtaleModules.{u, 0} Λ X} (φ : F ⟶ G)
    (h : IsIso ((Scheme.pointSmallEtale s).sheafFiber (A := ModuleCat.{u + 1} Λ) |>.map φ)) :
    IsIso φ := by
  let _ : PreservesColimits (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{u + 1, 0, u + 1, u + 1} Λ
  let _ : PreservesFilteredColimits (forget (ModuleCat.{u + 1} Λ)) :=
    comp_preservesFilteredColimits (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat)
      (forget AddCommGrpCat)
  have _ : HasColimitsOfSize.{u, u} (ModuleCat.{u + 1} Λ) :=
    hasColimitsOfSizeShrink.{u, u, u + 1, u + 1} _
  have hP := Scheme.isConservative_pointSmallEtale_ulift.{0, u} (fun _ : Unit => s)
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨(), hs ▸ Set.mem_univ x⟩)
  have happ : ∀ q : (ObjectProperty.ofObj (fun _ : Unit =>
      (Scheme.pointSmallEtale s).ulift.{u + 1})).FullSubcategory,
      IsIso (q.obj.sheafFiber.map φ) := by
    rintro ⟨_, ⟨x⟩⟩
    exact (NatIso.isIso_map_iff (GrothendieckTopology.Point.sheafFiberUliftNatIso _ _) φ).2 h
  exact (hP.jointlyReflectIsomorphisms (ModuleCat.{u + 1} Λ)).isIso φ

/-- **A sheaf of modules is zero as soon as its stalk at a geometric point `s` through which
every point of the scheme factors is zero.** -/
theorem isZero_of_isZero_sheafFiber_obj (hs : Set.range s = Set.univ)
    (F : EtaleModules.{u, 0} Λ X)
    (h : IsZero ((Scheme.pointSmallEtale s).sheafFiber (A := ModuleCat.{u + 1} Λ) |>.obj F)) :
    IsZero F := by
  have hiso : IsIso (0 : F ⟶ F) :=
    isIso_of_isIso_sheafFiber_map s hs 0 (by
      rw [Functor.map_zero, h.eq_of_src 0 (𝟙 _)]
      infer_instance)
  rw [IsZero.iff_id_eq_zero]
  simpa using (IsIso.inv_hom_id (0 : F ⟶ F)).symm

end Conservative

/-! ### The geometric point of `Spec k` -/

section Point

variable (Λ : Type) [CommRing Λ] {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) [IsIso f] (j : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [IsAlgClosed kbar] [Algebra k kbar]

omit [Fintype k] in
/-- The structure morphism of a scheme isomorphic to `Spec k` is étale. -/
theorem etale_over_mk_hom_of_isIso : Etale (Over.mk f).hom :=
  inferInstanceAs (Etale f)

omit [Fintype k] in
/-- The structure morphism of a scheme isomorphic to `Spec k` is finite. -/
theorem isFinite_over_mk_hom_of_isIso : IsFinite (Over.mk f).hom :=
  inferInstanceAs (IsFinite f)

attribute [local instance] etale_over_mk_hom_of_isIso isFinite_over_mk_hom_of_isIso

/-- The `k̄`-point of `X_k̄` over the rational point of `X ≅ Spec k`. -/
abbrev pointSection :
    EtaleSections (pullback.snd (Over.mk f).hom (specAlgebraMap k kbar)) :=
  ⟨rationalPointBaseChangeLift (Over.mk f) kbar (inv f) (IsIso.inv_hom_id f),
    rationalPointBaseChangeLift_snd _ _ _ _⟩

omit [Fintype k] [IsAlgClosed kbar] in
/-- `X_k̄` has only one `k̄`-point when `X ≅ Spec k`. -/
theorem subsingleton_etaleSections :
    Subsingleton (EtaleSections (pullback.snd (Over.mk f).hom (specAlgebraMap k kbar))) := by
  refine ⟨fun y₁ y₂ => Subtype.ext ?_⟩
  have : IsIso (pullback.snd (Over.mk f).hom (specAlgebraMap k kbar)) :=
    inferInstanceAs (IsIso (pullback.snd f (specAlgebraMap k kbar)))
  rw [← cancel_mono (pullback.snd (Over.mk f).hom (specAlgebraMap k kbar)), y₁.2, y₂.2]

/-- **The sections of `C|_{X_k̄}` over `X_k̄` are its sections over the `k̄`-point**, for
`X ≅ Spec k`: the block decomposition of the library has only one block. -/
def pointBlockIso :
    restrictionSections Λ (Over.mk f) kbar (baseChangeTop (Over.mk f) kbar) ≅
      restrictionSections Λ (Over.mk f) kbar
        (etaleSectionObj (pullback.snd (Over.mk f).hom (specAlgebraMap k kbar))
          (pointSection f kbar)) where
  hom := blockRestriction Λ (Over.mk f) kbar (pointSection f kbar)
  inv := blockInclusion Λ (Over.mk f) kbar (pointSection f kbar)
  hom_inv_id := by
    have := subsingleton_etaleSections f kbar
    rw [← sum_blockRestriction_comp_blockInclusion Λ (Over.mk f) kbar]
    exact (Fintype.sum_subsingleton (fun y => blockRestriction Λ (Over.mk f) kbar y ≫
      blockInclusion Λ (Over.mk f) kbar y) (pointSection f kbar)).symm
  inv_hom_id := blockInclusion_comp_blockRestriction_self Λ (Over.mk f) kbar (pointSection f kbar)

/-- **`H⁰_c(Spec k̄; −)` is the stalk at the geometric point `Spec k̄ ⟶ Spec k`**, naturally in the
sheaf of `Λ`-modules on `X ≅ Spec k`, for every compactification `j` of `X`. -/
def pointCohomologyStalkIso :
    compactSupportSheafCohomology Λ f j kbar 0 ≅
      rationalPointStalkFunctor.{u, 0} Λ kbar (inv f) :=
  Functor.isoWhiskerLeft (sheafSingleComplex Λ)
      (Functor.isoWhiskerRight (compactSupportFrobeniusFunctorIsoOfIsProper Λ f j kbar)
        (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) 0)) ≪≫
    geometricFibreCohomologyZeroNatIso Λ (Over.mk f) kbar ≪≫
    pointBlockIso Λ f kbar ≪≫
    rationalPointSectionsStalkIso Λ (Over.mk f) kbar (inv f) (IsIso.inv_hom_id f)

omit [Fintype k] in
/-- The stalk functor at the geometric point over a rational point is left exact. -/
theorem preservesFiniteLimits_rationalPointStalkFunctor {X : Scheme.{u}}
    (x : Spec (.of k) ⟶ X) :
    PreservesFiniteLimits (rationalPointStalkFunctor.{u, 0} Λ kbar x) := by
  have : AB5OfSize.{u, u} (ModuleCat.{u + 1} Λ) :=
    AB5OfSize_shrink.{u, u, u + 1, u + 1, u + 1, u + 2} (ModuleCat.{u + 1} Λ)
  infer_instance

/-- **`H⁰_c(Spec k̄; −)` is left exact** on sheaves of `Λ`-modules on `X ≅ Spec k`. -/
theorem preservesFiniteLimits_compactSupportSheafCohomology_zero :
    PreservesFiniteLimits (compactSupportSheafCohomology Λ f j kbar 0) :=
  have := preservesFiniteLimits_rationalPointStalkFunctor Λ kbar (inv f)
  preservesFiniteLimits_of_natIso (pointCohomologyStalkIso Λ f j kbar).symm

/-- **`H⁰_c(Spec k̄; −)` is right exact** on sheaves of `Λ`-modules on `X ≅ Spec k`. -/
theorem preservesFiniteColimits_compactSupportSheafCohomology_zero :
    PreservesFiniteColimits (compactSupportSheafCohomology Λ f j kbar 0) :=
  preservesFiniteColimits_of_natIso (pointCohomologyStalkIso Λ f j kbar).symm

omit [Fintype k] in
/-- Every point of `X ≅ Spec k` is in the image of the geometric point `Spec k̄ ⟶ X`. -/
theorem range_rationalGeometricPoint_hom :
    Set.range (rationalGeometricPoint kbar (inv f)).hom = Set.univ := by
  have : Subsingleton X := (Scheme.Hom.isOpenEmbedding f).injective.subsingleton
  exact Set.eq_univ_of_forall fun x => ⟨default, Subsingleton.elim _ _⟩

/-- **`H⁰_c(Spec k̄; −)` is conservative**: a sheaf of `Λ`-modules `G` on `X ≅ Spec k` with
`H⁰_c(Spec k̄; G) = 0` is zero. -/
theorem isZero_of_isZero_compactSupportSheafCohomology_zero (G : EtaleModules.{u, 0} Λ X)
    (h : IsZero ((compactSupportSheafCohomology Λ f j kbar 0).obj G)) : IsZero G :=
  isZero_of_isZero_sheafFiber_obj _ (range_rationalGeometricPoint_hom f kbar) G
    (h.of_iso ((pointCohomologyStalkIso Λ f j kbar).app G).symm)

variable (p q : ℕ) [Fact p.Prime] [CharP k p] [CharP kbar p] (hcard : Fintype.card k = p ^ q)

/-- **The Frobenius of `H⁰_c(Spec k̄; G)` is the geometric Frobenius of the stalk of `G`**, under
`pointCohomologyStalkIso`. -/
theorem pointCohomologyStalkIso_hom_app_frobenius (G : EtaleModules.{u, 0} Λ X) :
    (compactSupportSheafFrobenius Λ f j kbar p q hcard 0).app G ≫
        (pointCohomologyStalkIso Λ f j kbar).hom.app G =
      (pointCohomologyStalkIso Λ f j kbar).hom.app G ≫
        (geometricFrobeniusStalkFunctor (ModuleCat.{u + 1} Λ) kbar p q hcard (inv f)).app G := by
  have h₁ := functor_map_comp_eq_of_comp_eq
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) 0)
    (compactSupportFrobeniusCohomologyIsoOfIsProper_hom_frobenius Λ f j kbar p q hcard
      ((sheafSingleComplex Λ).obj G))
  have h₂ := geometricFibreCohomologyZeroIso_hom_frobenius Λ (Over.mk f) kbar p q hcard G
  have h₃ := NatTrans.congr_app (sectionsTwistEndo_comp_blockRestriction Λ (Over.mk f) kbar p q
    hcard (y := pointSection f kbar) (y₂ := pointSection f kbar)
    (rationalPointBaseChangeLift_comp_geometricFrobeniusBaseChange (Over.mk f) kbar (inv f)
      (IsIso.inv_hom_id f) p q hcard).symm) G
  have h₄ := rationalPointFrobeniusEndo_comp_rationalPointSectionsStalkIso_hom Λ (Over.mk f) kbar
    (inv f) (IsIso.inv_hom_id f) p q hcard G
  exact comm_comp_of_comm h₁ (comm_comp_of_comm h₂ (comm_comp_of_comm h₃ h₄))

end Point

/-! ### (Pt⊗): `H⁰_c(Spec k̄; −)` of a tensor product -/

section TensorAlgebra

variable {R : Type*} [CommRing R] {HA HA' HT SA SA' ST HB HB' HU SB SB' SU : Type*}
  [AddCommGroup HA] [Module R HA] [AddCommGroup HA'] [Module R HA'] [AddCommGroup HT]
  [Module R HT] [AddCommGroup SA] [Module R SA] [AddCommGroup SA'] [Module R SA']
  [AddCommGroup ST] [Module R ST] [AddCommGroup HB] [Module R HB] [AddCommGroup HB']
  [Module R HB'] [AddCommGroup HU] [Module R HU] [AddCommGroup SB] [Module R SB]
  [AddCommGroup SB'] [Module R SB'] [AddCommGroup SU] [Module R SU]

/-- Transport of structure for a tensor comparison: if `st : SA ⊗ SA' ≃ ST` and
`su : SB ⊗ SB' ≃ SU` are compatible with maps `sa`, `sa'`, `sT`, and these correspond to maps
`a`, `a'`, `t` under linear equivalences `e`, then the transported comparisons
`HA ⊗ HA' ≃ HT` and `HB ⊗ HB' ≃ HU` are compatible with `a`, `a'`, `t`. -/
private theorem tensorCongr_trans_apply_comm (eA : HA ≃ₗ[R] SA) (eA' : HA' ≃ₗ[R] SA')
    (eT : HT ≃ₗ[R] ST)
    (st : TensorProduct R SA SA' ≃ₗ[R] ST) (eB : HB ≃ₗ[R] SB) (eB' : HB' ≃ₗ[R] SB')
    (eU : HU ≃ₗ[R] SU) (su : TensorProduct R SB SB' ≃ₗ[R] SU) (a : HA →ₗ[R] HB)
    (a' : HA' →ₗ[R] HB') (t : HT →ₗ[R] HU) (sa : SA →ₗ[R] SB) (sa' : SA' →ₗ[R] SB')
    (sT : ST →ₗ[R] SU) (ha : ∀ x, eB (a x) = sa (eA x)) (ha' : ∀ x, eB' (a' x) = sa' (eA' x))
    (ht : ∀ x, eU (t x) = sT (eT x)) (hs : ∀ z, sT (st z) = su (TensorProduct.map sa sa' z))
    (z : TensorProduct R HA HA') :
    t ((TensorProduct.congr eA eA' ≪≫ₗ st ≪≫ₗ eT.symm) z) =
      (TensorProduct.congr eB eB' ≪≫ₗ su ≪≫ₗ eU.symm) (TensorProduct.map a a' z) := by
  apply eU.injective
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, ht, hs]
  congr 1
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [ha, ha']
  | add x y hx hy => simp only [map_add, hx, hy]

end TensorAlgebra

section Tensor

open MonoidalCategory

/-- **Sheafification of presheaves of `Λ`-modules on the small étale site**, with the universes
written out. With the imports of this file, instance resolution for this fact first tries an
instance which leaves a universe level undetermined ("stuck at solving universe constraint");
statements about the tensor product of sheaves of `Λ`-modules should therefore be made with
`attribute [local instance] ZhangWeilII.hasSheafify_smallEtaleTopology_moduleCat`. -/
theorem hasSheafify_smallEtaleTopology_moduleCat (Λ : Type) [Ring Λ] (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ) :=
  Stacks.ConstantSheaf.hasSheafify_moduleCat_of_univLE.{u + 1, u, 0, u + 1}
    X.smallEtaleTopology Λ

attribute [local instance] hasSheafify_smallEtaleTopology_moduleCat

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  AlgebraicGeometry.moduleCat_preservesColimits_tensorLeft
  AlgebraicGeometry.moduleCat_preservesColimits_tensorRight

variable (Λ : Type) [CommRing Λ] {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) [IsIso f] (j : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [IsAlgClosed kbar] [Algebra k kbar]

/-- **(Pt⊗) `H⁰_c(Spec k̄; A ⊗ A') = H⁰_c(Spec k̄; A) ⊗_Λ H⁰_c(Spec k̄; A')`** for sheaves of
`Λ`-modules `A`, `A'` on `X ≅ Spec k`: the stalk of a tensor product is the tensor product of
the stalks. -/
def pointCohomologyTensorEquiv (A A' : EtaleModules.{u, 0} Λ X) :
    TensorProduct Λ ((compactSupportSheafCohomology Λ f j kbar 0).obj A)
        ((compactSupportSheafCohomology Λ f j kbar 0).obj A') ≃ₗ[Λ]
      (compactSupportSheafCohomology Λ f j kbar 0).obj (A ⊗ A') :=
  (TensorProduct.congr ((pointCohomologyStalkIso Λ f j kbar).app A).toLinearEquiv
      ((pointCohomologyStalkIso Λ f j kbar).app A').toLinearEquiv) ≪≫ₗ
    stalkTensorEquiv (Scheme.pointSmallEtale (rationalGeometricPoint kbar (inv f)).hom) A A' ≪≫ₗ
    ((pointCohomologyStalkIso Λ f j kbar).app (A ⊗ A')).toLinearEquiv.symm

/-- **(Pt⊗) is natural** in both sheaves. -/
theorem pointCohomologyTensorEquiv_naturality {A B A' B' : EtaleModules.{u, 0} Λ X}
    (φ : A ⟶ B) (ψ : A' ⟶ B')
    (z : TensorProduct Λ ((compactSupportSheafCohomology Λ f j kbar 0).obj A)
      ((compactSupportSheafCohomology Λ f j kbar 0).obj A')) :
    ((compactSupportSheafCohomology Λ f j kbar 0).map (φ ⊗ₘ ψ)).hom
        (pointCohomologyTensorEquiv Λ f j kbar A A' z) =
      pointCohomologyTensorEquiv Λ f j kbar B B'
        (TensorProduct.map ((compactSupportSheafCohomology Λ f j kbar 0).map φ).hom
          ((compactSupportSheafCohomology Λ f j kbar 0).map ψ).hom z) := by
  have nat : ∀ {P Q : EtaleModules.{u, 0} Λ X} (χ : P ⟶ Q)
      (x : (compactSupportSheafCohomology Λ f j kbar 0).obj P),
      ((pointCohomologyStalkIso Λ f j kbar).app Q).toLinearEquiv
          (((compactSupportSheafCohomology Λ f j kbar 0).map χ).hom x) =
        ((rationalPointStalkFunctor.{u, 0} Λ kbar (inv f)).map χ).hom
          (((pointCohomologyStalkIso Λ f j kbar).app P).toLinearEquiv x) := fun χ x =>
    ConcreteCategory.congr_hom ((pointCohomologyStalkIso Λ f j kbar).hom.naturality χ) x
  exact tensorCongr_trans_apply_comm _ _ _ _ _ _ _ _ _ _ _ _ _ _ (nat φ) (nat ψ) (nat (φ ⊗ₘ ψ))
    (fun w => stalkTensorEquiv_naturality _ φ ψ w) z

/-- (Pt⊗) is natural in the first sheaf. -/
theorem pointCohomologyTensorEquiv_whiskerRight {A B : EtaleModules.{u, 0} Λ X} (φ : A ⟶ B)
    (A' : EtaleModules.{u, 0} Λ X)
    (z : TensorProduct Λ ((compactSupportSheafCohomology Λ f j kbar 0).obj A)
      ((compactSupportSheafCohomology Λ f j kbar 0).obj A')) :
    ((compactSupportSheafCohomology Λ f j kbar 0).map (φ ▷ A')).hom
        (pointCohomologyTensorEquiv Λ f j kbar A A' z) =
      pointCohomologyTensorEquiv Λ f j kbar B A'
        (((compactSupportSheafCohomology Λ f j kbar 0).map φ).hom.rTensor _ z) := by
  have h := pointCohomologyTensorEquiv_naturality Λ f j kbar φ (𝟙 A') z
  rw [MonoidalCategory.tensorHom_id, CategoryTheory.Functor.map_id] at h
  exact h

variable (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- **(Pt⊗) is Frobenius-equivariant**: the Frobenius of `H⁰_c(Spec k̄; A ⊗ A')` corresponds to
`F ⊗ F` on `H⁰_c(Spec k̄; A) ⊗_Λ H⁰_c(Spec k̄; A')`. -/
theorem pointCohomologyTensorEquiv_frobenius (A A' : EtaleModules.{u, 0} Λ X)
    (z : TensorProduct Λ ((compactSupportSheafCohomology Λ f j kbar 0).obj A)
      ((compactSupportSheafCohomology Λ f j kbar 0).obj A')) :
    ((compactSupportSheafFrobenius Λ f j kbar p q hcard 0).app (A ⊗ A')).hom
        (pointCohomologyTensorEquiv Λ f j kbar A A' z) =
      pointCohomologyTensorEquiv Λ f j kbar A A'
        (TensorProduct.map ((compactSupportSheafFrobenius Λ f j kbar p q hcard 0).app A).hom
          ((compactSupportSheafFrobenius Λ f j kbar p q hcard 0).app A').hom z) := by
  have : CharP kbar p := charP_of_injective_algebraMap (algebraMap k kbar).injective p
  have frob : ∀ (P : EtaleModules.{u, 0} Λ X)
      (x : (compactSupportSheafCohomology Λ f j kbar 0).obj P),
      ((pointCohomologyStalkIso Λ f j kbar).app P).toLinearEquiv
          (((compactSupportSheafFrobenius Λ f j kbar p q hcard 0).app P).hom x) =
        ((geometricFrobeniusStalkFunctor (ModuleCat.{u + 1} Λ) kbar p q hcard (inv f)).app P).hom
          (((pointCohomologyStalkIso Λ f j kbar).app P).toLinearEquiv x) := fun P x =>
    ConcreteCategory.congr_hom
      (pointCohomologyStalkIso_hom_app_frobenius Λ f j kbar p q hcard P) x
  exact tensorCongr_trans_apply_comm _ _ _ _ _ _ _ _ _ _ _ _ _ _ (frob A) (frob A')
    (frob (A ⊗ A')) (fun w => stalkTensorEquiv_pointHom (smallEtalePointHom X (galoisPointHom kbar
      (arithmeticFrobenius k kbar p q hcard).symm (inv f))) A A' w) z

end Tensor

/-! ### Changing the compactification, on sheaves killed by a power of `ℓ` -/

section Compactification

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (kbar : Type u) [Field kbar] [Algebra k kbar] (j₁ j₂ : CompactificationOf (Over.mk f))

/-- **`Hⁱ_c(X_k̄; −)` does not depend on the compactification**, as a natural isomorphism of
functors on the sheaves of `ℤ_ℓ`-modules killed by a power of `ℓ`: the library's
`Stacks.EtaleCohomology.compactSupportSheafCohomologyCompactificationIso`, assembled. -/
def compactSupportTorsionCompactificationIso (i : ℤ) :
    (IsLPowerTorsion ℓ X).ι ⋙ compactSupportSheafCohomology ℤ_[ℓ] f j₁ kbar i ≅
      (IsLPowerTorsion ℓ X).ι ⋙ compactSupportSheafCohomology ℤ_[ℓ] f j₂ kbar i :=
  NatIso.ofComponents
    (fun K => compactSupportSheafCohomologyCompactificationIso ℤ_[ℓ] f kbar j₁ j₂ K.1
      (ℓ ^ K.2.choose) (pow_pos (Fact.out : ℓ.Prime).pos _) K.2.choose_spec i)
    (fun {K K'} φ => compactSupportSheafCohomologyCompactificationIso_hom_naturality ℤ_[ℓ] f kbar
      j₁ j₂ ((IsLPowerTorsion ℓ X).ι.map φ) _ (pow_pos (Fact.out : ℓ.Prime).pos _)
      K.2.choose_spec _ (pow_pos (Fact.out : ℓ.Prime).pos _) K'.2.choose_spec i)

variable (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- **The change of compactification commutes with the Frobenius.** -/
theorem compactSupportTorsionCompactificationIso_hom_frobenius (i : ℤ) :
    Functor.whiskerLeft (IsLPowerTorsion ℓ X).ι
        (compactSupportSheafFrobenius ℤ_[ℓ] f j₁ kbar p q hcard i) ≫
        (compactSupportTorsionCompactificationIso ℓ f kbar j₁ j₂ i).hom =
      (compactSupportTorsionCompactificationIso ℓ f kbar j₁ j₂ i).hom ≫
        Functor.whiskerLeft (IsLPowerTorsion ℓ X).ι
          (compactSupportSheafFrobenius ℤ_[ℓ] f j₂ kbar p q hcard i) :=
  NatTrans.ext (funext fun K =>
    compactSupportSheafCohomologyCompactificationIso_hom_frobenius ℤ_[ℓ] f kbar j₁ j₂ p q hcard
      K.1 _ (pow_pos (Fact.out : ℓ.Prime).pos _) K.2.choose_spec i)

end Compactification

/-! ### `R^q f_!` in negative degrees -/

section Negative

variable (Λ : Type) [Ring Λ] {X Y : Scheme.{u}} (f : X ⟶ Y) (j : CompactificationOf (Over.mk f))

/-- **`R^q f_! K = 0` for `q < 0`**, for a sheaf `K` placed in degree `0`. -/
private theorem isZero_lowerShriekHomology_of_neg_aux (K : EtaleModules.{u, 0} Λ X) (q : ℤ)
    (hq : q < 0) :
    IsZero ((lowerShriekHomology Λ f j q).obj K) := by
  have h0 : ((DerivedCategory.Plus.Q).obj
      ((singlePlus (EtaleModules.{u, 0} Λ X)).obj K)).IsGE 0 := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    change (DerivedCategory.Q.obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      K)).IsGE 0
    rw [DerivedCategory.isGE_Q_obj_iff]
    infer_instance
  have h1 := isGE_derivedLowerShriek_obj Λ f j
    ((DerivedCategory.Plus.Q).obj ((singlePlus (EtaleModules.{u, 0} Λ X)).obj K)) 0
  have h2 := (DerivedCategory.Plus.isGE_ι_obj_iff _ 0).2 h1
  exact DerivedCategory.isZero_of_isGE _ 0 q hq

end Negative

/-! ### (c) `H⁰_c(Spec k̄; R^q a_! K) = H^q_c(X_k̄; K)` -/

section Leray

variable (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fintype k]
  {U : B.Scheme} [IsNoetherian U.1] (a : U.1 ⟶ Spec (.of k)) [LocallyOfFiniteType a]
  [QuasiCompact a] [IsSeparated a] (ja jU : CompactificationOf (Over.mk a))
  (jpt : CompactificationOf (Over.mk (𝟙 (Spec (.of k)))))
  (kbar : Type u) [Field kbar] [IsAlgClosed kbar] [Algebra k kbar] (p q : ℕ) [Fact p.Prime]
  [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- **(c) `H⁰_c(Spec k̄; R^r a_! K) ≅ H^r_c(X_k̄; K)`**, naturally in the sheaf `K` of
`ℤ_ℓ`-modules killed by a power of `ℓ` on `X`, and compatibly with the Frobenius, for
`a : X ⟶ Spec k` separated of finite type and all compactifications `ja`, `jU` of `a` and `jpt` of
`Spec k`: the library's Leray comparison at a point, with the compactification of `X` changed
to an arbitrary one. -/
theorem exists_lowerShriekHomology_pointCohomology_iso (r : ℕ) :
    ∃ Ψ : (IsLPowerTorsion ℓ U.1).ι ⋙ lowerShriekHomology ℤ_[ℓ] a ja r ⋙
          compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) jpt kbar 0 ≅
        (IsLPowerTorsion ℓ U.1).ι ⋙ compactSupportSheafCohomology ℤ_[ℓ] a jU kbar r,
      Functor.whiskerLeft (IsLPowerTorsion ℓ U.1).ι (Functor.whiskerLeft
          (lowerShriekHomology ℤ_[ℓ] a ja r)
          (compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) jpt kbar p q hcard 0)) ≫ Ψ.hom =
        Ψ.hom ≫ Functor.whiskerLeft (IsLPowerTorsion ℓ U.1).ι
          (compactSupportSheafFrobenius ℤ_[ℓ] a jU kbar p q hcard r) := by
  have hL := LAdicSheaf.lerayFrobeniusComparison B ℓ (specBaseHom B k a) ja
    (𝟙 (Spec (.of k))) jpt kbar p q hcard
  obtain ⟨jU', h⟩ := LAdicSheaf.exists_lowerShriekHomology_compactSupportSheafCohomology_iso B ℓ
    (specBaseHom B k a) ja (𝟙 (Spec (.of k))) jpt kbar p q hcard
    (topologicalKrullDim_specBase_le B k) hL
  let P : ∀ a' : U.1 ⟶ Spec (.of k), CompactificationOf (Over.mk a') → Prop := fun a' jU' =>
    ∃ Ψ : (IsLPowerTorsion ℓ U.1).ι ⋙ lowerShriekHomology ℤ_[ℓ] a ja r ⋙
          compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) jpt kbar 0 ≅
        (IsLPowerTorsion ℓ U.1).ι ⋙ compactSupportSheafCohomology ℤ_[ℓ] a' jU' kbar r,
      Functor.whiskerLeft (IsLPowerTorsion ℓ U.1).ι (Functor.whiskerLeft
          (lowerShriekHomology ℤ_[ℓ] a ja r)
          (compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) jpt kbar p q hcard 0)) ≫ Ψ.hom =
        Ψ.hom ≫ Functor.whiskerLeft (IsLPowerTorsion ℓ U.1).ι
          (compactSupportSheafFrobenius ℤ_[ℓ] a' jU' kbar p q hcard r)
  have key : ∀ (a' : U.1 ⟶ Spec (.of k)) (jU' : CompactificationOf (Over.mk a')), a = a' →
      P a' jU' → P a jU := by
    rintro _ jU' rfl ⟨Ψ, hΨ⟩
    refine ⟨Ψ ≪≫ compactSupportTorsionCompactificationIso ℓ a kbar jU' jU r, ?_⟩
    rw [Iso.trans_hom, ← Category.assoc, hΨ, Category.assoc,
      compactSupportTorsionCompactificationIso_hom_frobenius, Category.assoc]
  exact key _ jU' (Category.comp_id a).symm (h r)

/-- **If `Hⁱ_c(X_k̄; K) = 0` then `Rⁱ a_! K = 0`**, for a sheaf `K` of `ℤ_ℓ`-modules killed by
a power of `ℓ` on `X`, separated of finite type over the finite field `k`, and every `i : ℤ`: by
(c), the stalk of `Rⁱ a_! K` at the geometric point of `Spec k` is `Hⁱ_c(X_k̄; K)`. -/
theorem isZero_lowerShriekHomology_of_isZero_compactSupportSheafCohomology
    (K : EtaleModules.{u, 0} ℤ_[ℓ] U.1) (hK : IsLPowerTorsion ℓ U.1 K) (i : ℤ)
    (h : IsZero ((compactSupportSheafCohomology ℤ_[ℓ] a jU kbar i).obj K)) :
    IsZero ((lowerShriekHomology ℤ_[ℓ] a ja i).obj K) := by
  rcases lt_or_ge i 0 with hi | hi
  · exact isZero_lowerShriekHomology_of_neg_aux ℤ_[ℓ] a ja K i hi
  obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  obtain ⟨p, hp⟩ := CharP.exists k
  obtain ⟨n, hp', hn⟩ := FiniteField.card k p
  have : Fact p.Prime := ⟨hp'⟩
  obtain ⟨jpt⟩ : Nonempty (CompactificationOf (Over.mk (𝟙 (Spec (.of k))))) :=
    IsCofiltered.nonempty
  obtain ⟨Ψ, -⟩ := exists_lowerShriekHomology_pointCohomology_iso B ℓ a ja jU jpt kbar p n hn r
  exact isZero_of_isZero_compactSupportSheafCohomology_zero ℤ_[ℓ] (𝟙 (Spec (.of k))) jpt kbar _
    (h.of_iso (Ψ.app ⟨K, hK⟩))

end Leray

end ZhangWeilII
