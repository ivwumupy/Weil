module

public import ZhangWeilII.Kunneth.ProjectionFormula
public import ZhangWeilII.Kunneth.Point
public import ZhangWeilII.Kunneth.Geometry

/-! # Tensoring compactly supported cohomology with a sheaf on the base point -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII

open Bridge

attribute [local instance] hasSheafify_smallEtaleTopology_moduleCat

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  HasDerivedCategory.standard moduleCat_hasLimitsOfSize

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
theorem tensorCongr_trans_symm_apply_comm (eA : HA ≃ₗ[R] SA) (eA' : HA' ≃ₗ[R] SA')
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

section Construction

variable (ℓ : ℕ) [Fact ℓ.Prime] {Y : Scheme.{u}} {k : Type u} [Field k] [Fintype k]
  (f : Y ⟶ Spec (.of k)) (jf : CompactificationOf (Over.mk f))
  (j₀ : CompactificationOf (Over.mk (𝟙 (Spec (.of k)))))
  (kbar : Type u) [Field kbar] [IsAlgClosed kbar] [Algebra k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q) (r : ℕ)
  (Ψ : (IsLPowerTorsion ℓ Y).ι ⋙ lowerShriekHomology ℤ_[ℓ] f jf r ⋙
        compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0 ≅
      (IsLPowerTorsion ℓ Y).ι ⋙ compactSupportSheafCohomology ℤ_[ℓ] f jf kbar r)

/-- A sheaf of `ℤ_ℓ`-modules killed by `ℓ^(M+1)` is killed by a power of `ℓ`. -/
theorem isLPowerTorsion_of_killedByPow {M : ℕ} {𝓚 : EtaleModules.{u, 0} ℤ_[ℓ] Y}
    (h𝓚 : killedByPow ℓ Y M 𝓚) : IsLPowerTorsion ℓ Y 𝓚 :=
  ⟨M + 1, h𝓚⟩

/-- The component at an `ℓ`-power torsion sheaf `𝓚` of (the inverse of) a point comparison
`Ψ : H⁰_c(Spec k̄; R^r f_! -) ≅ H^r_c(Y_k̄; -)`, as a linear equivalence
`H^r_c(Y_k̄; 𝓚) ≃ H⁰_c(Spec k̄; R^r f_! 𝓚)`. -/
def pointComparisonEquiv {𝓚 : EtaleModules.{u, 0} ℤ_[ℓ] Y} (h𝓚 : IsLPowerTorsion ℓ Y 𝓚) :
    (compactSupportSheafCohomology ℤ_[ℓ] f jf kbar r).obj 𝓚 ≃ₗ[ℤ_[ℓ]]
      (compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).obj
        ((lowerShriekHomology ℤ_[ℓ] f jf r).obj 𝓚) :=
  (Ψ.app ⟨𝓚, h𝓚⟩).symm.toLinearEquiv

omit [Fintype k] [IsAlgClosed kbar] in
/-- The point comparison is natural in the `ℓ`-power torsion sheaf. -/
theorem pointComparisonEquiv_naturality {𝓚 𝓚' : EtaleModules.{u, 0} ℤ_[ℓ] Y}
    (h𝓚 : IsLPowerTorsion ℓ Y 𝓚) (h𝓚' : IsLPowerTorsion ℓ Y 𝓚') (φ : 𝓚 ⟶ 𝓚')
    (x : (compactSupportSheafCohomology ℤ_[ℓ] f jf kbar r).obj 𝓚) :
    pointComparisonEquiv ℓ f jf j₀ kbar r Ψ h𝓚'
        (((compactSupportSheafCohomology ℤ_[ℓ] f jf kbar r).map φ).hom x) =
      ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map
          ((lowerShriekHomology ℤ_[ℓ] f jf r).map φ)).hom
        (pointComparisonEquiv ℓ f jf j₀ kbar r Ψ h𝓚 x) :=
  ConcreteCategory.congr_hom (Ψ.inv.naturality
    (ObjectProperty.homMk φ : (⟨𝓚, h𝓚⟩ : (IsLPowerTorsion ℓ Y).FullSubcategory) ⟶ ⟨𝓚', h𝓚'⟩)) x

omit [IsAlgClosed kbar] in
/-- A Frobenius-equivariant point comparison is Frobenius-equivariant on components. -/
theorem pointComparisonEquiv_frobenius
    (hΨ : Functor.whiskerLeft (IsLPowerTorsion ℓ Y).ι (Functor.whiskerLeft
          (lowerShriekHomology ℤ_[ℓ] f jf r)
          (compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar p q hcard 0)) ≫ Ψ.hom =
        Ψ.hom ≫ Functor.whiskerLeft (IsLPowerTorsion ℓ Y).ι
          (compactSupportSheafFrobenius ℤ_[ℓ] f jf kbar p q hcard r))
    {𝓚 : EtaleModules.{u, 0} ℤ_[ℓ] Y} (h𝓚 : IsLPowerTorsion ℓ Y 𝓚)
    (x : (compactSupportSheafCohomology ℤ_[ℓ] f jf kbar r).obj 𝓚) :
    pointComparisonEquiv ℓ f jf j₀ kbar r Ψ h𝓚
        (((compactSupportSheafFrobenius ℤ_[ℓ] f jf kbar p q hcard r).app 𝓚).hom x) =
      ((compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar p q hcard 0).app
          ((lowerShriekHomology ℤ_[ℓ] f jf r).obj 𝓚)).hom
        (pointComparisonEquiv ℓ f jf j₀ kbar r Ψ h𝓚 x) := by
  have h := NatTrans.congr_app hΨ ⟨𝓚, h𝓚⟩
  have h' : (compactSupportSheafFrobenius ℤ_[ℓ] f jf kbar p q hcard r).app 𝓚 ≫
        (Ψ.app ⟨𝓚, h𝓚⟩).inv =
      (Ψ.app ⟨𝓚, h𝓚⟩).inv ≫
        (compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar p q hcard 0).app
          ((lowerShriekHomology ℤ_[ℓ] f jf r).obj 𝓚) :=
    (Iso.comp_inv_eq _).2 (by rw [Category.assoc]; exact (Iso.eq_inv_comp _).2 h.symm)
  exact ConcreteCategory.congr_hom h' x

variable (M : ℕ) {N' : EtaleModules.{u, 0} (ZMod (ℓ ^ (M + 1))) (Spec (.of k))}
  (hN' : IsLocallyFreeEtaleModule (ZMod (ℓ ^ (M + 1))) N')
  {𝓝 : EtaleModules.{u, 0} ℤ_[ℓ] (Spec (.of k))}
  (e : (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) (Spec (.of k))).obj
    N' ≅ 𝓝)

/-- **(Pt⊗) followed by the projection formula**:
`H⁰_c(Spec k̄; R^r f_! 𝓚) ⊗ H⁰_c(Spec k̄; 𝓝) ≃ H⁰_c(Spec k̄; R^r f_!(𝓚 ⊗ f⁻¹𝓝))` for a sheaf `𝓚`
of `ℤ_ℓ`-modules killed by `ℓ^(M+1)`. -/
def pointProjectionEquiv {𝓚 : EtaleModules.{u, 0} ℤ_[ℓ] Y} (h𝓚 : killedByPow ℓ Y M 𝓚) :
    TensorProduct ℤ_[ℓ]
        ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).obj
          ((lowerShriekHomology ℤ_[ℓ] f jf r).obj 𝓚))
        ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).obj 𝓝) ≃ₗ[ℤ_[ℓ]]
      (compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).obj
        ((lowerShriekHomology ℤ_[ℓ] f jf r).obj
          (𝓚 ⊗ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj 𝓝)) :=
  pointCohomologyTensorEquiv ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar _ 𝓝 ≪≫ₗ
    ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).mapIso
      (padicProjectionIsoApp ℓ f jf M e hN' r h𝓚).symm).toLinearEquiv

/-- `ZhangWeilII.pointProjectionEquiv` is natural in the sheaf `𝓚` killed by `ℓ^(M+1)`. -/
theorem pointProjectionEquiv_naturality {𝓚 𝓚' : EtaleModules.{u, 0} ℤ_[ℓ] Y}
    (h𝓚 : killedByPow ℓ Y M 𝓚) (h𝓚' : killedByPow ℓ Y M 𝓚') (φ : 𝓚 ⟶ 𝓚')
    (z : TensorProduct ℤ_[ℓ]
      ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).obj
        ((lowerShriekHomology ℤ_[ℓ] f jf r).obj 𝓚))
      ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).obj 𝓝)) :
    ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map
        ((lowerShriekHomology ℤ_[ℓ] f jf r).map
          (φ ▷ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj 𝓝))).hom
        (pointProjectionEquiv ℓ f jf j₀ kbar r M hN' e h𝓚 z) =
      pointProjectionEquiv ℓ f jf j₀ kbar r M hN' e h𝓚'
        (TensorProduct.map ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map
          ((lowerShriekHomology ℤ_[ℓ] f jf r).map φ)).hom LinearMap.id z) := by
  have h1 : (padicProjectionIsoApp ℓ f jf M e hN' r h𝓚).inv ≫
        (lowerShriekHomology ℤ_[ℓ] f jf r).map
          (φ ▷ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj 𝓝) =
      (lowerShriekHomology ℤ_[ℓ] f jf r).map φ ▷ 𝓝 ≫
        (padicProjectionIsoApp ℓ f jf M e hN' r h𝓚').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact padicProjectionIsoApp_hom_naturality ℓ f jf M e hN' r h𝓚 h𝓚' φ
  have h2 := congrArg (compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map h1
  rw [Functor.map_comp, Functor.map_comp] at h2
  have h3 := ConcreteCategory.congr_hom h2
    (pointCohomologyTensorEquiv ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar _ 𝓝 z)
  have h4 := pointCohomologyTensorEquiv_whiskerRight ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar
    ((lowerShriekHomology ℤ_[ℓ] f jf r).map φ) 𝓝 z
  unfold pointProjectionEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    Iso.toLinearEquiv_apply]
  rw [Functor.mapIso_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.symm_hom]
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h3
  rw [LinearMap.rTensor_def] at h4
  have h5 := congrArg (ConcreteCategory.hom
    ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map
      (padicProjectionIsoApp ℓ f jf M e hN' r h𝓚').inv)) h4
  refine Eq.trans (b := (ConcreteCategory.hom
    ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map
      (padicProjectionIsoApp ℓ f jf M e hN' r h𝓚').inv))
      ((ModuleCat.Hom.hom ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map
          ((lowerShriekHomology ℤ_[ℓ] f jf r).map φ ▷ 𝓝)))
        (pointCohomologyTensorEquiv ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar _ 𝓝 z))) ?_ ?_
  · set_option maxRecDepth 100000 in exact h3
  · set_option maxRecDepth 100000 in exact h5

/-- `ZhangWeilII.pointProjectionEquiv` is Frobenius-equivariant, with `F ⊗ F` on the source. -/
theorem pointProjectionEquiv_frobenius {𝓚 : EtaleModules.{u, 0} ℤ_[ℓ] Y}
    (h𝓚 : killedByPow ℓ Y M 𝓚)
    (z : TensorProduct ℤ_[ℓ]
      ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).obj
        ((lowerShriekHomology ℤ_[ℓ] f jf r).obj 𝓚))
      ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).obj 𝓝)) :
    ((compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar p q hcard 0).app
        ((lowerShriekHomology ℤ_[ℓ] f jf r).obj
          (𝓚 ⊗ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj 𝓝))).hom
        (pointProjectionEquiv ℓ f jf j₀ kbar r M hN' e h𝓚 z) =
      pointProjectionEquiv ℓ f jf j₀ kbar r M hN' e h𝓚
        (TensorProduct.map
          ((compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar p q hcard 0).app
            ((lowerShriekHomology ℤ_[ℓ] f jf r).obj 𝓚)).hom
          ((compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar p q hcard 0).app
            𝓝).hom z) := by
  have h1 := (compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar p q hcard
    0).naturality (padicProjectionIsoApp ℓ f jf M e hN' r h𝓚).inv
  have h3 := ConcreteCategory.congr_hom h1
    (pointCohomologyTensorEquiv ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar _ 𝓝 z)
  have h4 := pointCohomologyTensorEquiv_frobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar p q hcard
    ((lowerShriekHomology ℤ_[ℓ] f jf r).obj 𝓚) 𝓝 z
  unfold pointProjectionEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    Iso.toLinearEquiv_apply]
  rw [Functor.mapIso_hom, Iso.symm_hom]
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h3
  have h5 := congrArg (ConcreteCategory.hom
    ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map
      (padicProjectionIsoApp ℓ f jf M e hN' r h𝓚).inv)) h4
  refine Eq.trans (b := (ConcreteCategory.hom
    ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map
      (padicProjectionIsoApp ℓ f jf M e hN' r h𝓚).inv))
      ((ModuleCat.Hom.hom ((compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar p q
          hcard 0).app (((lowerShriekHomology ℤ_[ℓ] f jf r).obj 𝓚) ⊗ 𝓝)))
        (pointCohomologyTensorEquiv ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar _ 𝓝 z))) ?_ ?_
  · set_option maxRecDepth 100000 in exact h3
  · set_option maxRecDepth 100000 in exact h5

/-- **The Künneth isomorphism with a point**, from a point comparison `Ψ`:
`H^r_c(Y_k̄; 𝓚) ⊗ H⁰_c(Spec k̄; 𝓝) ≃ H^r_c(Y_k̄; 𝓚 ⊗ f⁻¹𝓝)` for `𝓚` killed by `ℓ^(M+1)`, the
composition of `Ψ⁻¹ ⊗ id`, of (Pt⊗) followed by the projection formula
(`ZhangWeilII.pointProjectionEquiv`), and of `Ψ`. -/
def kunnethPointEquiv {𝓚 : EtaleModules.{u, 0} ℤ_[ℓ] Y} (h𝓚 : killedByPow ℓ Y M 𝓚) :
    TensorProduct ℤ_[ℓ] ((compactSupportSheafCohomology ℤ_[ℓ] f jf kbar r).obj 𝓚)
        ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).obj 𝓝) ≃ₗ[ℤ_[ℓ]]
      (compactSupportSheafCohomology ℤ_[ℓ] f jf kbar r).obj
        (𝓚 ⊗ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj 𝓝) :=
  TensorProduct.congr
      (pointComparisonEquiv ℓ f jf j₀ kbar r Ψ (isLPowerTorsion_of_killedByPow ℓ h𝓚))
      (LinearEquiv.refl ℤ_[ℓ] _) ≪≫ₗ
    pointProjectionEquiv ℓ f jf j₀ kbar r M hN' e h𝓚 ≪≫ₗ
    (pointComparisonEquiv ℓ f jf j₀ kbar r Ψ (isLPowerTorsion_of_killedByPow ℓ
      (killedByPow_tensor_left h𝓚 ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj 𝓝)))).symm

/-- `ZhangWeilII.kunnethPointEquiv` is natural in the sheaf `𝓚` killed by `ℓ^(M+1)`. -/
theorem kunnethPointEquiv_naturality {𝓚 𝓚' : EtaleModules.{u, 0} ℤ_[ℓ] Y}
    (h𝓚 : killedByPow ℓ Y M 𝓚) (h𝓚' : killedByPow ℓ Y M 𝓚') (φ : 𝓚 ⟶ 𝓚')
    (z : TensorProduct ℤ_[ℓ] ((compactSupportSheafCohomology ℤ_[ℓ] f jf kbar r).obj 𝓚)
      ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).obj 𝓝)) :
    ((compactSupportSheafCohomology ℤ_[ℓ] f jf kbar r).map
        (φ ▷ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj 𝓝)).hom
        (kunnethPointEquiv ℓ f jf j₀ kbar r Ψ M hN' e h𝓚 z) =
      kunnethPointEquiv ℓ f jf j₀ kbar r Ψ M hN' e h𝓚' (TensorProduct.map
        ((compactSupportSheafCohomology ℤ_[ℓ] f jf kbar r).map φ).hom LinearMap.id z) :=
  tensorCongr_trans_symm_apply_comm _ _ _ _ _ _ _ _ _ _ _
    ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map
      ((lowerShriekHomology ℤ_[ℓ] f jf r).map φ)).hom LinearMap.id
    ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).map
      ((lowerShriekHomology ℤ_[ℓ] f jf r).map
        (φ ▷ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj 𝓝))).hom
    (pointComparisonEquiv_naturality ℓ f jf j₀ kbar r Ψ _ _ φ) (fun _ => rfl)
    (pointComparisonEquiv_naturality ℓ f jf j₀ kbar r Ψ _ _
      (φ ▷ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj 𝓝))
    (pointProjectionEquiv_naturality ℓ f jf j₀ kbar r M hN' e h𝓚 h𝓚' φ) z

/-- For a Frobenius-equivariant point comparison `Ψ`, the Frobenius of `H^r_c(Y_k̄; 𝓚 ⊗ f⁻¹𝓝)`
corresponds under `ZhangWeilII.kunnethPointEquiv` to `F ⊗ F`. -/
theorem kunnethPointEquiv_frobenius
    (hΨ : Functor.whiskerLeft (IsLPowerTorsion ℓ Y).ι (Functor.whiskerLeft
          (lowerShriekHomology ℤ_[ℓ] f jf r)
          (compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar p q hcard 0)) ≫ Ψ.hom =
        Ψ.hom ≫ Functor.whiskerLeft (IsLPowerTorsion ℓ Y).ι
          (compactSupportSheafFrobenius ℤ_[ℓ] f jf kbar p q hcard r))
    {𝓚 : EtaleModules.{u, 0} ℤ_[ℓ] Y} (h𝓚 : killedByPow ℓ Y M 𝓚)
    (z : TensorProduct ℤ_[ℓ] ((compactSupportSheafCohomology ℤ_[ℓ] f jf kbar r).obj 𝓚)
      ((compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0).obj 𝓝)) :
    ((compactSupportSheafFrobenius ℤ_[ℓ] f jf kbar p q hcard r).app
        (𝓚 ⊗ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj 𝓝)).hom
        (kunnethPointEquiv ℓ f jf j₀ kbar r Ψ M hN' e h𝓚 z) =
      kunnethPointEquiv ℓ f jf j₀ kbar r Ψ M hN' e h𝓚 (TensorProduct.map
        ((compactSupportSheafFrobenius ℤ_[ℓ] f jf kbar p q hcard r).app 𝓚).hom
        ((compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar p q hcard 0).app
          𝓝).hom z) :=
  tensorCongr_trans_symm_apply_comm _ _ _ _ _ _ _ _ _ _ _
    ((compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar p q hcard 0).app
      ((lowerShriekHomology ℤ_[ℓ] f jf r).obj 𝓚)).hom
    ((compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar p q hcard 0).app 𝓝).hom
    ((compactSupportSheafFrobenius ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar p q hcard 0).app
      ((lowerShriekHomology ℤ_[ℓ] f jf r).obj
        (𝓚 ⊗ (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] f).obj 𝓝))).hom
    (pointComparisonEquiv_frobenius ℓ f jf j₀ kbar p q hcard r Ψ hΨ _) (fun _ => rfl)
    (pointComparisonEquiv_frobenius ℓ f jf j₀ kbar p q hcard r Ψ hΨ _)
    (pointProjectionEquiv_frobenius ℓ f jf j₀ kbar p q hcard r M hN' e h𝓚) z

end Construction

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
  (Y : B.Scheme) [IsNoetherian Y.1] {k : Type u} [Field k] [Fintype k]
  (f : Y.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (jf : CompactificationOf (Over.mk f))
  (j₀ : CompactificationOf (Over.mk (𝟙 (Spec (.of k)))))
  (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

end ZhangWeilII
