module

public import ZhangWeilII.Gysin.OpenPushforward
public import ZhangWeilII.Gysin.ComplexLongExact

/-!
# The term `H^i_c(X; F)` of the exact sequence (†) as `H^i_c(X; τ_{≤ 0} Rj_*j^*F)`

In Section 2 of D. Zhang, *On an elementary proof of Weil II*, the long exact sequence (†)

`⋯ → H^i_c(X; F) → H^i_c(X; Rj_*j^*F) → H^{i-1}_c(Y; i^*F(-1)) → H^{i+1}_c(X; F) → ⋯`

is obtained by applying `RΓ_c(X, -)` to the triangle `i_*i^!F → F → Rj_*j^*F`, where `j : U ⟶ X`
is the open immersion of the complement of the smooth divisor `i : Y ⟶ X`, and by relative purity
`i^!F ≃ i^*F[-2](-1)`. In this project the sequence is built at each finite level `Fₙ` of the
`ℓ`-adic sheaf `F`, from the truncation triangle `τ_{≤ 0} K → K → τ_{≥ 1} K` of the complex
`K = Rj_*j^*Fₙ` (`ZhangWeilII.openPushforwardComplex`), whose long exact sequence of cohomology
with compact support, with its Frobenius, is constructed in `ZhangWeilII.Gysin.ComplexLongExact`.

This file identifies the first term of that sequence. If the unit `Fₙ ⟶ j_*j⁻¹Fₙ` is an
isomorphism (the part `R⁰j_*j^*Fₙ = Fₙ` of relative purity), the augmentation `Fₙ[0] ⟶ Rj_*j^*Fₙ`
is an isomorphism on the cohomology sheaves in degrees `≤ 0`: in degree `0` by the hypothesis, in
negative degrees because both complexes have no cohomology there. Hence it induces a
quasi-isomorphism `τ_{≤ 0}(Fₙ[0]) ⟶ τ_{≤ 0} Rj_*j^*Fₙ`, and isomorphisms

`H^i_c(X_k̄; Fₙ) ≅ H^i_c(X_k̄; τ_{≤ 0}(Fₙ[0])) ≅ H^i_c(X_k̄; τ_{≤ 0} Rj_*j^*Fₙ)`

which are natural in the level `n` and commute with the geometric Frobenius. Under this
identification, the map `H^i_c(X_k̄; τ_{≤ 0} K) ⟶ H^i_c(X_k̄; K)` of the truncation sequence is the
first map `H^i_c(X; F) ⟶ H^i_c(X; Rj_*j^*F)` of (†), induced by the augmentation.

## Main definitions

* `ZhangWeilII.geometricOpenPushforwardSystemMap`: the first map of (†) on inverse systems,
  `(H^i_c(X_k̄; Fₙ))ₙ ⟶ (H^i_c(X_k̄; Rj_*j^*Fₙ))ₙ`, from the inverse system
  `Stacks.EtaleCohomology.LAdicSheaf.geometricCompactlySupportedCohomologySystem` of the library.
* `ZhangWeilII.compactSupportSheafTruncLEIso`: `H^i_c(X_k̄; τ_{≤ 0}(G[0])) ≅ H^i_c(X_k̄; G)`,
  naturally in the sheaf `G`.
* `ZhangWeilII.openPushforwardSheafTruncLEMap`: the map
  `H^i_c(X_k̄; G) ⟶ H^i_c(X_k̄; τ_{≤ 0} Rj_*j^*G)`, naturally in the sheaf `G`.
* `ZhangWeilII.truncLETowerMap`, `ZhangWeilII.truncLETowerIso`: the map of inverse systems
  `(H^i_c(X_k̄; Fₙ))ₙ ⟶ (H^i_c(X_k̄; τ_{≤ 0} Rj_*j^*Fₙ))ₙ`, and the isomorphism of inverse systems
  that it defines when the units `Fₙ ⟶ j_*j⁻¹Fₙ` are isomorphisms.

## Main results

* `ZhangWeilII.geometricOpenPushforwardSystemMap_frobenius`: the first map of (†) commutes with
  the geometric Frobenius.
* `ZhangWeilII.quasiIsoAt_openPushforwardAugmentation_app_of_le`: the augmentation
  `G[0] ⟶ Rj_*j^*G` is an isomorphism on cohomology in degrees `≤ 0` if the unit `G ⟶ j_*j⁻¹G` is
  an isomorphism.
* `ZhangWeilII.truncLETowerIso_hom_ι`: under `truncLETowerIso`, the map
  `H^i_c(X_k̄; τ_{≤ 0} K) ⟶ H^i_c(X_k̄; K)` of the truncation sequence is the first map of (†).
* `ZhangWeilII.truncLETowerIso_hom_frobenius`, `ZhangWeilII.truncLETowerIso_inv_frobenius`:
  `truncLETowerIso` commutes with the geometric Frobenius.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-! ### The truncation `τ_{≤ 0} Rj_*j^*F`, for sheaves -/

section Sheaf

variable (Λ : Type) [Ring Λ] {k : Type u} [Field k] [Fintype k] {X U : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar] (jU : U ⟶ X) [IsOpenImmersion jU]
  (R : CochainComplex.Plus (EtaleModules.{u, 0} Λ U) ⥤
    CochainComplex.Plus (EtaleModules.{u, 0} Λ U)) (α : 𝟭 _ ⟶ R)

/-- A sheaf placed in degree `0`, as a bounded below complex, has no cohomology in positive
degrees. -/
instance isLE_sheafSingleComplex_obj (F : EtaleModules.{u, 0} Λ X) :
    ((sheafSingleComplex Λ).obj F).obj.IsLE 0 :=
  inferInstanceAs (CochainComplex.IsLE
    ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F) 0)

/-- A sheaf placed in degree `0`, as a bounded below complex, has no cohomology in negative
degrees. -/
instance isGE_sheafSingleComplex_obj (F : EtaleModules.{u, 0} Λ X) :
    ((sheafSingleComplex Λ).obj F).obj.IsGE 0 :=
  inferInstanceAs (CochainComplex.IsGE
    ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F) 0)

/-- **`H^i_c(X_k̄; τ_{≤ 0}(F[0])) ≅ H^i_c(X_k̄; F)`**, naturally in the sheaf `F` of `Λ`-modules on
`X_étale`: the isomorphism induced by the inclusion `τ_{≤ 0}(F[0]) ⟶ F[0]`, which is a
quasi-isomorphism (`ZhangWeilII.compactSupportTruncLEι` at the complex `F[0]`). -/
def compactSupportSheafTruncLEIso (i : ℤ) :
    sheafSingleComplex Λ ⋙ compactSupportTruncLEHomology Λ f j kbar 0 i ≅
      compactSupportSheafCohomology Λ f j kbar i :=
  haveI : ∀ F : EtaleModules.{u, 0} Λ X,
      IsIso ((compactSupportTruncLEι Λ f j kbar 0 i).app ((sheafSingleComplex Λ).obj F)) :=
    fun F => isIso_compactSupportTruncLEι_app Λ f j kbar 0 i ((sheafSingleComplex Λ).obj F)
  NatIso.ofComponents
    (fun F => asIso ((compactSupportTruncLEι Λ f j kbar 0 i).app ((sheafSingleComplex Λ).obj F)))
    (fun g => (compactSupportTruncLEι Λ f j kbar 0 i).naturality ((sheafSingleComplex Λ).map g))

variable (hα : ∀ K, QuasiIso (α.app K).hom) (hR : ∀ K n, Injective ((R.obj K).obj.X n))

include hα hR in
/-- **If the unit `F ⟶ j_*j⁻¹F` is an isomorphism, the augmentation `F[0] ⟶ Rj_*j^*F` induces an
isomorphism on the cohomology sheaves in degrees `≤ 0`**: in degree `0` this is
`quasiIsoAt_openPushforwardAugmentation_app_zero_iff`, and in negative degrees both complexes have
no cohomology. Hence the augmentation induces a quasi-isomorphism
`τ_{≤ 0}(F[0]) ⟶ τ_{≤ 0} Rj_*j^*F`. -/
theorem quasiIsoAt_openPushforwardAugmentation_app_of_le (F : EtaleModules.{u, 0} Λ X)
    (hF : IsIso ((etaleModuleRestrictionDirectImageAdj.{u, 0} Λ jU).unit.app F)) (m : ℤ)
    (hm : m ≤ 0) : QuasiIsoAt ((openPushforwardAugmentation Λ jU R α).app F).hom m := by
  obtain rfl | hm' := hm.eq_or_lt
  · exact (quasiIsoAt_openPushforwardAugmentation_app_zero_iff Λ jU R α hα hR F).2 hF
  · have := isGE_openPushforwardComplex_obj Λ jU R α hα hR F
    exact (quasiIsoAt_iff_exactAt _ m
      (((sheafSingleComplex Λ).obj F).obj.exactAt_of_isGE 0 m hm')).2
      (((openPushforwardComplex Λ jU R).obj F).obj.exactAt_of_isGE 0 m hm')

/-- **The map `H^i_c(X_k̄; F) ⟶ H^i_c(X_k̄; τ_{≤ 0} Rj_*j^*F)`**, naturally in the sheaf `F` of
`Λ`-modules on `X_étale`: the inverse of the isomorphism
`H^i_c(X_k̄; τ_{≤ 0}(F[0])) ≅ H^i_c(X_k̄; F)` followed by the map induced by the augmentation
`F[0] ⟶ Rj_*j^*F` on the truncations `τ_{≤ 0}`. -/
def openPushforwardSheafTruncLEMap (i : ℤ) :
    compactSupportSheafCohomology Λ f j kbar i ⟶
      openPushforwardComplex Λ jU R ⋙ compactSupportTruncLEHomology Λ f j kbar 0 i :=
  (compactSupportSheafTruncLEIso Λ f j kbar i).inv ≫
    Functor.whiskerRight (openPushforwardAugmentation Λ jU R α)
      (compactSupportTruncLEHomology Λ f j kbar 0 i)

omit [Fintype k] in
/-- The map `H^i_c(X_k̄; F) ⟶ H^i_c(X_k̄; τ_{≤ 0} Rj_*j^*F)` followed by the map
`H^i_c(X_k̄; τ_{≤ 0} Rj_*j^*F) ⟶ H^i_c(X_k̄; Rj_*j^*F)` induced by the inclusion of the truncation
is the map `H^i_c(X_k̄; F) ⟶ H^i_c(X_k̄; Rj_*j^*F)` induced by the augmentation: the first map of
the exact sequence (†), at the level of sheaves. -/
theorem openPushforwardSheafTruncLEMap_ι (i : ℤ) :
    openPushforwardSheafTruncLEMap Λ f j kbar jU R α i ≫
        Functor.whiskerLeft (openPushforwardComplex Λ jU R)
          (compactSupportTruncLEι Λ f j kbar 0 i) =
      openPushforwardSheafCohomologyMap Λ f j kbar jU R α i := by
  refine NatTrans.ext (funext fun F => ?_)
  have h := (compactSupportTruncLEι Λ f j kbar 0 i).naturality
    ((openPushforwardAugmentation Λ jU R α).app F)
  have h' : ((compactSupportSheafTruncLEIso Λ f j kbar i).inv.app F) ≫
      (compactSupportTruncLEι Λ f j kbar 0 i).app ((sheafSingleComplex Λ).obj F) = 𝟙 _ :=
    (compactSupportSheafTruncLEIso Λ f j kbar i).inv_hom_id_app F
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans (Category.id_comp _))))

omit [Fintype k] in
include hα hR in
/-- **If the unit `F ⟶ j_*j⁻¹F` is an isomorphism, then
`H^i_c(X_k̄; F) ⟶ H^i_c(X_k̄; τ_{≤ 0} Rj_*j^*F)` is an isomorphism**, for a functorial injective
resolution `R`. -/
theorem isIso_openPushforwardSheafTruncLEMap_app (i : ℤ) (F : EtaleModules.{u, 0} Λ X)
    (hF : IsIso ((etaleModuleRestrictionDirectImageAdj.{u, 0} Λ jU).unit.app F)) :
    IsIso ((openPushforwardSheafTruncLEMap Λ f j kbar jU R α i).app F) := by
  have h := isIso_compactSupportTruncLEHomology_map Λ f j kbar 0 i
    ((openPushforwardAugmentation Λ jU R α).app F)
    (quasiIsoAt_openPushforwardAugmentation_app_of_le Λ jU R α hα hR F hF)
  exact IsIso.comp_isIso'
    (inferInstance : IsIso ((compactSupportSheafTruncLEIso Λ f j kbar i).inv.app F)) h

variable (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- The isomorphism `H^i_c(X_k̄; τ_{≤ 0}(F[0])) ≅ H^i_c(X_k̄; F)` commutes with the geometric
Frobenius. -/
theorem compactSupportSheafTruncLEIso_hom_frobenius (i : ℤ) :
    Functor.whiskerLeft (sheafSingleComplex Λ)
        (compactSupportFrobeniusAlong Λ f j kbar p q hcard (plusTruncLEFunctor 0) i) ≫
        (compactSupportSheafTruncLEIso Λ f j kbar i).hom =
      (compactSupportSheafTruncLEIso Λ f j kbar i).hom ≫
        compactSupportSheafFrobenius Λ f j kbar p q hcard i :=
  NatTrans.ext (funext fun F => congrArg (fun t => t.app ((sheafSingleComplex Λ).obj F))
    (compactSupportTruncLEι_frobenius Λ f j kbar p q hcard 0 i))

/-- **The map `H^i_c(X_k̄; F) ⟶ H^i_c(X_k̄; τ_{≤ 0} Rj_*j^*F)` commutes with the geometric
Frobenius.** -/
theorem openPushforwardSheafTruncLEMap_frobenius (i : ℤ) :
    compactSupportSheafFrobenius Λ f j kbar p q hcard i ≫
        openPushforwardSheafTruncLEMap Λ f j kbar jU R α i =
      openPushforwardSheafTruncLEMap Λ f j kbar jU R α i ≫
        Functor.whiskerLeft (openPushforwardComplex Λ jU R)
          (compactSupportFrobeniusAlong Λ f j kbar p q hcard (plusTruncLEFunctor 0) i) := by
  have h₁ : compactSupportSheafFrobenius Λ f j kbar p q hcard i ≫
        (compactSupportSheafTruncLEIso Λ f j kbar i).inv =
      (compactSupportSheafTruncLEIso Λ f j kbar i).inv ≫
        Functor.whiskerLeft (sheafSingleComplex Λ)
          (compactSupportFrobeniusAlong Λ f j kbar p q hcard (plusTruncLEFunctor 0) i) := by
    rw [Iso.comp_inv_eq, Category.assoc, compactSupportSheafTruncLEIso_hom_frobenius,
      Iso.inv_hom_id_assoc]
  have h₂ : Functor.whiskerLeft (sheafSingleComplex Λ)
        (compactSupportFrobeniusAlong Λ f j kbar p q hcard (plusTruncLEFunctor 0) i) ≫
        Functor.whiskerRight (openPushforwardAugmentation Λ jU R α)
          (compactSupportTruncLEHomology Λ f j kbar 0 i) =
      Functor.whiskerRight (openPushforwardAugmentation Λ jU R α)
          (compactSupportTruncLEHomology Λ f j kbar 0 i) ≫
        Functor.whiskerLeft (openPushforwardComplex Λ jU R)
          (compactSupportFrobeniusAlong Λ f j kbar p q hcard (plusTruncLEFunctor 0) i) :=
    NatTrans.ext (funext fun F => ((compactSupportFrobeniusAlong Λ f j kbar p q hcard
      (plusTruncLEFunctor 0) i).naturality ((openPushforwardAugmentation Λ jU R α).app F)).symm)
  rw [openPushforwardSheafTruncLEMap, ← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

end Sheaf

/-! ### The first term of the exact sequence (†), for `ℓ`-adic sheaves -/

section LAdic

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
  [IsNoetherian X.1] {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  {U : Scheme.{u}} (jU : U ⟶ X.1) [IsOpenImmersion jU]
  (R : CochainComplex.Plus (EtaleModules.{u, 0} ℤ_[ℓ] U) ⥤
    CochainComplex.Plus (EtaleModules.{u, 0} ℤ_[ℓ] U)) (α : 𝟭 _ ⟶ R)
  (hα : ∀ K, QuasiIso (α.app K).hom) (hR : ∀ K n, Injective ((R.obj K).obj.X n))
  (F : LAdicSheaf.{u, u + 1} B X ℓ)
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- **The first map of the exact sequence (†) on inverse systems**: the map
`(H^i_c(X_k̄; Fₙ))ₙ ⟶ (H^i_c(X_k̄; Rj_*j^*Fₙ))ₙ` induced by the augmentations `Fₙ[0] ⟶ Rj_*j^*Fₙ`,
from the inverse system of the compactly supported cohomology of the levels of the `ℓ`-adic sheaf
`F` of the Stacks Project in Lean. The map `ZhangWeilII.openPushforwardCohomologyMap` is the map
it induces on the rational limits. -/
def geometricOpenPushforwardSystemMap (i : ℤ) :
    LAdicSheaf.geometricCompactlySupportedCohomologySystem B X ℓ f j kbar F i ⟶
      openPushforwardSystem B X ℓ f j kbar jU R F i :=
  (LAdicSheaf.padicTowerCohomologyIso B X ℓ f j kbar F i).inv ≫
    Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F)
      (openPushforwardSheafCohomologyMap ℤ_[ℓ] f j kbar jU R α i)

/-- The identification `LAdicSheaf.padicTowerCohomologyIso` commutes with the geometric Frobenius
(the version for the inverse of `LAdicSheaf.padicTowerCohomologyIso_hom_frobenius`). -/
theorem padicTowerCohomologyIso_inv_frobenius (i : ℤ) :
    LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B X ℓ f j kbar F i
        (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] f j kbar p q hcard) ≫
        (LAdicSheaf.padicTowerCohomologyIso B X ℓ f j kbar F i).inv =
      (LAdicSheaf.padicTowerCohomologyIso B X ℓ f j kbar F i).inv ≫
        Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F)
          (compactSupportSheafFrobenius ℤ_[ℓ] f j kbar p q hcard i) := by
  rw [Iso.comp_inv_eq, Category.assoc,
    LAdicSheaf.padicTowerCohomologyIso_hom_frobenius B X ℓ f j kbar p q hcard F i,
    Iso.inv_hom_id_assoc]

/-- **The first map of the exact sequence (†) on inverse systems commutes with the geometric
Frobenius.** -/
theorem geometricOpenPushforwardSystemMap_frobenius (i : ℤ) :
    LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B X ℓ f j kbar F i
        (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] f j kbar p q hcard) ≫
        geometricOpenPushforwardSystemMap B X ℓ f j kbar jU R α F i =
      geometricOpenPushforwardSystemMap B X ℓ f j kbar jU R α F i ≫
        openPushforwardSystemFrobenius B X ℓ f j kbar jU R p q hcard F i := by
  have h := congrArg (Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F))
    (openPushforwardSheafCohomologyMap_frobenius ℤ_[ℓ] f j kbar jU R α p q hcard i)
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp] at h
  have h' := padicTowerCohomologyIso_inv_frobenius B X ℓ f j kbar F p q hcard i
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)))

/-- **The map of inverse systems `(H^i_c(X_k̄; Fₙ))ₙ ⟶ (H^i_c(X_k̄; τ_{≤ 0} Rj_*j^*Fₙ))ₙ`**, for an
`ℓ`-adic sheaf `F = (Fₙ)` on `X`: the map `openPushforwardSheafTruncLEMap` at the levels of `F`.
It is an isomorphism if the units `Fₙ ⟶ j_*j⁻¹Fₙ` are isomorphisms (`truncLETowerIso`). -/
def truncLETowerMap (i : ℤ) :
    LAdicSheaf.geometricCompactlySupportedCohomologySystem B X ℓ f j kbar F i ⟶
      LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R ⋙
        compactSupportTruncLEHomology ℤ_[ℓ] f j kbar 0 i :=
  (LAdicSheaf.padicTowerCohomologyIso B X ℓ f j kbar F i).inv ≫
    Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F)
      (openPushforwardSheafTruncLEMap ℤ_[ℓ] f j kbar jU R α i)

omit [Fintype k] in
/-- The map `(H^i_c(X_k̄; Fₙ))ₙ ⟶ (H^i_c(X_k̄; τ_{≤ 0} Rj_*j^*Fₙ))ₙ` followed by the first map
`H^i_c(X_k̄; τ_{≤ 0} K) ⟶ H^i_c(X_k̄; K)` of the long exact sequence of the truncation sequence of
the complexes `K = Rj_*j^*Fₙ` is the first map of the exact sequence (†). -/
theorem truncLETowerMap_ι (i : ℤ) :
    truncLETowerMap B X ℓ f j kbar jU R α F i ≫
        Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R)
          (compactSupportTruncLEι ℤ_[ℓ] f j kbar 0 i) =
      geometricOpenPushforwardSystemMap B X ℓ f j kbar jU R α F i := by
  have h := congrArg (Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F))
    (openPushforwardSheafTruncLEMap_ι ℤ_[ℓ] f j kbar jU R α i)
  rw [Functor.whiskerLeft_comp] at h
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)

/-- The map `(H^i_c(X_k̄; Fₙ))ₙ ⟶ (H^i_c(X_k̄; τ_{≤ 0} Rj_*j^*Fₙ))ₙ` commutes with the geometric
Frobenius. -/
theorem truncLETowerMap_frobenius (i : ℤ) :
    LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B X ℓ f j kbar F i
        (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] f j kbar p q hcard) ≫
        truncLETowerMap B X ℓ f j kbar jU R α F i =
      truncLETowerMap B X ℓ f j kbar jU R α F i ≫
        Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R)
          (compactSupportFrobeniusAlong ℤ_[ℓ] f j kbar p q hcard (plusTruncLEFunctor 0) i) := by
  have h := congrArg (Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F))
    (openPushforwardSheafTruncLEMap_frobenius ℤ_[ℓ] f j kbar jU R α p q hcard i)
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp] at h
  have h' := padicTowerCohomologyIso_inv_frobenius B X ℓ f j kbar F p q hcard i
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)))

variable (hP0 : ∀ a : ℕᵒᵖ, IsIso ((etaleModuleRestrictionDirectImageAdj.{u, 0} ℤ_[ℓ] jU).unit.app
  ((LAdicSheaf.padicTower B X ℓ F).obj a)))

omit [Fintype k] in
include hα hR hP0 in
/-- If the units `Fₙ ⟶ j_*j⁻¹Fₙ` are isomorphisms at all the levels of the `ℓ`-adic sheaf `F`,
the map `(H^i_c(X_k̄; Fₙ))ₙ ⟶ (H^i_c(X_k̄; τ_{≤ 0} Rj_*j^*Fₙ))ₙ` is an isomorphism of inverse
systems, for a functorial injective resolution `R`. -/
theorem isIso_truncLETowerMap (i : ℤ) : IsIso (truncLETowerMap B X ℓ f j kbar jU R α F i) := by
  have h : ∀ a : ℕᵒᵖ, IsIso ((Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F)
      (openPushforwardSheafTruncLEMap ℤ_[ℓ] f j kbar jU R α i)).app a) := fun a =>
    isIso_openPushforwardSheafTruncLEMap_app ℤ_[ℓ] f j kbar jU R α hα hR i _ (hP0 a)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F)
    (openPushforwardSheafTruncLEMap ℤ_[ℓ] f j kbar jU R α i))
  exact IsIso.comp_isIso' inferInstance this

/-- **The first term of the exact sequence (†)**: if the units `Fₙ ⟶ j_*j⁻¹Fₙ` are isomorphisms
at all the levels of the `ℓ`-adic sheaf `F = (Fₙ)` (a consequence of relative purity for a lisse
sheaf and the complement `U` of a smooth divisor), the inverse system `(H^i_c(X_k̄; Fₙ))ₙ` of the
Stacks Project in Lean is isomorphic to the inverse system `(H^i_c(X_k̄; τ_{≤ 0} Rj_*j^*Fₙ))ₙ`,
the first term of the long exact sequence of the truncation sequences
`0 → τ_{≤ 0} K → K → K / τ_{≤ 0} K → 0` of the complexes `K = Rj_*j^*Fₙ`. Here `R` is a functorial
injective resolution of the bounded below complexes on `U`. -/
def truncLETowerIso (i : ℤ) :
    LAdicSheaf.geometricCompactlySupportedCohomologySystem B X ℓ f j kbar F i ≅
      LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R ⋙
        compactSupportTruncLEHomology ℤ_[ℓ] f j kbar 0 i :=
  haveI := isIso_truncLETowerMap B X ℓ f j kbar jU R α hα hR F hP0 i
  asIso (truncLETowerMap B X ℓ f j kbar jU R α F i)

omit [Fintype k] in
/-- **Under the isomorphism `truncLETowerIso`, the first map
`H^i_c(X_k̄; τ_{≤ 0} K) ⟶ H^i_c(X_k̄; K)` of the long exact sequence of the truncation sequence of
the complexes `K = Rj_*j^*Fₙ` is the first map `H^i_c(X; F) ⟶ H^i_c(X; Rj_*j^*F)` of the exact
sequence (†).** -/
theorem truncLETowerIso_hom_ι (i : ℤ) :
    (truncLETowerIso B X ℓ f j kbar jU R α hα hR F hP0 i).hom ≫
        Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R)
          (compactSupportTruncLEι ℤ_[ℓ] f j kbar 0 i) =
      geometricOpenPushforwardSystemMap B X ℓ f j kbar jU R α F i :=
  truncLETowerMap_ι B X ℓ f j kbar jU R α F i

omit [Fintype k] in
/-- The compatibility `truncLETowerIso_hom_ι` of the isomorphism `truncLETowerIso` with the first
map of the exact sequence (†), at the level `a` of the `ℓ`-adic sheaf `F`. -/
theorem truncLETowerIso_hom_app_ι (i : ℤ) (a : ℕᵒᵖ) :
    (truncLETowerIso B X ℓ f j kbar jU R α hα hR F hP0 i).hom.app a ≫
        (compactSupportTruncLEι ℤ_[ℓ] f j kbar 0 i).app
          ((openPushforwardComplex ℤ_[ℓ] jU R).obj ((LAdicSheaf.padicTower B X ℓ F).obj a)) =
      (geometricOpenPushforwardSystemMap B X ℓ f j kbar jU R α F i).app a :=
  NatTrans.congr_app (truncLETowerIso_hom_ι B X ℓ f j kbar jU R α hα hR F hP0 i) a

/-- **The isomorphism `truncLETowerIso` commutes with the geometric Frobenius.** -/
theorem truncLETowerIso_hom_frobenius (i : ℤ) :
    LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B X ℓ f j kbar F i
        (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] f j kbar p q hcard) ≫
        (truncLETowerIso B X ℓ f j kbar jU R α hα hR F hP0 i).hom =
      (truncLETowerIso B X ℓ f j kbar jU R α hα hR F hP0 i).hom ≫
        Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R)
          (compactSupportFrobeniusAlong ℤ_[ℓ] f j kbar p q hcard (plusTruncLEFunctor 0) i) :=
  truncLETowerMap_frobenius B X ℓ f j kbar jU R α F p q hcard i

/-- The inverse of the isomorphism `truncLETowerIso` commutes with the geometric Frobenius. -/
theorem truncLETowerIso_inv_frobenius (i : ℤ) :
    Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R)
        (compactSupportFrobeniusAlong ℤ_[ℓ] f j kbar p q hcard (plusTruncLEFunctor 0) i) ≫
        (truncLETowerIso B X ℓ f j kbar jU R α hα hR F hP0 i).inv =
      (truncLETowerIso B X ℓ f j kbar jU R α hα hR F hP0 i).inv ≫
        LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B X ℓ f j kbar F i
          (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] f j kbar p q hcard) := by
  rw [Iso.comp_inv_eq, Category.assoc, truncLETowerIso_hom_frobenius, Iso.inv_hom_id_assoc]

end LAdic

end ZhangWeilII
