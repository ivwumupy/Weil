module

public import ZhangWeilII.Gysin.OpenPushforward
public import ZhangWeilII.Gysin.ComplexLongExact

/-!
# The third term of the exact sequence (†): `H^m_c(X; τ_{≥ 1} Rj_*j^*F) = H^{m-1}_c(Y; i^*F(-1))`

In Section 2 of D. Zhang, *On an elementary proof of Weil II*, the long exact sequence

`⋯ → H^m_c(X; F) → H^m_c(X; Rj_*j^*F) → H^{m-1}_c(Y; i^*F(-1)) → H^{m+1}_c(X; F) → ⋯` (†)

is attached to a smooth divisor `i : Y ⟶ X` with open complement `j : U ⟶ X`. At the finite
levels `Fₙ` of the `ℓ`-adic sheaf `F` it is the long exact sequence of the truncation triangle
`τ_{≤ 0} K → K → τ_{≥ 1} K` of the complex `K = Rj_*j^*Fₙ`
(`ZhangWeilII.openPushforwardComplex`, `ZhangWeilII.compactSupportToTruncGE`,
`ZhangWeilII.compactSupportTruncGEδ`). This file identifies its third term: under the two
statements of relative purity

* (P2) `R^r j_*(j⁻¹Fₙ) = 0` for `r ≥ 2`,
* (P1) `R¹j_*(j⁻¹Fₙ) ≅ i_* Gₙ`, as inverse systems of sheaves, for an `ℓ`-adic sheaf `G` on `Y`
  (in the application `G = i^*F(-1)`, see `ZhangWeilII.nonempty_purityTower_iso_twistNegOne`),

the inverse system `n ↦ H^m_c(X_k̄; τ_{≥ 1} Rj_*j^*Fₙ)` is isomorphic to the inverse system
`n ↦ H^{m-1}_c(Y_k̄; Gₙ)` whose rational limit is the group `H^{m-1}_c(Y_k̄; G)` of the Stacks
Project in Lean, and the isomorphism commutes with the geometric Frobenius.

## Main definitions

* `ZhangWeilII.truncGETowerIso`: the isomorphism of inverse systems
  `H^m_c(X_k̄; τ_{≥ 1} Rj_*j^*Fₙ) ≅ H^{m'}_c(Y_k̄; Gₙ)` for `m' + 1 = m`. It is the composite of
  * `ZhangWeilII.openPushforwardGradedToTruncIso`: `τ_{≥ 1} K` is `ℋ¹(K)` placed in degree `1`
    when `K` has no cohomology in degrees `≥ 2`, which is (P2) for `K = Rj_*j^*Fₙ`;
  * `ZhangWeilII.openPushforwardGradedTowerIso`: `H^m_c` of `ℋ¹(K)` placed in degree `1` is
    `H^{m'}_c(X_k̄; ℋ¹(K))`, and `ℋ¹(Rj_*j^*Fₙ) = R¹j_*(j⁻¹Fₙ) ≅ i_*Gₙ` by (P1);
  * `ZhangWeilII.closedTowerCohomologyIso`: `H^{m'}_c(X_k̄; i_*Gₙ) = H^{m'}_c(Y_k̄; Gₙ)`.

## Main results

* `ZhangWeilII.isLE_openPushforwardComplex_obj`: the complex `Rj_*j^*F` has no cohomology in the
  degrees `r > n` in which `R^r j_*(j⁻¹F)` vanishes.
* `ZhangWeilII.truncGETowerIso_hom_frobenius`: the isomorphism `truncGETowerIso` commutes with
  the geometric Frobenius; `openPushforwardGradedToTruncIso_hom_frobenius`,
  `openPushforwardGradedTowerIso_hom_frobenius` and `closedTowerCohomologyIso_hom_frobenius` are
  the corresponding statements for its three factors.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-! ### Composition of equivariant maps -/

section Equivariant

variable {C : Type*} [Category* C] {A₁ A₂ A₃ : C} {a₁ : A₁ ⟶ A₁} {a₂ : A₂ ⟶ A₂} {a₃ : A₃ ⟶ A₃}

/-- A composite of maps commuting with given endomorphisms commutes with them. -/
private theorem comp_comm_of_comm {u : A₁ ⟶ A₂} {v : A₂ ⟶ A₃} (h₁ : a₁ ≫ u = u ≫ a₂)
    (h₂ : a₂ ≫ v = v ≫ a₃) : a₁ ≫ u ≫ v = (u ≫ v) ≫ a₃ := by
  rw [reassoc_of% h₁, h₂, Category.assoc]

/-- The inverse of an isomorphism commuting with given endomorphisms commutes with them. -/
private theorem inv_comm_of_hom_comm (u : A₁ ≅ A₂) (h : a₁ ≫ u.hom = u.hom ≫ a₂) :
    a₂ ≫ u.inv = u.inv ≫ a₁ := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

end Equivariant

/-! ### The cohomological amplitude of the complex `Rj_*j^*F` -/

section Complex

variable (Λ : Type) [Ring Λ] {X U : Scheme.{u}} (jU : U ⟶ X) [IsOpenImmersion jU]
  (R : CochainComplex.Plus (EtaleModules.{u, 0} Λ U) ⥤
    CochainComplex.Plus (EtaleModules.{u, 0} Λ U)) (α : 𝟭 _ ⟶ R)
  (hα : ∀ K, QuasiIso (α.app K).hom) (hR : ∀ K n, Injective ((R.obj K).obj.X n))

include hα hR in
/-- **The complex `Rj_*j^*F` has no cohomology above the degree `n`** if the higher direct images
`R^r j_*(j⁻¹F)` vanish for `r > n`. -/
theorem isLE_openPushforwardComplex_obj (F : EtaleModules.{u, 0} Λ X) (n : ℤ)
    (h : ∀ r : ℕ, n < (r : ℤ) →
      IsZero (((etaleModuleDirectImage.{u, 0} Λ jU).rightDerived r).obj
        ((etaleModuleRestriction.{u, 0} Λ jU).obj F))) :
    ((openPushforwardComplex Λ jU R).obj F).obj.IsLE n := by
  have h0 := isGE_openPushforwardComplex_obj Λ jU R α hα hR F
  rw [CochainComplex.isLE_iff]
  intro i hi
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  by_cases hi0 : 0 ≤ i
  · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    exact IsZero.of_iso (h r hi)
      ((openPushforwardComplexHomologyIso Λ jU R α hα hR r).app F)
  · exact ((openPushforwardComplex Λ jU R).obj F).obj.isZero_of_isGE 0 i (by omega)

end Complex

/-! ### The identification of the third term, for `ℓ`-adic sheaves -/

section LAdic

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
  {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  {U : Scheme.{u}} (jU : U ⟶ X.1) [IsOpenImmersion jU]
  (R : CochainComplex.Plus (EtaleModules.{u, 0} ℤ_[ℓ] U) ⥤
    CochainComplex.Plus (EtaleModules.{u, 0} ℤ_[ℓ] U))
  (α : 𝟭 _ ⟶ R) (hα : ∀ K, QuasiIso (α.app K).hom) (hR : ∀ K n, Injective ((R.obj K).obj.X n))
  (F : LAdicSheaf.{u, u + 1} B X ℓ) (i : Y ⟶ X) [IsClosedImmersion (B.inclusion.map i)]
  (G : LAdicSheaf.{u, u + 1} B Y ℓ)
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

  (hP2 : ∀ (a : ℕᵒᵖ) (r : ℕ), 2 ≤ r →
    IsZero (((etaleModuleDirectImage.{u, 0} ℤ_[ℓ] jU).rightDerived r).obj
      ((etaleModuleRestriction.{u, 0} ℤ_[ℓ] jU).obj ((LAdicSheaf.padicTower B X ℓ F).obj a))))
  (e : LAdicSheaf.padicTower B X ℓ F ⋙ etaleModuleRestriction.{u, 0} ℤ_[ℓ] jU ⋙
      (etaleModuleDirectImage.{u, 0} ℤ_[ℓ] jU).rightDerived 1 ≅
    LAdicSheaf.padicTower B Y ℓ G ⋙ etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i))

include hα hR hP2 in
/-- Under (P2), the complexes `Rj_*j^*Fₙ` attached to the levels of the `ℓ`-adic sheaf `F` have
no cohomology in degrees `≥ 2`. -/
theorem isLE_one_openPushforwardComplex_padicTower_obj (a : ℕᵒᵖ) :
    ((openPushforwardComplex ℤ_[ℓ] jU R).obj ((LAdicSheaf.padicTower B X ℓ F).obj a)).obj.IsLE 1 :=
  isLE_openPushforwardComplex_obj ℤ_[ℓ] jU R α hα hR _ 1 fun r hr => hP2 a r (by omega)

omit [Fintype k] [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] in
include hα hR hP2 in
/-- Under (P2), the map `H^m_c(X_k̄; τ_{≤ 1} τ_{≥ 1} Rj_*j^*Fₙ) ⟶ H^m_c(X_k̄; τ_{≥ 1} Rj_*j^*Fₙ)`
of inverse systems is an isomorphism. -/
theorem isIso_openPushforwardGradedToTrunc (m : ℤ) :
    IsIso (Functor.whiskerLeft
      (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R)
      (compactSupportGradedToTrunc ℤ_[ℓ] f j kbar 1 m)) := by
  have : ∀ a, IsIso ((Functor.whiskerLeft
      (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R)
      (compactSupportGradedToTrunc ℤ_[ℓ] f j kbar 1 m)).app a) := fun a => by
    have : ((LAdicSheaf.padicTower B X ℓ F ⋙
        openPushforwardComplex ℤ_[ℓ] jU R).obj a).obj.IsLE 1 :=
      isLE_one_openPushforwardComplex_padicTower_obj B X ℓ jU R α hα hR F hP2 a
    exact isIso_compactSupportGradedToTrunc_app ℤ_[ℓ] f j kbar 1 m _
  exact NatIso.isIso_of_isIso_app _

/-- **Under (P2), `τ_{≥ 1} Rj_*j^*Fₙ` is its cohomology sheaf in degree `1`, placed in
degree `1`**: the isomorphism of inverse systems
`H^m_c(X_k̄; τ_{≤ 1} τ_{≥ 1} Rj_*j^*Fₙ) ≅ H^m_c(X_k̄; τ_{≥ 1} Rj_*j^*Fₙ)` induced by the maps
`τ_{≤ 1} τ_{≥ 1} K ⟶ τ_{≥ 1} K` (`Stacks.EtaleCohomology.compactSupportGradedToTrunc`). -/
def openPushforwardGradedToTruncIso (m : ℤ) :
    (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R) ⋙
        compactSupportGradedHomology ℤ_[ℓ] f j kbar 1 m ≅
      (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R) ⋙
        compactSupportTruncHomology ℤ_[ℓ] f j kbar 1 m :=
  haveI := isIso_openPushforwardGradedToTrunc B X ℓ f j kbar jU R α hα hR F hP2 m
  asIso (Functor.whiskerLeft
    (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R)
    (compactSupportGradedToTrunc ℤ_[ℓ] f j kbar 1 m))

omit [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] in
/-- The isomorphism `openPushforwardGradedToTruncIso` commutes with the geometric Frobenius. -/
theorem openPushforwardGradedToTruncIso_hom_frobenius (m : ℤ) :
    Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R)
        (compactSupportFrobeniusAlong ℤ_[ℓ] f j kbar p q hcard
          (CochainComplex.Plus.gradedFunctor 1) m) ≫
        (openPushforwardGradedToTruncIso B X ℓ f j kbar jU R α hα hR F hP2 m).hom =
      (openPushforwardGradedToTruncIso B X ℓ f j kbar jU R α hα hR F hP2 m).hom ≫
        Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R)
          (compactSupportFrobeniusAlong ℤ_[ℓ] f j kbar p q hcard
            (CochainComplex.Plus.truncGEFunctor 1) m) := by
  have h := congrArg (Functor.whiskerLeft
      (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R))
    (compactSupportGradedToTrunc_frobenius ℤ_[ℓ] f j kbar p q hcard 1 m)
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp] at h
  exact h

/-- **Under (P1), the graded piece of degree `1` of `Rj_*j^*Fₙ` is `i_*Gₙ` placed in
degree `1`**: the isomorphism of inverse systems
`H^m_c(X_k̄; τ_{≤ 1} τ_{≥ 1} Rj_*j^*Fₙ) ≅ H^{m'}_c(X_k̄; i_*Gₙ)` for `m' + 1 = m`, composed of
`Stacks.EtaleCohomology.compactSupportGradedHomologyIso` (the graded piece of a complex `K` is
`ℋ¹(K)` placed in degree `1`), of `openPushforwardComplexHomologyIso`
(`ℋ¹(Rj_*j^*Fₙ) = R¹j_*(j⁻¹Fₙ)`) and of the isomorphism `e` of (P1). -/
def openPushforwardGradedTowerIso (m m' : ℤ) (h : m' + 1 = m) :
    (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R) ⋙
        compactSupportGradedHomology ℤ_[ℓ] f j kbar 1 m ≅
      (LAdicSheaf.padicTower B Y ℓ G ⋙
          etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i)) ⋙
        compactSupportSheafCohomology ℤ_[ℓ] f j kbar m' :=
  Functor.isoWhiskerLeft (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R)
      (compactSupportGradedHomologyIso ℤ_[ℓ] f j kbar 1 m m'
        (neg_add_eq_iff_eq_add.2 (h.symm.trans (add_comm m' 1)))) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (LAdicSheaf.padicTower B X ℓ F)
        (openPushforwardComplexHomologyIso ℤ_[ℓ] jU R α hα hR 1) ≪≫ e)
      (compactSupportSheafCohomology ℤ_[ℓ] f j kbar m')

omit [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  [IsClosedImmersion (B.inclusion.map i)] in
/-- The isomorphism `openPushforwardGradedTowerIso` commutes with the geometric Frobenius. -/
theorem openPushforwardGradedTowerIso_hom_frobenius (m m' : ℤ) (h : m' + 1 = m) :
    Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R)
        (compactSupportFrobeniusAlong ℤ_[ℓ] f j kbar p q hcard
          (CochainComplex.Plus.gradedFunctor 1) m) ≫
        (openPushforwardGradedTowerIso B X Y ℓ f j kbar jU R α hα hR F i G e m m' h).hom =
      (openPushforwardGradedTowerIso B X Y ℓ f j kbar jU R α hα hR F i G e m m' h).hom ≫
        Functor.whiskerLeft (LAdicSheaf.padicTower B Y ℓ G ⋙
            etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i))
          (compactSupportSheafFrobenius ℤ_[ℓ] f j kbar p q hcard m') := by
  have hm : -1 + m = m' := neg_add_eq_iff_eq_add.2 (h.symm.trans (add_comm m' 1))
  let W := LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R
  let θ := Functor.isoWhiskerLeft (LAdicSheaf.padicTower B X ℓ F)
    (openPushforwardComplexHomologyIso ℤ_[ℓ] jU R α hα hR 1) ≪≫ e
  have h₁ := congrArg (Functor.whiskerLeft W)
    (compactSupportGradedHomologyIso_hom_frobenius ℤ_[ℓ] f j kbar p q hcard 1 m m' hm)
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp] at h₁
  have h₂ : Functor.whiskerLeft W
        (Functor.whiskerLeft (CochainComplex.Plus.ι (EtaleModules.{u, 0} ℤ_[ℓ] X.1) ⋙
          HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 1)
          (compactSupportFrobeniusAlong ℤ_[ℓ] f j kbar p q hcard
            ((Stacks.DerivedIndexing.cplusSingleFunctors (EtaleModules.{u, 0} ℤ_[ℓ] X.1)).functor 0)
            m')) ≫
      (Functor.isoWhiskerRight θ (compactSupportSheafCohomology ℤ_[ℓ] f j kbar m')).hom =
      (Functor.isoWhiskerRight θ (compactSupportSheafCohomology ℤ_[ℓ] f j kbar m')).hom ≫
        Functor.whiskerLeft (LAdicSheaf.padicTower B Y ℓ G ⋙
            etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i))
          (compactSupportSheafFrobenius ℤ_[ℓ] f j kbar p q hcard m') :=
    NatTrans.ext (funext fun a => ((compactSupportSheafFrobenius ℤ_[ℓ] f j kbar p q hcard
      m').naturality (θ.hom.app a)).symm)
  change _ ≫ ((Functor.isoWhiskerLeft W
      (compactSupportGradedHomologyIso ℤ_[ℓ] f j kbar 1 m m' hm)).hom ≫ _) =
    ((Functor.isoWhiskerLeft W
      (compactSupportGradedHomologyIso ℤ_[ℓ] f j kbar 1 m m' hm)).hom ≫ _) ≫ _
  rw [Functor.isoWhiskerLeft_hom, reassoc_of% h₁, Category.assoc]
  exact congrArg _ h₂

/-- **`H^{m'}_c(X_k̄; i_*Gₙ) = H^{m'}_c(Y_k̄; Gₙ)`** for the closed immersion `i : Y ⟶ X` and the
levels of an `ℓ`-adic sheaf `G` on `Y`, as an isomorphism of inverse systems onto the system
`Stacks.EtaleCohomology.LAdicSheaf.geometricCompactlySupportedCohomologySystem` of `G` (for the
compactification of `Y` induced by that of `X`), whose rational limit is `H^{m'}_c(Y_k̄; G)`. -/
def closedTowerCohomologyIso (m' : ℤ) :
    (LAdicSheaf.padicTower B Y ℓ G ⋙
          etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i)) ⋙
        compactSupportSheafCohomology ℤ_[ℓ] f j kbar m' ≅
      LAdicSheaf.geometricCompactlySupportedCohomologySystem B Y ℓ (B.inclusion.map i ≫ f)
        (j.restrictClosed (B.inclusion.map i)) kbar G m' :=
  Functor.isoWhiskerLeft (LAdicSheaf.padicTower B Y ℓ G)
      (compactSupportSheafCohomologyRestrictClosedIso ℤ_[ℓ] f j kbar m'
        (B.inclusion.map i)).symm ≪≫
    LAdicSheaf.padicTowerCohomologyIso B Y ℓ (B.inclusion.map i ≫ f)
      (j.restrictClosed (B.inclusion.map i)) kbar G m'

omit [AlgebraicGeometry.IsNoetherian X.1] [LocallyOfFiniteType f] [IsSeparated f] in
/-- The isomorphism `closedTowerCohomologyIso` commutes with the geometric Frobenius. -/
theorem closedTowerCohomologyIso_hom_frobenius (m' : ℤ) :
    Functor.whiskerLeft (LAdicSheaf.padicTower B Y ℓ G ⋙
          etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i))
        (compactSupportSheafFrobenius ℤ_[ℓ] f j kbar p q hcard m') ≫
        (closedTowerCohomologyIso B X Y ℓ f j kbar i G m').hom =
      (closedTowerCohomologyIso B X Y ℓ f j kbar i G m').hom ≫
        LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B Y ℓ
          (B.inclusion.map i ≫ f) (j.restrictClosed (B.inclusion.map i)) kbar G m'
          (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] (B.inclusion.map i ≫ f)
            (j.restrictClosed (B.inclusion.map i)) kbar p q hcard) := by
  let rc := compactSupportSheafCohomologyRestrictClosedIso ℤ_[ℓ] f j kbar m' (B.inclusion.map i)
  have h₁ := compactSupportSheafCohomologyRestrictClosedIso_hom_frobenius ℤ_[ℓ] f j kbar m'
    (B.inclusion.map i) p q hcard
  have h₂ := LAdicSheaf.padicTowerCohomologyIso_hom_frobenius B Y ℓ (B.inclusion.map i ≫ f)
    (j.restrictClosed (B.inclusion.map i)) kbar p q hcard G m'
  have h₃ : Functor.whiskerLeft (etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i))
        (compactSupportSheafFrobenius ℤ_[ℓ] f j kbar p q hcard m') ≫ rc.inv =
      rc.inv ≫ compactSupportSheafFrobenius ℤ_[ℓ] (B.inclusion.map i ≫ f)
        (j.restrictClosed (B.inclusion.map i)) kbar p q hcard m' := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
    rfl
  have h₄ := congrArg (Functor.whiskerLeft (LAdicSheaf.padicTower B Y ℓ G)) h₃
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp] at h₄
  change Functor.whiskerLeft (LAdicSheaf.padicTower B Y ℓ G)
        (Functor.whiskerLeft (etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i))
          (compactSupportSheafFrobenius ℤ_[ℓ] f j kbar p q hcard m')) ≫
      (Functor.whiskerLeft (LAdicSheaf.padicTower B Y ℓ G) rc.inv ≫
        (LAdicSheaf.padicTowerCohomologyIso B Y ℓ (B.inclusion.map i ≫ f)
          (j.restrictClosed (B.inclusion.map i)) kbar G m').hom) =
    (Functor.whiskerLeft (LAdicSheaf.padicTower B Y ℓ G) rc.inv ≫
        (LAdicSheaf.padicTowerCohomologyIso B Y ℓ (B.inclusion.map i ≫ f)
          (j.restrictClosed (B.inclusion.map i)) kbar G m').hom) ≫ _
  rw [reassoc_of% h₄, Category.assoc]
  exact congrArg _ h₂

/-- **The third term of the exact sequence (†)**: under the two statements (P2) and (P1) of
relative purity for the levels of the `ℓ`-adic sheaf `F`, the inverse system
`n ↦ H^m_c(X_k̄; τ_{≥ 1} Rj_*j^*Fₙ)` is isomorphic to the inverse system
`n ↦ H^{m'}_c(Y_k̄; Gₙ)` of the `ℓ`-adic sheaf `G` on `Y`, for `m' + 1 = m`. It is the composite
of the inverse of `openPushforwardGradedToTruncIso`, of `openPushforwardGradedTowerIso` and of
`closedTowerCohomologyIso`. -/
def truncGETowerIso (m m' : ℤ) (h : m' + 1 = m) :
    LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R ⋙
        compactSupportTruncHomology ℤ_[ℓ] f j kbar 1 m ≅
      LAdicSheaf.geometricCompactlySupportedCohomologySystem B Y ℓ (B.inclusion.map i ≫ f)
        (j.restrictClosed (B.inclusion.map i)) kbar G m' :=
  (openPushforwardGradedToTruncIso B X ℓ f j kbar jU R α hα hR F hP2 m).symm ≪≫
    openPushforwardGradedTowerIso B X Y ℓ f j kbar jU R α hα hR F i G e m m' h ≪≫
    closedTowerCohomologyIso B X Y ℓ f j kbar i G m'

omit [LocallyOfFiniteType f] [IsSeparated f] in
/-- **The identification `H^m_c(X_k̄; τ_{≥ 1} Rj_*j^*Fₙ) ≅ H^{m'}_c(Y_k̄; Gₙ)` of the third term
of the exact sequence (†) commutes with the geometric Frobenius**: it carries the Frobenius
`π_X^*` of `RΓ_c(X_k̄, -)` to the Frobenius `π_Y^*` on the inverse system of `G`. -/
theorem truncGETowerIso_hom_frobenius (m m' : ℤ) (h : m' + 1 = m) :
    Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R)
        (compactSupportFrobeniusAlong ℤ_[ℓ] f j kbar p q hcard
          (CochainComplex.Plus.truncGEFunctor 1) m) ≫
        (truncGETowerIso B X Y ℓ f j kbar jU R α hα hR F i G hP2 e m m' h).hom =
      (truncGETowerIso B X Y ℓ f j kbar jU R α hα hR F i G hP2 e m m' h).hom ≫
        LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B Y ℓ
          (B.inclusion.map i ≫ f) (j.restrictClosed (B.inclusion.map i)) kbar G m'
          (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] (B.inclusion.map i ≫ f)
            (j.restrictClosed (B.inclusion.map i)) kbar p q hcard) :=
  comp_comm_of_comm
    (inv_comm_of_hom_comm _
      (openPushforwardGradedToTruncIso_hom_frobenius B X ℓ f j kbar jU R α hα hR F p q hcard
        hP2 m))
    (comp_comm_of_comm
      (openPushforwardGradedTowerIso_hom_frobenius B X Y ℓ f j kbar jU R α hα hR F i G p q
        hcard e m m' h)
      (closedTowerCohomologyIso_hom_frobenius B X Y ℓ f j kbar i G p q hcard m'))

omit [LocallyOfFiniteType f] [IsSeparated f] in
/-- The inverse `H^{m'}_c(Y_k̄; Gₙ) ≅ H^m_c(X_k̄; τ_{≥ 1} Rj_*j^*Fₙ)` of the identification
`truncGETowerIso` commutes with the geometric Frobenius. -/
theorem truncGETowerIso_inv_frobenius (m m' : ℤ) (h : m' + 1 = m) :
    LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B Y ℓ
          (B.inclusion.map i ≫ f) (j.restrictClosed (B.inclusion.map i)) kbar G m'
          (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] (B.inclusion.map i ≫ f)
            (j.restrictClosed (B.inclusion.map i)) kbar p q hcard) ≫
        (truncGETowerIso B X Y ℓ f j kbar jU R α hα hR F i G hP2 e m m' h).inv =
      (truncGETowerIso B X Y ℓ f j kbar jU R α hα hR F i G hP2 e m m' h).inv ≫
        Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R)
          (compactSupportFrobeniusAlong ℤ_[ℓ] f j kbar p q hcard
            (CochainComplex.Plus.truncGEFunctor 1) m) :=
  inv_comm_of_hom_comm _
    (truncGETowerIso_hom_frobenius B X Y ℓ f j kbar jU R α hα hR F i G p q hcard hP2 e m m' h)

end LAdic

end ZhangWeilII
