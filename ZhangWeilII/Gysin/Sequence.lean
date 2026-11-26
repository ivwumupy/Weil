module

public import ZhangWeilII.Gysin.TowerLeft
public import ZhangWeilII.Gysin.TowerRight
public import ZhangWeilII.Gysin.RationalLimit
public import ZhangWeilII.Gysin.ChartPurityUnit
public import ZhangWeilII.Gysin.ChartPurityClass
public import ZhangWeilII.Main.Inputs
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriekCondition
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicLowerShriekTower

/-!
# The long exact sequence (†) of relative purity

In Section 2 of D. Zhang, *On an elementary proof of Weil II*, for a lisse sheaf `𝒢` on `X = 𝔸ⁿ`,
a smooth hypersurface `i : Y → X` and the inclusion `j : U → X` of its complement, the relative
purity theorem `i^! 𝒢 ≃ i^* 𝒢[-2](-1)` and the triangle `i_* i^! 𝒢 → 𝒢 → Rj_* j^* 𝒢` give the long
exact sequence

`0 → Hⁿ_c(X; 𝒢) → Hⁿ_c(X; Rj_*j^*𝒢) → Hⁿ⁻¹_c(Y; i^*𝒢(-1)) → Hⁿ⁺¹_c(X; 𝒢) → ⋯`   (†)

of `ℚ_ℓ`-vector spaces with Frobenius-equivariant maps. This file assembles it from its pieces:

* the long exact sequence of cohomology with compact support of the truncation triangle
  `τ_{≤ 0} K → K → τ_{≥ 1} K` of the complexes `K = Rj_*j^*Fₙ` attached to the finite levels `Fₙ`
  of the `ℓ`-adic sheaf `F` (`ZhangWeilII.Gysin.ComplexLongExact`);
* the identification of its first term with `H^m_c(X_k̄; Fₙ)` (`ZhangWeilII.Gysin.TowerLeft`) and
  of its third term with `H^{m-1}_c(Y_k̄; (i^*F(-1))ₙ)` (`ZhangWeilII.Gysin.TowerRight`), which
  hold by the three statements of relative purity along a smooth divisor
  (`ZhangWeilII.Gysin.ChartPurityUnit`, `ZhangWeilII.Gysin.ChartPurityClass`);
* the passage to the limit over the levels and to `ℚ_ℓ`-coefficients
  (`ZhangWeilII.Gysin.RationalLimit`), which preserves exactness because the cohomology groups of
  the finite levels are finite.

## Main definitions

* `ZhangWeilII.gysinTowerβ`, `ZhangWeilII.gysinTowerγ`: the second and the third map of (†) on
  the inverse systems of the cohomology groups of the finite levels.
* `ZhangWeilII.towerGysinSequence`: the long exact sequence (†) of inverse systems, a
  `ZhangWeilII.TowerGysinSequence`, under the three statements of relative purity as hypotheses.
* `ZhangWeilII.purityTowerGysinSequence`: the same for a lisse sheaf `F` on `X`, a closed
  immersion `i : Y ⟶ X` with smooth local equations (`ZhangWeilII.HasSmoothLocalEquations`) and
  the open complement of `Y`, with third terms the cohomology groups of the Tate twist
  `i^*F(-1)`.
* `ZhangWeilII.gysinSequence`: **the exact sequence (†)**, an element of
  `ZhangWeilII.GysinSequenceOf`.

## Main results

* `ZhangWeilII.exact_geometricOpenPushforwardSystemMap_gysinTowerβ`,
  `ZhangWeilII.exact_gysinTowerβ_gysinTowerγ`,
  `ZhangWeilII.exact_gysinTowerγ_geometricOpenPushforwardSystemMap`: exactness of (†) at each
  finite level.
* `ZhangWeilII.gysinTowerβ_frobenius`, `ZhangWeilII.gysinTowerγ_frobenius`: the maps of (†)
  commute with the geometric Frobenius.
* `ZhangWeilII.finite_geometricCompactlySupportedCohomologySystem_obj`: the groups
  `H^m_c(X_k̄; Fₙ)` are finite.
* `ZhangWeilII.gysinSequence_weakLefschetz_iff`: the weak Lefschetz theorem (Definition 2.3) for
  the sequence (†) says that `H^{d+e}_c(X; Rj_*j^*F) = 0` for `e ≠ 0`.

## Implementation notes

The compactification of `Y` is the one induced by the compactification of `X`
(`CompactificationOf.restrictClosed`). The middle terms of the sequence are the rational limits
of the inverse systems `ZhangWeilII.openPushforwardSystem`, formed with a functorial injective
resolution `R` of the bounded below complexes on `U`, an explicit parameter.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-! ### Transport of exactness along isomorphisms -/

section Exact

variable {Λ : Type*} [Ring Λ] {A' A M M' N N' : ModuleCat.{u + 1} Λ}

/-- Exactness of `A → M → N` is preserved by precomposing the first map with an isomorphism and
postcomposing the second map with an isomorphism. -/
theorem exact_iso_comp_comp_iso {a : A ⟶ M} {b : M ⟶ N}
    (h : Function.Exact a.hom b.hom) (s : A' ⟶ A) [IsIso s] (t : N ⟶ N') [IsIso t] :
    Function.Exact (s ≫ a).hom (b ≫ t).hom := by
  intro y
  have ht : Function.Injective t.hom := (ConcreteCategory.bijective_of_isIso t).1
  have hs : Function.Surjective s.hom := (ConcreteCategory.bijective_of_isIso s).2
  constructor
  · intro hy
    have hy' : b.hom y = 0 := ht (by rw [map_zero]; exact hy)
    obtain ⟨x, rfl⟩ := (h y).1 hy'
    obtain ⟨x', rfl⟩ := hs x
    exact ⟨x', rfl⟩
  · rintro ⟨x, rfl⟩
    have h0 : b.hom (a.hom (s.hom x)) = 0 := (h _).2 ⟨_, rfl⟩
    change t.hom (b.hom (a.hom (s.hom x))) = 0
    rw [h0, map_zero]

/-- Exactness of `A → M → N` is preserved by replacing the middle term by an isomorphic one. -/
theorem exact_comp_iso_iso_comp {a : A ⟶ M} {b : M ⟶ N}
    (h : Function.Exact a.hom b.hom) (e : M ≅ M') :
    Function.Exact (a ≫ e.hom).hom (e.inv ≫ b).hom := by
  intro y
  have he : ∀ m, e.inv.hom (e.hom.hom m) = m := fun m =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) m
  have he' : ∀ m, e.hom.hom (e.inv.hom m) = m := fun m =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.inv_hom_id) m
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (h (e.inv.hom y)).1 hy
    exact ⟨x, (congrArg e.hom.hom hx).trans (he' y)⟩
  · rintro ⟨x, rfl⟩
    change b.hom (e.inv.hom (e.hom.hom (a.hom x))) = 0
    rw [he]
    exact (h _).2 ⟨x, rfl⟩

end Exact

/-- A composite of three maps commuting with given endomorphisms commutes with them. -/
theorem comp_comp_comm_of_comm {C : Type*} [Category* C] {A₁ A₂ A₃ A₄ : C} {a₁ : A₁ ⟶ A₁}
    {a₂ : A₂ ⟶ A₂} {a₃ : A₃ ⟶ A₃} {a₄ : A₄ ⟶ A₄} {u : A₁ ⟶ A₂} {v : A₂ ⟶ A₃} {w : A₃ ⟶ A₄}
    (h₁ : a₁ ≫ u = u ≫ a₂) (h₂ : a₂ ≫ v = v ≫ a₃) (h₃ : a₃ ≫ w = w ≫ a₄) :
    a₁ ≫ u ≫ v ≫ w = (u ≫ v ≫ w) ≫ a₄ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

/-! ### The long exact sequence of inverse systems -/

section Tower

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
  (hP0 : ∀ a : ℕᵒᵖ, IsIso ((etaleModuleRestrictionDirectImageAdj.{u, 0} ℤ_[ℓ] jU).unit.app
    ((LAdicSheaf.padicTower B X ℓ F).obj a)))
  (hP2 : ∀ (a : ℕᵒᵖ) (r : ℕ), 2 ≤ r →
    IsZero (((etaleModuleDirectImage.{u, 0} ℤ_[ℓ] jU).rightDerived r).obj
      ((etaleModuleRestriction.{u, 0} ℤ_[ℓ] jU).obj ((LAdicSheaf.padicTower B X ℓ F).obj a))))
  (e : LAdicSheaf.padicTower B X ℓ F ⋙ etaleModuleRestriction.{u, 0} ℤ_[ℓ] jU ⋙
      (etaleModuleDirectImage.{u, 0} ℤ_[ℓ] jU).rightDerived 1 ≅
    LAdicSheaf.padicTower B Y ℓ G ⋙ etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i))

/-- **The second map of the exact sequence (†) on inverse systems**:
`(H^m_c(X_k̄; Rj_*j^*Fₙ))ₙ ⟶ (H^{m'}_c(Y_k̄; Gₙ))ₙ` for `m' + 1 = m`, the map
`H^m_c(X_k̄; K) ⟶ H^m_c(X_k̄; τ_{≥ 1} K)` of the truncation sequence of the complexes
`K = Rj_*j^*Fₙ` followed by the identification `truncGETowerIso` of relative purity. -/
def gysinTowerβ (m m' : ℤ) (h : m' + 1 = m) :
    openPushforwardSystem B X ℓ f j kbar jU R F m ⟶
      LAdicSheaf.geometricCompactlySupportedCohomologySystem B Y ℓ (B.inclusion.map i ≫ f)
        (j.restrictClosed (B.inclusion.map i)) kbar G m' :=
  Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R)
      (compactSupportToTruncGE ℤ_[ℓ] f j kbar 1 m) ≫
    (truncGETowerIso B X Y ℓ f j kbar jU R α hα hR F i G hP2 e m m' h).hom

/-- **The third map of the exact sequence (†) on inverse systems** (the Gysin map):
`(H^m_c(Y_k̄; Gₙ))ₙ ⟶ (H^{m'}_c(X_k̄; Fₙ))ₙ` for `m + 2 = m'`, the connecting map
`H^{m+1}_c(X_k̄; τ_{≥ 1} K) ⟶ H^{m+2}_c(X_k̄; τ_{≤ 0} K)` of the truncation sequence of the
complexes `K = Rj_*j^*Fₙ`, read through the identifications `truncGETowerIso` and
`truncLETowerIso` of relative purity. -/
def gysinTowerγ (m m' : ℤ) (h : m + 2 = m') :
    LAdicSheaf.geometricCompactlySupportedCohomologySystem B Y ℓ (B.inclusion.map i ≫ f)
        (j.restrictClosed (B.inclusion.map i)) kbar G m ⟶
      LAdicSheaf.geometricCompactlySupportedCohomologySystem B X ℓ f j kbar F m' :=
  (truncGETowerIso B X Y ℓ f j kbar jU R α hα hR F i G hP2 e (m + 1) m rfl).inv ≫
    Functor.whiskerLeft (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R)
      (compactSupportTruncGEδ ℤ_[ℓ] f j kbar p q hcard 0 1 rfl (m + 1) m'
        (h ▸ add_assoc m 1 1)) ≫
    (truncLETowerIso B X ℓ f j kbar jU R α hα hR F hP0 m').inv

omit [LocallyOfFiniteType f] [IsSeparated f] in
include hP0 in
/-- **Exactness of (†) at `H^m_c(X_k̄; Rj_*j^*Fₙ)`**, at every level `n`. -/
theorem exact_geometricOpenPushforwardSystemMap_gysinTowerβ (m m' : ℤ) (h : m' + 1 = m)
    (n : ℕᵒᵖ) :
    Function.Exact ((geometricOpenPushforwardSystemMap B X ℓ f j kbar jU R α F m).app n).hom
      ((gysinTowerβ B X Y ℓ f j kbar jU R α hα hR F i G hP2 e m m' h).app n).hom := by
  have h₁ := truncLETowerIso_hom_app_ι B X ℓ f j kbar jU R α hα hR F hP0 m n
  have h₂ := exact_iso_comp_comp_iso
    (exact_compactSupportTruncLEι_toTruncGE ℤ_[ℓ] f j kbar 0 1 rfl m
      ((openPushforwardComplex ℤ_[ℓ] jU R).obj ((LAdicSheaf.padicTower B X ℓ F).obj n)))
    ((truncLETowerIso B X ℓ f j kbar jU R α hα hR F hP0 m).hom.app n)
    ((truncGETowerIso B X Y ℓ f j kbar jU R α hα hR F i G hP2 e m m' h).hom.app n)
  rw [h₁] at h₂
  exact h₂

omit [LocallyOfFiniteType f] [IsSeparated f] in
/-- **Exactness of (†) at `H^{m'}_c(Y_k̄; Gₙ)`**, at every level `n`. -/
theorem exact_gysinTowerβ_gysinTowerγ (m m' m'' : ℤ) (h : m' + 1 = m) (h' : m' + 2 = m'')
    (n : ℕᵒᵖ) :
    Function.Exact ((gysinTowerβ B X Y ℓ f j kbar jU R α hα hR F i G hP2 e m m' h).app n).hom
      ((gysinTowerγ B X Y ℓ f j kbar jU R α hα hR F i G p q hcard hP0 hP2 e m' m'' h').app
        n).hom := by
  subst h
  have h₂ := exact_compactSupportToTruncGE_δ ℤ_[ℓ] f j kbar p q hcard 0 1 rfl (m' + 1) m''
    (h' ▸ add_assoc m' 1 1)
    ((openPushforwardComplex ℤ_[ℓ] jU R).obj ((LAdicSheaf.padicTower B X ℓ F).obj n))
  have h₃ := exact_iso_comp_comp_iso h₂ (𝟙 _)
    ((truncLETowerIso B X ℓ f j kbar jU R α hα hR F hP0 m'').inv.app n)
  have h₄ := exact_comp_iso_iso_comp h₃
    ((truncGETowerIso B X Y ℓ f j kbar jU R α hα hR F i G hP2 e (m' + 1) m' rfl).app n)
  rw [Category.id_comp] at h₄
  exact h₄

omit [LocallyOfFiniteType f] [IsSeparated f] in
/-- **Exactness of (†) at `H^{m'}_c(X_k̄; Fₙ)`**, at every level `n`. -/
theorem exact_gysinTowerγ_geometricOpenPushforwardSystemMap (m m' : ℤ) (h : m + 2 = m')
    (n : ℕᵒᵖ) :
    Function.Exact
      ((gysinTowerγ B X Y ℓ f j kbar jU R α hα hR F i G p q hcard hP0 hP2 e m m' h).app n).hom
      ((geometricOpenPushforwardSystemMap B X ℓ f j kbar jU R α F m').app n).hom := by
  have h₁ := truncLETowerIso_hom_app_ι B X ℓ f j kbar jU R α hα hR F hP0 m' n
  have h₂ := exact_compactSupportTruncGEδ_ι ℤ_[ℓ] f j kbar p q hcard 0 1 rfl (m + 1) m'
    (h ▸ add_assoc m 1 1)
    ((openPushforwardComplex ℤ_[ℓ] jU R).obj ((LAdicSheaf.padicTower B X ℓ F).obj n))
  have h₃ := exact_iso_comp_comp_iso h₂
    ((truncGETowerIso B X Y ℓ f j kbar jU R α hα hR F i G hP2 e (m + 1) m rfl).inv.app n) (𝟙 _)
  have h₄ := exact_comp_iso_iso_comp h₃
    ((truncLETowerIso B X ℓ f j kbar jU R α hα hR F hP0 m').symm.app n)
  rw [Category.comp_id, Category.assoc] at h₄
  rw [← h₁]
  exact h₄

omit [LocallyOfFiniteType f] [IsSeparated f] in
/-- **The second map of the exact sequence (†) commutes with the geometric Frobenius.** -/
theorem gysinTowerβ_frobenius (m m' : ℤ) (h : m' + 1 = m) :
    openPushforwardSystemFrobenius B X ℓ f j kbar jU R p q hcard F m ≫
        gysinTowerβ B X Y ℓ f j kbar jU R α hα hR F i G hP2 e m m' h =
      gysinTowerβ B X Y ℓ f j kbar jU R α hα hR F i G hP2 e m m' h ≫
        LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B Y ℓ
          (B.inclusion.map i ≫ f) (j.restrictClosed (B.inclusion.map i)) kbar G m'
          (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] (B.inclusion.map i ≫ f)
            (j.restrictClosed (B.inclusion.map i)) kbar p q hcard) := by
  have h₁ := congrArg (Functor.whiskerLeft
      (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R))
    (compactSupportToTruncGE_frobenius ℤ_[ℓ] f j kbar p q hcard 1 m)
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp] at h₁
  have h₂ := truncGETowerIso_hom_frobenius B X Y ℓ f j kbar jU R α hα hR F i G p q hcard hP2 e
    m m' h
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

omit [LocallyOfFiniteType f] [IsSeparated f] in
/-- **The third map of the exact sequence (†), the Gysin map, commutes with the geometric
Frobenius.** -/
theorem gysinTowerγ_frobenius (m m' : ℤ) (h : m + 2 = m') :
    LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B Y ℓ
          (B.inclusion.map i ≫ f) (j.restrictClosed (B.inclusion.map i)) kbar G m
          (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] (B.inclusion.map i ≫ f)
            (j.restrictClosed (B.inclusion.map i)) kbar p q hcard) ≫
        gysinTowerγ B X Y ℓ f j kbar jU R α hα hR F i G p q hcard hP0 hP2 e m m' h =
      gysinTowerγ B X Y ℓ f j kbar jU R α hα hR F i G p q hcard hP0 hP2 e m m' h ≫
        LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B X ℓ f j kbar F m'
          (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] f j kbar p q hcard) := by
  have h₁ := truncGETowerIso_inv_frobenius B X Y ℓ f j kbar jU R α hα hR F i G p q hcard hP2 e
    (m + 1) m rfl
  have h₂ := congrArg (Functor.whiskerLeft
      (LAdicSheaf.padicTower B X ℓ F ⋙ openPushforwardComplex ℤ_[ℓ] jU R))
    (compactSupportTruncGEδ_frobenius ℤ_[ℓ] f j kbar p q hcard 0 1 rfl (m + 1) m'
      (h ▸ add_assoc m 1 1))
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp] at h₂
  have h₃ := truncLETowerIso_inv_frobenius B X ℓ f j kbar jU R α hα hR F p q hcard hP0 m'
  exact comp_comp_comm_of_comm h₁ h₂ h₃

/-- **The long exact sequence (†) of inverse systems**: for an `ℓ`-adic sheaf `F` on `X`, a closed
immersion `i : Y ⟶ X`, an open immersion `jU : U ⟶ X` and an `ℓ`-adic sheaf `G` on `Y` such that
the three statements of relative purity hold at the levels of `F` (`hP0`: `Fₙ ≅ j_*j⁻¹Fₙ`; `e`:
`R¹j_*j⁻¹Fₙ ≅ i_*Gₙ`; `hP2`: `R^r j_*j⁻¹Fₙ = 0` for `r ≥ 2`), the long exact sequence

`⋯ → H^m_c(X_k̄; Fₙ) → H^m_c(X_k̄; Rj_*j^*Fₙ) → H^{m-1}_c(Y_k̄; Gₙ) → H^{m+1}_c(X_k̄; Fₙ) → ⋯`

of inverse systems of `ℤ_ℓ`-modules, with the geometric Frobenius endomorphisms. It is the long
exact sequence of cohomology with compact support of the truncation triangles
`τ_{≤ 0} K → K → τ_{≥ 1} K` of the complexes `K = Rj_*j^*Fₙ`. -/
def towerGysinSequence :
    TowerGysinSequence
      (fun m : ℤ => LAdicSheaf.geometricCompactlySupportedCohomologySystem B X ℓ f j kbar F m)
      (fun m : ℤ => LAdicSheaf.geometricCompactlySupportedCohomologySystem B Y ℓ
        (B.inclusion.map i ≫ f) (j.restrictClosed (B.inclusion.map i)) kbar G m)
      (fun m : ℤ => LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B X ℓ f j
        kbar F m (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] f j kbar p q hcard))
      (fun m : ℤ => LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B Y ℓ
        (B.inclusion.map i ≫ f) (j.restrictClosed (B.inclusion.map i)) kbar G m
        (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] (B.inclusion.map i ≫ f)
          (j.restrictClosed (B.inclusion.map i)) kbar p q hcard)) where
  M m := openPushforwardSystem B X ℓ f j kbar jU R F m
  F m := openPushforwardSystemFrobenius B X ℓ f j kbar jU R p q hcard F m
  α m := geometricOpenPushforwardSystemMap B X ℓ f j kbar jU R α F m
  β m m' h := gysinTowerβ B X Y ℓ f j kbar jU R α hα hR F i G hP2 e m m' h
  γ m m' h := gysinTowerγ B X Y ℓ f j kbar jU R α hα hR F i G p q hcard hP0 hP2 e m m' h
  α_comp m := geometricOpenPushforwardSystemMap_frobenius B X ℓ f j kbar jU R α F p q hcard m
  β_comp m m' h :=
    gysinTowerβ_frobenius B X Y ℓ f j kbar jU R α hα hR F i G p q hcard hP2 e m m' h
  γ_comp m m' h :=
    gysinTowerγ_frobenius B X Y ℓ f j kbar jU R α hα hR F i G p q hcard hP0 hP2 e m m' h
  exact_α_β m m' h n := exact_geometricOpenPushforwardSystemMap_gysinTowerβ B X Y ℓ f j kbar jU
    R α hα hR F i G hP0 hP2 e m m' h n
  exact_β_γ m m' m'' h h' n := exact_gysinTowerβ_gysinTowerγ B X Y ℓ f j kbar jU R α hα hR F i
    G p q hcard hP0 hP2 e m m' m'' h h' n
  exact_γ_α m m' h n := exact_gysinTowerγ_geometricOpenPushforwardSystemMap B X Y ℓ f j kbar jU
    R α hα hR F i G p q hcard hP0 hP2 e m m' h n

end Tower

/-! ### Finiteness of the cohomology of the finite levels -/

section Finite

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
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  [IsAlgClosure k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
  (hℓ : ℓ ≠ p) (F : LAdicSheaf.{u, u + 1} B X ℓ)

include hcard hℓ in
/-- **The groups `H^m_c(X_k̄; Fₙ)` are finite**, for the levels `Fₙ` of an `ℓ`-adic sheaf `F` on a
scheme `X` separated of finite type over a finite field `k` of characteristic `p ≠ ℓ` (Stacks
Tag 03V3 with torsion coefficients: the levels are constructible sheaves killed by a power of
`ℓ`). -/
theorem finite_geometricCompactlySupportedCohomologySystem_obj (m : ℤ) (n : ℕᵒᵖ) :
    Finite ((LAdicSheaf.geometricCompactlySupportedCohomologySystem B X ℓ f j kbar F m).obj n) := by
  have h : Finite ((compactSupportSheafCohomology ℤ_[ℓ] f j kbar m).obj
      ((LAdicSheaf.padicTower B X ℓ F).obj n)) :=
    LAdicSheaf.torsionCompactSupportFinitenessInput B ℓ k kbar p q hcard hℓ X f j _
      (LAdicSheaf.isConstructibleEtaleModule_padicTower F n.unop)
      ⟨n.unop + 1, LAdicSheaf.padicTower_annihilated B X ℓ F n.unop⟩ m
  exact @Finite.of_equiv _ _ h
    ((LAdicSheaf.padicTowerCohomologyIso B X ℓ f j kbar F m).app n).toLinearEquiv.toEquiv

end Finite

/-- A closed immersion followed by a morphism locally of finite type is locally of finite type
(instance search times out on this). -/
theorem locallyOfFiniteType_closedImmersion_comp {X Y S : Scheme.{u}} (i : X ⟶ Y) (g : Y ⟶ S)
    [IsClosedImmersion i] [LocallyOfFiniteType g] : LocallyOfFiniteType (i ≫ g) :=
  MorphismProperty.comp_mem @LocallyOfFiniteType i g
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType i).mp
      ((IsClosedImmersion.iff_isFinite_and_mono i).mp ‹_›).1).2 ‹_›

/-! ### The exact sequence (†) for a smooth divisor -/

section Purity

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
  {k : Type u} [Field k] [Fintype k] (fX : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType fX]
  [QuasiCompact fX] [IsSeparated fX] (i : Y ⟶ X) [IsClosedImmersion (B.inclusion.map i)]
  (jX : CompactificationOf (Over.mk fX)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q) [NeZero (ℓ : k)]
  {U : Scheme.{u}} (jU : U ⟶ X.1) [IsOpenImmersion jU]
  (R : CochainComplex.Plus (EtaleModules.{u, 0} ℤ_[ℓ] U) ⥤
    CochainComplex.Plus (EtaleModules.{u, 0} ℤ_[ℓ] U))
  (α : 𝟭 _ ⟶ R) (hα : ∀ K, QuasiIso (α.app K).hom) (hR : ∀ K n, Injective ((R.obj K).obj.X n))
  {F : LAdicSheaf.{u, u + 1} B X ℓ} (hF : F.IsLisse)
  (hi : HasSmoothLocalEquations k (B.inclusion.map i))
  (hj : Set.range jU.base = (Set.range (B.inclusion.map i).base)ᶜ)

/-- **Relative purity in degree one, as a chosen isomorphism of towers**: for a lisse sheaf `F`
on `X`, a closed immersion `i : Y ⟶ X` with smooth local equations and the open complement
`jU : U ⟶ X`, an isomorphism between the tower `n ↦ R¹j_*(j⁻¹Fₙ)` and `i_*` of the tower of
levels of the Tate twist `i^*F(-1)` (`ZhangWeilII.nonempty_purityTower_iso_twistNegOne`). -/
def purityTowerIso :
    LAdicSheaf.padicTower B X ℓ F ⋙ etaleModuleRestriction.{u, 0} ℤ_[ℓ] jU ⋙
        (etaleModuleDirectImage.{u, 0} ℤ_[ℓ] jU).rightDerived 1 ≅
      LAdicSheaf.padicTower B Y ℓ
          (LAdicSheaf.twistNegOne (B.inclusion.map i ≫ fX) (hF.inverseImage i)) ⋙
        etaleModuleDirectImage.{u, 0} ℤ_[ℓ] (B.inclusion.map i) :=
  purityTowerTargetIso k fX i hi jU hj hF ≪≫ Functor.isoWhiskerRight
    (LAdicSheaf.padicTowerTwistNegOneIso (B.inclusion.map i ≫ fX) (hF.inverseImage i)).symm _

/-- **The long exact sequence (†) of inverse systems for a smooth divisor**: for a lisse sheaf `F`
on `X`, a closed immersion `i : Y ⟶ X` with smooth local equations and the open complement
`jU : U ⟶ X`, the long exact sequence

`⋯ → H^m_c(X_k̄; Fₙ) → H^m_c(X_k̄; Rj_*j^*Fₙ) → H^{m-1}_c(Y_k̄; Gₙ) → H^{m+1}_c(X_k̄; Fₙ) → ⋯`

of inverse systems with their geometric Frobenius endomorphisms, where `G = i^*F(-1)` is the Tate
twist of the inverse image of `F`: this is `towerGysinSequence` for the three statements of
relative purity along a smooth divisor given by local equations. -/
def purityTowerGysinSequence :
    TowerGysinSequence
      (fun m : ℤ => LAdicSheaf.geometricCompactlySupportedCohomologySystem B X ℓ fX jX kbar F m)
      (fun m : ℤ => LAdicSheaf.geometricCompactlySupportedCohomologySystem B Y ℓ
        (B.inclusion.map i ≫ fX) (jX.restrictClosed (B.inclusion.map i)) kbar
        (LAdicSheaf.twistNegOne (B.inclusion.map i ≫ fX) (hF.inverseImage i)) m)
      (fun m : ℤ => LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B X ℓ fX jX
        kbar F m (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] fX jX kbar p q hcard))
      (fun m : ℤ => LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B Y ℓ
        (B.inclusion.map i ≫ fX) (jX.restrictClosed (B.inclusion.map i)) kbar
        (LAdicSheaf.twistNegOne (B.inclusion.map i ≫ fX) (hF.inverseImage i)) m
        (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] (B.inclusion.map i ≫ fX)
          (jX.restrictClosed (B.inclusion.map i)) kbar p q hcard)) :=
  towerGysinSequence B X Y ℓ fX jX kbar jU R α hα hR F i
    (LAdicSheaf.twistNegOne (B.inclusion.map i ≫ fX) (hF.inverseImage i)) p q hcard
    (fun a => isIso_unit_padicTower_of_hasSmoothLocalEquations B ℓ k
      (NeZero.ne (ℓ : k)).isUnit fX (B.inclusion.map i) hi jU hj F hF a)
    (fun a r hr => isZero_rightDerived_padicTower_of_hasSmoothLocalEquations B ℓ k
      (NeZero.ne (ℓ : k)).isUnit fX (B.inclusion.map i) hi jU hj F hF a r hr)
    (purityTowerIso B X Y ℓ fX i jU hF hi hj)

variable [IsAlgClosure k kbar] (hℓ : ℓ ≠ p) (d : ℕ)

/-- **The long exact sequence (†)** of D. Zhang, *On an elementary proof of Weil II*, Section 2,

`0 → H^d_c(X; F) → H^d_c(X; Rj_*j^*F) → H^{d-1}_c(Y; i^*F(-1)) → H^{d+1}_c(X; F) → ⋯`,

for a lisse sheaf `F` on a scheme `X` separated of finite type over a finite field `k` of
characteristic `p ≠ ℓ`, a closed immersion `i : Y ⟶ X` with smooth local equations (a smooth
divisor) and the open complement `jU : U ⟶ X`: a sequence of `ℚ_ℓ`-vector spaces with
Frobenius-equivariant maps, the rational limit of `purityTowerGysinSequence`. The sequence begins
with an injection because `H^{d-2}_c(Y; i^*F(-1)) = 0` (hypothesis `h0`; in the paper, by Artin's
vanishing theorem and Poincaré duality on `Y`, smooth affine of dimension `d - 1`). The middle
terms are the groups `H^e_c(X; Rj_*j^*F)` formed with the functorial injective resolution `R`. -/
def gysinSequence
    (h0 : Subsingleton (Hc B ℓ Y (B.inclusion.map i ≫ fX)
      (jX.restrictClosed (B.inclusion.map i)) kbar
      (LAdicSheaf.twistNegOne (B.inclusion.map i ≫ fX) (hF.inverseImage i)) ((d : ℤ) - 2))) :
    GysinSequenceOf B ℓ X Y fX i jX (jX.restrictClosed (B.inclusion.map i)) kbar p q hcard hF d :=
  haveI : LocallyOfFiniteType (B.inclusion.map i ≫ fX) :=
    locallyOfFiniteType_closedImmersion_comp _ _
  (purityTowerGysinSequence B X Y ℓ fX i jX kbar p q hcard jU R α hα hR hF hi hj).rational d
    (fun m n => finite_geometricCompactlySupportedCohomologySystem_obj B X ℓ fX jX kbar p q hcard
      hℓ F m n)
    (fun m n => finite_geometricCompactlySupportedCohomologySystem_obj B Y ℓ
      (B.inclusion.map i ≫ fX) (jX.restrictClosed (B.inclusion.map i)) kbar p q hcard hℓ _ m n)
    h0

/-- **The weak Lefschetz theorem (Definition 2.3) for the exact sequence (†)** says that the
groups `H^{d+e}_c(X; Rj_*j^*F)`, the rational limits of the inverse systems
`n ↦ H^{d+e}_c(X_k̄; Rj_*j^*Fₙ)`, vanish for `e ≠ 0`. -/
theorem gysinSequence_weakLefschetz_iff
    (h0 : Subsingleton (Hc B ℓ Y (B.inclusion.map i ≫ fX)
      (jX.restrictClosed (B.inclusion.map i)) kbar
      (LAdicSheaf.twistNegOne (B.inclusion.map i ≫ fX) (hF.inverseImage i)) ((d : ℤ) - 2))) :
    (gysinSequence B X Y ℓ fX i jX kbar p q hcard jU R α hα hR hF hi hj hℓ d h0).WeakLefschetz ↔
      ∀ e : ℕ, e ≠ 0 → Subsingleton ((rationalLim.{u + 1} (ℓ := ℓ)).obj
        (openPushforwardSystem B X ℓ fX jX kbar jU R F ((d : ℤ) + e))) :=
  Iff.rfl

/-- The weak Lefschetz theorem holds for the exact sequence (†) if the groups
`H^e_c(X; Rj_*j^*F)` vanish for `e > d`. -/
theorem gysinSequence_weakLefschetz
    (h0 : Subsingleton (Hc B ℓ Y (B.inclusion.map i ≫ fX)
      (jX.restrictClosed (B.inclusion.map i)) kbar
      (LAdicSheaf.twistNegOne (B.inclusion.map i ≫ fX) (hF.inverseImage i)) ((d : ℤ) - 2)))
    (hM : ∀ e : ℤ, (d : ℤ) < e → Subsingleton ((rationalLim.{u + 1} (ℓ := ℓ)).obj
      (openPushforwardSystem B X ℓ fX jX kbar jU R F e))) :
    (gysinSequence B X Y ℓ fX i jX kbar p q hcard jU R α hα hR hF hi hj hℓ d h0).WeakLefschetz :=
  (gysinSequence_weakLefschetz_iff B X Y ℓ fX i jX kbar p q hcard jU R α hα hR hF hi hj hℓ d
    h0).2 fun e he => hM _ (by omega)

end Purity

end ZhangWeilII
