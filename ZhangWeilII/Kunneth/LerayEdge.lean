module

public import ZhangWeilII.Gysin.ComplexLongExact
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriekLeray
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LerayFrobeniusComparisonDischarge

/-! # The first nonvanishing edge map for compactly supported cohomology -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard

/-! ### The edge maps of a complex with no cohomology below the degree `d` -/

section Complex

variable (Λ : Type) [Ring Λ] {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar]

omit [Fintype k] in
/-- **`Hⁱ(RΓ_c(X_k̄, K)) = 0` for `i < d`** if the bounded below complex `K` has no cohomology
sheaves in degrees `< d`: `K ⟶ τ_{≥ d} K` is a quasi-isomorphism and `τ_{≥ d} K` is concentrated
in degrees `≥ d`. -/
theorem isZero_compactSupportComplexHomology_of_isGE [Finite k] (d i : ℤ) (h : i < d)
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) [K.obj.IsGE d] :
    IsZero ((compactSupportComplexHomology Λ f j kbar i).obj K) := by
  have := isIso_compactSupportToTruncGE_app Λ f j kbar d i K
  exact (isZero_compactSupportTruncHomology Λ f j kbar d i h K).of_iso
    (asIso ((compactSupportToTruncGE Λ f j kbar d i).app K))

/-- `K ↦ Hⁱ(RΓ_c(X_k̄, ℋᵈ(K)))`, the compactly supported cohomology of the `d`-th cohomology
sheaf of a bounded below complex `K`. -/
abbrev compactSupportHomologySheafCohomology (d i : ℤ) :
    CochainComplex.Plus (EtaleModules.{u, 0} Λ X) ⥤ ModuleCat.{u + 1} Λ :=
  (CochainComplex.Plus.ι (EtaleModules.{u, 0} Λ X) ⋙
      HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) d) ⋙
    compactSupportSheafCohomology Λ f j kbar i

/-- **`Hᵐ(RΓ_c(X_k̄, τ_{≤ d} τ_{≥ d} K)) ≅ Hⁱ(RΓ_c(X_k̄, ℋᵈ(K)))` for `d + i = m`**, naturally
in the bounded below complex `K`: the graded piece `τ_{≤ d} τ_{≥ d} K` is `ℋᵈ(K)` placed in
degree `d`. This is the library's `Stacks.EtaleCohomology.compactSupportGradedHomologyIso`, with
its target written with `Stacks.EtaleCohomology.compactSupportSheafCohomology`. -/
def compactSupportGradedSheafIso (d i m : ℤ) (h : d + i = m) :
    compactSupportGradedHomology Λ f j kbar d m ≅
      compactSupportHomologySheafCohomology Λ f j kbar d i :=
  compactSupportGradedHomologyIso Λ f j kbar d m i (by omega)

/-- **The edge map with values in the truncation**,
`Hⁱ(RΓ_c(X_k̄, ℋᵈ(K))) ⟶ Hᵐ(RΓ_c(X_k̄, τ_{≥ d} K))` for `d + i = m`, naturally in the bounded
below complex `K`: the graded piece `τ_{≤ d} τ_{≥ d} K` is `ℋᵈ(K)` placed in degree `d`
(`Stacks.EtaleCohomology.compactSupportGradedHomologyIso`), and it maps to `τ_{≥ d} K`. -/
def compactSupportEdgeToTrunc (d i m : ℤ) (h : d + i = m) :
    compactSupportHomologySheafCohomology Λ f j kbar d i ⟶
      compactSupportTruncHomology Λ f j kbar d m :=
  (compactSupportGradedSheafIso Λ f j kbar d i m h).inv ≫
    compactSupportGradedToTrunc Λ f j kbar d m

/-- **`Hᵐ(RΓ_c(X_k̄, τ_{≤ d} τ_{≥ d} K)) ⟶ Hᵐ(RΓ_c(X_k̄, τ_{≥ d} K))` is injective for
`m ≤ d + 1`**: its kernel is the image of `H^{m-1}(RΓ_c(X_k̄, τ_{≥ d + 1} τ_{≥ d} K))`, which
vanishes for degree reasons. -/
theorem injective_compactSupportGradedToTrunc_app (d m : ℤ) (h : m ≤ d + 1)
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) :
    Function.Injective ((compactSupportGradedToTrunc Λ f j kbar d m).app K).hom := by
  obtain ⟨p, hp⟩ := CharP.exists k
  have : CharP k p := hp
  obtain ⟨q, hpr, hq⟩ := FiniteField.card k p
  have : Fact p.Prime := ⟨hpr⟩
  let M := (CochainComplex.Plus.truncGEFunctor d).obj K
  have hex := exact_compactSupportTruncGEδ_ι Λ f j kbar p q hq d (d + 1) rfl (m - 1) m
    (by omega) M
  have : Subsingleton ((compactSupportTruncHomology Λ f j kbar (d + 1) (m - 1)).obj M) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_compactSupportTruncHomology Λ f j kbar (d + 1) (m - 1) (by omega) M)
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := (hex x).1 hx
  rw [Subsingleton.elim y 0]
  exact map_zero _

/-- **`Hᵐ(RΓ_c(X_k̄, τ_{≤ d} τ_{≥ d} K)) ⟶ Hᵐ(RΓ_c(X_k̄, τ_{≥ d} K))` is surjective for
`m ≤ d`**: its cokernel embeds into `Hᵐ(RΓ_c(X_k̄, τ_{≥ d + 1} τ_{≥ d} K))`, which vanishes for
degree reasons. -/
theorem surjective_compactSupportGradedToTrunc_app (d m : ℤ) (h : m ≤ d)
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) :
    Function.Surjective ((compactSupportGradedToTrunc Λ f j kbar d m).app K).hom := by
  let M := (CochainComplex.Plus.truncGEFunctor d).obj K
  have hex := exact_compactSupportTruncLEι_toTruncGE Λ f j kbar d (d + 1) rfl m M
  have : Subsingleton ((compactSupportTruncHomology Λ f j kbar (d + 1) m).obj M) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_compactSupportTruncHomology Λ f j kbar (d + 1) m (by omega) M)
  exact fun x => (hex x).1 (Subsingleton.elim _ _)

/-- **The edge map `Hⁱ(RΓ_c(X_k̄, ℋᵈ(K))) ⟶ H^{d+i}(RΓ_c(X_k̄, K))`** of a bounded below complex
`K` without cohomology sheaves in degrees `< d`: the edge map with values in the truncation
`τ_{≥ d} K` (`compactSupportEdgeToTrunc`), read through the quasi-isomorphism `K ⟶ τ_{≥ d} K`.
It is the edge map `E₂^{i,d} ⟶ H^{d+i}` of the spectral sequence
`E₂^{a,b} = Hᵃ(RΓ_c(X_k̄, ℋᵇ(K))) ⇒ H^{a+b}(RΓ_c(X_k̄, K))`. -/
def compactSupportEdge (d i m : ℤ) (h : d + i = m)
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) [K.obj.IsGE d] :
    (compactSupportHomologySheafCohomology Λ f j kbar d i).obj K ⟶
      (compactSupportComplexHomology Λ f j kbar m).obj K :=
  haveI := isIso_compactSupportToTruncGE_app Λ f j kbar d m K
  (compactSupportEdgeToTrunc Λ f j kbar d i m h).app K ≫
    inv ((compactSupportToTruncGE Λ f j kbar d m).app K)

omit [Fintype k] in
/-- The edge map followed by `Hᵐ(RΓ_c(X_k̄, K)) ⟶ Hᵐ(RΓ_c(X_k̄, τ_{≥ d} K))` is the edge map with
values in the truncation. -/
@[reassoc]
theorem compactSupportEdge_comp_toTruncGE (d i m : ℤ) (h : d + i = m)
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) [K.obj.IsGE d] :
    compactSupportEdge Λ f j kbar d i m h K ≫ (compactSupportToTruncGE Λ f j kbar d m).app K =
      (compactSupportEdgeToTrunc Λ f j kbar d i m h).app K := by
  have := isIso_compactSupportToTruncGE_app Λ f j kbar d m K
  rw [compactSupportEdge, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

omit [Fintype k] in
/-- **The edge maps are natural** in the complex without cohomology sheaves in degrees `< d`. -/
theorem compactSupportEdge_naturality (d i m : ℤ) (h : d + i = m)
    {K L : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)} [K.obj.IsGE d] [L.obj.IsGE d]
    (φ : K ⟶ L) :
    (compactSupportHomologySheafCohomology Λ f j kbar d i).map φ ≫
        compactSupportEdge Λ f j kbar d i m h L =
      compactSupportEdge Λ f j kbar d i m h K ≫
        (compactSupportComplexHomology Λ f j kbar m).map φ := by
  have hL := isIso_compactSupportToTruncGE_app Λ f j kbar d m L
  have : Mono ((compactSupportToTruncGE Λ f j kbar d m).app L) := @IsIso.mono_of_iso _ _ _ _ _ hL
  rw [← cancel_mono ((compactSupportToTruncGE Λ f j kbar d m).app L), Category.assoc,
    Category.assoc, compactSupportEdge_comp_toTruncGE,
    (compactSupportToTruncGE Λ f j kbar d m).naturality φ,
    compactSupportEdge_comp_toTruncGE_assoc]
  exact (compactSupportEdgeToTrunc Λ f j kbar d i m h).naturality φ

/-- The edge map with values in the truncation is injective for `i ≤ 1`. -/
theorem injective_compactSupportEdgeToTrunc_app (d i m : ℤ) (h : d + i = m) (hi : i ≤ 1)
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) :
    Function.Injective ((compactSupportEdgeToTrunc Λ f j kbar d i m h).app K).hom := by
  have h₁ := injective_compactSupportGradedToTrunc_app Λ f j kbar d m (by omega) K
  have h₂ : Function.Injective
      ((compactSupportGradedSheafIso Λ f j kbar d i m h).inv.app K).hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  exact h₁.comp h₂

/-- The edge map with values in the truncation is surjective for `i ≤ 0`. -/
theorem surjective_compactSupportEdgeToTrunc_app (d i m : ℤ) (h : d + i = m) (hi : i ≤ 0)
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) :
    Function.Surjective ((compactSupportEdgeToTrunc Λ f j kbar d i m h).app K).hom := by
  have h₁ := surjective_compactSupportGradedToTrunc_app Λ f j kbar d m (by omega) K
  have h₂ : Function.Surjective
      ((compactSupportGradedSheafIso Λ f j kbar d i m h).inv.app K).hom :=
    (ConcreteCategory.bijective_of_isIso _).2
  exact h₁.comp h₂

/-- **The edge map `Hⁱ(RΓ_c(X_k̄, ℋᵈ(K))) ⟶ H^{d+i}(RΓ_c(X_k̄, K))` is injective for `i ≤ 1`**
(in particular for `i = 1`): the obstruction `H^{d+i-1}(RΓ_c(X_k̄, τ_{≥ d + 1} K))` vanishes for
degree reasons. -/
theorem injective_compactSupportEdge (d i m : ℤ) (h : d + i = m) (hi : i ≤ 1)
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) [K.obj.IsGE d] :
    Function.Injective (compactSupportEdge Λ f j kbar d i m h K).hom := by
  have hK := isIso_compactSupportToTruncGE_app Λ f j kbar d m K
  have h₁ := injective_compactSupportEdgeToTrunc_app Λ f j kbar d i m h hi K
  have h₂ : Function.Injective (inv ((compactSupportToTruncGE Λ f j kbar d m).app K)).hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  exact h₂.comp h₁

/-- **The edge map `Hⁱ(RΓ_c(X_k̄, ℋᵈ(K))) ⟶ H^{d+i}(RΓ_c(X_k̄, K))` is surjective for `i ≤ 0`.** -/
theorem surjective_compactSupportEdge (d i m : ℤ) (h : d + i = m) (hi : i ≤ 0)
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) [K.obj.IsGE d] :
    Function.Surjective (compactSupportEdge Λ f j kbar d i m h K).hom := by
  have hK := isIso_compactSupportToTruncGE_app Λ f j kbar d m K
  have h₁ := surjective_compactSupportEdgeToTrunc_app Λ f j kbar d i m h hi K
  have h₂ : Function.Surjective (inv ((compactSupportToTruncGE Λ f j kbar d m).app K)).hom :=
    (ConcreteCategory.bijective_of_isIso _).2
  exact h₂.comp h₁

/-- **The edge map `Hⁱ(RΓ_c(X_k̄, ℋᵈ(K))) ⟶ H^{d+i}(RΓ_c(X_k̄, K))` is an isomorphism for
`i ≤ 0`**, in particular `H⁰(RΓ_c(X_k̄, ℋᵈ(K))) ≅ Hᵈ(RΓ_c(X_k̄, K))`. -/
theorem isIso_compactSupportEdge (d i m : ℤ) (h : d + i = m) (hi : i ≤ 0)
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) [K.obj.IsGE d] :
    IsIso (compactSupportEdge Λ f j kbar d i m h K) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ⟨injective_compactSupportEdge Λ f j kbar d i m h (by omega) K,
      surjective_compactSupportEdge Λ f j kbar d i m h hi K⟩

variable (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- The identification of the graded piece with `ℋᵈ(K)` placed in degree `d` commutes with the
geometric Frobenius. -/
theorem compactSupportGradedSheafIso_hom_frobenius (d i m : ℤ) (h : d + i = m) :
    compactSupportFrobeniusAlong Λ f j kbar p q hcard (CochainComplex.Plus.gradedFunctor d) m ≫
        (compactSupportGradedSheafIso Λ f j kbar d i m h).hom =
      (compactSupportGradedSheafIso Λ f j kbar d i m h).hom ≫
        Functor.whiskerLeft (CochainComplex.Plus.ι (EtaleModules.{u, 0} Λ X) ⋙
            HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) d)
          (compactSupportSheafFrobenius Λ f j kbar p q hcard i) :=
  compactSupportGradedHomologyIso_hom_frobenius Λ f j kbar p q hcard d m i (by omega)

/-- **The edge map with values in the truncation commutes with the geometric Frobenius.** -/
theorem compactSupportEdgeToTrunc_frobenius (d i m : ℤ) (h : d + i = m) :
    Functor.whiskerLeft (CochainComplex.Plus.ι (EtaleModules.{u, 0} Λ X) ⋙
            HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) d)
          (compactSupportSheafFrobenius Λ f j kbar p q hcard i) ≫
        compactSupportEdgeToTrunc Λ f j kbar d i m h =
      compactSupportEdgeToTrunc Λ f j kbar d i m h ≫
        compactSupportFrobeniusAlong Λ f j kbar p q hcard
          (CochainComplex.Plus.truncGEFunctor d) m := by
  have h₁ := compactSupportGradedSheafIso_hom_frobenius Λ f j kbar p q hcard d i m h
  have h₂ := compactSupportGradedToTrunc_frobenius Λ f j kbar p q hcard d m
  have h₃ : Functor.whiskerLeft (CochainComplex.Plus.ι (EtaleModules.{u, 0} Λ X) ⋙
            HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) d)
          (compactSupportSheafFrobenius Λ f j kbar p q hcard i) ≫
        (compactSupportGradedSheafIso Λ f j kbar d i m h).inv =
      (compactSupportGradedSheafIso Λ f j kbar d i m h).inv ≫
        compactSupportFrobeniusAlong Λ f j kbar p q hcard
          (CochainComplex.Plus.gradedFunctor d) m := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  rw [compactSupportEdgeToTrunc, ← Category.assoc, h₃, Category.assoc, h₂, Category.assoc]

/-- **The edge map `Hⁱ(RΓ_c(X_k̄, ℋᵈ(K))) ⟶ H^{d+i}(RΓ_c(X_k̄, K))` commutes with the geometric
Frobenius.** -/
theorem compactSupportEdge_frobenius (d i m : ℤ) (h : d + i = m)
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) [K.obj.IsGE d] :
    (compactSupportSheafFrobenius Λ f j kbar p q hcard i).app
          ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) d).obj K.obj) ≫
        compactSupportEdge Λ f j kbar d i m h K =
      compactSupportEdge Λ f j kbar d i m h K ≫
        (compactSupportComplexFrobenius Λ f j kbar p q hcard m).app K := by
  have hK := isIso_compactSupportToTruncGE_app Λ f j kbar d m K
  have : Mono ((compactSupportToTruncGE Λ f j kbar d m).app K) := @IsIso.mono_of_iso _ _ _ _ _ hK
  have h₁ := congrArg (fun t => t.app K)
    (compactSupportEdgeToTrunc_frobenius Λ f j kbar p q hcard d i m h)
  have h₂ := congrArg (fun t => t.app K)
    (compactSupportToTruncGE_frobenius Λ f j kbar p q hcard d m)
  simp only [NatTrans.comp_app] at h₁ h₂
  rw [← cancel_mono ((compactSupportToTruncGE Λ f j kbar d m).app K), Category.assoc,
    Category.assoc, compactSupportEdge_comp_toTruncGE, h₂,
    compactSupportEdge_comp_toTruncGE_assoc]
  exact h₁

end Complex

/-! ### Pasting commutative squares -/

section Pasting

variable {D : Type*} [Category* D] {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : D}
  {u₁ : A₁ ⟶ A₂} {u₂ : A₂ ⟶ A₃} {u₃ : A₃ ⟶ A₄} {v₁ : B₁ ⟶ B₂} {v₂ : B₂ ⟶ B₃} {v₃ : B₃ ⟶ B₄}
  {a₁ : A₁ ⟶ B₁} {a₂ : A₂ ⟶ B₂} {a₃ : A₃ ⟶ B₃} {a₄ : A₄ ⟶ B₄}

/-- Three commutative squares placed side by side form a commutative rectangle. -/
private theorem comp₃_comm (h₁ : a₁ ≫ v₁ = u₁ ≫ a₂) (h₂ : a₂ ≫ v₂ = u₂ ≫ a₃)
    (h₃ : a₃ ≫ v₃ = u₃ ≫ a₄) : a₁ ≫ v₁ ≫ v₂ ≫ v₃ = (u₁ ≫ u₂ ≫ u₃) ≫ a₄ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

/-- The inverse of an isomorphism commuting with given endomorphisms commutes with them. -/
private theorem inv_comm_of_hom_comm (u : A₁ ≅ B₁) {a : A₁ ⟶ A₁} {b : B₁ ⟶ B₁}
    (h : a ≫ u.hom = u.hom ≫ b) : b ≫ u.inv = u.inv ≫ a := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

end Pasting

/-! ### The edge maps of the Leray spectral sequence of `g : U ⟶ W` -/

section Leray

variable (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime] {U W : B.Scheme} (g : U ⟶ W)
  (jg : CompactificationOf (Over.mk (B.inclusion.map g))) {k : Type u} [Field k] [Fintype k]
  (fW : W.1 ⟶ Spec (.of k)) (jW : CompactificationOf (Over.mk fW))
  (kbar : Type u) [Field kbar] [Algebra k kbar]
  (jU : CompactificationOf (Over.mk (B.inclusion.map g ≫ fW)))
  (C : (IsLPowerTorsion ℓ U.1).FullSubcategory ⥤
    CochainComplex.Plus (EtaleModules.{u, 0} ℤ_[ℓ] W.1))
  (ψ : C ⋙ DerivedCategory.Plus.Q ≅ LAdicSheaf.torsionLowerShriek B ℓ g jg)
  (φ : LAdicSheaf.torsionCompactSupport B ℓ g fW kbar jU ≅
    C ⋙ compactSupportFrobeniusFunctor.{u, 0} ℤ_[ℓ] fW jW kbar)

/-- The hypothesis of the Leray edge maps on an ℓ-power torsion sheaf `T` on `U`:
`Rⁿ g_! T = 0` for `0 ≤ n < d` (for `n < 0` this always holds). -/
abbrev LowerShriekHomologyIsZeroBelow (d : ℤ) (T : (IsLPowerTorsion ℓ U.1).FullSubcategory) :
    Prop :=
  ∀ n : ℤ, 0 ≤ n → n < d →
    IsZero ((lowerShriekHomology ℤ_[ℓ] (B.inclusion.map g) jg n).obj T.obj)

include ψ in
/-- **The complex `C T` computing `Rg_! T` has no cohomology sheaves in degrees `< d`** if
`Rⁿ g_! T = 0` for `0 ≤ n < d` (in negative degrees this is automatic). -/
theorem isGE_lerayComplex_of_isZero (d : ℤ) (T : (IsLPowerTorsion ℓ U.1).FullSubcategory)
    (hd : LowerShriekHomologyIsZeroBelow B ℓ g jg d T) :
    (C.obj T).obj.IsGE d := by
  have h0 : (C.obj T).obj.IsGE 0 := isGE_lerayComplex B ℓ g jg C ψ T
  rw [CochainComplex.isGE_iff]
  intro n hn
  by_cases h : n < 0
  · exact (C.obj T).obj.exactAt_of_isGE 0 n h
  · rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (hd n (by omega) hn).of_iso ((lerayComplexHomologyIso B ℓ g jg C ψ n).app T)

include ψ φ in
/-- **`Hⁱ_c(U_k̄, T) = 0` for `i < d` if `Rⁿ g_! T = 0` for `0 ≤ n < d`**, for an ℓ-power torsion
sheaf `T` on `U` and the compactification `j_U` of the Leray comparison `φ`. -/
theorem isZero_compactSupportSheafCohomology_of_isZero_lowerShriekHomology (d i : ℤ) (hi : i < d)
    (T : (IsLPowerTorsion ℓ U.1).FullSubcategory)
    (hd : LowerShriekHomologyIsZeroBelow B ℓ g jg d T) :
    IsZero ((compactSupportSheafCohomology ℤ_[ℓ] (B.inclusion.map g ≫ fW) jU kbar i).obj
      T.obj) := by
  have := isGE_lerayComplex_of_isZero B ℓ g jg C ψ d T hd
  exact (isZero_compactSupportComplexHomology_of_isGE ℤ_[ℓ] fW jW kbar d i hi (C.obj T)).of_iso
    ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} ℤ_[ℓ]) i).mapIso (φ.app T))

/-- **The Leray edge map `Hⁱ_c(W_k̄, Rᵈ g_! T) ⟶ H^{d+i}_c(U_k̄, T)`** for an ℓ-power torsion
sheaf `T` on `U` with `Rⁿ g_! T = 0` for `0 ≤ n < d`: the edge map `compactSupportEdge` of the
complex `C T` computing `Rg_! T`, read through `ℋᵈ(C T) ≅ Rᵈ g_! T`
(`Stacks.EtaleCohomology.lerayComplexHomologyIso`) and through the Leray comparison
`φ : RΓ_c(U_k̄, T) ≅ RΓ_c(W_k̄, C T)`. It is the edge map `E₂^{i,d} ⟶ H^{d+i}` of the Leray
spectral sequence `E₂^{a,b} = Hᵃ_c(W_k̄, Rᵇ g_! T) ⇒ H^{a+b}_c(U_k̄, T)`. -/
def lerayEdge (d i m : ℤ) (h : d + i = m) (T : (IsLPowerTorsion ℓ U.1).FullSubcategory)
    (hd : LowerShriekHomologyIsZeroBelow B ℓ g jg d T) :
    (compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar i).obj
        ((lowerShriekHomology ℤ_[ℓ] (B.inclusion.map g) jg d).obj T.obj) ⟶
      (compactSupportSheafCohomology ℤ_[ℓ] (B.inclusion.map g ≫ fW) jU kbar m).obj T.obj :=
  haveI := isGE_lerayComplex_of_isZero B ℓ g jg C ψ d T hd
  (compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar i).map
      ((lerayComplexHomologyIso B ℓ g jg C ψ d).inv.app T) ≫
    compactSupportEdge ℤ_[ℓ] fW jW kbar d i m h (C.obj T) ≫
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} ℤ_[ℓ]) m).map (φ.inv.app T)

omit [Fintype k] in
/-- **The Leray edge maps are natural** in the ℓ-power torsion sheaf `T` with `Rⁿ g_! T = 0` for
`0 ≤ n < d`. -/
theorem lerayEdge_naturality (d i m : ℤ) (h : d + i = m)
    {T T' : (IsLPowerTorsion ℓ U.1).FullSubcategory} (a : T ⟶ T')
    (hd : LowerShriekHomologyIsZeroBelow B ℓ g jg d T)
    (hd' : LowerShriekHomologyIsZeroBelow B ℓ g jg d T') :
    (compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar i).map
          ((lowerShriekHomology ℤ_[ℓ] (B.inclusion.map g) jg d).map a.hom) ≫
        lerayEdge B ℓ g jg fW jW kbar jU C ψ φ d i m h T' hd' =
      lerayEdge B ℓ g jg fW jW kbar jU C ψ φ d i m h T hd ≫
        (compactSupportSheafCohomology ℤ_[ℓ] (B.inclusion.map g ≫ fW) jU kbar m).map a.hom := by
  have hT := isGE_lerayComplex_of_isZero B ℓ g jg C ψ d T hd
  have hT' := isGE_lerayComplex_of_isZero B ℓ g jg C ψ d T' hd'
  have h₁ : (compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar i).map
        ((lowerShriekHomology ℤ_[ℓ] (B.inclusion.map g) jg d).map a.hom) ≫
        (compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar i).map
          ((lerayComplexHomologyIso B ℓ g jg C ψ d).inv.app T') =
      (compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar i).map
          ((lerayComplexHomologyIso B ℓ g jg C ψ d).inv.app T) ≫
        (compactSupportHomologySheafCohomology ℤ_[ℓ] fW jW kbar d i).map (C.map a) :=
    ((compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar i).map_comp _ _).symm.trans
      ((congrArg (compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar i).map
        ((lerayComplexHomologyIso B ℓ g jg C ψ d).inv.naturality a)).trans
        ((compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar i).map_comp _ _))
  have h₂ := compactSupportEdge_naturality ℤ_[ℓ] fW jW kbar d i m h (C.map a)
  have h₃ : (compactSupportComplexHomology ℤ_[ℓ] fW jW kbar m).map (C.map a) ≫
        (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} ℤ_[ℓ]) m).map (φ.inv.app T') =
      (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} ℤ_[ℓ]) m).map (φ.inv.app T) ≫
        (compactSupportSheafCohomology ℤ_[ℓ] (B.inclusion.map g ≫ fW) jU kbar m).map a.hom :=
    ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} ℤ_[ℓ]) m).map_comp _ _).symm.trans
      ((congrArg (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} ℤ_[ℓ]) m).map
        (φ.inv.naturality a)).trans
        ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} ℤ_[ℓ]) m).map_comp _ _))
  exact comp₃_comm h₁ h₂ h₃

/-- **The Leray edge map `Hⁱ_c(W_k̄, Rᵈ g_! T) ⟶ H^{d+i}_c(U_k̄, T)` is injective for `i ≤ 1`**,
in particular for `i = 1`. -/
theorem injective_lerayEdge (d i m : ℤ) (h : d + i = m) (hi : i ≤ 1)
    (T : (IsLPowerTorsion ℓ U.1).FullSubcategory)
    (hd : LowerShriekHomologyIsZeroBelow B ℓ g jg d T) :
    Function.Injective (lerayEdge B ℓ g jg fW jW kbar jU C ψ φ d i m h T hd).hom := by
  have := isGE_lerayComplex_of_isZero B ℓ g jg C ψ d T hd
  have h₁ : Function.Injective ((compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar i).map
      ((lerayComplexHomologyIso B ℓ g jg C ψ d).inv.app T)).hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  have h₂ := injective_compactSupportEdge ℤ_[ℓ] fW jW kbar d i m h hi (C.obj T)
  have h₃ : Function.Injective ((DerivedCategory.Plus.homologyFunctor
      (ModuleCat.{u + 1} ℤ_[ℓ]) m).map (φ.inv.app T)).hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  exact h₃.comp (h₂.comp h₁)

/-- **The Leray edge map `Hⁱ_c(W_k̄, Rᵈ g_! T) ⟶ H^{d+i}_c(U_k̄, T)` is an isomorphism for
`i ≤ 0`**, in particular `H⁰_c(W_k̄, Rᵈ g_! T) ≅ Hᵈ_c(U_k̄, T)`. -/
theorem isIso_lerayEdge (d i m : ℤ) (h : d + i = m) (hi : i ≤ 0)
    (T : (IsLPowerTorsion ℓ U.1).FullSubcategory)
    (hd : LowerShriekHomologyIsZeroBelow B ℓ g jg d T) :
    IsIso (lerayEdge B ℓ g jg fW jW kbar jU C ψ φ d i m h T hd) := by
  have := isGE_lerayComplex_of_isZero B ℓ g jg C ψ d T hd
  have := isIso_compactSupportEdge ℤ_[ℓ] fW jW kbar d i m h hi (C.obj T)
  unfold lerayEdge
  infer_instance

variable (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- **The Leray edge map commutes with the geometric Frobenius**, if the Leray comparison `φ`
does. -/
theorem lerayEdge_frobenius
    (hφ : Functor.whiskerLeft ((IsLPowerTorsion ℓ U.1).ι ⋙ singlePlus _)
        (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] (B.inclusion.map g ≫ fW) jU kbar
          p q hcard) ≫ φ.hom =
      φ.hom ≫ Functor.whiskerLeft C
        (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] fW jW kbar p q hcard))
    (d i m : ℤ) (h : d + i = m) (T : (IsLPowerTorsion ℓ U.1).FullSubcategory)
    (hd : LowerShriekHomologyIsZeroBelow B ℓ g jg d T) :
    (compactSupportSheafFrobenius ℤ_[ℓ] fW jW kbar p q hcard i).app
          ((lowerShriekHomology ℤ_[ℓ] (B.inclusion.map g) jg d).obj T.obj) ≫
        lerayEdge B ℓ g jg fW jW kbar jU C ψ φ d i m h T hd =
      lerayEdge B ℓ g jg fW jW kbar jU C ψ φ d i m h T hd ≫
        (compactSupportSheafFrobenius ℤ_[ℓ] (B.inclusion.map g ≫ fW) jU kbar p q hcard m).app
          T.obj := by
  have hT := isGE_lerayComplex_of_isZero B ℓ g jg C ψ d T hd
  have h₁ := ((compactSupportSheafFrobenius ℤ_[ℓ] fW jW kbar p q hcard i).naturality
    ((lerayComplexHomologyIso B ℓ g jg C ψ d).inv.app T)).symm
  have h₂ := compactSupportEdge_frobenius ℤ_[ℓ] fW jW kbar p q hcard d i m h (C.obj T)
  have h := congrArg (fun t => (DerivedCategory.Plus.homologyFunctor
    (ModuleCat.{u + 1} ℤ_[ℓ]) m).map (t.app T)) hφ
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.map_comp] at h
  have h₃ := inv_comm_of_hom_comm
    ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} ℤ_[ℓ]) m).mapIso (φ.app T)) h
  exact comp₃_comm h₁ h₂ h₃

end Leray

/-! ### The Leray edge maps, with the Leray comparison of the library -/

section Discharge

variable (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime] {U W : B.Scheme} [IsNoetherian U.1]
  [IsNoetherian W.1] (g : U ⟶ W) [LocallyOfFiniteType (B.inclusion.map g)]
  [QuasiCompact (B.inclusion.map g)] [IsSeparated (B.inclusion.map g)]
  (jg : CompactificationOf (Over.mk (B.inclusion.map g))) {k : Type u} [Field k] [Fintype k]
  (fW : W.1 ⟶ Spec (.of k)) (jW : CompactificationOf (Over.mk fW))
  (kbar : Type u) [Field kbar] [Algebra k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p]
  (hcard : Fintype.card k = p ^ q)

/-- **The Leray edge maps in the two lowest degrees.** Let `g : U ⟶ W` be separated of finite
type between noetherian schemes, `W` over a finite field `k` with a compactification `j_W`. There
are a compactification `j_U` of `U` over `k` and, for every `d` and every ℓ-power torsion sheaf
`T` on `U` with `Rⁿ g_! T = 0` for `0 ≤ n < d`, maps
`e : Hⁱ_c(W_k̄, Rᵈ g_! T) ⟶ H^{d+i}_c(U_k̄, T)` such that
* `Hⁱ_c(U_k̄, T) = 0` for `i < d`;
* `e` is natural in `T`;
* `e` commutes with the geometric Frobenius;
* `e` is injective for `i ≤ 1`;
* `e` is an isomorphism for `i ≤ 0`.
The maps are `lerayEdge` for the Leray comparison of the library
(`Stacks.EtaleCohomology.LAdicSheaf.lerayFrobeniusComparison`). -/
theorem exists_lerayEdge :
    ∃ (jU : CompactificationOf (Over.mk (B.inclusion.map g ≫ fW)))
      (e : ∀ (d i m : ℤ) (_ : d + i = m) (T : (IsLPowerTorsion ℓ U.1).FullSubcategory)
        (_ : LowerShriekHomologyIsZeroBelow B ℓ g jg d T),
        (compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar i).obj
            ((lowerShriekHomology ℤ_[ℓ] (B.inclusion.map g) jg d).obj T.obj) ⟶
          (compactSupportSheafCohomology ℤ_[ℓ] (B.inclusion.map g ≫ fW) jU kbar m).obj T.obj),
      (∀ (d i : ℤ) (T : (IsLPowerTorsion ℓ U.1).FullSubcategory),
        LowerShriekHomologyIsZeroBelow B ℓ g jg d T → i < d →
        IsZero ((compactSupportSheafCohomology ℤ_[ℓ] (B.inclusion.map g ≫ fW) jU kbar i).obj
          T.obj)) ∧
      (∀ (d i m : ℤ) (h : d + i = m) (T T' : (IsLPowerTorsion ℓ U.1).FullSubcategory)
        (a : T ⟶ T') (hd : LowerShriekHomologyIsZeroBelow B ℓ g jg d T)
        (hd' : LowerShriekHomologyIsZeroBelow B ℓ g jg d T'),
        (compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar i).map
              ((lowerShriekHomology ℤ_[ℓ] (B.inclusion.map g) jg d).map a.hom) ≫
            e d i m h T' hd' =
          e d i m h T hd ≫
            (compactSupportSheafCohomology ℤ_[ℓ] (B.inclusion.map g ≫ fW) jU kbar m).map
              a.hom) ∧
      (∀ (d i m : ℤ) (h : d + i = m) (T : (IsLPowerTorsion ℓ U.1).FullSubcategory)
        (hd : LowerShriekHomologyIsZeroBelow B ℓ g jg d T),
        (compactSupportSheafFrobenius ℤ_[ℓ] fW jW kbar p q hcard i).app
              ((lowerShriekHomology ℤ_[ℓ] (B.inclusion.map g) jg d).obj T.obj) ≫
            e d i m h T hd =
          e d i m h T hd ≫
            (compactSupportSheafFrobenius ℤ_[ℓ] (B.inclusion.map g ≫ fW) jU kbar p q hcard
              m).app T.obj) ∧
      (∀ (d i m : ℤ) (h : d + i = m) (T : (IsLPowerTorsion ℓ U.1).FullSubcategory)
        (hd : LowerShriekHomologyIsZeroBelow B ℓ g jg d T), i ≤ 1 →
        Function.Injective (e d i m h T hd).hom) ∧
      (∀ (d i m : ℤ) (h : d + i = m) (T : (IsLPowerTorsion ℓ U.1).FullSubcategory)
        (hd : LowerShriekHomologyIsZeroBelow B ℓ g jg d T), i ≤ 0 →
        IsIso (e d i m h T hd)) := by
  obtain ⟨jU, C, ψ, φ, hφ⟩ := LAdicSheaf.lerayFrobeniusComparison B ℓ g jg fW jW kbar p q hcard
  exact ⟨jU, lerayEdge B ℓ g jg fW jW kbar jU C ψ φ,
    fun d i T hd hi => isZero_compactSupportSheafCohomology_of_isZero_lowerShriekHomology B ℓ g
      jg fW jW kbar jU C ψ φ d i hi T hd,
    fun d i m h _ _ a hd hd' => lerayEdge_naturality B ℓ g jg fW jW kbar jU C ψ φ d i m h a hd hd',
    fun d i m h T hd => lerayEdge_frobenius B ℓ g jg fW jW kbar jU C ψ φ p q hcard hφ d i m h T hd,
    fun d i m h T hd hi => injective_lerayEdge B ℓ g jg fW jW kbar jU C ψ φ d i m h hi T hd,
    fun d i m h T hd hi => isIso_lerayEdge B ℓ g jg fW jW kbar jU C ψ φ d i m h hi T hd⟩

end Discharge

end ZhangWeilII
