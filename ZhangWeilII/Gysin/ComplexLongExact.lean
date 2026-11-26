module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportConnectingMap
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportTruncation

/-!
# The Frobenius-equivariant long exact sequence of `RΓ_c` of a short exact sequence of complexes

In Section 2 of D. Zhang, *On an elementary proof of Weil II*, the long exact sequence (†) is
obtained by applying `RΓ_c(𝔸ⁿ, -)` to the triangle `i_* i^! 𝒢 → 𝒢 → Rj_* j^* 𝒢`, and all its maps
commute with the geometric Frobenius. This file provides the formal part of that step: for a short
exact sequence `0 → K' → K → K'' → 0` of bounded below complexes of sheaves of `Λ`-modules on
`X_étale` (`X` over a finite field `k`, with a compactification), the long exact sequence

`⋯ → Hⁱ(RΓ_c(X_k̄, K')) → Hⁱ(RΓ_c(X_k̄, K)) → Hⁱ(RΓ_c(X_k̄, K'')) --δ--> Hⁱ⁺¹(RΓ_c(X_k̄, K')) → ⋯`

is exact at all three kinds of terms, every map (the connecting map `δ` included) commutes with
the geometric Frobenius `π_X^*`, and every map is natural in the short exact sequence. It is then
specialized to the canonical truncation sequence `0 → τ_{≤ n} K → K → K / τ_{≤ n} K → 0`, whose
third term is quasi-isomorphic to `τ_{≥ n + 1} K`; for `K` a model of `Rj_* j^* 𝒢` and `n = 0`
this is the triangle above. This is the complex-level version of the library's statements for
sheaves (`Stacks.EtaleCohomology.compactSupportSheafδ` and its companions).

## Main definitions

* `ZhangWeilII.compactSupportComplexHomology`, `ZhangWeilII.compactSupportComplexFrobenius`: the
  functor `K ↦ Hⁱ(RΓ_c(X_k̄, K))` and the geometric Frobenius on it.
* `ZhangWeilII.compactSupportComplexδ`: the connecting map of a short exact sequence.
* `ZhangWeilII.plusTruncLEFunctor`, `ZhangWeilII.plusTruncLEQuotientFunctor`: `τ_{≤ n} K` and
  `K / τ_{≤ n} K` as functors of the bounded below complex `K`.
* `ZhangWeilII.compactSupportTruncLEι`, `compactSupportTruncLEπ`, `compactSupportTruncLEδ`: the
  three maps of the long exact sequence of the truncation sequence, as natural transformations.
* `ZhangWeilII.compactSupportToTruncGE`, `compactSupportTruncGEδ`: the same sequence with third
  term `τ_{≥ n + 1} K`.

## Main results

* `ZhangWeilII.compactSupportComplexδ_frobenius` and
  `ZhangWeilII.compactSupportComplexδ_naturality` give equivariance and naturality of
  the connecting morphism.
* `ZhangWeilII.exact_compactSupportTruncLEι_π`, `exact_compactSupportTruncLEπ_δ`,
  `exact_compactSupportTruncLEδ_ι` and the `_frobenius` lemmas: the truncation sequence.
* `ZhangWeilII.exact_compactSupportTruncLEι_toTruncGE`, `exact_compactSupportToTruncGE_δ`,
  `exact_compactSupportTruncGEδ_ι` and the `_frobenius` lemmas: the same with `τ_{≥ n + 1} K`.
* `ZhangWeilII.isIso_compactSupportTruncLEι_app` and the other isomorphism criteria, which
  identify the terms for a complex whose cohomology is concentrated in two consecutive degrees.

## Implementation notes

The connecting map is read off the distinguished triangle
`Stacks.EtaleCohomology.compactSupportFrobeniusTriangle` of the library, on which the Frobenius
acts by a morphism of triangles and whose connecting morphism is natural
(`Stacks.EtaleCohomology.compactSupportFrobeniusTriangle_mor₃_naturality`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.Frobenius Stacks.EtaleCohomology

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] CategoryTheory.Functor.commShiftRightDerivedFunctorPlus
  CategoryTheory.Functor.natTransCommShiftRightDerivedFunctorPlusUnit

variable (Λ : Type) [Ring Λ] {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p]
  (hcard : Fintype.card k = p ^ q)

/-! ### Cohomology of `RΓ_c` of a bounded below complex and its Frobenius -/

/-- `K ↦ Hⁱ(RΓ_c(X_k̄, K))` on bounded below complexes of sheaves of `Λ`-modules on `X_étale`. -/
abbrev compactSupportComplexHomology (i : ℤ) :
    CochainComplex.Plus (EtaleModules.{u, 0} Λ X) ⥤ ModuleCat.{u + 1} Λ :=
  compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar ⋙
    DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i

/-- The geometric Frobenius `π_X^*` on `Hⁱ(RΓ_c(X_k̄, K))`, naturally in the bounded below
complex `K`. The library's `Stacks.EtaleCohomology.compactSupportFrobeniusAlong` along a functor
`S` is `Functor.whiskerLeft S` of it, by definition. -/
abbrev compactSupportComplexFrobenius (i : ℤ) :
    compactSupportComplexHomology Λ f j kbar i ⟶ compactSupportComplexHomology Λ f j kbar i :=
  Functor.whiskerRight (canonicalCompactSupportFrobeniusNatTrans.{u, 0} Λ f j kbar p q hcard)
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i)

omit [Fintype k] in
/-- **`Hⁱ(RΓ_c(X_k̄, -))` inverts quasi-isomorphisms** of bounded below complexes. -/
theorem isIso_compactSupportComplexHomology_map_of_quasiIso (i : ℤ)
    {K L : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)} (φ : K ⟶ L) [QuasiIso φ.hom] :
    IsIso ((compactSupportComplexHomology Λ f j kbar i).map φ) := by
  have := isIso_compactSupportFrobeniusFunctor_map_of_quasiIso Λ f j kbar φ
  exact inferInstanceAs (IsIso ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i).map
    ((compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar).map φ)))

/-! ### The connecting map of a short exact sequence of bounded below complexes -/

section ShortExact

variable {S : ShortComplex (CochainComplex (EtaleModules.{u, 0} Λ X) ℤ)} (hS : S.ShortExact)
  (h₁ : CochainComplex.plus _ S.X₁) (h₂ : CochainComplex.plus _ S.X₂)
  (h₃ : CochainComplex.plus _ S.X₃)

/-- **The connecting map `Hⁱ(RΓ_c(X_k̄, K'')) ⟶ Hⁱ⁺¹(RΓ_c(X_k̄, K'))`** of a short exact sequence
`0 → K' → K → K'' → 0` of bounded below complexes of sheaves of `Λ`-modules on `X_étale`, read off
the distinguished triangle `Stacks.EtaleCohomology.compactSupportFrobeniusTriangle`. -/
def compactSupportComplexδ (i i' : ℤ) (hi : i + 1 = i') :
    (compactSupportComplexHomology Λ f j kbar i).obj ⟨S.X₃, h₃⟩ ⟶
      (compactSupportComplexHomology Λ f j kbar i').obj ⟨S.X₁, h₁⟩ :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Λ) 0).homologySequenceδ
    (compactSupportFrobeniusTriangle.{u, 0} Λ f j kbar p q hcard hS h₁ h₂ h₃) i i' hi

variable {S' : ShortComplex (CochainComplex (EtaleModules.{u, 0} Λ X) ℤ)} (hS' : S'.ShortExact)
  (h₁' : CochainComplex.plus _ S'.X₁) (h₂' : CochainComplex.plus _ S'.X₂)
  (h₃' : CochainComplex.plus _ S'.X₃)

/-- The morphism of distinguished triangles of `RΓ_c(X_k̄, -)` induced by a morphism of short
exact sequences of bounded below complexes. -/
def compactSupportComplexTriangleMap (φ : S ⟶ S') :
    compactSupportFrobeniusTriangle.{u, 0} Λ f j kbar p q hcard hS h₁ h₂ h₃ ⟶
      compactSupportFrobeniusTriangle.{u, 0} Λ f j kbar p q hcard hS' h₁' h₂' h₃' where
  hom₁ := compactSupportComplexMap Λ f j kbar h₁ h₁' φ.τ₁
  hom₂ := compactSupportComplexMap Λ f j kbar h₂ h₂' φ.τ₂
  hom₃ := compactSupportComplexMap Λ f j kbar h₃ h₃' φ.τ₃
  comm₁ := map_homMk_comp_eq (compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar ⋙
    DerivedCategory.Plus.ι) _ _ _ _ _ _ _ _ φ.comm₁₂.symm
  comm₂ := map_homMk_comp_eq (compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar ⋙
    DerivedCategory.Plus.ι) _ _ _ _ _ _ _ _ φ.comm₂₃.symm
  comm₃ := compactSupportFrobeniusTriangle_mor₃_naturality Λ f j kbar p q hcard hS hS'
    h₁ h₂ h₃ h₁' h₂' h₃' φ

/-- **The connecting maps are natural** in the short exact sequence of bounded below
complexes. -/
theorem compactSupportComplexδ_naturality (φ : S ⟶ S') (i i' : ℤ) (hi : i + 1 = i') :
    (compactSupportComplexHomology Λ f j kbar i).map
        (ObjectProperty.homMk φ.τ₃ : (⟨S.X₃, h₃⟩ : CochainComplex.Plus _) ⟶ ⟨S'.X₃, h₃'⟩) ≫
        compactSupportComplexδ Λ f j kbar p q hcard hS' h₁' h₂' h₃' i i' hi =
      compactSupportComplexδ Λ f j kbar p q hcard hS h₁ h₂ h₃ i i' hi ≫
        (compactSupportComplexHomology Λ f j kbar i').map
          (ObjectProperty.homMk φ.τ₁ : (⟨S.X₁, h₁⟩ : CochainComplex.Plus _) ⟶ ⟨S'.X₁, h₁'⟩) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Λ) 0).homologySequenceδ_naturality
    (compactSupportComplexTriangleMap Λ f j kbar p q hcard hS h₁ h₂ h₃ hS' h₁' h₂' h₃' φ) i i' hi

/-- **The connecting maps commute with the canonical geometric Frobenius `π_X^*`.** -/
theorem compactSupportComplexδ_frobenius (i i' : ℤ) (hi : i + 1 = i') :
    (compactSupportComplexFrobenius Λ f j kbar p q hcard i).app ⟨S.X₃, h₃⟩ ≫
        compactSupportComplexδ Λ f j kbar p q hcard hS h₁ h₂ h₃ i i' hi =
      compactSupportComplexδ Λ f j kbar p q hcard hS h₁ h₂ h₃ i i' hi ≫
        (compactSupportComplexFrobenius Λ f j kbar p q hcard i').app ⟨S.X₁, h₁⟩ :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Λ) 0).homologySequenceδ_naturality
    (compactSupportFrobeniusTriangleEndo.{u, 0} Λ f j kbar p q hcard hS h₁ h₂ h₃) i i' hi

/-- **Exactness at `Hⁱ(RΓ_c(X_k̄, K''))`**:
`Hⁱ(RΓ_c(X_k̄, K)) ⟶ Hⁱ(RΓ_c(X_k̄, K'')) ⟶ Hⁱ⁺¹(RΓ_c(X_k̄, K'))` is exact. -/
theorem exact_compactSupportComplex_g_δ (i i' : ℤ) (hi : i + 1 = i') :
    Function.Exact
      ((compactSupportComplexHomology Λ f j kbar i).map
        (ObjectProperty.homMk S.g : (⟨S.X₂, h₂⟩ : CochainComplex.Plus _) ⟶ ⟨S.X₃, h₃⟩)).hom
      (compactSupportComplexδ Λ f j kbar p q hcard hS h₁ h₂ h₃ i i' hi).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Λ) 0).homologySequence_exact₃ _
      (compactSupportFrobeniusTriangle_distinguished.{u, 0} Λ f j kbar p q hcard hS h₁ h₂ h₃)
      i i' hi)

/-- **Exactness at `Hⁱ⁺¹(RΓ_c(X_k̄, K'))`**:
`Hⁱ(RΓ_c(X_k̄, K'')) ⟶ Hⁱ⁺¹(RΓ_c(X_k̄, K')) ⟶ Hⁱ⁺¹(RΓ_c(X_k̄, K))` is exact. -/
theorem exact_compactSupportComplex_δ_f (i i' : ℤ) (hi : i + 1 = i') :
    Function.Exact
      (compactSupportComplexδ Λ f j kbar p q hcard hS h₁ h₂ h₃ i i' hi).hom
      ((compactSupportComplexHomology Λ f j kbar i').map
        (ObjectProperty.homMk S.f : (⟨S.X₁, h₁⟩ : CochainComplex.Plus _) ⟶ ⟨S.X₂, h₂⟩)).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Λ) 0).homologySequence_exact₁ _
      (compactSupportFrobeniusTriangle_distinguished.{u, 0} Λ f j kbar p q hcard hS h₁ h₂ h₃)
      i i' hi)

end ShortExact

/-! ### The canonical truncation sequence, functorially -/

section TruncationSequence

variable {C : Type*} [Category* C] [Abelian C]

/-- The morphism of truncation sequences `0 → τ_{≤ n} K → K → K / τ_{≤ n} K → 0` induced by a
morphism of complexes. -/
def shortComplexTruncLEMap {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ) :
    K.shortComplexTruncLE n ⟶ L.shortComplexTruncLE n where
  τ₁ := CochainComplex.truncLEMap φ n
  τ₂ := φ
  τ₃ := cokernel.map _ _ (CochainComplex.truncLEMap φ n) φ
    (CochainComplex.ιTruncLE_naturality φ n).symm
  comm₁₂ := CochainComplex.ιTruncLE_naturality φ n
  comm₂₃ := (cokernel.π_desc _ _ _).symm

/-- The map induced on the quotients `K / τ_{≤ n} K` is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem shortComplexTruncLE_g_map_τ₃ {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ) :
    (K.shortComplexTruncLE n).g ≫ (shortComplexTruncLEMap φ n).τ₃ =
      φ ≫ (L.shortComplexTruncLE n).g :=
  (shortComplexTruncLEMap φ n).comm₂₃.symm

/-- The morphism of truncation sequences induced by an identity is the identity. -/
theorem shortComplexTruncLEMap_id (K : CochainComplex C ℤ) (n : ℤ) :
    shortComplexTruncLEMap (𝟙 K) n = 𝟙 _ := by
  refine ShortComplex.hom_ext _ _ (HomologicalComplex.truncLEMap_id K _) rfl ?_
  rw [← cancel_epi (K.shortComplexTruncLE n).g]
  exact (shortComplexTruncLE_g_map_τ₃ (𝟙 K) n).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The morphism of truncation sequences induced by a composition. -/
theorem shortComplexTruncLEMap_comp {K L M : CochainComplex C ℤ} (φ : K ⟶ L) (ψ : L ⟶ M)
    (n : ℤ) :
    shortComplexTruncLEMap (φ ≫ ψ) n =
      shortComplexTruncLEMap φ n ≫ shortComplexTruncLEMap ψ n := by
  refine ShortComplex.hom_ext _ _ (HomologicalComplex.truncLEMap_comp φ ψ _) rfl ?_
  rw [← cancel_epi (K.shortComplexTruncLE n).g]
  exact (shortComplexTruncLE_g_map_τ₃ (φ ≫ ψ) n).trans
    ((Category.assoc φ ψ _).trans
      ((congrArg (φ ≫ ·) (shortComplexTruncLE_g_map_τ₃ ψ n).symm).trans
        ((Category.assoc φ _ _).symm.trans (shortComplexTruncLE_g_map_τ₃_assoc φ n _).symm)))

/-- The truncation `τ_{≤ n} K` of a bounded below complex is bounded below. -/
theorem plus_truncLE_of_plus {K : CochainComplex C ℤ} (hK : CochainComplex.plus C K) (n : ℤ) :
    CochainComplex.plus C (K.truncLE n) := by
  obtain ⟨a, ha⟩ := hK
  exact ⟨a, CochainComplex.isStrictlyGE_truncLE K a n⟩

/-- The quotient `K / τ_{≤ n} K` of a bounded below complex is bounded below. -/
theorem plus_truncLEQuotient_of_plus {K : CochainComplex C ℤ} (hK : CochainComplex.plus C K)
    (n : ℤ) : CochainComplex.plus C (K.shortComplexTruncLE n).X₃ := by
  obtain ⟨a, ha⟩ := hK
  refine ⟨a, ?_⟩
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  have hS := (K.shortComplexTruncLE_shortExact n).map_of_exact
    (HomologicalComplex.eval _ (ComplexShape.up ℤ) i)
  have := hS.epi_g
  exact IsZero.of_epi ((K.shortComplexTruncLE n).g.f i) (K.isZero_of_isStrictlyGE a i hi)

/-- **The canonical truncation `τ_{≤ n}`** on bounded below complexes. -/
def plusTruncLEFunctor (n : ℤ) : CochainComplex.Plus C ⥤ CochainComplex.Plus C where
  obj K := ⟨K.obj.truncLE n, plus_truncLE_of_plus K.property n⟩
  map φ := ObjectProperty.homMk (CochainComplex.truncLEMap φ.hom n)
  map_id K := ObjectProperty.hom_ext _ (HomologicalComplex.truncLEMap_id K.obj _)
  map_comp φ ψ := ObjectProperty.hom_ext _ (HomologicalComplex.truncLEMap_comp φ.hom ψ.hom _)

/-- **The quotient `K / τ_{≤ n} K`** on bounded below complexes. -/
def plusTruncLEQuotientFunctor (n : ℤ) : CochainComplex.Plus C ⥤ CochainComplex.Plus C where
  obj K := ⟨(K.obj.shortComplexTruncLE n).X₃, plus_truncLEQuotient_of_plus K.property n⟩
  map φ := ObjectProperty.homMk (shortComplexTruncLEMap φ.hom n).τ₃
  map_id K := ObjectProperty.hom_ext _
    (congrArg ShortComplex.Hom.τ₃ (shortComplexTruncLEMap_id K.obj n))
  map_comp φ ψ := ObjectProperty.hom_ext _
    (congrArg ShortComplex.Hom.τ₃ (shortComplexTruncLEMap_comp φ.hom ψ.hom n))

/-- The inclusion `τ_{≤ n} K ⟶ K`, naturally in the bounded below complex `K`. -/
def plusιTruncLE (n : ℤ) : plusTruncLEFunctor (C := C) n ⟶ 𝟭 _ where
  app K := ObjectProperty.homMk (K.obj.ιTruncLE n)
  naturality _ _ φ := ObjectProperty.hom_ext _ (CochainComplex.ιTruncLE_naturality φ.hom n)

/-- The projection `K ⟶ K / τ_{≤ n} K`, naturally in the bounded below complex `K`. -/
def plusπTruncLEQuotient (n : ℤ) : 𝟭 _ ⟶ plusTruncLEQuotientFunctor (C := C) n where
  app K := ObjectProperty.homMk (K.obj.shortComplexTruncLE n).g
  naturality _ _ φ := ObjectProperty.hom_ext _ (shortComplexTruncLE_g_map_τ₃ φ.hom n).symm

/-- The quasi-isomorphisms `K / τ_{≤ n} K ⟶ τ_{≥ n + 1} K` are natural in the complex `K`. -/
theorem shortComplexTruncLEMap_τ₃_toTruncGE {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n n' : ℤ)
    (h : n + 1 = n') :
    (shortComplexTruncLEMap φ n).τ₃ ≫ L.shortComplexTruncLEX₃ToTruncGE n n' h =
      K.shortComplexTruncLEX₃ToTruncGE n n' h ≫ CochainComplex.truncGEMap φ n' := by
  have h₁ : (K.shortComplexTruncLE n).g ≫ (shortComplexTruncLEMap φ n).τ₃ ≫
      L.shortComplexTruncLEX₃ToTruncGE n n' h = φ ≫ L.πTruncGE n' :=
    (shortComplexTruncLE_g_map_τ₃_assoc φ n _).trans ((Category.assoc φ _ _).trans
      (congrArg (φ ≫ ·) (L.g_shortComplexTruncLEX₃ToTruncGE n n' h)))
  have h₂ : (K.shortComplexTruncLE n).g ≫ K.shortComplexTruncLEX₃ToTruncGE n n' h ≫
      CochainComplex.truncGEMap φ n' = φ ≫ L.πTruncGE n' :=
    (K.g_shortComplexTruncLEX₃ToTruncGE_assoc n n' h _).trans
      (CochainComplex.πTruncGE_naturality φ n')
  rw [← cancel_epi (K.shortComplexTruncLE n).g]
  exact h₁.trans h₂.symm

/-- The quasi-isomorphism `K / τ_{≤ n} K ⟶ τ_{≥ n + 1} K`, naturally in the bounded below
complex `K`. -/
def plusTruncLEQuotientToTruncGE (n n' : ℤ) (h : n + 1 = n') :
    plusTruncLEQuotientFunctor (C := C) n ⟶ CochainComplex.Plus.truncGEFunctor n' where
  app K := ObjectProperty.homMk (K.obj.shortComplexTruncLEX₃ToTruncGE n n' h)
  naturality _ _ φ := ObjectProperty.hom_ext _ (shortComplexTruncLEMap_τ₃_toTruncGE φ.hom n n' h)

/-- `K / τ_{≤ n} K ⟶ τ_{≥ n + 1} K` is a quasi-isomorphism. -/
instance quasiIso_plusTruncLEQuotientToTruncGE_app (n n' : ℤ) (h : n + 1 = n')
    (K : CochainComplex.Plus C) : QuasiIso ((plusTruncLEQuotientToTruncGE n n' h).app K).hom :=
  inferInstanceAs (QuasiIso (K.obj.shortComplexTruncLEX₃ToTruncGE n n' h))

/-- The composite `K ⟶ K / τ_{≤ n} K ⟶ τ_{≥ n + 1} K` is the canonical map `K ⟶ τ_{≥ n + 1} K`. -/
theorem plusπTruncLEQuotient_comp_toTruncGE (n n' : ℤ) (h : n + 1 = n') :
    plusπTruncLEQuotient (C := C) n ≫ plusTruncLEQuotientToTruncGE n n' h =
      CochainComplex.Plus.πTruncGE n' :=
  NatTrans.ext (funext fun K =>
    ObjectProperty.hom_ext _ (K.obj.g_shortComplexTruncLEX₃ToTruncGE n n' h))

/-- If `Hᵐ(K) = 0` for `m > a`, then the same holds for the truncation `τ_{≥ n} K`. -/
theorem isLE_truncGE (K : CochainComplex C ℤ) (n a : ℤ) [K.IsLE a] : (K.truncGE n).IsLE a := by
  rw [CochainComplex.isLE_iff]
  intro i hi
  by_cases hn : n ≤ i
  · exact (quasiIsoAt_iff_exactAt (K.πTruncGE n) i (K.exactAt_of_isLE a i hi)).1
      (K.quasiIsoAt_πTruncGE n i hn)
  · exact HomologicalComplex.ExactAt.of_isZero
      ((K.truncGE n).isZero_of_isStrictlyGE n i (by lia))

end TruncationSequence

/-! ### Transport of exactness along bijections -/

section Exact

variable {A A' B B' C : Type*} [Zero C] {a : A → B} {b : B → C}

/-- Exactness of `A → B → C` is preserved by precomposing the first map with a surjection. -/
private theorem exact_comp_of_surjective (h : Function.Exact a b) {s : A' → A}
    (hs : Function.Surjective s) : Function.Exact (a ∘ s) b :=
  fun y => (h y).trans (by rw [hs.range_comp])

/-- Exactness of `A → B → C` is preserved by replacing the middle term by a bijective copy. -/
private theorem exact_comp_of_inverse (h : Function.Exact a b) {e : B → B'} {e' : B' → B}
    (h₁ : ∀ y, e (e' y) = y) (h₂ : ∀ x, e' (e x) = x) : Function.Exact (e ∘ a) (b ∘ e') := by
  intro y
  refine (h (e' y)).trans ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (congrArg e hx).trans (h₁ y)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, (h₂ (a x)).symm⟩

end Exact

/-! ### The long exact sequence of the truncation sequence -/

section TruncationCohomology

/-- `K ↦ Hⁱ(RΓ_c(X_k̄, τ_{≤ n} K))`. -/
abbrev compactSupportTruncLEHomology (n i : ℤ) :
    CochainComplex.Plus (EtaleModules.{u, 0} Λ X) ⥤ ModuleCat.{u + 1} Λ :=
  plusTruncLEFunctor n ⋙ compactSupportComplexHomology Λ f j kbar i

/-- `K ↦ Hⁱ(RΓ_c(X_k̄, K / τ_{≤ n} K))`. -/
abbrev compactSupportTruncLEQuotientHomology (n i : ℤ) :
    CochainComplex.Plus (EtaleModules.{u, 0} Λ X) ⥤ ModuleCat.{u + 1} Λ :=
  plusTruncLEQuotientFunctor n ⋙ compactSupportComplexHomology Λ f j kbar i

/-- `Hⁱ(RΓ_c(X_k̄, τ_{≤ n} K)) ⟶ Hⁱ(RΓ_c(X_k̄, K))`, naturally in `K`. -/
def compactSupportTruncLEι (n i : ℤ) :
    compactSupportTruncLEHomology Λ f j kbar n i ⟶ compactSupportComplexHomology Λ f j kbar i where
  app K := (compactSupportComplexHomology Λ f j kbar i).map ((plusιTruncLE n).app K)
  naturality _ _ φ :=
    (((compactSupportComplexHomology Λ f j kbar i).map_comp _ _).symm.trans
      (congrArg (compactSupportComplexHomology Λ f j kbar i).map
        ((plusιTruncLE n).naturality φ))).trans
      ((compactSupportComplexHomology Λ f j kbar i).map_comp _ _)

/-- `Hⁱ(RΓ_c(X_k̄, K)) ⟶ Hⁱ(RΓ_c(X_k̄, K / τ_{≤ n} K))`, naturally in `K`. -/
def compactSupportTruncLEπ (n i : ℤ) :
    compactSupportComplexHomology Λ f j kbar i ⟶
      compactSupportTruncLEQuotientHomology Λ f j kbar n i where
  app K := (compactSupportComplexHomology Λ f j kbar i).map ((plusπTruncLEQuotient n).app K)
  naturality _ _ φ :=
    (((compactSupportComplexHomology Λ f j kbar i).map_comp _ _).symm.trans
      (congrArg (compactSupportComplexHomology Λ f j kbar i).map
        ((plusπTruncLEQuotient n).naturality φ))).trans
      ((compactSupportComplexHomology Λ f j kbar i).map_comp _ _)

/-- **The connecting map `Hⁱ(RΓ_c(X_k̄, K / τ_{≤ n} K)) ⟶ Hⁱ⁺¹(RΓ_c(X_k̄, τ_{≤ n} K))`** of the
truncation sequence `0 → τ_{≤ n} K → K → K / τ_{≤ n} K → 0`, naturally in the bounded below
complex `K`. -/
def compactSupportTruncLEδ (n i i' : ℤ) (hi : i + 1 = i') :
    compactSupportTruncLEQuotientHomology Λ f j kbar n i ⟶
      compactSupportTruncLEHomology Λ f j kbar n i' where
  app K := compactSupportComplexδ Λ f j kbar p q hcard (K.obj.shortComplexTruncLE_shortExact n)
    (plus_truncLE_of_plus K.property n) K.property (plus_truncLEQuotient_of_plus K.property n)
    i i' hi
  naturality K L φ := compactSupportComplexδ_naturality Λ f j kbar p q hcard
    (K.obj.shortComplexTruncLE_shortExact n) (plus_truncLE_of_plus K.property n) K.property
    (plus_truncLEQuotient_of_plus K.property n) (L.obj.shortComplexTruncLE_shortExact n)
    (plus_truncLE_of_plus L.property n) L.property (plus_truncLEQuotient_of_plus L.property n)
    (shortComplexTruncLEMap φ.hom n) i i' hi

/-- **Exactness at `Hⁱ(RΓ_c(X_k̄, K))`** of the long exact sequence of the truncation sequence. -/
theorem exact_compactSupportTruncLEι_π (n i : ℤ)
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) :
    Function.Exact ((compactSupportTruncLEι Λ f j kbar n i).app K).hom
      ((compactSupportTruncLEπ Λ f j kbar n i).app K).hom :=
  exact_homology_compactSupportFrobeniusFunctor_map Λ f j kbar
    (K.obj.shortComplexTruncLE_shortExact n) (plus_truncLE_of_plus K.property n) K.property
    (plus_truncLEQuotient_of_plus K.property n) i

/-- **Exactness at `Hⁱ(RΓ_c(X_k̄, K / τ_{≤ n} K))`** of the long exact sequence of the truncation
sequence. -/
theorem exact_compactSupportTruncLEπ_δ (n i i' : ℤ) (hi : i + 1 = i')
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) :
    Function.Exact ((compactSupportTruncLEπ Λ f j kbar n i).app K).hom
      ((compactSupportTruncLEδ Λ f j kbar p q hcard n i i' hi).app K).hom :=
  exact_compactSupportComplex_g_δ Λ f j kbar p q hcard _ _ _ _ i i' hi

/-- **Exactness at `Hⁱ⁺¹(RΓ_c(X_k̄, τ_{≤ n} K))`** of the long exact sequence of the truncation
sequence. -/
theorem exact_compactSupportTruncLEδ_ι (n i i' : ℤ) (hi : i + 1 = i')
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) :
    Function.Exact ((compactSupportTruncLEδ Λ f j kbar p q hcard n i i' hi).app K).hom
      ((compactSupportTruncLEι Λ f j kbar n i').app K).hom :=
  exact_compactSupportComplex_δ_f Λ f j kbar p q hcard _ _ _ _ i i' hi

/-- **`Hⁱ(RΓ_c(X_k̄, τ_{≤ n} K)) ⟶ Hⁱ(RΓ_c(X_k̄, K))` commutes with the geometric Frobenius.** -/
theorem compactSupportTruncLEι_frobenius (n i : ℤ) :
    compactSupportFrobeniusAlong Λ f j kbar p q hcard (plusTruncLEFunctor n) i ≫
        compactSupportTruncLEι Λ f j kbar n i =
      compactSupportTruncLEι Λ f j kbar n i ≫
        compactSupportComplexFrobenius Λ f j kbar p q hcard i :=
  NatTrans.ext (funext fun K =>
    ((compactSupportComplexFrobenius Λ f j kbar p q hcard i).naturality
      ((plusιTruncLE n).app K)).symm)

/-- **The connecting map `Hⁱ(RΓ_c(X_k̄, K / τ_{≤ n} K)) ⟶ Hⁱ⁺¹(RΓ_c(X_k̄, τ_{≤ n} K))` commutes
with the geometric Frobenius.** -/
theorem compactSupportTruncLEδ_frobenius (n i i' : ℤ) (hi : i + 1 = i') :
    compactSupportFrobeniusAlong Λ f j kbar p q hcard (plusTruncLEQuotientFunctor n) i ≫
        compactSupportTruncLEδ Λ f j kbar p q hcard n i i' hi =
      compactSupportTruncLEδ Λ f j kbar p q hcard n i i' hi ≫
        compactSupportFrobeniusAlong Λ f j kbar p q hcard (plusTruncLEFunctor n) i' :=
  NatTrans.ext (funext fun _ =>
    compactSupportComplexδ_frobenius Λ f j kbar p q hcard _ _ _ _ i i' hi)

/-! ### The quotient `K / τ_{≤ n} K` and the truncation `τ_{≥ n + 1} K` -/

/-- `Hⁱ(RΓ_c(X_k̄, K / τ_{≤ n} K)) ⟶ Hⁱ(RΓ_c(X_k̄, τ_{≥ n + 1} K))`, naturally in `K`; it is an
isomorphism (`isIso_compactSupportTruncLEQuotientToTruncGE`). -/
def compactSupportTruncLEQuotientToTruncGE (n n' : ℤ) (h : n + 1 = n') (i : ℤ) :
    compactSupportTruncLEQuotientHomology Λ f j kbar n i ⟶
      compactSupportTruncHomology Λ f j kbar n' i :=
  Functor.whiskerRight (plusTruncLEQuotientToTruncGE n n' h)
    (compactSupportComplexHomology Λ f j kbar i)

omit [Fintype k] in
/-- `Hⁱ(RΓ_c(X_k̄, K / τ_{≤ n} K)) ⟶ Hⁱ(RΓ_c(X_k̄, τ_{≥ n + 1} K))` is an isomorphism. -/
instance isIso_compactSupportTruncLEQuotientToTruncGE (n n' : ℤ) (h : n + 1 = n') (i : ℤ) :
    IsIso (compactSupportTruncLEQuotientToTruncGE Λ f j kbar n n' h i) := by
  have : ∀ K, IsIso ((compactSupportTruncLEQuotientToTruncGE Λ f j kbar n n' h i).app K) :=
    fun K => isIso_compactSupportComplexHomology_map_of_quasiIso Λ f j kbar i
      ((plusTruncLEQuotientToTruncGE n n' h).app K)
  exact NatIso.isIso_of_isIso_app _

/-- **`Hⁱ(RΓ_c(X_k̄, K / τ_{≤ n} K)) ⟶ Hⁱ(RΓ_c(X_k̄, τ_{≥ n + 1} K))` commutes with the geometric
Frobenius.** -/
theorem compactSupportTruncLEQuotientToTruncGE_frobenius (n n' : ℤ) (h : n + 1 = n') (i : ℤ) :
    compactSupportFrobeniusAlong Λ f j kbar p q hcard (plusTruncLEQuotientFunctor n) i ≫
        compactSupportTruncLEQuotientToTruncGE Λ f j kbar n n' h i =
      compactSupportTruncLEQuotientToTruncGE Λ f j kbar n n' h i ≫
        compactSupportFrobeniusAlong Λ f j kbar p q hcard
          (CochainComplex.Plus.truncGEFunctor n') i :=
  compactSupportFrobeniusAlong_whiskerRight Λ f j kbar p q hcard _ i

/-- `Hⁱ(RΓ_c(X_k̄, K)) ⟶ Hⁱ(RΓ_c(X_k̄, τ_{≥ m} K))`, naturally in `K`. -/
def compactSupportToTruncGE (m i : ℤ) :
    compactSupportComplexHomology Λ f j kbar i ⟶ compactSupportTruncHomology Λ f j kbar m i where
  app K := (compactSupportComplexHomology Λ f j kbar i).map
    ((CochainComplex.Plus.πTruncGE m).app K)
  naturality _ _ φ :=
    (((compactSupportComplexHomology Λ f j kbar i).map_comp _ _).symm.trans
      (congrArg (compactSupportComplexHomology Λ f j kbar i).map
        ((CochainComplex.Plus.πTruncGE m).naturality φ))).trans
      ((compactSupportComplexHomology Λ f j kbar i).map_comp _ _)

omit [Fintype k] in
/-- The composite `Hⁱ(RΓ_c(X_k̄, K)) ⟶ Hⁱ(RΓ_c(X_k̄, K / τ_{≤ n} K)) ⟶ Hⁱ(RΓ_c(X_k̄, τ_{≥ n+1} K))`
is induced by the canonical map `K ⟶ τ_{≥ n + 1} K`. -/
theorem compactSupportTruncLEπ_comp_toTruncGE (n n' : ℤ) (h : n + 1 = n') (i : ℤ) :
    compactSupportTruncLEπ Λ f j kbar n i ≫
        compactSupportTruncLEQuotientToTruncGE Λ f j kbar n n' h i =
      compactSupportToTruncGE Λ f j kbar n' i :=
  NatTrans.ext (funext fun K =>
    ((compactSupportComplexHomology Λ f j kbar i).map_comp _ _).symm.trans
      (congrArg (compactSupportComplexHomology Λ f j kbar i).map
        (congrArg (fun t => t.app K) (plusπTruncLEQuotient_comp_toTruncGE n n' h))))

/-- **The connecting map `Hⁱ(RΓ_c(X_k̄, τ_{≥ n + 1} K)) ⟶ Hⁱ⁺¹(RΓ_c(X_k̄, τ_{≤ n} K))`** of the
truncation triangle `τ_{≤ n} K → K → τ_{≥ n + 1} K`, naturally in the bounded below complex `K`:
the connecting map of `0 → τ_{≤ n} K → K → K / τ_{≤ n} K → 0` read through the quasi-isomorphism
`K / τ_{≤ n} K ⟶ τ_{≥ n + 1} K`. -/
def compactSupportTruncGEδ (n n' : ℤ) (h : n + 1 = n') (i i' : ℤ) (hi : i + 1 = i') :
    compactSupportTruncHomology Λ f j kbar n' i ⟶ compactSupportTruncLEHomology Λ f j kbar n i' :=
  inv (compactSupportTruncLEQuotientToTruncGE Λ f j kbar n n' h i) ≫
    compactSupportTruncLEδ Λ f j kbar p q hcard n i i' hi

/-- **Exactness at `Hⁱ(RΓ_c(X_k̄, K))`** of
`Hⁱ(RΓ_c(X_k̄, τ_{≤ n} K)) ⟶ Hⁱ(RΓ_c(X_k̄, K)) ⟶ Hⁱ(RΓ_c(X_k̄, τ_{≥ n + 1} K))`. -/
theorem exact_compactSupportTruncLEι_toTruncGE (n n' : ℤ) (h : n + 1 = n') (i : ℤ)
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) :
    Function.Exact ((compactSupportTruncLEι Λ f j kbar n i).app K).hom
      ((compactSupportToTruncGE Λ f j kbar n' i).app K).hom := by
  rw [← compactSupportTruncLEπ_comp_toTruncGE Λ f j kbar n n' h i]
  let e := (compactSupportTruncLEQuotientToTruncGE Λ f j kbar n n' h i).app K
  exact (exact_compactSupportTruncLEι_π Λ f j kbar n i K).comp_injective e.hom
    (ConcreteCategory.bijective_of_isIso e).1 (map_zero e.hom)

/-- **Exactness at `Hⁱ(RΓ_c(X_k̄, τ_{≥ n + 1} K))`** of
`Hⁱ(RΓ_c(X_k̄, K)) ⟶ Hⁱ(RΓ_c(X_k̄, τ_{≥ n + 1} K)) ⟶ Hⁱ⁺¹(RΓ_c(X_k̄, τ_{≤ n} K))`. -/
theorem exact_compactSupportToTruncGE_δ (n n' : ℤ) (h : n + 1 = n') (i i' : ℤ) (hi : i + 1 = i')
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) :
    Function.Exact ((compactSupportToTruncGE Λ f j kbar n' i).app K).hom
      ((compactSupportTruncGEδ Λ f j kbar p q hcard n n' h i i' hi).app K).hom := by
  let e := (compactSupportTruncLEQuotientToTruncGE Λ f j kbar n n' h i).app K
  have h₁ : (compactSupportToTruncGE Λ f j kbar n' i).app K =
      (compactSupportTruncLEπ Λ f j kbar n i).app K ≫ e :=
    (congrArg (fun t => t.app K) (compactSupportTruncLEπ_comp_toTruncGE Λ f j kbar n n' h i)).symm
  have h₂ : (compactSupportTruncGEδ Λ f j kbar p q hcard n n' h i i' hi).app K =
      inv e ≫ (compactSupportTruncLEδ Λ f j kbar p q hcard n i i' hi).app K := by
    rw [compactSupportTruncGEδ, NatTrans.comp_app, NatIso.isIso_inv_app]
  rw [h₁, h₂]
  exact exact_comp_of_inverse (exact_compactSupportTruncLEπ_δ Λ f j kbar p q hcard n i i' hi K)
    (e := e.hom) (e' := (inv e).hom)
    (fun y => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (IsIso.inv_hom_id e)) y)
    (fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (IsIso.hom_inv_id e)) x)

/-- **Exactness at `Hⁱ⁺¹(RΓ_c(X_k̄, τ_{≤ n} K))`** of
`Hⁱ(RΓ_c(X_k̄, τ_{≥ n + 1} K)) ⟶ Hⁱ⁺¹(RΓ_c(X_k̄, τ_{≤ n} K)) ⟶ Hⁱ⁺¹(RΓ_c(X_k̄, K))`. -/
theorem exact_compactSupportTruncGEδ_ι (n n' : ℤ) (h : n + 1 = n') (i i' : ℤ) (hi : i + 1 = i')
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) :
    Function.Exact ((compactSupportTruncGEδ Λ f j kbar p q hcard n n' h i i' hi).app K).hom
      ((compactSupportTruncLEι Λ f j kbar n i').app K).hom := by
  let e := (compactSupportTruncLEQuotientToTruncGE Λ f j kbar n n' h i).app K
  have h₂ : (compactSupportTruncGEδ Λ f j kbar p q hcard n n' h i i' hi).app K =
      inv e ≫ (compactSupportTruncLEδ Λ f j kbar p q hcard n i i' hi).app K := by
    rw [compactSupportTruncGEδ, NatTrans.comp_app, NatIso.isIso_inv_app]
  rw [h₂]
  exact exact_comp_of_surjective
    (exact_compactSupportTruncLEδ_ι Λ f j kbar p q hcard n i i' hi K) (s := (inv e).hom)
    (ConcreteCategory.bijective_of_isIso (inv e)).2

/-- **`Hⁱ(RΓ_c(X_k̄, K)) ⟶ Hⁱ(RΓ_c(X_k̄, τ_{≥ m} K))` commutes with the geometric Frobenius.** -/
theorem compactSupportToTruncGE_frobenius (m i : ℤ) :
    compactSupportComplexFrobenius Λ f j kbar p q hcard i ≫
        compactSupportToTruncGE Λ f j kbar m i =
      compactSupportToTruncGE Λ f j kbar m i ≫
        compactSupportFrobeniusAlong Λ f j kbar p q hcard
          (CochainComplex.Plus.truncGEFunctor m) i :=
  NatTrans.ext (funext fun K =>
    ((compactSupportComplexFrobenius Λ f j kbar p q hcard i).naturality
      ((CochainComplex.Plus.πTruncGE m).app K)).symm)

/-- **The connecting map `Hⁱ(RΓ_c(X_k̄, τ_{≥ n + 1} K)) ⟶ Hⁱ⁺¹(RΓ_c(X_k̄, τ_{≤ n} K))` commutes
with the geometric Frobenius.** -/
theorem compactSupportTruncGEδ_frobenius (n n' : ℤ) (h : n + 1 = n') (i i' : ℤ)
    (hi : i + 1 = i') :
    compactSupportFrobeniusAlong Λ f j kbar p q hcard (CochainComplex.Plus.truncGEFunctor n') i ≫
        compactSupportTruncGEδ Λ f j kbar p q hcard n n' h i i' hi =
      compactSupportTruncGEδ Λ f j kbar p q hcard n n' h i i' hi ≫
        compactSupportFrobeniusAlong Λ f j kbar p q hcard (plusTruncLEFunctor n) i' := by
  have h₁ := compactSupportTruncLEQuotientToTruncGE_frobenius Λ f j kbar p q hcard n n' h i
  have h₂ := compactSupportTruncLEδ_frobenius Λ f j kbar p q hcard n i i' hi
  rw [compactSupportTruncGEδ, Category.assoc, ← h₂, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [IsIso.comp_inv_eq, Category.assoc, h₁, IsIso.inv_hom_id_assoc]

/-! ### Isomorphism criteria -/

omit [Fintype k] in
/-- If `Hᵐ(K) = 0` for `m > n`, then `Hⁱ(RΓ_c(X_k̄, τ_{≤ n} K)) ⟶ Hⁱ(RΓ_c(X_k̄, K))` is an
isomorphism. -/
theorem isIso_compactSupportTruncLEι_app (n i : ℤ)
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) [K.obj.IsLE n] :
    IsIso ((compactSupportTruncLEι Λ f j kbar n i).app K) := by
  have : QuasiIso ((plusιTruncLE n).app K).hom := inferInstanceAs (QuasiIso (K.obj.ιTruncLE n))
  exact isIso_compactSupportComplexHomology_map_of_quasiIso Λ f j kbar i _

omit [Fintype k] in
/-- If `Hᵐ(K) = 0` for `m < n`, then `Hⁱ(RΓ_c(X_k̄, K)) ⟶ Hⁱ(RΓ_c(X_k̄, τ_{≥ n} K))` is an
isomorphism. -/
theorem isIso_compactSupportToTruncGE_app (n i : ℤ)
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) [K.obj.IsGE n] :
    IsIso ((compactSupportToTruncGE Λ f j kbar n i).app K) := by
  have : QuasiIso ((CochainComplex.Plus.πTruncGE (C := EtaleModules.{u, 0} Λ X) n).app K).hom :=
    inferInstanceAs (QuasiIso (K.obj.πTruncGE n))
  exact isIso_compactSupportComplexHomology_map_of_quasiIso Λ f j kbar i _

omit [Fintype k] in
/-- A morphism of bounded below complexes which is an isomorphism on `Hᵐ` for `m ≤ n` induces an
isomorphism on `Hⁱ(RΓ_c(X_k̄, τ_{≤ n} -))`. -/
theorem isIso_compactSupportTruncLEHomology_map (n i : ℤ)
    {K L : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)} (φ : K ⟶ L)
    (hφ : ∀ m : ℤ, m ≤ n → QuasiIsoAt φ.hom m) :
    IsIso ((compactSupportTruncLEHomology Λ f j kbar n i).map φ) := by
  have : QuasiIso ((plusTruncLEFunctor n).map φ).hom :=
    (CochainComplex.quasiIso_truncLEMap_iff φ.hom n).2 hφ
  exact isIso_compactSupportComplexHomology_map_of_quasiIso Λ f j kbar i _

omit [Fintype k] in
/-- If `Hᵐ(K) = 0` for `m > n`, then the map
`Hⁱ(RΓ_c(X_k̄, τ_{≤ n} τ_{≥ n} K)) ⟶ Hⁱ(RΓ_c(X_k̄, τ_{≥ n} K))` of the library
(`Stacks.EtaleCohomology.compactSupportGradedToTrunc`) is an isomorphism: the top truncation
`τ_{≥ n} K` is `Hⁿ(K)` placed in degree `n`. -/
theorem isIso_compactSupportGradedToTrunc_app (n i : ℤ)
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) [K.obj.IsLE n] :
    IsIso ((compactSupportGradedToTrunc Λ f j kbar n i).app K) := by
  have := isLE_truncGE K.obj n n
  have : QuasiIso ((CochainComplex.Plus.ιGraded (C := EtaleModules.{u, 0} Λ X) n).app K).hom :=
    inferInstanceAs (QuasiIso ((K.obj.truncGE n).ιTruncLE n))
  exact isIso_compactSupportComplexHomology_map_of_quasiIso Λ f j kbar i _

end TruncationCohomology

end ZhangWeilII
