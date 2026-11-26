module

public import ZhangWeilII.WeakLefschetz.GeometricCore
public import ZhangWeilII.WeakLefschetz.Interface
public import ZhangWeilII.WeakLefschetz.Devissage
public import ZhangWeilII.Gysin.OpenPushforward
public import ZhangWeilII.Main.Inputs
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.HigherDirectImageShriekBaseChangeIsogeny
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTorsionFree
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicExcisionWeights
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.LisseFiniteLocallyConstant

/-!
# The upper vanishing of the weak Lefschetz theorem

Deligne's weak Lefschetz theorem (Theorem 2.4 of D. Zhang, *On an elementary proof of Weil II*)
asserts, in the situation of Construction 2.5, that for a lisse `ℓ`-adic sheaf `𝒢` on `𝔸ⁿ` over a
finite field `k` and a general hyperplane section `Y = {P_{a,c} = 0}`, the middle groups
`H^e_c(𝔸ⁿ_k̄; Rj_*j^*𝒢)` of the exact sequence (†) vanish for `e ≠ n`. This file proves the upper
half, `e > n`, for the groups `ZhangWeilII.openPushforwardSheafCohomology` of
`ZhangWeilII/Gysin/OpenPushforward.lean`, with one polynomial `D ≠ 0` in `k̄[a₁, …, aₙ, c]` for
all the finite extensions `k'` of `k` and all the levels of `𝒢`.

## The proof

Let `𝒢' = ℓᴺ𝒢` be the torsion-free model of `𝒢`
(`Stacks.EtaleCohomology.LAdicSheaf.torsionFreeModel`): a lisse `ℓ`-adic sheaf on `𝔸ⁿ_k` with flat
levels and morphisms `𝒢 ⟶ 𝒢' ⟶ 𝒢` whose composite is `ℓᴺ`.

1. The geometric core (`GeometricCore.lean`), applied to the level `0` of `𝒢'` pulled back to
   `𝔸ⁿ_k̄` (a locally constant sheaf of `ℤ/ℓ`-modules), produces `D`; the vanishing is transferred
   to sheaves of `ℤ_ℓ`-modules by restriction of scalars
   (`exists_ne_zero_forall_isZero_homology_derivedLowerShriek_purityComplex_level_zero`).
2. All the levels of `𝒢'` follow by induction from the exact sequences
   `0 → 𝒢'ₘ → 𝒢'ₘ₊₁ → 𝒢'₀ → 0` and the half exactness of `H ↦ H^e(R f_!(R j_* j⁻¹ H))`
   (`isZero_homology_derivedLowerShriek_purityComplex_padicTower`).
3. The scheme `Spec k̄[x₁, …, xₙ]` is identified with the geometric fibre `𝔸ⁿ_{k'} ×_{k'} k̄` of
   `𝔸ⁿ_{k'} = 𝔸ⁿ_k ×_k k'` (`geometricFibreIso`), the complement of `{P_{a,c} = 0}` over `k̄` with
   the base change of the complement over `k'` (`range_snd_comp_geometricFibreIso_hom`), and the
   vanishing is transported (`isZero_homology_derivedLowerShriek_purityComplex_geometricFibre`).
4. By additivity, `ℓᴺ` kills `H^e(R f_!(R j_* j⁻¹ -))` of every level of `𝒢`
   (`pow_nsmul_id_obj_padicTower_eq_zero`), hence the Gysin groups over `k'`
   (`nsmul_id_openPushforwardSheafCohomology_obj_eq_zero`, from the interface (M0') of
   `Interface.lean`), and the rational limit of an inverse system killed by `ℓᴺ` is zero.

## Main results

* `ZhangWeilII.exists_ne_zero_forall_subsingleton_standardOpenPushforwardCohomology`: the upper
  vanishing.
* `ZhangWeilII.IsSmoothHypersurface.map`, `ZhangWeilII.isLisse_torsionFreeModel`,
  `ZhangWeilII.countable_of_isAlgClosure`: smoothness in the sense of the Jacobian criterion is
  preserved by a change of the coefficient ring; the torsion-free model of a lisse sheaf is lisse;
  an algebraic closure of a finite field is countable.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-! ### Preliminaries -/

/-- Smoothness in the sense of the Jacobian criterion is preserved by a change of the coefficient
ring. -/
theorem IsSmoothHypersurface.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {N : ℕ}
    {P : MvPolynomial (Fin N) R} (h : IsSmoothHypersurface P) :
    IsSmoothHypersurface (MvPolynomial.map f P) := by
  have hmap := congrArg (Ideal.map (MvPolynomial.map f)) h
  rw [Ideal.map_top, Ideal.map_span, Set.image_insert_eq, ← Set.range_comp] at hmap
  have hrange : (Set.range fun i => MvPolynomial.pderiv i (MvPolynomial.map f P)) =
      Set.range (MvPolynomial.map f ∘ fun i => MvPolynomial.pderiv i P) :=
    congrArg Set.range (funext fun i => MvPolynomial.pderiv_map)
  rw [IsSmoothHypersurface, hrange]
  exact hmap

/-- An algebraic closure of a finite field is countable. -/
theorem countable_of_isAlgClosure (k : Type u) [Field k] [Finite k] (kbar : Type u) [Field kbar]
    [Algebra k kbar] [IsAlgClosure k kbar] : Countable kbar := by
  have : Algebra.IsAlgebraic k kbar := IsAlgClosure.isAlgebraic
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Algebra.IsAlgebraic.cardinalMk_le_max k kbar).trans ?_
  exact max_le (Cardinal.mk_le_aleph0_iff.2 inferInstance) le_rfl

/-! ### The geometric fibre of the affine space over a finite extension -/

section GeometricFibre

variable (k : Type u) [Field k] (k' : Type u) [Field k'] [Algebra k k'] (kbar : Type u)
  [Field kbar] [Algebra k' kbar] (n : ℕ)

/-- **`𝔸ⁿ_k̄` is the geometric fibre of `𝔸ⁿ_{k'} = 𝔸ⁿ_k ×_k k'`**: the square
`Spec k̄[x] ⟶ 𝔸ⁿ_k ×_k k'`, `Spec k̄[x] ⟶ Spec k̄` over `Spec k'` is a pullback square. -/
theorem isPullback_affineSpaceExtMap_specAlgebraMap :
    IsPullback
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) (algebraMap k' kbar))) ≫
        (affineSpaceExtIso k k' n).hom)
      (affineSpaceMap kbar n) (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar) :=
  (isPullback_affineSpaceMap_specAlgebraMap k' kbar n).of_iso (Iso.refl _)
    (affineSpaceExtIso k k' n) (Iso.refl _) (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.comp_id, affineSpaceExtIso_hom_snd])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])

/-- The identification `𝔸ⁿ_{k'} ×_{k'} k̄ ≅ Spec k̄[x₁, …, xₙ]` of the geometric fibre of the
affine space over `k'` with the affine space over `k̄`. -/
def geometricFibreIso :
    pullback (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar) ≅
      Spec (.of (MvPolynomial (Fin n) kbar)) :=
  (isPullback_affineSpaceExtMap_specAlgebraMap k k' kbar n).isoPullback.symm

/-- The identification `𝔸ⁿ_{k'} ×_{k'} k̄ ≅ Spec k̄[x]` is a morphism over `Spec k̄`. -/
theorem geometricFibreIso_hom_comp :
    (geometricFibreIso k k' kbar n).hom ≫ affineSpaceMap kbar n =
      pullback.snd (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar) :=
  (isPullback_affineSpaceExtMap_specAlgebraMap k k' kbar n).isoPullback_inv_snd

/-- The inverse of the identification `𝔸ⁿ_{k'} ×_{k'} k̄ ≅ Spec k̄[x]`, followed by the projection
to `𝔸ⁿ_{k'} = 𝔸ⁿ_k ×_k k'`. -/
theorem geometricFibreIso_inv_fst :
    (geometricFibreIso k k' kbar n).inv ≫
        pullback.fst (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) (algebraMap k' kbar))) ≫
        (affineSpaceExtIso k k' n).hom :=
  (isPullback_affineSpaceExtMap_specAlgebraMap k k' kbar n).isoPullback_hom_fst

/-- The base change to the geometric fibre of the complement of the hypersurface `{P = 0}` of
`𝔸ⁿ_{k'}` is, in `Spec k̄[x]`, the principal open set `D(P)`. -/
theorem range_snd_comp_geometricFibreIso_hom {U : Scheme.{u}} (P : MvPolynomial (Fin n) k')
    (jU : U ⟶ pullback (affineSpaceMap k n) (specAlgebraMap k k'))
    (hU : Set.range jU.base = (Set.range (pullback.lift (hypersurfaceToAffineSpace k k' n P)
        (hypersurfaceMap k' n P) (hypersurfaceToAffineSpace_comp k k' n P)).base)ᶜ) :
    Set.range (pullback.snd jU
          (pullback.fst (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar)) ≫
        (geometricFibreIso k k' kbar n).hom).base =
      ((Spec (.of (MvPolynomial (Fin n) kbar))).basicOpen
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) kbar))).inv
          (MvPolynomial.map (algebraMap k' kbar) P)) : Set _) := by
  set θ := geometricFibreIso k k' kbar n with hθ
  set π' := pullback.fst (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar) with hπ'
  ext y
  rw [basicOpen_eq_of_affine]
  have h1 : y ∈ Set.range (pullback.snd jU π' ≫ θ.hom).base ↔
      θ.inv.base y ∈ Set.range (pullback.snd jU π').base := by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, by
        rw [← Scheme.Hom.comp_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, by
        rw [Scheme.Hom.comp_apply, hx, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl⟩
  rw [h1, Scheme.Pullback.range_snd, Set.mem_preimage, ← Scheme.Hom.comp_apply,
    geometricFibreIso_inv_fst, hU, Set.mem_compl_iff, ← specMap_mk_comp_affineSpaceExtIso_hom]
  have h2 : (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) (algebraMap k' kbar))) ≫
        (affineSpaceExtIso k k' n).hom).base y ∈
      Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {P}))) ≫
        (affineSpaceExtIso k k' n).hom).base ↔
      MvPolynomial.map (algebraMap k' kbar) P ∈ y.asIdeal := by
    constructor
    · rintro ⟨z, hz⟩
      have hz' := congrArg (affineSpaceExtIso k k' n).inv.base hz
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Category.assoc, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Category.comp_id] at hz'
      have hP : P ∈ ((Spec.map (CommRingCat.ofHom
          (MvPolynomial.map (σ := Fin n) (algebraMap k' kbar)))).base y).asIdeal := by
        rw [← hz']
        change Ideal.Quotient.mk (Ideal.span {P}) P ∈ z.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self P)]
        exact zero_mem _
      exact hP
    · intro hP
      have hx : (Spec.map (CommRingCat.ofHom
          (MvPolynomial.map (σ := Fin n) (algebraMap k' kbar)))).base y ∈
          Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {P}))) := by
        rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
          Ideal.mk_ker, PrimeSpectrum.zeroLocus_span]
        exact (PrimeSpectrum.mem_zeroLocus _ _).2 (Set.singleton_subset_iff.2 hP)
      obtain ⟨z, hz⟩ := hx
      refine ⟨(z : ↥(Spec (.of (MvPolynomial (Fin n) k' ⧸ Ideal.span {P})))), ?_⟩
      rw [Scheme.Hom.comp_apply]
      exact congrArg (affineSpaceExtIso k k' n).hom.base hz
  rw [h2]
  exact (PrimeSpectrum.mem_basicOpen _ _).symm

variable [Algebra k kbar] [IsScalarTower k k' kbar]

/-- The identification `𝔸ⁿ_{k'} ×_{k'} k̄ ≅ Spec k̄[x]` is compatible with the projections to
`𝔸ⁿ_k`. -/
theorem geometricFibreIso_hom_comp_specMap :
    (geometricFibreIso k k' kbar n).hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) (algebraMap k kbar))) =
      pullback.fst (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar) ≫
        pullback.fst (affineSpaceMap k n) (specAlgebraMap k k') := by
  have hmap : (MvPolynomial.map (σ := Fin n) (algebraMap k' kbar)).comp
      (MvPolynomial.map (algebraMap k k')) = MvPolynomial.map (algebraMap k kbar) :=
    RingHom.ext fun p => by
      rw [RingHom.comp_apply, MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq]
  rw [← cancel_epi (geometricFibreIso k k' kbar n).inv, Iso.inv_hom_id_assoc,
    reassoc_of% geometricFibreIso_inv_fst k k' kbar n, affineSpaceExtIso_hom_fst,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, hmap]

end GeometricFibre

/-! ### Transport along an isomorphism -/

/-- **Transport along an isomorphism of schemes over a field**: the vanishing of
`H^e(R g_!(R j_* j⁻¹ H))` is carried along an isomorphism `θ : X' ≅ X` over `Spec K` (stubs (S8)
and (I3), the latter for the trivial field extension `K/K`). -/
theorem isZero_homology_derivedLowerShriek_purityComplex_inverseImage_of_iso (Λ : Type) [CommRing Λ]
    (K : Type u) [Field K] {X X' U' : Scheme.{u}} (θ : X' ≅ X) (g : X ⟶ Spec (.of K))
    (g' : X' ⟶ Spec (.of K)) (hθ : θ.hom ≫ g = g') [IsSeparated g] [LocallyOfFiniteType g]
    [QuasiCompact g] (jc : CompactificationOf (Over.mk g))
    (jc' : CompactificationOf (Over.mk g')) (j' : U' ⟶ X') [IsOpenImmersion j']
    [QuasiCompact (j' ≫ θ.hom)] (m : ℕ) (hm : IsUnit (m : K))
    (H : EtaleModules.{u, 0} Λ X) (hH : m • 𝟙 H = 0) (e : ℤ)
    (h : IsZero ((DerivedCategory.Plus.homologyFunctor _ e).obj
      ((derivedLowerShriek.{u, 0} g jc Λ).obj ((purityComplex Λ (j' ≫ θ.hom)).obj H)))) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ e).obj
      ((derivedLowerShriek.{u, 0} g' jc' Λ).obj
        ((purityComplex Λ j').obj ((etaleModuleInverseImage.{u, 0} Λ θ.hom).obj H)))) := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have hK : isTorsionPlus.{u, 0} Λ X ((purityComplex Λ (j' ≫ θ.hom)).obj H) :=
    isTorsionPlus_of_nsmul_id_eq_zero _ m hm0
      (by rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hH, Functor.map_zero])
  have h₁ := isZero_homology_derivedLowerShriek_of_iso Λ θ g g' hθ jc jc' _ hK e h
  have hid : specAlgebraMap K K = 𝟙 _ := by
    simp [specAlgebraMap]
  have hX' : IsPullback θ.hom g' g (specAlgebraMap K K) := by
    rw [hid]
    exact IsPullback.of_horiz_isIso ⟨by rw [hθ, Category.comp_id]⟩
  have sq : IsPullback (𝟙 U') j' (j' ≫ θ.hom) θ.hom :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]⟩
  obtain ⟨i⟩ := nonempty_inverseImage_purityComplex_iso_of_fieldExtension K K Λ g (j' ≫ θ.hom)
    θ.hom g' hX' j' (𝟙 U') sq m hm H hH
  exact h₁.of_iso ((DerivedCategory.Plus.homologyFunctor _ e).mapIso
    ((derivedLowerShriek.{u, 0} g' jc' Λ).mapIso i.symm))

section GeometricFibreTransport

variable (Λ : Type) [CommRing Λ] (k : Type u) [Field k] (k' : Type u) [Field k'] [Algebra k k']
  (kbar : Type u) [Field kbar] [Algebra k' kbar] [Algebra k kbar] [IsScalarTower k k' kbar]
  (n : ℕ)

/-- **From `𝔸ⁿ_k̄` to the geometric fibre of `𝔸ⁿ_{k'}`**: for a sheaf `F` on `𝔸ⁿ_k` killed by an
integer invertible in `k̄`, the vanishing of `H^e(R f_!(R j_* j⁻¹ F|_{𝔸ⁿ_k̄}))` on `Spec k̄[x]`
gives the vanishing of the same group formed on the geometric fibre `𝔸ⁿ_{k'} ×_{k'} k̄`, with the
pullback of `F` along `𝔸ⁿ_{k'} ×_{k'} k̄ ⟶ 𝔸ⁿ_{k'} ⟶ 𝔸ⁿ_k`. -/
theorem isZero_homology_derivedLowerShriek_purityComplex_geometricFibre {U' : Scheme.{u}}
    (jU' : U' ⟶ pullback (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar))
    [IsOpenImmersion jU'] (jc₀ : CompactificationOf (Over.mk (affineSpaceMap kbar n)))
    (jc : CompactificationOf (Over.mk
      (pullback.snd (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar))))
    (M : ℕ) (hM : IsUnit (M : kbar))
    (F : EtaleModules.{u, 0} Λ (Spec (.of (MvPolynomial (Fin n) k)))) (hF : M • 𝟙 F = 0) (e : ℤ)
    (h : IsZero ((DerivedCategory.Plus.homologyFunctor _ e).obj
      ((derivedLowerShriek.{u, 0} (affineSpaceMap kbar n) jc₀ Λ).obj
        ((purityComplex Λ (jU' ≫ (geometricFibreIso k k' kbar n).hom)).obj
          ((etaleModuleInverseImage.{u, 0} Λ (Spec.map (CommRingCat.ofHom
            (MvPolynomial.map (σ := Fin n) (algebraMap k kbar))))).obj F))))) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ e).obj
      ((derivedLowerShriek.{u, 0}
          (pullback.snd (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar)) jc Λ).obj
        ((purityComplex Λ jU').obj
          ((etaleModuleInverseImage.{u, 0} Λ
              (pullback.fst (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar))).obj
            ((etaleModuleInverseImage.{u, 0} Λ
              (pullback.fst (affineSpaceMap k n) (specAlgebraMap k k'))).obj F))))) := by
  have hF' : M • 𝟙 ((etaleModuleInverseImage.{u, 0} Λ (Spec.map (CommRingCat.ofHom
      (MvPolynomial.map (σ := Fin n) (algebraMap k kbar))))).obj F) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hF, Functor.map_zero]
  have h₁ := isZero_homology_derivedLowerShriek_purityComplex_inverseImage_of_iso Λ kbar
    (geometricFibreIso k k' kbar n) (affineSpaceMap kbar n) _
    (geometricFibreIso_hom_comp k k' kbar n) jc₀ jc jU' M hM _ hF' e h
  exact h₁.of_iso ((DerivedCategory.Plus.homologyFunctor _ e).mapIso
    ((derivedLowerShriek.{u, 0} _ jc Λ).mapIso ((purityComplex Λ jU').mapIso
      ((etaleModuleInverseImageCompIso.{u, 0} Λ _ _).symm.app F ≪≫
        eqToIso (congrArg (fun φ => (etaleModuleInverseImage.{u, 0} Λ φ).obj F)
          (geometricFibreIso_hom_comp_specMap k k' kbar n).symm) ≪≫
        (etaleModuleInverseImageCompIso.{u, 0} Λ _ _).app F))))

end GeometricFibreTransport

/-! ### The Gysin groups and the geometric fibre, for torsion -/

/-- Annihilation by an integer is invariant under isomorphism. -/
theorem nsmul_id_source_eq_zero_of_iso {C : Type*} [Category C] [Preadditive C] {X Y : C} (i : X ≅ Y)
    (n : ℕ) (h : n • 𝟙 Y = 0) : n • 𝟙 X = 0 := by
  rw [← cancel_mono i.hom, zero_comp, Preadditive.nsmul_comp, Category.id_comp,
    ← Category.comp_id i.hom, ← Preadditive.comp_nsmul, h, comp_zero]

/-- **(M0') for torsion**: over a separably closed field `k̄`, the Gysin group
`H^e_c(X_k̄; R j_* j⁻¹ F)` at a sheaf `F` killed by an integer invertible in `k` is killed by `M`
if the `e`-th cohomology sheaf of `R f_!(R j'_* j'⁻¹ F_k̄)` on `Spec k̄` is, where `F_k̄` is the
pullback of `F` to the geometric fibre `X_k̄` and `j'` is the base change of `j`. -/
theorem nsmul_id_openPushforwardSheafCohomology_obj_eq_zero (Λ : Type) [CommRing Λ]
    {k : Type u} [Field k] {X U : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (jc : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
    [IsSepClosed kbar] (jU : U ⟶ X) [IsOpenImmersion jU] [QuasiCompact jU]
    (R : CochainComplex.Plus (EtaleModules.{u, 0} Λ U) ⥤
      CochainComplex.Plus (EtaleModules.{u, 0} Λ U)) (α : 𝟭 _ ⟶ R)
    (hα : ∀ K, QuasiIso (α.app K).hom) (hR : ∀ K m, Injective ((R.obj K).obj.X m))
    {U' : Scheme.{u}} (jU' : U' ⟶ pullback f (specAlgebraMap k kbar)) [IsOpenImmersion jU']
    (π₀ : U' ⟶ U) (sq : IsPullback π₀ jU' jU (pullback.fst f (specAlgebraMap k kbar)))
    (m : ℕ) (hm : IsUnit (m : k)) (F : EtaleModules.{u, 0} Λ X) (hF : m • 𝟙 F = 0) (e : ℤ)
    (M : ℕ)
    (h : M • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ e).obj
      ((derivedLowerShriek.{u, 0} (pullback.snd f (specAlgebraMap k kbar))
          (compactificationFieldBaseChange f jc kbar) Λ).obj
        ((purityComplex Λ jU').obj
          ((etaleModuleInverseImage.{u, 0} Λ
            (pullback.fst f (specAlgebraMap k kbar))).obj F)))) = 0) :
    M • 𝟙 ((openPushforwardSheafCohomology Λ f jc kbar jU R e).obj F) = 0 := by
  obtain ⟨i⟩ := nonempty_openPushforwardSheafCohomology_iso Λ f jc kbar jU R α hα hR jU' π₀ sq
    m hm F hF e
  refine nsmul_id_source_eq_zero_of_iso
    (i ≪≫ etaleModuleDerivedGlobalSectionsHomologyIsoOfIsSepClosed kbar Λ _ e) M ?_
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, h, Functor.map_zero]

/-! ### The torsion-free model of a lisse sheaf -/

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

/-- The torsion-free model `ℓᴺ G` of a lisse `ℓ`-adic sheaf `G` is lisse. -/
theorem isLisse_torsionFreeModel {X : B.Scheme} [IsNoetherian X.1]
    {G : LAdicSheaf.{u, u + 1} B X ℓ} (hG : G.IsLisse) (N : ℕ) :
    (LAdicSheaf.torsionFreeModel G N).IsLisse := fun n =>
  have := (Stacks.ConstantSheaf.isFiniteLocallyConstant_moduleSheaf_iff_forget₂ _ _ _).2
    (LAdicSheaf.isFiniteLocallyConstant_underlyingLAdicLevel_torsionFreeModel G hG N n)
  inferInstance

/-! ### Dévissage on the levels -/

/-- **All the levels from the level `0`**: for an `ℓ`-adic sheaf `F` with flat levels and an
exact functor `Φ` (an inverse image), if `H^e(R g_!(R j_* j⁻¹ Φ(F₀))) = 0` then
`H^e(R g_!(R j_* j⁻¹ Φ(Fₘ))) = 0` for all `m`, by induction on `m` with the exact sequences
`0 → Fₘ → Fₘ₊₁ → F₀ → 0`. -/
theorem isZero_homology_derivedLowerShriek_purityComplex_padicTower {X : B.Scheme}
    [IsNoetherian X.1] (F : LAdicSheaf.{u, u + 1} B X ℓ)
    (hF : ∀ n, Abelian.PowExact ℓ (n + 1) (LAdicSheaf.etaleLevel B X ℓ F n))
    {Z U₀ W : Scheme.{u}} (Φ : EtaleModules.{u, 0} ℤ_[ℓ] X.1 ⥤ EtaleModules.{u, 0} ℤ_[ℓ] Z)
    [Φ.PreservesZeroMorphisms] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    (j : U₀ ⟶ Z) [IsOpenImmersion j] (g : Z ⟶ W) (jg : CompactificationOf (Over.mk g)) (e : ℤ)
    (h₀ : IsZero ((DerivedCategory.Plus.homologyFunctor _ e).obj
      ((derivedLowerShriek.{u, 0} g jg ℤ_[ℓ]).obj ((purityComplex ℤ_[ℓ] j).obj
        (Φ.obj ((LAdicSheaf.padicTower B X ℓ F).obj (Opposite.op 0)))))))
    (m : ℕ) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ e).obj
      ((derivedLowerShriek.{u, 0} g jg ℤ_[ℓ]).obj ((purityComplex ℤ_[ℓ] j).obj
        (Φ.obj ((LAdicSheaf.padicTower B X ℓ F).obj (Opposite.op m)))))) := by
  induction m with
  | zero => exact h₀
  | succ m ih =>
    have hS := (LAdicSheaf.levelSES_shortExact B X ℓ F hF m 0).map_of_exact Φ
    exact isZero_homology_derivedLowerShriek_purityComplex_X₂ ℤ_[ℓ] j g jg hS e ih h₀

/-- If `φ ≫ ψ = ℓᴺ` for morphisms `φ : F ⟶ F'`, `ψ : F' ⟶ F` of `ℓ`-adic sheaves, an additive
functor which vanishes on the level `m` of `F'` is killed by `ℓᴺ` on the level `m` of `F`. -/
theorem pow_nsmul_id_obj_padicTower_eq_zero {X : B.Scheme} [IsNoetherian X.1]
    {F F' : LAdicSheaf.{u, u + 1} B X ℓ} (φ : F ⟶ F') (ψ : F' ⟶ F) (N : ℕ)
    (h : φ ≫ ψ = (ℓ ^ N) • 𝟙 F) {A : Type*} [Category A] [Preadditive A]
    (Ξ : EtaleModules.{u, 0} ℤ_[ℓ] X.1 ⥤ A) [Ξ.Additive] (m : ℕ)
    (hz : IsZero (Ξ.obj ((LAdicSheaf.padicTower B X ℓ F').obj (Opposite.op m)))) :
    (ℓ ^ N) • 𝟙 (Ξ.obj ((LAdicSheaf.padicTower B X ℓ F).obj (Opposite.op m))) = 0 := by
  have h₁ := congrArg (fun t => t.app (Opposite.op m)) (congrArg LAdicSheaf.padicTowerMap h)
  simp only [LAdicSheaf.padicTowerMap_comp, LAdicSheaf.padicTowerMap_nsmul,
    LAdicSheaf.padicTowerMap_id, NatTrans.comp_app] at h₁
  have h₂ : (ℓ ^ N) • 𝟙 ((LAdicSheaf.padicTower B X ℓ F).obj (Opposite.op m)) =
      (LAdicSheaf.padicTowerMap φ).app (Opposite.op m) ≫
        (LAdicSheaf.padicTowerMap ψ).app (Opposite.op m) := by
    rw [h₁]
    rfl
  rw [← Ξ.map_id, ← Functor.map_nsmul, h₂, Ξ.map_comp, hz.eq_of_tgt (Ξ.map _) 0, zero_comp]

/-! ### The geometric core with `ℤ_ℓ`-coefficients -/

/-- **The geometric core for the level `0` of a lisse `ℓ`-adic sheaf, with `ℤ_ℓ`-coefficients**:
for a lisse `ℓ`-adic sheaf `G` on `𝔸ⁿ_k` there is `D ≠ 0` in `k̄[a₁, …, aₙ, c]` such that for all
`(a, c) ∈ k̄ⁿ⁺¹` with `D(a, c) ≠ 0` and `{P_{a,c} = 0}` smooth,
`H^e(R f_!(R j_* j⁻¹ G₀|_{𝔸ⁿ_k̄})) = 0` for `e > n`, where `G₀|_{𝔸ⁿ_k̄}` is the inverse image on
`𝔸ⁿ_k̄` of the level `0` of `G`, as a sheaf of `ℤ_ℓ`-modules. -/
theorem exists_ne_zero_forall_isZero_homology_derivedLowerShriek_purityComplex_level_zero
    {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar] (hℓ : (ℓ : k) ≠ 0) {n : ℕ}
    (G : LAdicSheaf.{u, u + 1} B (affineSpace B k n) ℓ) (hG : G.IsLisse) :
    ∃ D : MvPolynomial (Fin (n + 1)) kbar, D ≠ 0 ∧ ∀ (a : Fin n → kbar) (c : kbar),
      MvPolynomial.eval (Fin.snoc a c : Fin (n + 1) → kbar) D ≠ 0 →
      IsSmoothHypersurface (sectionPoly a c) →
      ∀ (jc : CompactificationOf (Over.mk (affineSpaceMap kbar n))) {U₀ : Scheme.{u}}
        (j : U₀ ⟶ Spec (.of (MvPolynomial (Fin n) kbar))) [IsOpenImmersion j],
        Set.range j.base = ((Spec (.of (MvPolynomial (Fin n) kbar))).basicOpen
          ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) kbar))).inv (sectionPoly a c)) : Set _) →
        ∀ e : ℤ, (n : ℤ) < e →
          IsZero ((DerivedCategory.Plus.homologyFunctor _ e).obj
            ((derivedLowerShriek.{u, 0} (affineSpaceMap kbar n) jc ℤ_[ℓ]).obj
              ((purityComplex ℤ_[ℓ] j).obj
                ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (Spec.map (CommRingCat.ofHom
                  (MvPolynomial.map (σ := Fin n) (algebraMap k kbar))))).obj
                  ((LAdicSheaf.padicTower B (affineSpace B k n) ℓ G).obj (Opposite.op 0)))))) := by
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have : Countable kbar := countable_of_isAlgClosure k kbar
  have : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hN : IsUnit ((ℓ ^ (0 + 1) : ℕ) : kbar) := by
    rw [Nat.cast_pow]
    refine (IsUnit.mk0 _ ?_).pow _
    rw [← map_natCast (algebraMap k kbar)]
    exact (map_ne_zero _).2 hℓ
  obtain ⟨D, hD, h⟩ := exists_ne_zero_forall_isZero_homology_derivedLowerShriek_purityComplex
    kbar (ℓ ^ (0 + 1)) hN n
    ((etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (0 + 1))) (Spec.map (CommRingCat.ofHom
      (MvPolynomial.map (σ := Fin n) (algebraMap k kbar))))).obj
        (LAdicSheaf.etaleLevel B (affineSpace B k n) ℓ G 0))
    (lccModules_etaleModuleInverseImage _ _ _
      (lccModules_etaleLevel_of_isLisse B ℓ _ G hG 0))
  refine ⟨D, hD, fun a c hac hP jc U₀ j _ hj e he => ?_⟩
  have h₁ := isZero_homology_derivedLowerShriek_purityComplex_restrictScalars
    (PadicInt.toZModPow (p := ℓ) (0 + 1)) j (affineSpaceMap kbar n) jc _ e
    (h a c hac hP jc j hj e he)
  exact h₁.of_iso ((DerivedCategory.Plus.homologyFunctor _ e).mapIso
    ((derivedLowerShriek.{u, 0} (affineSpaceMap kbar n) jc ℤ_[ℓ]).mapIso
      ((purityComplex ℤ_[ℓ] j).mapIso
        ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] _).mapIso (padicTowerObjIso B ℓ _ G 0).symm ≪≫
          (etaleModuleInverseImageRestrictScalars (PadicInt.toZModPow (p := ℓ) (0 + 1))
            _).app _))))

/-! ### The upper vanishing -/

/-- **Upper vanishing** (target of the weak Lefschetz work packages): there is `D ≠ 0` such that
for every finite extension `k'` of `k` in `k̄` and `(a, c) ∈ k'ⁿ⁺¹` with `D(a, c) ≠ 0` and
`{P_{a,c} = 0}` smooth, `H^e_c(𝔸ⁿ_k̄; Rj_*j^*G) = 0` for `e > n`. -/
theorem exists_ne_zero_forall_subsingleton_standardOpenPushforwardCohomology
    {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar] (hℓ : (ℓ : k) ≠ 0) {n : ℕ}
    {G : LAdicSheaf.{u, u + 1} B (affineSpace B k n) ℓ} (hG : G.IsLisse)
    (jₙ : CompactificationOf (Over.mk (affineSpaceMap k n))) :
    ∃ D : MvPolynomial (Fin (n + 1)) kbar, D ≠ 0 ∧
      ∀ (k' : Type u) [Field k'] [Fintype k'] [Algebra k k'] [Algebra k' kbar]
        [IsScalarTower k k' kbar] (a : Fin n → k') (c : k'),
        MvPolynomial.eval (fun i => algebraMap k' kbar ((Fin.snoc a c : Fin (n + 1) → k') i)) D
            ≠ 0 →
        IsSmoothHypersurface (sectionPoly a c) →
        ∀ {U : Scheme.{u}} (jU : U ⟶ (affineSpaceExt B k k' n).1) [IsOpenImmersion jU]
          (R : CochainComplex.Plus (EtaleModules.{u, 0} ℤ_[ℓ] U) ⥤
            CochainComplex.Plus (EtaleModules.{u, 0} ℤ_[ℓ] U)) (α : 𝟭 _ ⟶ R),
          (∀ K, QuasiIso (α.app K).hom) → (∀ K m, Injective ((R.obj K).obj.X m)) →
          Set.range jU.base =
            (Set.range (hypersurfaceι B k k' n (sectionPoly a c)).hom.base)ᶜ →
          ∀ e : ℤ, (n : ℤ) < e →
            Subsingleton ((rationalLim.{u + 1} (ℓ := ℓ)).obj
              (LAdicSheaf.padicTower B (affineSpaceExt B k k' n) ℓ
                  (LAdicSheaf.inverseImage (affineSpaceExtProj B k k' n) G) ⋙
                openPushforwardSheafCohomology ℤ_[ℓ] (affineSpaceExtMap k k' n)
                  (compactificationFieldBaseChange (affineSpaceMap k n) jₙ k') kbar jU R e)) := by
  have hflat := LAdicSheaf.powExact_etaleLevel_torsionFreeModel B (affineSpace B k n) ℓ G
    (le_refl (LAdicSheaf.torsionBound G))
  obtain ⟨D, hD, hcore⟩ :=
    exists_ne_zero_forall_isZero_homology_derivedLowerShriek_purityComplex_level_zero B ℓ kbar hℓ
      (LAdicSheaf.torsionFreeModel G (LAdicSheaf.torsionBound G))
      (isLisse_torsionFreeModel B ℓ hG _)
  refine ⟨D, hD, fun k' _ _ _ _ _ a c hac hP U jU _ R α hα hR hU e he => ?_⟩
  refine subsingleton_rationalLim_obj_of_pow_nsmul_eq_zero.{u + 1} (ℓ := ℓ) _
    (LAdicSheaf.torsionBound G)
    fun m => ?_
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have hunit : ∀ r : ℕ, IsUnit ((ℓ ^ r : ℕ) : k') := fun r => by
    rw [Nat.cast_pow]
    refine (IsUnit.mk0 _ ?_).pow _
    rw [← map_natCast (algebraMap k k')]
    exact (map_ne_zero _).2 hℓ
  have hunit' : ∀ r : ℕ, IsUnit ((ℓ ^ r : ℕ) : kbar) := fun r => by
    rw [← map_natCast (algebraMap k' kbar)]
    exact (hunit r).map _
  obtain ⟨jc₀⟩ : Nonempty (CompactificationOf (Over.mk (affineSpaceMap kbar n))) :=
    IsCofiltered.nonempty
  -- the hyperplane over `k̄`
  have hac' : MvPolynomial.eval (Fin.snoc (fun i => algebraMap k' kbar (a i))
      (algebraMap k' kbar c) : Fin (n + 1) → kbar) D ≠ 0 := by
    have hsnoc : (Fin.snoc (fun i => algebraMap k' kbar (a i)) (algebraMap k' kbar c) :
        Fin (n + 1) → kbar) = fun i => algebraMap k' kbar ((Fin.snoc a c : Fin (n + 1) → k') i) :=
      (Fin.comp_snoc (algebraMap k' kbar) a c).symm
    rw [hsnoc]
    exact hac
  have hP' : IsSmoothHypersurface (sectionPoly (fun i => algebraMap k' kbar (a i))
      (algebraMap k' kbar c)) := by
    rw [← map_sectionPoly]
    exact hP.map (algebraMap k' kbar)
  -- the open immersion on the geometric fibre has image `{P_{a,c} ≠ 0}` in `𝔸ⁿ_k̄`
  have hj : Set.range (pullback.snd jU
        (pullback.fst (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar)) ≫
      (geometricFibreIso k k' kbar n).hom).base =
      ((Spec (.of (MvPolynomial (Fin n) kbar))).basicOpen
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) kbar))).inv
          (sectionPoly (fun i => algebraMap k' kbar (a i)) (algebraMap k' kbar c))) : Set _) := by
    rw [← map_sectionPoly]
    exact range_snd_comp_geometricFibreIso_hom k k' kbar n (sectionPoly a c) jU hU
  -- the level `0` of the torsion-free model, then all its levels
  have h₀ := hcore _ _ hac' hP' jc₀ _ hj e he
  have hall := isZero_homology_derivedLowerShriek_purityComplex_padicTower B ℓ _ hflat
    (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] (Spec.map (CommRingCat.ofHom
      (MvPolynomial.map (σ := Fin n) (algebraMap k kbar))))) _ (affineSpaceMap kbar n) jc₀ e h₀ m
  -- transport to the geometric fibre of `𝔸ⁿ_{k'}`
  have hgeo := isZero_homology_derivedLowerShriek_purityComplex_geometricFibre ℤ_[ℓ] k k' kbar n
    (pullback.snd jU (pullback.fst (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar))) jc₀
    (compactificationFieldBaseChange (affineSpaceExtMap k k' n)
      (compactificationFieldBaseChange (affineSpaceMap k n) jₙ k') kbar)
    (ℓ ^ (m + 1)) (hunit' (m + 1)) _
    (LAdicSheaf.padicTower_annihilated B (affineSpace B k n) ℓ
      (LAdicSheaf.torsionFreeModel G (LAdicSheaf.torsionBound G)) m) e hall
  -- the functor `H ↦ H^e(R f_!(R j'_* j'⁻¹ H|_{k̄}))` on the sheaves on `𝔸ⁿ_{k'}`
  let Ξ : EtaleModules.{u, 0} ℤ_[ℓ] (affineSpaceExt B k k' n).1 ⥤
      EtaleModules.{u, 0} ℤ_[ℓ] (Spec (.of kbar)) :=
    etaleModuleInverseImage.{u, 0} ℤ_[ℓ]
        (pullback.fst (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar)) ⋙
      purityComplex ℤ_[ℓ]
        (pullback.snd jU (pullback.fst (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar))) ⋙
      derivedLowerShriek.{u, 0} (pullback.snd (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar))
        (compactificationFieldBaseChange (affineSpaceExtMap k k' n)
          (compactificationFieldBaseChange (affineSpaceMap k n) jₙ k') kbar) ℤ_[ℓ] ⋙
      DerivedCategory.Plus.homologyFunctor _ e
  have hz : IsZero (Ξ.obj ((LAdicSheaf.padicTower B (affineSpaceExt B k k' n) ℓ
      (LAdicSheaf.inverseImage (affineSpaceExtProj B k k' n)
        (LAdicSheaf.torsionFreeModel G (LAdicSheaf.torsionBound G)))).obj (Opposite.op m))) :=
    hgeo.of_iso (Ξ.mapIso ((LAdicSheaf.padicTowerInverseImageIso B ℓ
      (affineSpaceExtProj B k k' n)
      (LAdicSheaf.torsionFreeModel G (LAdicSheaf.torsionBound G))).app (Opposite.op m)).symm)
  -- the levels of `G` itself are killed by `ℓᴺ`
  have hcomp : (LAdicSheaf.inverseImageFunctor (affineSpaceExtProj B k k' n)).map
        (LAdicSheaf.toTorsionFreeModel G (LAdicSheaf.torsionBound G)) ≫
      (LAdicSheaf.inverseImageFunctor (affineSpaceExtProj B k k' n)).map
        (LAdicSheaf.fromTorsionFreeModel G (LAdicSheaf.torsionBound G)) =
      (ℓ ^ LAdicSheaf.torsionBound G) •
        𝟙 (LAdicSheaf.inverseImage (affineSpaceExtProj B k k' n) G) := by
    rw [← Functor.map_comp, LAdicSheaf.toTorsionFreeModel_comp_fromTorsionFreeModel,
      Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  have hkill := pow_nsmul_id_obj_padicTower_eq_zero B ℓ _ _ (LAdicSheaf.torsionBound G) hcomp
    Ξ m hz
  -- back to the Gysin group over `k'`
  exact nsmul_id_openPushforwardSheafCohomology_obj_eq_zero ℤ_[ℓ] (affineSpaceExtMap k k' n)
    (compactificationFieldBaseChange (affineSpaceMap k n) jₙ k') kbar jU R α hα hR
    (pullback.snd jU (pullback.fst (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar)))
    (pullback.fst jU (pullback.fst (affineSpaceExtMap k k' n) (specAlgebraMap k' kbar)))
    (IsPullback.of_hasPullback _ _) (ℓ ^ (m + 1)) (hunit (m + 1)) _
    (LAdicSheaf.padicTower_annihilated B (affineSpaceExt B k k' n) ℓ
      (LAdicSheaf.inverseImage (affineSpaceExtProj B k k' n) G) m) e
    (ℓ ^ LAdicSheaf.torsionBound G) hkill

end ZhangWeilII
