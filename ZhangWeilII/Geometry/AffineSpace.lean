module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicFieldExtension
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldValuedPointCount
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ComparingBigSmall.RestrictionModules

/-!
# Affine spaces and hypersurfaces over finite fields, and their points

D. Zhang's note *On an elementary proof of Weil II* works with the affine line `𝔸¹` and the affine
space `𝔸ⁿ` over a finite field `𝔽_q`, their base change to a finite extension, hypersurfaces
`Y = {P = 0} ⊂ 𝔸ⁿ`, and their points with values in the fields `𝔽_{q^m}`. This file sets up
these schemes as objects of the big étale site `B` of the Stacks Project library, and identifies
their points with values in a field. It is scheme-theoretic plumbing: no sheaves, no cohomology.

Throughout, `k` is a field with `[Countable k]` (in the applications a finite field: `Finite k`
or `Fintype k` provide `Countable k` by instance resolution), `k'` is a finite extension of `k`
(`[Module.Finite k k']`, automatic when `k'` is finite), and `K` is an extension field of `k'`.
Coordinates are `0`-based: the paper's `x₁, …, xₙ` are `x 0, …, x (n - 1)`.

## The schemes

* `ZhangWeilII.affineLine B k`, `ZhangWeilII.affineSpace B k n`: `𝔸¹_k = Spec k[T]` and
  `𝔸ⁿ_k = Spec k[x₁, …, xₙ]`, with structure maps `affineLineMap k`, `affineSpaceMap k n`.
* `ZhangWeilII.affineSpaceProj B k n i`: the `i`-th coordinate projection `𝔸ⁿ_k ⟶ 𝔸¹_k`.
* `ZhangWeilII.affineSpaceExt B k k' n`: `𝔸ⁿ_{k'} = 𝔸ⁿ_k ×_k k'`, the Stacks base change
  `Stacks.EtaleCohomology.fieldExtensionScheme`, with structure map `affineSpaceExtMap k k' n`
  (the second projection) and projection `affineSpaceExtProj B k k' n` to `𝔸ⁿ_k`.
* `ZhangWeilII.hypersurface B k' n P`: `Y = Spec k'[x₁, …, xₙ]/(P)`, with structure map
  `hypersurfaceMap k' n P`.
* `ZhangWeilII.hypersurfaceι B k k' n P`: the inclusion `Y ↪ 𝔸ⁿ_{k'}`, a closed immersion
  (`ZhangWeilII.isClosedImmersion_hypersurfaceι`).

The four structure maps are locally of finite type, quasi-compact and separated, and the four
schemes are Noetherian; all of this is available to instance resolution.

## Points with values in a field

* `ZhangWeilII.affineLinePoint k u`, `ZhangWeilII.affineSpacePoint k x`,
  `ZhangWeilII.affineSpaceExtPoint k k' x`, `ZhangWeilII.hypersurfacePoint k' P x hx`: the
  `K`-valued points with coordinate `u ∈ K`, resp. coordinates `x ∈ Kⁿ` (a zero of `P` in the
  last case), compatible with the projections and with the inclusion
  (`affineSpacePoint_comp_proj`, `affineSpaceExtPoint_comp_proj`, `hypersurfacePoint_comp_ι`).
* `ZhangWeilII.affineSpaceExtPointEquiv`: `𝔸ⁿ_{k'}(K) = Kⁿ`.
* `ZhangWeilII.hypersurfacePointEquiv`: `Y(K) = {x ∈ Kⁿ | P(x) = 0}`.
* `ZhangWeilII.finsum_fieldValuedPoints_affineSpaceExt_eq_sum`,
  `ZhangWeilII.finsum_fieldValuedPoints_hypersurface_eq_sum`: sums over the points with values in
  a finite field `K` as sums over `Kⁿ`, resp. over the zeros of `P` in `Kⁿ`.

Here the set of `K`-valued points of a `k`-scheme is `Stacks.EtaleCohomology.fieldValuedPoints`,
and all bijections come from `ZhangWeilII.algHomEquivFieldValuedPoints`: the `K`-valued points of
`Spec A` over `k` are the `k`-algebra maps `A → K`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.Frobenius

universe u

namespace ZhangWeilII

/-! ### The affine line and the affine space -/

section Schemes

variable (B : BigEtaleSite.{u}) (k : Type u) [Field k] (n : ℕ)

/-- The structure map `𝔸ⁿ_k ⟶ Spec k` of the affine space over `k`. -/
abbrev affineSpaceMap : Spec (.of (MvPolynomial (Fin n) k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))

/-- The structure map `𝔸¹_k ⟶ Spec k` of the affine line over `k`. -/
abbrev affineLineMap : Spec (.of (Polynomial k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))

/-- The spectrum of a finitely generated algebra over a countable field (for instance a finite
field) lies in every big étale site. -/
theorem contains_spec_of_finiteType [Countable k] (A : Type u) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : B.Contains (Spec (.of A)) :=
  Scheme.size_Spec_lt_of_finiteType B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit k A
    (B.contains_spec_of_countable k)

/-- The affine space is locally of finite type over `k`. -/
instance locallyOfFiniteType_affineSpaceMap : LocallyOfFiniteType (affineSpaceMap k n) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 inferInstance)

/-- The affine line is locally of finite type over `k`. -/
instance locallyOfFiniteType_affineLineMap : LocallyOfFiniteType (affineLineMap k) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 inferInstance)

variable [Countable k]

/-- The affine space `𝔸ⁿ_k = Spec k[x₁, …, xₙ]` as an object of the big étale site. -/
abbrev affineSpace : B.Scheme :=
  B.obj (Spec (.of (MvPolynomial (Fin n) k))) (contains_spec_of_finiteType B k _)

/-- The affine line `𝔸¹_k = Spec k[T]` as an object of the big étale site. -/
abbrev affineLine : B.Scheme :=
  B.obj (Spec (.of (Polynomial k))) (contains_spec_of_finiteType B k _)

/-- The `i`-th coordinate projection `𝔸ⁿ_k ⟶ 𝔸¹_k`, induced by the `k`-algebra map
`k[T] → k[x₁, …, xₙ]`, `T ↦ xᵢ`. -/
def affineSpaceProj (i : Fin n) : affineSpace B k n ⟶ affineLine B k :=
  ObjectProperty.homMk (Spec.map (CommRingCat.ofHom
    (Polynomial.aeval (R := k) (MvPolynomial.X i : MvPolynomial (Fin n) k)).toRingHom))

/-- The morphism of schemes underlying the `i`-th coordinate projection. -/
theorem inclusion_map_affineSpaceProj (i : Fin n) :
    B.inclusion.map (affineSpaceProj B k n i) = Spec.map (CommRingCat.ofHom
      (Polynomial.aeval (R := k) (MvPolynomial.X i : MvPolynomial (Fin n) k)).toRingHom) :=
  rfl

/-- The coordinate projections are morphisms over `Spec k`. -/
@[reassoc]
theorem affineSpaceProj_comp (i : Fin n) :
    B.inclusion.map (affineSpaceProj B k n i) ≫ affineLineMap k = affineSpaceMap k n := by
  rw [inclusion_map_affineSpaceProj, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact (Polynomial.aeval (R := k) (MvPolynomial.X i : MvPolynomial (Fin n) k)).comp_algebraMap

end Schemes

/-! ### Hypersurfaces -/

section Hypersurface

variable (B : BigEtaleSite.{u}) (k : Type u) [Field k] (n : ℕ) (P : MvPolynomial (Fin n) k)

/-- The structure map `Y ⟶ Spec k` of the hypersurface `Y = {P = 0} ⊂ 𝔸ⁿ_k`. -/
abbrev hypersurfaceMap :
    Spec (.of (MvPolynomial (Fin n) k ⧸ Ideal.span {P})) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k ⧸ Ideal.span {P})))

/-- The hypersurface `Y = {P = 0}` is locally of finite type over `k`. -/
instance locallyOfFiniteType_hypersurfaceMap : LocallyOfFiniteType (hypersurfaceMap k n P) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 inferInstance)

/-- The hypersurface `Y = {P = 0} = Spec k[x₁, …, xₙ]/(P)` of `𝔸ⁿ_k`, as an object of the big
étale site. -/
abbrev hypersurface [Countable k] : B.Scheme :=
  B.obj (Spec (.of (MvPolynomial (Fin n) k ⧸ Ideal.span {P}))) (contains_spec_of_finiteType B k _)

end Hypersurface

/-! ### Base change to an extension field -/

section Extension

variable (B : BigEtaleSite.{u}) (k : Type u) [Field k] (k' : Type u) [Field k'] [Algebra k k']
  (n : ℕ)

/-- The structure map `𝔸ⁿ_{k'} ⟶ Spec k'` of the base change `𝔸ⁿ_{k'} = 𝔸ⁿ_k ×_k k'` of the
affine space to an extension field `k'` of `k`. -/
abbrev affineSpaceExtMap :
    pullback (affineSpaceMap k n) (specAlgebraMap k k') ⟶ Spec (.of k') :=
  pullback.snd (affineSpaceMap k n) (specAlgebraMap k k')

/-- The scheme `𝔸ⁿ_k ×_k k'` is Noetherian, for any extension field `k'` of `k`. -/
instance isNoetherian_pullback_affineSpaceMap :
    IsNoetherian (pullback (affineSpaceMap k n) (specAlgebraMap k k')) :=
  { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (affineSpaceExtMap k k' n)
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (affineSpaceExtMap k k' n) }

variable [Countable k] [Module.Finite k k']

/-- The affine space `𝔸ⁿ_{k'} = 𝔸ⁿ_k ×_k k'` over a finite extension `k'` of `k`, as an object
of the big étale site. -/
abbrev affineSpaceExt : B.Scheme :=
  fieldExtensionScheme B (affineSpace B k n) (affineSpaceMap k n) k'

/-- The projection `𝔸ⁿ_{k'} ⟶ 𝔸ⁿ_k`, a morphism of the big étale site. -/
abbrev affineSpaceExtProj : affineSpaceExt B k k' n ⟶ affineSpace B k n :=
  fieldExtensionProj B (affineSpace B k n) (affineSpaceMap k n) k'

end Extension

/-! ### The inclusion of a hypersurface in the affine space -/

section HypersurfaceInclusion

variable (B : BigEtaleSite.{u}) (k : Type u) [Field k] (k' : Type u) [Field k'] [Algebra k k']
  (n : ℕ) (P : MvPolynomial (Fin n) k')

/-- The ring map `k[x₁, …, xₙ] → k'[x₁, …, xₙ] → k'[x₁, …, xₙ]/(P)`. -/
def hypersurfaceRingHom :
    MvPolynomial (Fin n) k →+* MvPolynomial (Fin n) k' ⧸ Ideal.span {P} :=
  (Ideal.Quotient.mk (Ideal.span {P})).comp (MvPolynomial.map (algebraMap k k'))

/-- The ring map `k[x₁, …, xₙ] → k'[x₁, …, xₙ]/(P)` restricts on constants to
`k → k' → k'[x₁, …, xₙ]/(P)`. -/
theorem hypersurfaceRingHom_comp_algebraMap :
    (hypersurfaceRingHom k k' n P).comp (algebraMap k (MvPolynomial (Fin n) k)) =
      (algebraMap k' (MvPolynomial (Fin n) k' ⧸ Ideal.span {P})).comp (algebraMap k k') := by
  ext c
  simp only [hypersurfaceRingHom, RingHom.comp_apply, MvPolynomial.algebraMap_eq,
    MvPolynomial.map_C]
  rfl

/-- The morphism `Y ⟶ 𝔸ⁿ_k` from the hypersurface `Y = {P = 0} ⊂ 𝔸ⁿ_{k'}` to the affine space
over `k`, induced by `k[x₁, …, xₙ] → k'[x₁, …, xₙ] → k'[x₁, …, xₙ]/(P)`. -/
def hypersurfaceToAffineSpace :
    Spec (.of (MvPolynomial (Fin n) k' ⧸ Ideal.span {P})) ⟶
      Spec (.of (MvPolynomial (Fin n) k)) :=
  Spec.map (CommRingCat.ofHom (hypersurfaceRingHom k k' n P))

/-- The morphism `Y ⟶ 𝔸ⁿ_k` lies over `Spec k' ⟶ Spec k`. -/
theorem hypersurfaceToAffineSpace_comp :
    hypersurfaceToAffineSpace k k' n P ≫ affineSpaceMap k n =
      hypersurfaceMap k' n P ≫ specAlgebraMap k k' := by
  simp only [hypersurfaceToAffineSpace, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    hypersurfaceRingHom_comp_algebraMap]

variable [Countable k] [Countable k'] [Module.Finite k k']

/-- The inclusion `Y = {P = 0} ↪ 𝔸ⁿ_{k'}` of the hypersurface defined by a polynomial `P` over
`k'`, a morphism of the big étale site. -/
def hypersurfaceι : hypersurface B k' n P ⟶ affineSpaceExt B k k' n :=
  ObjectProperty.homMk (pullback.lift (hypersurfaceToAffineSpace k k' n P)
    (hypersurfaceMap k' n P) (hypersurfaceToAffineSpace_comp k k' n P))

/-- The morphism of schemes underlying the inclusion `Y ↪ 𝔸ⁿ_{k'}`. -/
theorem inclusion_map_hypersurfaceι :
    B.inclusion.map (hypersurfaceι B k k' n P) =
      pullback.lift (hypersurfaceToAffineSpace k k' n P) (hypersurfaceMap k' n P)
        (hypersurfaceToAffineSpace_comp k k' n P) :=
  rfl

/-- The inclusion `Y ↪ 𝔸ⁿ_{k'}` is a morphism over `Spec k'`. -/
@[reassoc]
theorem hypersurfaceι_comp :
    B.inclusion.map (hypersurfaceι B k k' n P) ≫ affineSpaceExtMap k k' n =
      hypersurfaceMap k' n P :=
  pullback.lift_snd _ _ _

end HypersurfaceInclusion

/-! ### Points of affine schemes with values in a field -/

section AffinePoints

variable (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A]
  (K : Type u) [Field K] [Algebra k K]

/-- **Points of an affine scheme with values in a field.** For a `k`-algebra `A` and an
extension field `K` of `k`, the `K`-valued points of `Spec A` over `k` are the `k`-algebra maps
`A → K`: a map `φ` gives the point `Spec φ : Spec K ⟶ Spec A`. -/
def algHomEquivFieldValuedPoints :
    (A →ₐ[k] K) ≃ fieldValuedPoints (Spec.map (CommRingCat.ofHom (algebraMap k A))) K where
  toFun φ := ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun ψ => Spec.map (CommRingCat.ofHom ψ)) φ.comp_algebraMap⟩
  invFun y :=
    { toRingHom := (Spec.preimage y.1).hom
      commutes' := fun c => by
        have h : CommRingCat.ofHom (algebraMap k A) ≫ Spec.preimage y.1 =
            CommRingCat.ofHom (algebraMap k K) :=
          Spec.map_injective (by rw [Spec.map_comp, Spec.map_preimage]; exact y.2)
        exact congrArg (fun φ => φ.hom c) h }
  left_inv φ := by
    ext a
    simp
  right_inv y := Subtype.ext (Spec.map_preimage y.1)

end AffinePoints

/-! ### Points of the affine line and of the affine space -/

section Points

variable (B : BigEtaleSite.{u}) (k : Type u) [Field k] {n : ℕ} {K : Type u} [Field K]
  [Algebra k K]

/-- The `K`-valued point of the affine line `𝔸¹_k` with coordinate `u ∈ K`: the morphism
`Spec K ⟶ Spec k[T]` induced by `T ↦ u`. -/
def affineLinePoint (u : K) : Spec (.of K) ⟶ Spec (.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) u).toRingHom)

/-- The `K`-valued point of the affine space `𝔸ⁿ_k` with coordinates `x ∈ Kⁿ`: the morphism
`Spec K ⟶ Spec k[x₁, …, xₙ]` induced by `xᵢ ↦ x i`. -/
def affineSpacePoint (x : Fin n → K) : Spec (.of K) ⟶ Spec (.of (MvPolynomial (Fin n) k)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) x).toRingHom)

/-- The point of `𝔸ⁿ_k` with coordinates `x ∈ Kⁿ` lies over `Spec k`. -/
@[reassoc]
theorem affineSpacePoint_comp_affineSpaceMap (x : Fin n → K) :
    affineSpacePoint k x ≫ affineSpaceMap k n = Spec.map (CommRingCat.ofHom (algebraMap k K)) :=
  (algHomEquivFieldValuedPoints k (MvPolynomial (Fin n) k) K (MvPolynomial.aeval x)).2

/-- The `i`-th coordinate projection sends the point of `𝔸ⁿ_k` with coordinates `x` to the point
of `𝔸¹_k` with coordinate `x i`. -/
@[reassoc]
theorem affineSpacePoint_comp_proj [Countable k] (x : Fin n → K) (i : Fin n) :
    affineSpacePoint k x ≫ B.inclusion.map (affineSpaceProj B k n i) =
      affineLinePoint k (x i) := by
  rw [inclusion_map_affineSpaceProj, affineSpacePoint, affineLinePoint, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp

/-- **The `K`-valued points of the affine space `𝔸ⁿ_k` are the elements of `Kⁿ`**: the bijection
`x ↦ affineSpacePoint k x`. -/
def affineSpacePointEquiv : (Fin n → K) ≃ fieldValuedPoints (affineSpaceMap k n) K :=
  Equiv.trans
    { toFun := fun x => MvPolynomial.aeval (R := k) x
      invFun := fun φ i => φ (MvPolynomial.X i)
      left_inv := fun x => funext fun i => MvPolynomial.aeval_X x i
      right_inv := fun φ => (MvPolynomial.aeval_unique φ).symm }
    (algHomEquivFieldValuedPoints k (MvPolynomial (Fin n) k) K)

end Points

/-! ### Points of the affine space over an extension field -/

section ExtPoints

variable (B : BigEtaleSite.{u}) (k : Type u) [Field k] (k' : Type u) [Field k'] [Algebra k k']
  {n : ℕ} {K : Type u} [Field K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]

/-- The `K`-valued point of `𝔸ⁿ_{k'} = 𝔸ⁿ_k ×_k k'` with coordinates `x ∈ Kⁿ`, for an extension
field `K` of `k'`: the morphism `Spec K ⟶ 𝔸ⁿ_{k'}` with components the point
`affineSpacePoint k x` of `𝔸ⁿ_k` and the structure map `Spec K ⟶ Spec k'`. -/
def affineSpaceExtPoint (x : Fin n → K) :
    Spec (.of K) ⟶ pullback (affineSpaceMap k n) (specAlgebraMap k k') :=
  pullback.lift (affineSpacePoint k x) (Spec.map (CommRingCat.ofHom (algebraMap k' K))) (by
    rw [affineSpacePoint_comp_affineSpaceMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq])

/-- The point of `𝔸ⁿ_{k'}` with coordinates `x ∈ Kⁿ` lies over `Spec k'`. -/
@[reassoc]
theorem affineSpaceExtPoint_comp_map (x : Fin n → K) :
    affineSpaceExtPoint k k' x ≫ affineSpaceExtMap k k' n =
      Spec.map (CommRingCat.ofHom (algebraMap k' K)) :=
  pullback.lift_snd _ _ _

/-- The point of `𝔸ⁿ_{k'}` with coordinates `x ∈ Kⁿ` lies over the point of `𝔸ⁿ_k` with the same
coordinates (in terms of the first projection of the fibre product). -/
@[reassoc]
theorem affineSpaceExtPoint_comp_fst (x : Fin n → K) :
    affineSpaceExtPoint k k' x ≫ pullback.fst (affineSpaceMap k n) (specAlgebraMap k k') =
      affineSpacePoint k x :=
  pullback.lift_fst _ _ _

/-- The point of `𝔸ⁿ_{k'}` with coordinates `x ∈ Kⁿ` lies over the point of `𝔸ⁿ_k` with the same
coordinates. -/
@[reassoc]
theorem affineSpaceExtPoint_comp_proj [Countable k] [Module.Finite k k'] (x : Fin n → K) :
    affineSpaceExtPoint k k' x ≫ B.inclusion.map (affineSpaceExtProj B k k' n) =
      affineSpacePoint k x :=
  pullback.lift_fst _ _ _

/-- **The `K`-valued points of `𝔸ⁿ_{k'}` are the elements of `Kⁿ`**, for a tower of fields
`k ⊆ k' ⊆ K`: the bijection `x ↦ affineSpaceExtPoint k k' x` from `Kⁿ` to the set of morphisms
`Spec K ⟶ 𝔸ⁿ_{k'}` over `Spec k'`. -/
def affineSpaceExtPointEquiv :
    (Fin n → K) ≃ fieldValuedPoints (affineSpaceExtMap k k' n) K where
  toFun x := ⟨affineSpaceExtPoint k k' x, affineSpaceExtPoint_comp_map k k' x⟩
  invFun y := (affineSpacePointEquiv k).symm
    ⟨y.1 ≫ pullback.fst (affineSpaceMap k n) (specAlgebraMap k k'), by
      rw [Category.assoc, pullback.condition, ← Category.assoc, y.2, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]⟩
  left_inv x := (Equiv.symm_apply_eq _).2
    (Subtype.ext (affineSpaceExtPoint_comp_fst k k' x))
  right_inv y := Subtype.ext (pullback.hom_ext
    ((affineSpaceExtPoint_comp_fst k k' _).trans
      (congrArg Subtype.val ((affineSpacePointEquiv k).apply_symm_apply _)))
    ((affineSpaceExtPoint_comp_map k k' _).trans y.2.symm))

end ExtPoints

/-! ### Points of a hypersurface -/

section HypersurfacePoints

variable (k : Type u) [Field k] {n : ℕ} (P : MvPolynomial (Fin n) k) {K : Type u} [Field K]
  [Algebra k K]

/-- The `k`-algebra map `k[x₁, …, xₙ]/(P) → K`, `xᵢ ↦ x i`, attached to a zero `x ∈ Kⁿ` of
`P`. -/
def hypersurfaceEval (x : Fin n → K) (hx : MvPolynomial.aeval x P = 0) :
    MvPolynomial (Fin n) k ⧸ Ideal.span {P} →ₐ[k] K :=
  Ideal.Quotient.liftₐ (Ideal.span {P}) (MvPolynomial.aeval x) fun _ ha =>
    (Ideal.span_singleton_le_iff_mem (I := RingHom.ker (MvPolynomial.aeval (R := k) x))).2 hx ha

/-- The map `k[x₁, …, xₙ]/(P) → K` attached to a zero `x` of `P` sends the class of a polynomial
`p` to `p(x)`. -/
@[simp]
theorem hypersurfaceEval_mk (x : Fin n → K) (hx : MvPolynomial.aeval x P = 0)
    (p : MvPolynomial (Fin n) k) :
    hypersurfaceEval k P x hx (Ideal.Quotient.mk (Ideal.span {P}) p) = MvPolynomial.aeval x p :=
  rfl

/-- The `K`-valued point of the hypersurface `Y = {P = 0}` with coordinates `x ∈ Kⁿ`, for a
zero `x` of `P`: the morphism `Spec K ⟶ Spec k[x₁, …, xₙ]/(P)` induced by `xᵢ ↦ x i`. -/
def hypersurfacePoint (x : Fin n → K) (hx : MvPolynomial.aeval x P = 0) :
    Spec (.of K) ⟶ Spec (.of (MvPolynomial (Fin n) k ⧸ Ideal.span {P})) :=
  Spec.map (CommRingCat.ofHom (hypersurfaceEval k P x hx).toRingHom)

/-- The point of the hypersurface `Y` with coordinates `x` lies over `Spec k`. -/
@[reassoc]
theorem hypersurfacePoint_comp_hypersurfaceMap (x : Fin n → K)
    (hx : MvPolynomial.aeval x P = 0) :
    hypersurfacePoint k P x hx ≫ hypersurfaceMap k n P =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) :=
  (algHomEquivFieldValuedPoints k _ K (hypersurfaceEval k P x hx)).2

/-- **The `K`-valued points of the hypersurface `Y = {P = 0}` are the zeros of `P` in `Kⁿ`**:
the bijection `x ↦ hypersurfacePoint k P x _` from the set of zeros of `P` in `Kⁿ` to the set of
morphisms `Spec K ⟶ Y` over `Spec k`. -/
def hypersurfacePointEquiv :
    {x : Fin n → K // MvPolynomial.aeval x P = 0} ≃
      fieldValuedPoints (hypersurfaceMap k n P) K :=
  Equiv.trans
    { toFun := fun x => hypersurfaceEval k P x.1 x.2
      invFun := fun φ => ⟨fun i => φ (Ideal.Quotient.mk _ (MvPolynomial.X i)), by
        have h : φ (Ideal.Quotient.mk _ P) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self P), map_zero]
        rw [← h]
        exact (congrArg (fun ψ => ψ P)
          (MvPolynomial.aeval_unique (φ.comp (Ideal.Quotient.mkₐ k (Ideal.span {P}))))).symm⟩
      left_inv := fun x => Subtype.ext (funext fun i => by simp)
      right_inv := fun φ => by
        refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => ?_)
        simp }
    (algHomEquivFieldValuedPoints k _ K)

end HypersurfacePoints

section HypersurfacePointsExt

variable (B : BigEtaleSite.{u}) (k : Type u) [Field k] (k' : Type u) [Field k'] [Algebra k k']
  {n : ℕ} (P : MvPolynomial (Fin n) k') {K : Type u} [Field K] [Algebra k K] [Algebra k' K]
  [IsScalarTower k k' K]

/-- The point of the hypersurface `Y ⊂ 𝔸ⁿ_{k'}` with coordinates `x` lies over the point of
`𝔸ⁿ_k` with the same coordinates. -/
@[reassoc]
theorem hypersurfacePoint_comp_hypersurfaceToAffineSpace (x : Fin n → K)
    (hx : MvPolynomial.aeval x P = 0) :
    hypersurfacePoint k' P x hx ≫ hypersurfaceToAffineSpace k k' n P = affineSpacePoint k x := by
  rw [hypersurfacePoint, hypersurfaceToAffineSpace, affineSpacePoint, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun p => MvPolynomial.aeval_map_algebraMap k' x p

/-- The inclusion `Y ↪ 𝔸ⁿ_{k'}` sends the point of the hypersurface `Y` with coordinates `x` to
the point of `𝔸ⁿ_{k'}` with the same coordinates. -/
@[reassoc]
theorem hypersurfacePoint_comp_ι [Countable k] [Countable k'] [Module.Finite k k']
    (x : Fin n → K) (hx : MvPolynomial.aeval x P = 0) :
    hypersurfacePoint k' P x hx ≫ B.inclusion.map (hypersurfaceι B k k' n P) =
      affineSpaceExtPoint k k' x := by
  rw [inclusion_map_hypersurfaceι]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, affineSpaceExtPoint_comp_fst,
      hypersurfacePoint_comp_hypersurfaceToAffineSpace]
  · rw [Category.assoc, pullback.lift_snd, hypersurfacePoint_comp_hypersurfaceMap]
    exact (affineSpaceExtPoint_comp_map k k' x).symm

end HypersurfacePointsExt

/-! ### Sums over the points -/

section Sums

variable {M : Type*} [AddCommMonoid M] {n : ℕ} {K : Type u} [Field K]

section AffineSpace

variable (k : Type u) [Field k] (k' : Type u) [Field k'] [Algebra k k'] [Algebra k K]
  [Algebra k' K] [IsScalarTower k k' K]

/-- A sum over the `K`-valued points of `𝔸ⁿ_{k'}` is a sum over `Kⁿ`. -/
theorem finsum_fieldValuedPoints_affineSpaceExt_eq_finsum
    (φ : (Spec (.of K) ⟶ pullback (affineSpaceMap k n) (specAlgebraMap k k')) → M) :
    ∑ᶠ y : fieldValuedPoints (affineSpaceExtMap k k' n) K, φ y.1 =
      ∑ᶠ x : Fin n → K, φ (affineSpaceExtPoint k k' x) :=
  (finsum_comp_equiv (affineSpaceExtPointEquiv k k') (f := fun y => φ y.1)).symm

/-- A sum over the `K`-valued points of `𝔸ⁿ_{k'}`, for a finite field `K`, is a finite sum over
`Kⁿ`. -/
theorem finsum_fieldValuedPoints_affineSpaceExt_eq_sum [Fintype (Fin n → K)]
    (φ : (Spec (.of K) ⟶ pullback (affineSpaceMap k n) (specAlgebraMap k k')) → M) :
    ∑ᶠ y : fieldValuedPoints (affineSpaceExtMap k k' n) K, φ y.1 =
      ∑ x : Fin n → K, φ (affineSpaceExtPoint k k' x) := by
  rw [finsum_fieldValuedPoints_affineSpaceExt_eq_finsum, finsum_eq_sum_of_fintype]

end AffineSpace

section Hypersurface

variable (k : Type u) [Field k] (P : MvPolynomial (Fin n) k) [Algebra k K]

/-- A sum over the `K`-valued points of the hypersurface `Y = {P = 0}` is a sum over the zeros
of `P` in `Kⁿ`. -/
theorem finsum_fieldValuedPoints_hypersurface_eq_finsum
    (φ : (Spec (.of K) ⟶ Spec (.of (MvPolynomial (Fin n) k ⧸ Ideal.span {P}))) → M) :
    ∑ᶠ y : fieldValuedPoints (hypersurfaceMap k n P) K, φ y.1 =
      ∑ᶠ x : {x : Fin n → K // MvPolynomial.aeval x P = 0},
        φ (hypersurfacePoint k P x.1 x.2) :=
  (finsum_comp_equiv (hypersurfacePointEquiv k P) (f := fun y => φ y.1)).symm

/-- A sum over the `K`-valued points of the hypersurface `Y = {P = 0}`, for a finite field `K`,
is a finite sum over the zeros of `P` in `Kⁿ`. -/
theorem finsum_fieldValuedPoints_hypersurface_eq_sum
    [Fintype {x : Fin n → K // MvPolynomial.aeval x P = 0}]
    (φ : (Spec (.of K) ⟶ Spec (.of (MvPolynomial (Fin n) k ⧸ Ideal.span {P}))) → M) :
    ∑ᶠ y : fieldValuedPoints (hypersurfaceMap k n P) K, φ y.1 =
      ∑ x : {x : Fin n → K // MvPolynomial.aeval x P = 0},
        φ (hypersurfacePoint k P x.1 x.2) := by
  rw [finsum_fieldValuedPoints_hypersurface_eq_finsum, finsum_eq_sum_of_fintype]

/-- A sum over the `K`-valued points of the hypersurface `Y = {P = 0}`, for a finite field `K`,
as a sum over the zero locus of `P` in `Kⁿ`: if the zero locus is cut out by the decidable
predicate `p` (for instance `p x = (P(x) = 0)`, or `sectionFn a c x = 0` for the polynomial of
Construction 2.5) and the summand at the point with coordinates `x` is `g x`, then the sum is
`∑_{x ∈ Kⁿ, p x} g x`. -/
theorem finsum_fieldValuedPoints_hypersurface_eq_sum_filter [Fintype (Fin n → K)]
    (p : (Fin n → K) → Prop) [DecidablePred p]
    (hp : ∀ x : Fin n → K, p x ↔ MvPolynomial.aeval x P = 0)
    (φ : (Spec (.of K) ⟶ Spec (.of (MvPolynomial (Fin n) k ⧸ Ideal.span {P}))) → M)
    (g : (Fin n → K) → M)
    (h : ∀ (x : Fin n → K) (hx : MvPolynomial.aeval x P = 0),
      φ (hypersurfacePoint k P x hx) = g x) :
    ∑ᶠ y : fieldValuedPoints (hypersurfaceMap k n P) K, φ y.1 = ∑ x : Fin n → K with p x, g x := by
  classical
  rw [finsum_fieldValuedPoints_hypersurface_eq_sum]
  exact (Finset.sum_congr rfl fun x _ => h x.1 x.2).trans
    (Finset.sum_subtype _ (by simp [hp]) g).symm

end Hypersurface

end Sums

/-! ### The inclusion of a hypersurface is a closed immersion -/

section ClosedImmersion

open TensorProduct

variable (B : BigEtaleSite.{u}) (k : Type u) [Field k] (k' : Type u) [Field k'] [Algebra k k']
  (n : ℕ) (P : MvPolynomial (Fin n) k')

/-- The `k`-algebra map `k[x₁, …, xₙ] ⊗[k] k' → k'[x₁, …, xₙ]/(P)`, `p ⊗ c ↦ c · p mod P`. Under
the identification `𝔸ⁿ_k ×_k k' ≅ Spec (k[x₁, …, xₙ] ⊗[k] k')` it corresponds to the inclusion of
the hypersurface `Y = {P = 0}`. -/
def hypersurfaceTensorHom :
    MvPolynomial (Fin n) k ⊗[k] k' →ₐ[k] MvPolynomial (Fin n) k' ⧸ Ideal.span {P} :=
  Algebra.TensorProduct.productMap
    ((Ideal.Quotient.mkₐ k (Ideal.span {P})).comp (MvPolynomial.mapAlgHom (Algebra.ofId k k')))
    (IsScalarTower.toAlgHom k k' (MvPolynomial (Fin n) k' ⧸ Ideal.span {P}))

/-- The map `k[x₁, …, xₙ] ⊗[k] k' → k'[x₁, …, xₙ]/(P)` on pure tensors. -/
theorem hypersurfaceTensorHom_tmul (p : MvPolynomial (Fin n) k) (c : k') :
    hypersurfaceTensorHom k k' n P (p ⊗ₜ c) =
      hypersurfaceRingHom k k' n P p *
        algebraMap k' (MvPolynomial (Fin n) k' ⧸ Ideal.span {P}) c := by
  simp [hypersurfaceTensorHom, hypersurfaceRingHom]

/-- The map `k[x₁, …, xₙ] ⊗[k] k' → k'[x₁, …, xₙ]/(P)` is surjective: its image contains the
classes of the constants and of the variables. -/
theorem hypersurfaceTensorHom_surjective :
    Function.Surjective (hypersurfaceTensorHom k k' n P) := by
  intro q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨1 ⊗ₜ c, ?_⟩
    rw [hypersurfaceTensorHom_tmul, map_one, one_mul]
    rfl
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨a * (MvPolynomial.X i ⊗ₜ 1), ?_⟩
    rw [map_mul, ha, hypersurfaceTensorHom_tmul, map_one, mul_one, map_mul]
    simp [hypersurfaceRingHom]

/-- Under the identification `𝔸ⁿ_k ×_k k' ≅ Spec (k[x₁, …, xₙ] ⊗[k] k')`, the morphism
`Y ⟶ 𝔸ⁿ_k ×_k k'` underlying the inclusion of the hypersurface is `Spec` of the surjection
`k[x₁, …, xₙ] ⊗[k] k' → k'[x₁, …, xₙ]/(P)`. -/
theorem hypersurfaceLift_eq :
    pullback.lift (hypersurfaceToAffineSpace k k' n P) (hypersurfaceMap k' n P)
        (hypersurfaceToAffineSpace_comp k k' n P) =
      Spec.map (CommRingCat.ofHom (hypersurfaceTensorHom k k' n P).toRingHom) ≫
        (pullbackSpecIso k (MvPolynomial (Fin n) k) k').inv := by
  refine pullback.hom_ext ?_ ?_
  · rw [pullback.lift_fst, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    refine congrArg (fun ψ => Spec.map (CommRingCat.ofHom ψ)) (RingHom.ext fun p => ?_)
    change hypersurfaceRingHom k k' n P p = hypersurfaceTensorHom k k' n P (p ⊗ₜ 1)
    rw [hypersurfaceTensorHom_tmul, map_one, mul_one]
  · rw [pullback.lift_snd, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    refine congrArg (fun ψ => Spec.map (CommRingCat.ofHom ψ)) (RingHom.ext fun c => ?_)
    change algebraMap k' (MvPolynomial (Fin n) k' ⧸ Ideal.span {P}) c =
      hypersurfaceTensorHom k k' n P (1 ⊗ₜ c)
    rw [hypersurfaceTensorHom_tmul, map_one, one_mul]

/-- The morphism `Y ⟶ 𝔸ⁿ_k ×_k k'` underlying the inclusion of the hypersurface `Y = {P = 0}` is
a closed immersion. -/
instance isClosedImmersion_hypersurfaceLift :
    IsClosedImmersion (pullback.lift (hypersurfaceToAffineSpace k k' n P)
      (hypersurfaceMap k' n P) (hypersurfaceToAffineSpace_comp k k' n P)) := by
  rw [hypersurfaceLift_eq]
  have : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (hypersurfaceTensorHom k k' n P).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ (hypersurfaceTensorHom_surjective k k' n P)
  infer_instance

/-- **The inclusion `Y = {P = 0} ↪ 𝔸ⁿ_{k'}` of a hypersurface is a closed immersion.** -/
instance isClosedImmersion_hypersurfaceι [Countable k] [Countable k'] [Module.Finite k k'] :
    IsClosedImmersion (B.inclusion.map (hypersurfaceι B k k' n P)) :=
  isClosedImmersion_hypersurfaceLift k k' n P

end ClosedImmersion

end ZhangWeilII
