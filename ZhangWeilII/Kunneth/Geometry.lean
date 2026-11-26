module

public import ZhangWeilII.Geometry.AffineSpace
public import ZhangWeilII.Geometry.Smooth

/-! # Affine space as the product of its tail and first coordinate -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.Frobenius

universe u

namespace ZhangWeilII

/-! ### `R[x₀, …, xₙ] = R[x₁, …, xₙ] ⊗_R R[x₀]` -/

section Pushout

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The square of ring maps `R → R[x₀, …, x_{n-1}] → R[x₀, …, xₙ]` (the second map being
`xᵢ ↦ x_{i+1}`) and `R → R[T] → R[x₀, …, xₙ]` (the second map being `T ↦ x₀`) commutes. -/
theorem ofHom_algebraMap_comp_rename_succ :
    CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R)) ≫ CommRingCat.ofHom
        (MvPolynomial.rename (R := R) (Fin.succ : Fin n → Fin (n + 1))).toRingHom =
      CommRingCat.ofHom (algebraMap R (Polynomial R)) ≫ CommRingCat.ofHom (Polynomial.aeval
        (R := R) (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) R)).toRingHom := by
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 1
  exact (MvPolynomial.rename (R := R) (Fin.succ : Fin n → Fin (n + 1))).comp_algebraMap.trans
    (Polynomial.aeval (R := R)
      (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) R)).comp_algebraMap.symm

/-- The ring map `R[x₀, …, xₙ] → S` glued from ring maps `a : R[x₀, …, x_{n-1}] → S` and
`b : R[T] → S`: it sends `x₀` to `b T` and `x_{i+1}` to `a xᵢ`, and is `a` on the constants. -/
def mvPolynomialSuccDesc {S : Type u} [CommRing S] (a : MvPolynomial (Fin n) R →+* S)
    (b : Polynomial R →+* S) : MvPolynomial (Fin (n + 1)) R →+* S :=
  MvPolynomial.eval₂Hom (a.comp MvPolynomial.C)
    (Fin.cons (b Polynomial.X) (fun i => a (MvPolynomial.X i)) : Fin (n + 1) → S)

/-- The glued map restricts to `a` along `xᵢ ↦ x_{i+1}`. -/
theorem mvPolynomialSuccDesc_comp_rename {S : Type u} [CommRing S]
    (a : MvPolynomial (Fin n) R →+* S) (b : Polynomial R →+* S) :
    (mvPolynomialSuccDesc R n a b).comp
      (MvPolynomial.rename (R := R) (Fin.succ : Fin n → Fin (n + 1))).toRingHom = a := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp [mvPolynomialSuccDesc]
  · simp [mvPolynomialSuccDesc]

/-- The glued map restricts to `b` along `T ↦ x₀`, if `a` and `b` agree on the constants. -/
theorem mvPolynomialSuccDesc_comp_aeval {S : Type u} [CommRing S]
    (a : MvPolynomial (Fin n) R →+* S) (b : Polynomial R →+* S)
    (h : a.comp (algebraMap R (MvPolynomial (Fin n) R)) = b.comp (algebraMap R (Polynomial R))) :
    (mvPolynomialSuccDesc R n a b).comp (Polynomial.aeval (R := R)
      (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) R)).toRingHom = b := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · have := congrArg (fun φ => φ c) h
    simpa [mvPolynomialSuccDesc] using this
  · simp [mvPolynomialSuccDesc]

/-- A ring map out of `R[x₀, …, xₙ]` is determined by its restrictions along `xᵢ ↦ x_{i+1}` and
along `T ↦ x₀`. -/
theorem mvPolynomial_ringHom_ext_succ {S : Type u} [CommRing S]
    {φ ψ : MvPolynomial (Fin (n + 1)) R →+* S}
    (h₁ : φ.comp (MvPolynomial.rename (R := R) (Fin.succ : Fin n → Fin (n + 1))).toRingHom =
      ψ.comp (MvPolynomial.rename (R := R) (Fin.succ : Fin n → Fin (n + 1))).toRingHom)
    (h₂ : φ.comp (Polynomial.aeval (R := R)
        (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) R)).toRingHom =
      ψ.comp (Polynomial.aeval (R := R)
        (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) R)).toRingHom) : φ = ψ := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · have := congrArg (fun χ => χ (MvPolynomial.C c)) h₁
    simpa using this
  · induction i using Fin.cases with
    | zero =>
      have := congrArg (fun χ => χ Polynomial.X) h₂
      simpa using this
    | succ i =>
      have := congrArg (fun χ => χ (MvPolynomial.X i)) h₁
      simpa using this

/-- **`R[x₀, …, xₙ] = R[x₁, …, xₙ] ⊗_R R[x₀]`**: the square of ring maps `R → R[x₀, …, x_{n-1}]`,
`R → R[T]`, `R[x₀, …, x_{n-1}] → R[x₀, …, xₙ]` (`xᵢ ↦ x_{i+1}`), `R[T] → R[x₀, …, xₙ]`
(`T ↦ x₀`) is a pushout of commutative rings. -/
theorem isPushout_rename_succ_aeval :
    IsPushout (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R)))
      (CommRingCat.ofHom (algebraMap R (Polynomial R)))
      (CommRingCat.ofHom
        (MvPolynomial.rename (R := R) (Fin.succ : Fin n → Fin (n + 1))).toRingHom)
      (CommRingCat.ofHom (Polynomial.aeval (R := R)
        (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) R)).toRingHom) := by
  have hw := ofHom_algebraMap_comp_rename_succ R n
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk hw
    (fun s => CommRingCat.ofHom (mvPolynomialSuccDesc R n s.inl.hom s.inr.hom))
    (fun s => ?_) (fun s => ?_) (fun s m h₁ h₂ => ?_)⟩⟩
  · exact CommRingCat.hom_ext (mvPolynomialSuccDesc_comp_rename R n s.inl.hom s.inr.hom)
  · exact CommRingCat.hom_ext (mvPolynomialSuccDesc_comp_aeval R n s.inl.hom s.inr.hom
      (congrArg CommRingCat.Hom.hom s.condition))
  · refine CommRingCat.hom_ext (mvPolynomial_ringHom_ext_succ R n ?_ ?_)
    · exact (congrArg CommRingCat.Hom.hom h₁).trans
        (mvPolynomialSuccDesc_comp_rename R n s.inl.hom s.inr.hom).symm
    · exact (congrArg CommRingCat.Hom.hom h₂).trans
        (mvPolynomialSuccDesc_comp_aeval R n s.inl.hom s.inr.hom
          (congrArg CommRingCat.Hom.hom s.condition)).symm

end Pushout

/-! ### The tail projection -/

section Tail

variable (B : BigEtaleSite.{u}) (k : Type u) [Field k] [Countable k] (n : ℕ)

/-- The tail projection `𝔸ⁿ⁺¹_k ⟶ 𝔸ⁿ_k`, `(x₀, …, xₙ) ↦ (x₁, …, xₙ)`: it is induced by the
`k`-algebra map `k[x₀, …, x_{n-1}] → k[x₀, …, xₙ]`, `xᵢ ↦ x_{i+1}`. -/
def affineSpaceTail : affineSpace B k (n + 1) ⟶ affineSpace B k n :=
  ObjectProperty.homMk (Spec.map (CommRingCat.ofHom
    (MvPolynomial.rename (R := k) (Fin.succ : Fin n → Fin (n + 1))).toRingHom))

/-- The morphism of schemes underlying the tail projection. -/
theorem inclusion_map_affineSpaceTail :
    B.inclusion.map (affineSpaceTail B k n) = Spec.map (CommRingCat.ofHom
      (MvPolynomial.rename (R := k) (Fin.succ : Fin n → Fin (n + 1))).toRingHom) :=
  rfl

/-- The tail projection followed by the `i`-th coordinate projection of `𝔸ⁿ_k` is the
`(i + 1)`-st coordinate projection of `𝔸ⁿ⁺¹_k`, on the underlying schemes. -/
@[reassoc]
theorem inclusion_map_affineSpaceTail_comp_proj (i : Fin n) :
    B.inclusion.map (affineSpaceTail B k n) ≫ B.inclusion.map (affineSpaceProj B k n i) =
      B.inclusion.map (affineSpaceProj B k (n + 1) i.succ) := by
  rw [inclusion_map_affineSpaceTail, inclusion_map_affineSpaceProj,
    inclusion_map_affineSpaceProj, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp

/-- The tail projection is a morphism over `Spec k`. -/
@[reassoc]
theorem affineSpaceTail_comp :
    B.inclusion.map (affineSpaceTail B k n) ≫ affineSpaceMap k n = affineSpaceMap k (n + 1) := by
  rw [inclusion_map_affineSpaceTail, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact (MvPolynomial.rename (R := k) (Fin.succ : Fin n → Fin (n + 1))).comp_algebraMap

/-- The coordinate projection `x₀ : 𝔸ⁿ⁺¹_k ⟶ 𝔸¹_k` is a morphism over `Spec k` (a special case of
`affineSpaceProj_comp`, in the form used with the square `𝔸ⁿ⁺¹ = 𝔸ⁿ ×_k 𝔸¹`). -/
@[reassoc]
theorem affineSpaceProj_zero_comp :
    B.inclusion.map (affineSpaceProj B k (n + 1) 0) ≫ affineLineMap k =
      affineSpaceMap k (n + 1) :=
  affineSpaceProj_comp B k (n + 1) 0

/-- **`𝔸ⁿ⁺¹ = 𝔸ⁿ ×_k 𝔸¹`**: the square formed by the tail projection `𝔸ⁿ⁺¹_k ⟶ 𝔸ⁿ_k`, the
coordinate projection `x₀ : 𝔸ⁿ⁺¹_k ⟶ 𝔸¹_k` and the two structure maps is a pullback square,
because `k[x₀, …, xₙ] = k[x₁, …, xₙ] ⊗_k k[x₀]`. -/
theorem isPullback_affineSpaceTail_proj_zero :
    IsPullback (B.inclusion.map (affineSpaceTail B k n))
      (B.inclusion.map (affineSpaceProj B k (n + 1) 0)) (affineSpaceMap k n) (affineLineMap k) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_rename_succ_aeval k n)

end Tail

/-! ### The affine space of dimension one is the affine line -/

section One

variable (B : BigEtaleSite.{u}) (k : Type u) [Field k] [Countable k]

/-- The morphism `𝔸¹_k = Spec k[T] ⟶ Spec k[x₀]` induced by `x₀ ↦ T`: the inverse of the
coordinate projection `affineSpaceProj B k 1 0`. -/
def affineLineToAffineSpaceOne : affineLine B k ⟶ affineSpace B k 1 :=
  ObjectProperty.homMk (Spec.map (CommRingCat.ofHom
    (MvPolynomial.aeval (R := k) (fun _ : Fin 1 => (Polynomial.X : Polynomial k))).toRingHom))

/-- **The affine space of dimension one is the affine line**: the coordinate projection
`x₀ : Spec k[x₀] ⟶ Spec k[T]` is an isomorphism of the big étale site. -/
def affineSpaceOneIso : affineSpace B k 1 ≅ affineLine B k where
  hom := affineSpaceProj B k 1 0
  inv := affineLineToAffineSpaceOne B k
  hom_inv_id := by
    refine ObjectProperty.hom_ext _ ?_
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
    congr 1
    refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_))
    · simp
    · simp [Subsingleton.elim i 0]
  inv_hom_id := by
    refine ObjectProperty.hom_ext _ ?_
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
    congr 1
    refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_)
    · simp
    · simp

/-- **`𝔸² = 𝔸¹ ×_k 𝔸¹`**: the square formed by the two coordinate projections
`x₁, x₀ : 𝔸²_k ⟶ 𝔸¹_k` and the structure map of the affine line is a pullback square. This is the
base case `n = 2` of the induction on the number of factors. -/
theorem isPullback_affineSpaceProj_one_zero :
    IsPullback (B.inclusion.map (affineSpaceProj B k 2 1))
      (B.inclusion.map (affineSpaceProj B k 2 0)) (affineLineMap k) (affineLineMap k) := by
  refine (isPullback_affineSpaceTail_proj_zero B k 1).of_iso (Iso.refl _)
    (B.inclusion.mapIso (affineSpaceOneIso B k)) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    exact inclusion_map_affineSpaceTail_comp_proj B k 1 0
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact (affineSpaceProj_comp B k 1 0).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end One

/-! ### Points with values in a field -/

section Points

variable (B : BigEtaleSite.{u}) (k : Type u) [Field k] [Countable k] {n : ℕ} {K : Type u}
  [Field K]

/-- For a `K`-valued point `y` of `𝔸ⁿ⁺¹_k`, the `i`-th coordinate of its image under the tail
projection is the `(i + 1)`-st coordinate of `y`. -/
theorem comp_affineSpaceTail_comp_proj (y : Spec (.of K) ⟶ (affineSpace B k (n + 1)).1)
    (i : Fin n) :
    (y ≫ B.inclusion.map (affineSpaceTail B k n)) ≫ B.inclusion.map (affineSpaceProj B k n i) =
      y ≫ B.inclusion.map (affineSpaceProj B k (n + 1) i.succ) := by
  rw [Category.assoc, inclusion_map_affineSpaceTail_comp_proj]

/-- **The product over the coordinates of a point of `𝔸ⁿ⁺¹`**: for a function `t` on the
`K`-valued points of the affine line and a `K`-valued point `y` of `𝔸ⁿ⁺¹_k`, the product of the
`t (yᵢ)` over the `n + 1` coordinates of `y` is `t (y₀)` times the product over the `n`
coordinates of the image of `y` under the tail projection. (With `t` the trace function of a
sheaf `ℰ` on the affine line, this is the induction step for the trace function of `ℰ^{⊠n}`.) -/
theorem prod_comp_affineSpaceProj_succ {M : Type*} [CommMonoid M]
    (t : (Spec (.of K) ⟶ (affineLine B k).1) → M)
    (y : Spec (.of K) ⟶ (affineSpace B k (n + 1)).1) :
    ∏ i : Fin (n + 1), t (y ≫ B.inclusion.map (affineSpaceProj B k (n + 1) i)) =
      t (y ≫ B.inclusion.map (affineSpaceProj B k (n + 1) 0)) *
        ∏ i : Fin n, t ((y ≫ B.inclusion.map (affineSpaceTail B k n)) ≫
          B.inclusion.map (affineSpaceProj B k n i)) := by
  rw [Fin.prod_univ_succ]
  simp only [comp_affineSpaceTail_comp_proj]

/-- The product over the two coordinates of a point of `𝔸²` (the base case of the induction). -/
theorem prod_comp_affineSpaceProj_two {M : Type*} [CommMonoid M]
    (t : (Spec (.of K) ⟶ (affineLine B k).1) → M) (y : Spec (.of K) ⟶ (affineSpace B k 2).1) :
    ∏ i : Fin 2, t (y ≫ B.inclusion.map (affineSpaceProj B k 2 i)) =
      t (y ≫ B.inclusion.map (affineSpaceProj B k 2 0)) *
        t (y ≫ B.inclusion.map (affineSpaceProj B k 2 1)) :=
  Fin.prod_univ_two _

end Points

/-! ### The base `Spec k` in the big étale site -/

section Base

variable (B : BigEtaleSite.{u}) (k : Type u) [Field k] [Countable k]

/-- `Spec k` as an object of the big étale site. -/
abbrev specBase : B.Scheme :=
  B.obj (Spec (.of k)) (B.contains_spec_of_countable k)

/-- A morphism of schemes `X ⟶ Spec k`, for `X` in the big étale site, as a morphism of the big
étale site. -/
abbrev specBaseHom {X : B.Scheme} (f : X.1 ⟶ Spec (.of k)) : X ⟶ specBase B k :=
  ObjectProperty.homMk f

/-- `Spec k` has dimension zero. -/
theorem topologicalKrullDim_specBase_le : topologicalKrullDim (specBase B k).1 ≤ 0 := by
  change topologicalKrullDim (PrimeSpectrum k) ≤ 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]

/-- A morphism `X ⟶ Spec k` which is locally of finite type stays so when it is seen as a
morphism of the big étale site (instance resolution does not unfold `B.inclusion.map _`). -/
instance locallyOfFiniteType_inclusion_map_specBaseHom {X : B.Scheme} (f : X.1 ⟶ Spec (.of k))
    [h : LocallyOfFiniteType f] : LocallyOfFiniteType (B.inclusion.map (specBaseHom B k f)) :=
  h

/-- A quasi-compact morphism `X ⟶ Spec k` stays so when it is seen as a morphism of the big
étale site. -/
instance quasiCompact_inclusion_map_specBaseHom {X : B.Scheme} (f : X.1 ⟶ Spec (.of k))
    [h : QuasiCompact f] : QuasiCompact (B.inclusion.map (specBaseHom B k f)) :=
  h

/-- A separated morphism `X ⟶ Spec k` stays so when it is seen as a morphism of the big étale
site. -/
instance isSeparated_inclusion_map_specBaseHom {X : B.Scheme} (f : X.1 ⟶ Spec (.of k))
    [h : IsSeparated f] : IsSeparated (B.inclusion.map (specBaseHom B k f)) :=
  h

end Base

/-! ### Instances for the projections -/

section Instances

variable (B : BigEtaleSite.{u}) (k : Type u) [Field k] [Countable k] (n : ℕ)

/-- The coordinate projections `𝔸ⁿ_k ⟶ 𝔸¹_k` are locally of finite type. -/
instance locallyOfFiniteType_inclusion_map_affineSpaceProj (i : Fin n) :
    LocallyOfFiniteType (B.inclusion.map (affineSpaceProj B k n i)) :=
  haveI : LocallyOfFiniteType (B.inclusion.map (affineSpaceProj B k n i) ≫ affineLineMap k) := by
    rw [affineSpaceProj_comp]
    infer_instance
  locallyOfFiniteType_of_comp _ (affineLineMap k)

end Instances

end ZhangWeilII
