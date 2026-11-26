module

public import ZhangWeilII.Main.Inputs
public import ZhangWeilII.Geometry.TraceFunction
public import ZhangWeilII.Geometry.Smooth
public import StacksFrontier.FieldTheory.Finite.ExtensionInAlgClosure
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.LisseRepresentation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationStalk
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.FlatStalkTrace
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.EtaleFundamental.ChangeBasePoint

/-! # Rank, finiteness and trace sums for Proposition 1.5

The rational stalks of a lisse sheaf on a connected scheme have constant rank.
The cohomology and finite-sum lemmas here are used in the trace identities for the
ambient affine space and for the hypersurface of Construction 2.5. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius TensorProduct

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-! ### Alternating sums of traces -/

/-- The trace of an endomorphism of a zero space is zero. -/
theorem trace_eq_zero_of_subsingleton {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Subsingleton M] (φ : Module.End R M) : LinearMap.trace R M φ = 0 := by
  rw [Subsingleton.elim φ 0, map_zero]

/-- A sum over `ℤ` of a function vanishing outside `[d, d + N)` is a sum over `range N`. -/
theorem finsum_int_eq_sum_range {M : Type*} [AddCommMonoid M] (g : ℤ → M) (d : ℤ) (N : ℕ)
    (h : ∀ e : ℤ, e < d ∨ d + N ≤ e → g e = 0) :
    ∑ᶠ e : ℤ, g e = ∑ i ∈ Finset.range N, g (d + i) := by
  rw [finsum_eq_sum_of_support_subset g (s := (Finset.range N).image fun i : ℕ => d + (i : ℤ))]
  · rw [Finset.sum_image]
    intro a _ b _ hab
    simpa using hab
  · intro e he
    rw [Function.mem_support] at he
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    by_contra hcon
    refine he (h e ?_)
    by_contra hcon2
    push Not at hcon2
    exact hcon ⟨(e - d).toNat, by omega, by omega⟩

/-- The sign `(-1)^(d + i)` of the cohomological degree `d + i`, for an integer `d` of the parity
of the natural number `c`. -/
theorem ite_even_eq_neg_one_pow {R : Type*} [Ring R] {d : ℤ} {c : ℕ} (hc : Even ((c : ℤ) + d))
    (i : ℕ) : (if Even (d + (i : ℤ)) then (1 : R) else -1) = (-1) ^ (c + i) := by
  have hpar : Even (d + (i : ℤ)) ↔ Even (c + i) := by
    rw [← Int.even_coe_nat (c + i), Nat.cast_add, Int.even_add, Int.even_add]
    rw [Int.even_add] at hc
    tauto
  simp only [hpar]
  split_ifs with h
  · exact h.neg_one_pow.symm
  · exact (Nat.not_even_iff_odd.1 h).neg_one_pow.symm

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

/-! ### The rank of a lisse sheaf -/

section Rank

variable (X : B.Scheme) [IsNoetherian X.1]

variable {B ℓ X} in
/-- An isogeny of ℓ-adic sheaves is bijective on the rational stalks: if `φ ≫ ψ` and `ψ ≫ φ` are
multiplication by `ℓᴺ`, the map of rational stalks of `φ` has inverse `ℓ⁻ᴺ` times that of `ψ`. -/
theorem bijective_rationalStalkMap_of_isogeny {F G : LAdicSheaf.{u, u + 1} B X ℓ}
    (φ : F ⟶ G) (ψ : G ⟶ F) (N : ℕ) (h₁ : φ ≫ ψ = (ℓ ^ N) • 𝟙 F)
    (h₂ : ψ ≫ φ = (ℓ ^ N) • 𝟙 G) (s : GeometricPoint X.1) :
    Function.Bijective (LAdicSheaf.rationalStalkMap φ s) := by
  have hc : ((ℓ ^ N : ℕ) : ℚ_[ℓ]) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
  have hcomp : ∀ {F' G' : LAdicSheaf.{u, u + 1} B X ℓ} (α : F' ⟶ G') (β : G' ⟶ F'),
      α ≫ β = (ℓ ^ N) • 𝟙 F' →
        LAdicSheaf.rationalStalkMap β s ∘ₗ LAdicSheaf.rationalStalkMap α s =
          ((ℓ ^ N : ℕ) : ℚ_[ℓ]) • LinearMap.id := by
    intro F' G' α β h
    rw [← LAdicSheaf.rationalStalkMap_nsmul_id, ← h]
    simp only [LAdicSheaf.rationalStalkMap, LAdicSheaf.stalkMap_comp, LinearMap.baseChange_comp]
  let e : LAdicSheaf.rationalStalkLeft B X ℓ F s ≃ₗ[ℚ_[ℓ]] LAdicSheaf.rationalStalkLeft B X ℓ G s :=
    LinearEquiv.ofLinearMap (LAdicSheaf.rationalStalkMap φ s)
      (((ℓ ^ N : ℕ) : ℚ_[ℓ])⁻¹ • LAdicSheaf.rationalStalkMap ψ s)
      (by rw [LinearMap.comp_smul, hcomp ψ φ h₂, smul_smul, inv_mul_cancel₀ hc, one_smul])
      (by rw [LinearMap.smul_comp, hcomp φ ψ h₁, smul_smul, inv_mul_cancel₀ hc, one_smul])
  exact e.bijective

/-- **The rank of a lisse sheaf.** The rational stalks `ℚ_ℓ ⊗ F_{x̄}` of a lisse ℓ-adic sheaf `F` on
a connected Noetherian scheme all have the same dimension `r = rk F`: up to isogeny `F` is the
sheaf of a continuous representation `π₁(X, x̄) → GL_r(ℚ_ℓ)`, whose stalks are `ℤ_ℓ^r`. -/
theorem exists_finrank_rationalStalkLeft_eq [ConnectedSpace X.1]
    (F : LAdicSheaf.{u, u + 1} B X ℓ) (hF : F.IsLisse) :
    ∃ r : ℕ, ∀ s : GeometricPoint X.1,
      Module.finrank ℚ_[ℓ] (LAdicSheaf.rationalStalkLeft B X ℓ F s) = r := by
  by_cases hne : Nonempty (GeometricPoint X.1)
  swap
  · exact ⟨0, fun s => (hne ⟨s⟩).elim⟩
  obtain ⟨x⟩ := hne
  have := compactSpace_etaleFundamentalGroup X.1 x
  obtain ⟨r, ρ, hρ, φ, ψ, N, h₁, h₂⟩ :=
    LAdicSheaf.exists_representationSheaf_isogeny_of_isLisse (B := B) (X := X) (ℓ := ℓ) (x := x)
      (F := F) (hF := hF)
  refine ⟨r, fun s => ?_⟩
  -- the rational stalk of `F` at `s` is that of `ℱ_ρ`, which is `ℚ_ℓ^r`
  let T := representationLevelTrivialization B X x (integralModel ρ hρ)
    (continuous_integralModel ρ hρ) (nonempty_finiteEtaleFiberFunctorIso X.1 s x).some
  let e₁ := LinearEquiv.ofBijective (LAdicSheaf.rationalStalkMap φ s)
    (bijective_rationalStalkMap_of_isogeny φ ψ N h₁ h₂ s)
  let e₂ := (T.stalkEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _).trans
    (TensorProduct.piScalarRight ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] (Fin r))
  rw [(e₁.trans e₂).finrank_eq, Module.finrank_fin_fun]

end Rank

/-! ### Finiteness of compactly supported cohomology -/

section Cohomology

variable (X : B.Scheme) [IsNoetherian X.1] {k : Type u} [Field k] [Fintype k]
  (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  [IsAlgClosure k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
  (hℓ : ℓ ≠ p) (F : LAdicSheaf.{u, u + 1} B X ℓ)

include hcard hℓ in
/-- The groups `Hⁱ_c(X_{k̄}; F)` are finite-dimensional, for `X` separated of finite type over a
finite field `k` of characteristic `p ≠ ℓ` (Stacks Tag 03V2, the finiteness part of
`Stacks.EtaleCohomology.LAdicSheaf.traceFormula`). -/
theorem finiteDimensional_Hc (i : ℤ) : FiniteDimensional ℚ_[ℓ] (Hc B ℓ X f j kbar F i) :=
  (LAdicSheaf.traceFormula B X ℓ f j kbar p q hcard hℓ F).1 i

end Cohomology

/-! ### The hypersurface of Construction 2.5 -/

section Section

variable {k : Type u} [Field k] [Fintype k] (k' : Type u) [Field k'] [Fintype k'] [Algebra k k']
  {n : ℕ}

/-- The structure map `Y ⟶ 𝔸ⁿ_{k'} ⟶ Spec k'` of the hypersurface `Y = {P = 0}` of
Construction 2.5, `P = x₁x₂ + ⋯ + x_{n-1}xₙ + a₁x₁ + ⋯ + aₙxₙ + c`. It is equal to
`hypersurfaceMap k' n (sectionPoly a c)` (`hypersurfaceι_comp`). -/
abbrev sectionMap (a : Fin n → k') (c : k') :
    (hypersurface B k' n (sectionPoly a c)).1 ⟶ Spec (.of k') :=
  B.inclusion.map (hypersurfaceι B k k' n (sectionPoly a c)) ≫ affineSpaceExtMap k k' n

/-- The hypersurface `Y` is locally of finite type over `k'`. -/
theorem locallyOfFiniteType_sectionMap (a : Fin n → k') (c : k') :
    LocallyOfFiniteType (sectionMap B (k := k) k' a c) := by
  rw [sectionMap, hypersurfaceι_comp]
  infer_instance

/-- A smooth hypersurface `Y` is smooth of relative dimension `n - 1` over `k'`. -/
theorem smoothOfRelativeDimension_sectionMap (a : Fin n → k') (c : k')
    (h : IsSmoothHypersurface (sectionPoly a c)) :
    SmoothOfRelativeDimension (n - 1) (sectionMap B (k := k) k' a c) := by
  rw [sectionMap, hypersurfaceι_comp]
  exact smoothOfRelativeDimension_hypersurfaceMap h

end Section

/-- Transport a sum over finite-field-valued points along equality of the structure maps. -/
theorem finsum_fieldValuedPoints_congr {X : Scheme.{u}} {k₀ : Type u} [Field k₀]
    {f g : X ⟶ Spec (.of k₀)} (h : f = g) (K₀ : Type u) [Field K₀] [Algebra k₀ K₀] {M : Type*}
    [AddCommMonoid M] (φ : (Spec (.of K₀) ⟶ X) → M) :
    ∑ᶠ y : fieldValuedPoints f K₀, φ y.1 = ∑ᶠ y : fieldValuedPoints g K₀, φ y.1 := by
  subst h
  rfl

end ZhangWeilII
