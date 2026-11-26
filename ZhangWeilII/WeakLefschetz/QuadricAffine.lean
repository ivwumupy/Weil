module

public import ZhangWeilII.WeakLefschetz.QuadricDefs
public import ZhangWeilII.WeakLefschetz.Family

/-!
# The universal family of hyperplane sections: the affine part

This file proves the properties of the affine part `𝒳 = D₊(z₀) = Spec A[x₁, …, xₙ]`,
`A = Ω[a₁, …, aₙ, c]`, of the universal family of hyperplane sections (see
`ZhangWeilII.WeakLefschetz.Family`, `ZhangWeilII.WeakLefschetz.Quadric` and
`ZhangWeilII.WeakLefschetz.QuadricDefs`) which are fields of the structure
`ZhangWeilII.UniversalFamily`.

## Main definitions

* `familyU Ω n`: the scheme `𝒰 = D₊(z₀ h)`, the complement of the universal hyperplane section.
* `familyJ Ω n : 𝒰 ⟶ 𝒳` and `familyK' Ω n : 𝒰 ⟶ 𝒰̄ = D₊(h)`: the open immersions.
* `chartZeroIso Ω n`: the isomorphism of schemes `D₊(z₀) ≅ Spec A[x₁, …, xₙ]`.

## Main results

* `familyK_pbar`: the structure map `p̄ ∘ K : 𝒳 ⟶ S` is the projection `Spec A[x] ⟶ Spec A`.
* `isPullback_familyPrx` (`X_prod`): `𝒳 = 𝔸ⁿ_Ω ×_Ω S`.
* `familyFib_prx`, `familyFib_τ`, `isPullback_familyFib` (`fib_prx`, `fib_τ`, `fib_sq`): the
  fibre of `𝒳 ⟶ S` over an `Ω`-point `(a, c)`.
* `isPullback_familyK'_familyJ` (`sq`): `𝒰 = 𝒳 ∩ 𝒰̄` in `𝒳̄`.
* `chartZero_universalPoly`: the function `h / z₀` on `D₊(z₀)` is the universal polynomial.
* `range_familyJ` (`range_J`): `𝒰 = τ⁻¹(𝔾_m)`.
* `smooth_familyτ` (`τ_smooth`): the universal equation `τ` is smooth, because the substitution
  `c ↦ t - (Q(x) + a·x)` makes `A[x]` a polynomial algebra over `Ω[t]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization MvPolynomial
open Stacks.RingTheory.HomogeneousQuotient Stacks.EtaleCohomology

universe u

namespace ZhangWeilII

attribute [local instance] MvPolynomial.gradedAlgebra

variable (Ω : Type u) [Field Ω] (n : ℕ)

/-! ### The structure map of the affine part -/

/-- The structure map `p = p̄ ∘ K : 𝒳 ⟶ S` of the affine part is the projection
`Spec A[x₁, …, xₙ] ⟶ Spec A`. -/
theorem familyK_pbar : familyK Ω n ≫ pbar Ω n =
    Spec.map (CommRingCat.ofHom (algebraMap (ParamRing Ω n) (AffineRing Ω n))) := by
  have h := Proj.awayι_toSpecZero (familyGrading Ω n) (zZero Ω n) (zZero_mem Ω n) Nat.one_pos
  rw [familyK, pbar_eq, Category.assoc, reassoc_of% h, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun r => ?_
  change (chartZero Ω n).symm (algebraMap (ParamRing Ω n) (ChartRingZero Ω n) r) = C r
  rw [RingEquiv.symm_apply_eq]
  exact (chart₀_C _ r).symm

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- (`X_prod`) `𝒳 = 𝔸ⁿ_Ω ×_Ω S`: this is `Ω[x₁, …, xₙ] ⊗_Ω A = A[x₁, …, xₙ]`. -/
theorem isPullback_familyPrx :
    IsPullback (familyPrx Ω n) (familyK Ω n ≫ pbar Ω n) (affineSpaceMap Ω n)
      (affineSpaceMap Ω (n + 1)) := by
  rw [familyK_pbar]
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout Ω (MvPolynomial (Fin n) Ω) (ParamRing Ω n)
      (AffineRing Ω n))

/-! ### The fibre over an `Ω`-point of the parameter space -/

/-- (`fib_prx`) The fibre inclusion `𝔸ⁿ_Ω ⟶ 𝒳 = 𝔸ⁿ × S` is a section of the projection `pr_x`. -/
theorem familyFib_prx (a : Fin n → Ω) (c : Ω) : familyFib Ω n a c ≫ familyPrx Ω n = 𝟙 _ := by
  rw [familyFib, familyPrx, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (MvPolynomial.map (MvPolynomial.eval (Fin.snoc a c : Fin (n + 1) → Ω))).comp
      (MvPolynomial.map (σ := Fin n) (algebraMap Ω (ParamRing Ω n))) = RingHom.id _ := by
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, MvPolynomial.map_map]
    have h' : (MvPolynomial.eval (Fin.snoc a c : Fin (n + 1) → Ω)).comp
        (algebraMap Ω (ParamRing Ω n)) = RingHom.id Ω := by
      ext r
      simp
    rw [h', MvPolynomial.map_id, RingHom.id_apply]
  rw [h]
  exact Spec.map_id _

/-- The value of the universal polynomial at the `Ω`-point `(a, c)` of the parameter space is
the polynomial `sectionPoly a c` of Construction 2.5. -/
theorem map_eval_universalPoly (a : Fin n → Ω) (c : Ω) :
    MvPolynomial.map (MvPolynomial.eval (Fin.snoc a c : Fin (n + 1) → Ω)) (universalPoly Ω n) =
      sectionPoly a c := by
  rw [universalPoly, map_sectionPoly]
  simp

/-- (`fib_τ`) On the fibre over `(a, c)`, the universal equation `τ` is the polynomial
`sectionPoly a c`. -/
theorem familyFib_τ (a : Fin n → Ω) (c : Ω) :
    familyFib Ω n a c ≫ familyτ Ω n = polynomialMap Ω (sectionPoly a c) := by
  rw [familyFib, familyτ, polynomialMap, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 3
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun t => ?_)
  · simp
  · simp [map_eval_universalPoly]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- (`fib_sq`) The fibre of `p : 𝒳 ⟶ S` over the `Ω`-point `(a, c)` is `𝔸ⁿ_Ω`: this is
`A[x₁, …, xₙ] ⊗_A Ω = Ω[x₁, …, xₙ]`. -/
theorem isPullback_familyFib (a : Fin n → Ω) (c : Ω) :
    IsPullback (familyFib Ω n a c) (affineSpaceMap Ω n) (familyK Ω n ≫ pbar Ω n)
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (Fin.snoc a c : Fin (n + 1) → Ω)))) := by
  rw [familyK_pbar]
  let : Algebra (ParamRing Ω n) Ω :=
    (MvPolynomial.eval (Fin.snoc a c : Fin (n + 1) → Ω)).toAlgebra
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout (ParamRing Ω n) (AffineRing Ω n) Ω
      (MvPolynomial (Fin n) Ω))

/-! ### The open `𝒰 = D₊(z₀ h)` -/

/-- The isomorphism `D₊(z₀) ≅ Spec A[x₁, …, xₙ]` of schemes given by the chart `chartZero`. -/
def chartZeroIso : Spec (.of (ChartRingZero Ω n)) ≅ Spec (.of (AffineRing Ω n)) where
  hom := Spec.map (CommRingCat.ofHom (chartZero Ω n).toRingHom)
  inv := Spec.map (CommRingCat.ofHom (chartZero Ω n).symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp

/-- The open immersion `K` is the chart `D₊(z₀) ⟶ 𝒳̄` up to the isomorphism `chartZeroIso`. -/
theorem chartZeroIso_inv_ιZero : (chartZeroIso Ω n).inv ≫ ιZero Ω n = familyK Ω n := rfl

/-- The scheme `𝒰 = D₊(z₀ h) = 𝒳 ∩ 𝒰̄`, the complement of the universal hyperplane section in
`𝒳 = 𝔸ⁿ × S`. -/
abbrev familyU : Scheme.{u} :=
  Spec (.of (Away (familyGrading Ω n) (zZero Ω n * hyperplane Ω n)))

/-- The open immersion `K' : 𝒰 = D₊(z₀ h) ⟶ 𝒰̄ = D₊(h)`. -/
def familyK' : familyU Ω n ⟶ Spec (.of (ChartRingH Ω n)) :=
  Spec.map (CommRingCat.ofHom (awayMap (familyGrading Ω n) (zZero_mem Ω n)
    (mul_comm (zZero Ω n) (hyperplane Ω n))))

/-- The inclusion `D₊(z₀ h) ⟶ D₊(z₀)`. -/
def familyJ₀ : familyU Ω n ⟶ Spec (.of (ChartRingZero Ω n)) :=
  Spec.map (CommRingCat.ofHom (awayMap (familyGrading Ω n) (hyperplane_mem Ω n)
    (rfl : zZero Ω n * hyperplane Ω n = zZero Ω n * hyperplane Ω n)))

/-- The open immersion `J : 𝒰 = D₊(z₀ h) ⟶ 𝒳 = Spec A[x₁, …, xₙ]`. -/
def familyJ : familyU Ω n ⟶ Spec (.of (AffineRing Ω n)) :=
  familyJ₀ Ω n ≫ (chartZeroIso Ω n).hom

/-- `K'` is an open immersion. -/
instance isOpenImmersion_familyK' : IsOpenImmersion (familyK' Ω n) :=
  isOpenImmersion_SpecMap_awayMap (familyGrading Ω n) (hyperplane_mem Ω n) Nat.one_pos
    (zZero_mem Ω n) (mul_comm (zZero Ω n) (hyperplane Ω n))

/-- The inclusion `D₊(z₀ h) ⟶ D₊(z₀)` is an open immersion. -/
instance isOpenImmersion_familyJ₀ : IsOpenImmersion (familyJ₀ Ω n) :=
  isOpenImmersion_SpecMap_awayMap (familyGrading Ω n) (zZero_mem Ω n) Nat.one_pos
    (hyperplane_mem Ω n) rfl

/-- `J` is an open immersion. -/
instance isOpenImmersion_familyJ : IsOpenImmersion (familyJ Ω n) := by
  unfold familyJ
  infer_instance

/-- (`sq`) `𝒰 = 𝒳 ∩ 𝒰̄` in `𝒳̄`: the square of the open immersions `K'`, `J`, `J̄`, `K` is a
pullback square. -/
theorem isPullback_familyK'_familyJ :
    IsPullback (familyK' Ω n) (familyJ Ω n) (Jbar Ω n) (familyK Ω n) := by
  have h := isPullback_awayι (familyGrading Ω n) (hyperplane_mem Ω n) Nat.one_pos
    (zZero_mem Ω n) Nat.one_pos (mul_comm (zZero Ω n) (hyperplane Ω n))
  refine h.of_iso (Iso.refl _) (Iso.refl _) (chartZeroIso Ω n) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  · simp only [Iso.refl_hom, Category.id_comp]
    rfl
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rw [← chartZeroIso_inv_ιZero, Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id]

/-! ### The open `𝒰` is the locus `τ ≠ 0` -/

/-- The chart `chartZero` sends `xᵢ` to `zᵢ / z₀`. -/
theorem chartZero_X (l : Fin n) : chartZero Ω n (X l) =
    frac (zZero_mem Ω n) (zMid Ω n l) (zMid_mem Ω n l) :=
  chart₀_X _ l

/-- The chart `chartZero` is `A`-linear. -/
theorem chartZero_C (r : ParamRing Ω n) : chartZero Ω n (C r) =
    algebraMap (ParamRing Ω n) (ChartRingZero Ω n) r :=
  chart₀_C _ r

/-- The chart `chartZero` sends the quadratic form `Q(x)` to `z_{n+1} / z₀`. -/
theorem chartZero_quadForm : chartZero Ω n (quadForm Ω n) =
    frac (zZero_mem Ω n) (zLast Ω n) (zLast_mem Ω n) :=
  toChart₀_Q _

/-- **The function `h / z₀` on the chart `D₊(z₀)` is the universal polynomial**
`P = Q(x) + a₁x₁ + ⋯ + aₙxₙ + c`. -/
theorem chartZero_universalPoly : chartZero Ω n (universalPoly Ω n) =
    frac (zZero_mem Ω n) (hyperplane Ω n) (hyperplane_mem Ω n) := by
  have h1 : frac (zZero_mem Ω n) (hyperplane Ω n) (hyperplane_mem Ω n) =
      aeval (fun j => frac (zZero_mem Ω n) (cls (familyIdeal Ω n) (X j))
        (cls_mem _ (isHomogeneous_X _ j))) (hyperplanePoly Ω n) :=
    (aeval_frac (zZero_mem Ω n) (hyperplanePoly Ω n) (hyperplanePoly_isHomogeneous Ω n)).symm
  have h0 : frac (zZero_mem Ω n) (cls (familyIdeal Ω n) (X QC.z0))
      (cls_mem _ (isHomogeneous_X _ _)) = 1 := frac_self (zZero_mem Ω n)
  rw [h1, universalPoly, sectionPoly_eq, ← quadForm_eq, hyperplanePoly]
  simp only [map_add, map_sum, map_mul, aeval_X, aeval_C, chartZero_X, chartZero_C,
    chartZero_quadForm, h0, mul_one]
  rfl

/-- The preimage of the punctured line under the universal equation `τ` is the principal open
`D(P)` of the universal polynomial. -/
theorem familyτ_preimage_punctured :
    familyτ Ω n ⁻¹ᵁ Purity.punctured Ω =
      (Spec (.of (AffineRing Ω n))).basicOpen
        ((Scheme.ΓSpecIso (.of (AffineRing Ω n))).inv (universalPoly Ω n)) := by
  rw [Purity.punctured, Scheme.preimage_basicOpen_top]
  congr 1
  rw [familyτ, Scheme.Hom.comp_appTop, Purity.coordinate, CommRingCat.comp_apply,
    AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  congr 1
  exact MvPolynomial.aeval_X _ _

/-- A point `x` of `𝒳` lies in `τ⁻¹(𝔾_m)` if and only if the universal polynomial does not
vanish at `x`. -/
theorem familyτ_base_mem_punctured_iff (x : Spec (.of (AffineRing Ω n))) :
    (familyτ Ω n).base x ∈ (Purity.punctured Ω : Set (Purity.affineLine Ω)) ↔
      universalPoly Ω n ∉ x.asIdeal := by
  have h : (familyτ Ω n).base x ∈ (Purity.punctured Ω : Set (Purity.affineLine Ω)) ↔
      x ∈ familyτ Ω n ⁻¹ᵁ Purity.punctured Ω := Iff.rfl
  rw [h, familyτ_preimage_punctured, basicOpen_eq_of_affine]
  rfl

/-- The range of the inclusion `D₊(z₀ h) ⟶ D₊(z₀)` is the principal open of the function
`h / z₀`. -/
theorem range_familyJ₀ :
    Set.range (familyJ₀ Ω n).base =
      (PrimeSpectrum.basicOpen (frac (zZero_mem Ω n) (hyperplane Ω n) (hyperplane_mem Ω n)) :
        Set (PrimeSpectrum (ChartRingZero Ω n))) := by
  let := (awayMap (familyGrading Ω n) (hyperplane_mem Ω n)
    (rfl : zZero Ω n * hyperplane Ω n = zZero Ω n * hyperplane Ω n)).toAlgebra
  have := HomogeneousLocalization.Away.isLocalization_mul (zZero_mem Ω n) (hyperplane_mem Ω n)
    (rfl : zZero Ω n * hyperplane Ω n = zZero Ω n * hyperplane Ω n) one_ne_zero
  have hel : Away.isLocalizationElem (zZero_mem Ω n) (hyperplane_mem Ω n) =
      frac (zZero_mem Ω n) (hyperplane Ω n) (hyperplane_mem Ω n) := by
    apply val_injective
    rw [frac, Away.val_mk, Away.val_mk]
    simp only [pow_one]
  rw [← hel]
  exact PrimeSpectrum.localization_away_comap_range _ _

/-- A point of `𝒳` lies in `𝒰` if and only if the corresponding point of the chart `D₊(z₀)`
lies in `D₊(z₀ h)`. -/
theorem mem_range_familyJ_iff_inv (x : Spec (.of (AffineRing Ω n))) :
    x ∈ Set.range (familyJ Ω n).base ↔
      (chartZeroIso Ω n).inv.base x ∈ Set.range (familyJ₀ Ω n).base := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    rw [familyJ, ← Scheme.Hom.comp_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [familyJ, Scheme.Hom.comp_apply]
    change (chartZeroIso Ω n).hom.base ((familyJ₀ Ω n).base y) = x
    rw [hy, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl

/-- (`range_J`) The open `𝒰 ⊆ 𝒳` is the locus `τ ≠ 0`, the preimage of `𝔾_m` under the
universal equation. -/
theorem range_familyJ (x : Spec (.of (AffineRing Ω n))) :
    x ∈ Set.range (familyJ Ω n).base ↔
      (familyτ Ω n).base x ∈ (Purity.punctured Ω : Set (Purity.affineLine Ω)) := by
  rw [mem_range_familyJ_iff_inv, range_familyJ₀, familyτ_base_mem_punctured_iff]
  have h : (chartZero Ω n).symm
      (frac (zZero_mem Ω n) (hyperplane Ω n) (hyperplane_mem Ω n)) = universalPoly Ω n := by
    rw [RingEquiv.symm_apply_eq, chartZero_universalPoly]
  rw [← h]
  rfl

/-! ### The universal equation is smooth

The universal polynomial is `P = c + (Q(x) + a₁x₁ + ⋯ + aₙxₙ)`, so the substitution
`c ↦ t - (Q(x) + a·x)` identifies `A[x₁, …, xₙ]`, as an algebra over `Ω[t]` through `t ↦ P`, with
the polynomial algebra `Ω[t][a₁, …, aₙ, x₁, …, xₙ]`. -/

/-- The polynomial ring `Ω[t][a₁, …, aₙ, x₁, …, xₙ]` over the coordinate ring `Ω[t]` of the
affine line: the variable `Sum.inl i` is `aᵢ` and the variable `Sum.inr i` is `xᵢ`. -/
abbrev ShearRing : Type u := MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (ULift.{u} (Fin 1)) Ω)

/-- The map `Ω[t][a, x] → A[x]`, `t ↦ P`, `aᵢ ↦ aᵢ`, `xᵢ ↦ xᵢ`. -/
def fromShear : ShearRing Ω n →+* AffineRing Ω n :=
  eval₂Hom (aeval (R := Ω) fun _ : ULift.{u} (Fin 1) => universalPoly Ω n).toRingHom
    (Sum.elim (fun i => C (X i.castSucc)) X)

/-- The element `t - (Q(x) + a₁x₁ + ⋯ + aₙxₙ)` of `Ω[t][a, x]`: the value of the parameter `c`
on the graph of the universal equation. -/
def shearC : ShearRing Ω n :=
  C (X default) - (pathForm (fun i => X (Sum.inr i)) + ∑ i, X (Sum.inl i) * X (Sum.inr i))

/-- The map `A[x] → Ω[t][a, x]`, `aᵢ ↦ aᵢ`, `c ↦ t - (Q(x) + a·x)`, `xᵢ ↦ xᵢ`. -/
def toShear : AffineRing Ω n →+* ShearRing Ω n :=
  eval₂Hom (aeval (R := Ω)
      (Fin.snoc (fun i => X (Sum.inl i)) (shearC Ω n) : Fin (n + 1) → ShearRing Ω n)).toRingHom
    (fun i => X (Sum.inr i))

/-- The map `Ω[t][a, x] → A[x]` sends `t` to the universal polynomial. -/
theorem fromShear_C (r : MvPolynomial (ULift.{u} (Fin 1)) Ω) :
    fromShear Ω n (C r) = aeval (R := Ω) (fun _ : ULift.{u} (Fin 1) => universalPoly Ω n) r :=
  eval₂Hom_C _ _ _

/-- The map `Ω[t][a, x] → A[x]` sends `aᵢ` to `aᵢ`. -/
theorem fromShear_X_inl (i : Fin n) : fromShear Ω n (X (Sum.inl i)) = C (X i.castSucc) :=
  eval₂Hom_X' _ _ _

/-- The map `Ω[t][a, x] → A[x]` sends `xᵢ` to `xᵢ`. -/
theorem fromShear_X_inr (i : Fin n) : fromShear Ω n (X (Sum.inr i)) = X i :=
  eval₂Hom_X' _ _ _

/-- The map `A[x] → Ω[t][a, x]` on the coefficients. -/
theorem toShear_C (p : ParamRing Ω n) : toShear Ω n (C p) = aeval (R := Ω)
    (Fin.snoc (fun i => X (Sum.inl i)) (shearC Ω n) : Fin (n + 1) → ShearRing Ω n) p :=
  eval₂Hom_C _ _ _

/-- The map `A[x] → Ω[t][a, x]` sends `xᵢ` to `xᵢ`. -/
theorem toShear_X (i : Fin n) : toShear Ω n (X i) = X (Sum.inr i) :=
  eval₂Hom_X' _ _ _

/-- The map `A[x] → Ω[t][a, x]` sends `aᵢ` to `aᵢ`. -/
theorem toShear_C_X_castSucc (i : Fin n) :
    toShear Ω n (C (X i.castSucc)) = X (Sum.inl i) := by
  rw [toShear_C, aeval_X, Fin.snoc_castSucc]

/-- The map `A[x] → Ω[t][a, x]` sends `c` to `t - (Q(x) + a·x)`. -/
theorem toShear_C_X_last : toShear Ω n (C (X (Fin.last n))) = shearC Ω n := by
  rw [toShear_C, aeval_X, Fin.snoc_last]

/-- The map `A[x] → Ω[t][a, x]` sends the universal polynomial to `t`. -/
theorem toShear_universalPoly : toShear Ω n (universalPoly Ω n) = C (X default) := by
  rw [universalPoly, sectionPoly, map_sectionFn]
  simp only [toShear_C_X_castSucc, toShear_C_X_last, toShear_X, sectionFn, shearC]
  ring

/-- The map `Ω[t][a, x] → A[x]` sends `t - (Q(x) + a·x)` to `c`. -/
theorem fromShear_shearC : fromShear Ω n (shearC Ω n) = C (X (Fin.last n)) := by
  rw [shearC, map_sub, map_add, map_pathForm, map_sum, fromShear_C, aeval_X, universalPoly,
    sectionPoly_eq]
  simp only [map_mul, fromShear_X_inl, fromShear_X_inr]
  ring

/-- The map `A[x] → Ω[t][a, x]` is the identity on the constants. -/
theorem toShear_C_C (r : Ω) : toShear Ω n (C (C r)) = C (C r) := by
  rw [toShear_C, aeval_C]
  rfl

/-- The map `Ω[t][a, x] → A[x]` is the identity on the constants. -/
theorem fromShear_C_C (r : Ω) : fromShear Ω n (C (C r)) = C (C r) := by
  rw [fromShear_C, aeval_C]
  rfl

/-- The substitution `c ↦ t - (Q(x) + a·x)` followed by `t ↦ P` is the identity of `A[x]`. -/
theorem fromShear_comp_toShear : (fromShear Ω n).comp (toShear Ω n) = RingHom.id _ := by
  have hC : ((fromShear Ω n).comp (toShear Ω n)).comp C = (C : ParamRing Ω n →+* _) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, toShear_C_C, fromShear_C_C]
    · simp only [RingHom.comp_apply]
      induction j using Fin.lastCases with
      | last => rw [toShear_C_X_last, fromShear_shearC]
      | cast i => rw [toShear_C_X_castSucc, fromShear_X_inl]
  refine MvPolynomial.ringHom_ext (fun p => ?_) (fun i => ?_)
  · exact congrArg (fun f => f p) hC
  · rw [RingHom.comp_apply, toShear_X, fromShear_X_inr, RingHom.id_apply]

/-- The substitution `t ↦ P` followed by `c ↦ t - (Q(x) + a·x)` is the identity of
`Ω[t][a, x]`. -/
theorem toShear_comp_fromShear : (toShear Ω n).comp (fromShear Ω n) = RingHom.id _ := by
  have hC : ((toShear Ω n).comp (fromShear Ω n)).comp C =
      (C : MvPolynomial (ULift.{u} (Fin 1)) Ω →+* _) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun s => ?_)
    · simp only [RingHom.comp_apply, fromShear_C_C, toShear_C_C]
    · rw [RingHom.comp_apply, RingHom.comp_apply, fromShear_C, aeval_X, toShear_universalPoly,
        Subsingleton.elim s default]
  refine MvPolynomial.ringHom_ext (fun p => ?_) (fun j => ?_)
  · exact congrArg (fun f => f p) hC
  · rw [RingHom.comp_apply, RingHom.id_apply]
    cases j with
    | inl i => rw [fromShear_X_inl, toShear_C_X_castSucc]
    | inr i => rw [fromShear_X_inr, toShear_X]

/-- The substitution `t ↦ P`, `aᵢ ↦ aᵢ`, `xᵢ ↦ xᵢ` is a bijection `Ω[t][a, x] → A[x]`. -/
theorem bijective_fromShear : Function.Bijective (fromShear Ω n) :=
  ⟨Function.LeftInverse.injective (g := toShear Ω n)
      fun p => congrArg (fun f => f p) (toShear_comp_fromShear Ω n),
    Function.RightInverse.surjective (g := toShear Ω n)
      fun p => congrArg (fun f => f p) (fromShear_comp_toShear Ω n)⟩

/-- **The ring map `Ω[t] → A[x]`, `t ↦ P`, is smooth**: it is the inclusion of `Ω[t]` in the
polynomial algebra `Ω[t][a, x]` followed by an isomorphism. -/
theorem smooth_aeval_universalPoly :
    (aeval (R := Ω) fun _ : ULift.{u} (Fin 1) => universalPoly Ω n).toRingHom.Smooth := by
  have h1 : (algebraMap (MvPolynomial (ULift.{u} (Fin 1)) Ω) (ShearRing Ω n)).Smooth :=
    RingHom.smooth_algebraMap.2 inferInstance
  have h2 : (fromShear Ω n).Smooth := RingHom.Smooth.of_bijective (bijective_fromShear Ω n)
  have h : (aeval (R := Ω) fun _ : ULift.{u} (Fin 1) => universalPoly Ω n).toRingHom =
      (fromShear Ω n).comp (algebraMap _ (ShearRing Ω n)) :=
    RingHom.ext fun r => (fromShear_C Ω n r).symm
  rw [h]
  exact h1.comp h2

/-- (`τ_smooth`) **The universal equation `τ : 𝒳 ⟶ 𝔸¹_Ω` is smooth.** -/
instance smooth_familyτ : Smooth (familyτ Ω n) := by
  have : Smooth (Spec.map (CommRingCat.ofHom
      (aeval (R := Ω) fun _ : ULift.{u} (Fin 1) => universalPoly Ω n).toRingHom)) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (smooth_aeval_universalPoly Ω n)
  unfold familyτ
  infer_instance

end ZhangWeilII
