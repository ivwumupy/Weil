module

public import ZhangWeilII.WeakLefschetz.QuadricAssembly
public import ZhangWeilII.WeakLefschetz.DenseOpen
public import ZhangWeilII.WeakLefschetz.SmoothEquationBaseChange
public import ZhangWeilII.Geometry.AffineSpace
public import ZhangWeilII.Geometry.Hyperplane

/-!
# The geometric core of the weak Lefschetz theorem

Deligne's weak Lefschetz theorem (Theorem 2.4 of D. Zhang, *On an elementary proof of Weil II*) is
proved in this project in the situation of Construction 2.5, on the universal family of
hyperplane sections `{P_{a,c} = 0}` of `𝔸ⁿ_Ω`, `P_{a,c} = Q(x) + a·x + c`, parametrized by
`S = Spec Ω[a₁,…,aₙ,c]` (`ZhangWeilII.UniversalFamily`). This file specializes the family to a
single hyperplane: for `𝒢` locally constant of finite type of `ℤ/N`-modules on `𝔸ⁿ_Ω` there is
`D ≠ 0` such that `H^e_c(𝔸ⁿ_Ω; R j_* j⁻¹ 𝒢) = 0` for `e > n`, whenever `D(a, c) ≠ 0` and
`{P_{a,c} = 0}` is smooth, `j` being the inclusion of `{P_{a,c} ≠ 0}`.

The proof has three steps, for `ℳ = R J_* J⁻¹ pr_x⁻¹ 𝒢` on `𝒳 = 𝔸ⁿ × S` and `𝒦 = R p_! ℳ` on `S`.

1. The cohomology sheaves `H^e(𝒦)`, `e > n`, have zero fibre at the `Ω`-points `(a, c)` of `S`
   with `D(a, c) ≠ 0`, for a suitable `D ≠ 0`
   (`ZhangWeilII.UniversalFamily.exists_ne_zero_forall_isZero_inverseImage_homology_𝒦`).
2. Proper base change for `R p_!` along the point `s = (a, c)`
   (`Stacks.EtaleCohomology.isIso_derivedLowerShriekBaseChange_app`, Stacks Tag 0F7L):
   `s⁻¹ 𝒦 ≅ R f_!(ℳ|_{fibre})`, `f : 𝔸ⁿ_Ω ⟶ Spec Ω`, and `s⁻¹` commutes with `H^e`. The
   compactification of `f` obtained from the family is exchanged for the given one by the
   independence of `R f_!` of the compactification (Stacks Tag 0F7I).
3. The restriction of `ℳ` to the fibre is `R j_* j⁻¹ 𝒢`
   (`ZhangWeilII.UniversalFamily.nonempty_inverseImage_purityComplex_iso`): base change for
   `R J_* J⁻¹` along the fibre inclusion, which holds because `𝒰 = {τ ≠ 0}` for the smooth
   equation `τ`, and `τ` restricts on the fibre to `P_{a,c}`, smooth near its zero locus
   (`ZhangWeilII.isIso_etaleModuleDerivedBaseChange_app_single_restriction_of_smooth_equation`).

## Main results

* `ZhangWeilII.UniversalFamily.nonempty_inverseImage_purityComplex_iso`: step 3.
* `ZhangWeilII.UniversalFamily.isZero_homology_derivedLowerShriek_purityComplex`: steps 2 and 3,
  for one hyperplane.
* `ZhangWeilII.exists_ne_zero_forall_isZero_homology_derivedLowerShriek_purityComplex`: the
  geometric core.

## Implementation notes

The statements are made in the standard model `HasDerivedCategory.standard`, in which
`Stacks.EtaleCohomology.derivedLowerShriek` is defined.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

namespace ZhangWeilII

/-! ### The fibre of the universal family over a hyperplane -/

/-- The preimage of the punctured line under `P : 𝔸ⁿ_k ⟶ 𝔸¹_k` is the principal open `D(P)`. -/
theorem polynomialMap_preimage_punctured (k : Type u) [Field k] {n : ℕ}
    (P : MvPolynomial (Fin n) k) :
    polynomialMap k P ⁻¹ᵁ Purity.punctured k =
      (Spec (.of (MvPolynomial (Fin n) k))).basicOpen
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).inv P) := by
  rw [Purity.punctured, Scheme.preimage_basicOpen_top]
  congr 1
  rw [polynomialMap, Scheme.Hom.comp_appTop, Purity.coordinate, CommRingCat.comp_apply,
    AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  congr 1
  exact MvPolynomial.aeval_X _ _

/-- The zero locus of `P` is contained in the open set `⋃ⱼ D(∂ⱼP)` when `{P = 0}` is smooth in
the sense of the Jacobian criterion. -/
theorem compl_basicOpen_subset_jacobianOpen (k : Type u) [Field k] {n : ℕ}
    {P : MvPolynomial (Fin n) k} (hP : IsSmoothHypersurface P) :
    (((Spec (.of (MvPolynomial (Fin n) k))).basicOpen
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).inv P) : Set _))ᶜ ⊆
      (jacobianOpen k P : Set (Spec (.of (MvPolynomial (Fin n) k)))) := by
  intro x hx
  rw [basicOpen_eq_of_affine] at hx
  have h0 : P ∈ x.asIdeal := by
    by_contra h
    exact hx h
  by_contra hy
  have hd (j : Fin n) : MvPolynomial.pderiv j P ∈ x.asIdeal := by
    by_contra hj
    exact hy (TopologicalSpace.Opens.mem_iSup.2 ⟨j, hj⟩)
  refine x.isPrime.ne_top (top_le_iff.1 ?_)
  rw [← hP]
  refine Ideal.span_le.2 ?_
  rintro _ (rfl | ⟨j, rfl⟩)
  · exact h0
  · exact hd j

section Fibre

variable {Ω : Type u} [Field Ω] {n : ℕ} (𝔉 : UniversalFamily Ω n) (a : Fin n → Ω) (c : Ω)

/-- The preimage of `𝒰 = {τ ≠ 0}` under the fibre inclusion `𝔸ⁿ_Ω ⟶ 𝒳` over `(a, c)` is
`{P_{a,c} ≠ 0}`. -/
theorem UniversalFamily.fib_preimage_opensRange_J :
    𝔉.fib a c ⁻¹ᵁ 𝔉.J.opensRange =
      (Spec (.of (MvPolynomial (Fin n) Ω))).basicOpen
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) Ω))).inv (sectionPoly a c)) := by
  rw [← polynomialMap_preimage_punctured, ← 𝔉.fib_τ a c]
  ext x
  exact 𝔉.range_J ((𝔉.fib a c).base x)

/-- An open immersion `j` with image `{P_{a,c} ≠ 0}` is the base change of `J : 𝒰 ⟶ 𝒳` along
the fibre inclusion over `(a, c)`. -/
theorem UniversalFamily.exists_isPullback_fib {U₀ : Scheme.{u}}
    (j : U₀ ⟶ Spec (.of (MvPolynomial (Fin n) Ω))) [IsOpenImmersion j]
    (hj : Set.range j.base = ((Spec (.of (MvPolynomial (Fin n) Ω))).basicOpen
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) Ω))).inv (sectionPoly a c)) : Set _)) :
    ∃ u₀ : U₀ ⟶ 𝔉.U, IsPullback u₀ j 𝔉.J (𝔉.fib a c) := by
  have h : 𝔉.fib a c ⁻¹ᵁ 𝔉.J.opensRange = j.opensRange := by
    rw [𝔉.fib_preimage_opensRange_J]
    exact TopologicalSpace.Opens.ext hj.symm
  have hsub : Set.range (j ≫ 𝔉.fib a c).base ⊆ Set.range 𝔉.J.base := by
    rintro _ ⟨y, rfl⟩
    have hy : j.base y ∈ 𝔉.fib a c ⁻¹ᵁ 𝔉.J.opensRange := by rw [h]; exact ⟨y, rfl⟩
    exact hy
  exact ⟨IsOpenImmersion.lift 𝔉.J (j ≫ 𝔉.fib a c) hsub,
    IsOpenImmersion.isPullback _ _ _ _ (IsOpenImmersion.lift_fac _ _ _).symm h⟩

end Fibre

/-! ### Sheaves on the fibre -/

section Sheaves

-- `AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives` has a free universe; with it in scope
-- the instance problems `EnoughInjectives (EtaleModules Λ X)` get stuck on a universe constraint.
attribute [-instance] AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives

attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

/-- The inverse image along a section `s` of `r` undoes the inverse image along `r`:
`s⁻¹ r⁻¹ F ≅ F` when `s ≫ r = 𝟙`. -/
def etaleModuleInverseImageSectionIso (Λ : Type) [Ring Λ] {X Y : Scheme.{u}} (s : X ⟶ Y)
    (r : Y ⟶ X) (h : s ≫ r = 𝟙 X) (F : EtaleModules.{u, 0} Λ X) :
    (etaleModuleInverseImage.{u, 0} Λ s).obj ((etaleModuleInverseImage.{u, 0} Λ r).obj F) ≅ F :=
  ((etaleModuleInverseImageCompIso.{u, 0} Λ s r).symm ≪≫
    eqToIso (congrArg (etaleModuleInverseImage.{u, 0} Λ) h) ≪≫
      etaleModuleInverseImageIdIso.{u, 0} Λ X).app F

/-- `R j_*(j⁻¹ H)` has torsion cohomology sheaves, for a sheaf `H` of `ℤ/N`-modules: it is killed
by `N`. -/
theorem isTorsionPlus_purityComplex_zmod (N : ℕ) [NeZero N] {U U₀ : Scheme.{u}} (j : U₀ ⟶ U)
    [IsOpenImmersion j] (H : EtaleModules.{u, 0} (ZMod N) U) :
    isTorsionPlus.{u, 0} (ZMod N) U ((purityComplex (ZMod N) j).obj H) := by
  refine isTorsionPlus_of_nsmul_id_eq_zero _ N (NeZero.pos N) ?_
  have hF : N • 𝟙 ((etaleModuleRestriction.{u, 0} (ZMod N) j).obj H) = 0 := by
    rw [nsmul_id_sheaf_zmod_eq _ (a := N) (b := 0) (by simp), zero_smul]
  change N • 𝟙 ((etaleModuleDerivedDirectImage.{u, 0} (ZMod N) j).obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj
      ((etaleModuleRestriction.{u, 0} (ZMod N) j).obj H))) = 0
  rw [← CategoryTheory.Functor.map_id (etaleModuleDerivedDirectImage.{u, 0} (ZMod N) j),
    ← CategoryTheory.Functor.map_id (DerivedCategory.Plus.singleFunctor _ 0),
    ← Functor.map_nsmul, ← Functor.map_nsmul, hF, Functor.map_zero, Functor.map_zero]

variable {Ω : Type u} [Field Ω] {n : ℕ} (𝔉 : UniversalFamily Ω n) (a : Fin n → Ω) (c : Ω)

/-- **Base change of `R J_* J⁻¹` to the fibre** (PLAN §5, with the base change statement (A)):
for `{P_{a,c} = 0}` smooth and `𝒢` locally constant of finite type, the restriction of
`ℳ = R J_* J⁻¹ pr_x⁻¹ 𝒢` to the fibre of `𝒳` over `(a, c)` is `R j_* j⁻¹ 𝒢`, `j` the inclusion
of `{P_{a,c} ≠ 0}`. -/
theorem UniversalFamily.nonempty_inverseImage_purityComplex_iso (N : ℕ) [NeZero N]
    (hN : IsUnit (N : Ω))
    (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω))))
    (h𝒢 : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod N)
      (Spec (.of (MvPolynomial (Fin n) Ω))).smallEtaleTopology 𝒢)
    (hP : IsSmoothHypersurface (sectionPoly a c)) {U₀ : Scheme.{u}}
    (j : U₀ ⟶ Spec (.of (MvPolynomial (Fin n) Ω))) [IsOpenImmersion j]
    (hj : Set.range j.base = ((Spec (.of (MvPolynomial (Fin n) Ω))).basicOpen
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) Ω))).inv (sectionPoly a c)) : Set _)) :
    Nonempty ((etaleModuleDerivedInverseImagePlus.{u, 0} (ZMod N) (𝔉.fib a c)).obj
        ((purityComplex (ZMod N) 𝔉.J).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod N) 𝔉.prx).obj 𝒢)) ≅
      (purityComplex (ZMod N) j).obj 𝒢) := by
  obtain ⟨u₀, sq⟩ := 𝔉.exists_isPullback_fib a c j hj
  have : Smooth 𝔉.τ := 𝔉.τ_smooth
  have : IsNoetherianRing 𝔉.RX := Algebra.FiniteType.isNoetherianRing Ω 𝔉.RX
  have : IsLocallyNoetherian (Spec (.of 𝔉.RX)) := inferInstance
  have : QuasiCompact 𝔉.J := inferInstance
  have : QuasiCompact j := inferInstance
  have hΦ' : Smooth ((jacobianOpen Ω (sectionPoly a c)).ι ≫ 𝔉.fib a c ≫ 𝔉.τ) := by
    rw [𝔉.fib_τ]
    exact smooth_jacobianOpen_ι_comp_polynomialMap Ω _
  have hV' : (Set.range j.base)ᶜ ⊆ (jacobianOpen Ω (sectionPoly a c) : Set _) := by
    rw [hj]
    exact compl_basicOpen_subset_jacobianOpen Ω hP
  have hH := lccModules_etaleModuleInverseImage N 𝔉.prx 𝒢 h𝒢
  have hβ := isIso_etaleModuleDerivedBaseChange_app_single_restriction_of_smooth_equation Ω N hN
    𝔉.τ 𝔉.J 𝔉.range_J (𝔉.fib a c) j u₀ sq _ hV' hΦ' _ hH
  exact ⟨asIso ((etaleModuleDerivedBaseChange.{u, 0} (ZMod N) 𝔉.J j (𝔉.fib a c) u₀
        sq.w.symm).app _) ≪≫
    (etaleModuleDerivedDirectImage.{u, 0} (ZMod N) j).mapIso
      ((etaleModuleInverseImage.{u, 0} (ZMod N) u₀).mapDerivedCategoryPlusObjSingleIso _ ≪≫
        (DerivedCategory.Plus.singleFunctor _ 0).mapIso
          (etaleModuleInverseImageRestrictionSquareIso (ZMod N) 𝔉.J j (𝔉.fib a c) u₀
            sq.w.symm _)) ≪≫
    (purityComplex (ZMod N) j).mapIso
      (etaleModuleInverseImageSectionIso (ZMod N) (𝔉.fib a c) 𝔉.prx (𝔉.fib_prx a c) 𝒢)⟩

/-- **Specialization to a hyperplane** (PLAN §5): if the fibre of `H^e(𝒦)` at the `Ω`-point
`(a, c)` of `S` vanishes and `{P_{a,c} = 0}` is smooth, then `H^e(R f_!(R j_* j⁻¹ 𝒢)) = 0` on
`𝔸ⁿ_Ω`, for every compactification: proper base change for `R p_!` along the point `(a, c)`,
the base change of `R J_* J⁻¹` to the fibre, and the independence of the compactification. -/
theorem UniversalFamily.isZero_homology_derivedLowerShriek_purityComplex (N : ℕ) [NeZero N]
    (hN : IsUnit (N : Ω))
    (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω))))
    (h𝒢 : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod N)
      (Spec (.of (MvPolynomial (Fin n) Ω))).smallEtaleTopology 𝒢)
    (hP : IsSmoothHypersurface (sectionPoly a c))
    (jc : CompactificationOf (Over.mk (affineSpaceMap Ω n))) {U₀ : Scheme.{u}}
    (j : U₀ ⟶ Spec (.of (MvPolynomial (Fin n) Ω))) [IsOpenImmersion j]
    (hj : Set.range j.base = ((Spec (.of (MvPolynomial (Fin n) Ω))).basicOpen
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) Ω))).inv (sectionPoly a c)) : Set _))
    (e : ℤ)
    (h : IsZero ((etaleModuleInverseImage.{u, 0} (ZMod N) (Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval (Fin.snoc a c : Fin (n + 1) → Ω))))).obj
      ((DerivedCategory.Plus.homologyFunctor _ e).obj (𝔉.𝒦 N 𝒢)))) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ e).obj
      ((derivedLowerShriek.{u, 0} (affineSpaceMap Ω n) jc (ZMod N)).obj
        ((purityComplex (ZMod N) j).obj 𝒢))) := by
  have sq := 𝔉.fib_sq a c
  have hℳ := isTorsionPlus_purityComplex_zmod N 𝔉.J
    ((etaleModuleInverseImage.{u, 0} (ZMod N) 𝔉.prx).obj 𝒢)
  have hbc := isIso_derivedLowerShriekBaseChange_app (ZMod N) sq 𝔉.jc _ hℳ
  obtain ⟨e₁⟩ := nonempty_homology_etaleModuleDerivedInverseImagePlus_iso (ZMod N)
    (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (Fin.snoc a c : Fin (n + 1) → Ω))))
    (𝔉.𝒦 N 𝒢) e
  obtain ⟨e₂⟩ := 𝔉.nonempty_inverseImage_purityComplex_iso a c N hN 𝒢 h𝒢 hP j hj
  have e₃ := (derivedLowerShriekCompactificationIso (affineSpaceMap Ω n) (𝔉.jc.baseChange sq) jc
    (ZMod N)).app ⟨_, isTorsionPlus_purityComplex_zmod N j 𝒢⟩
  exact h.of_iso ((DerivedCategory.Plus.homologyFunctor _ e).mapIso (e₃.symm ≪≫
    (derivedLowerShriek.{u, 0} (affineSpaceMap Ω n) (𝔉.jc.baseChange sq) (ZMod N)).mapIso
      e₂.symm ≪≫
    (asIso ((derivedLowerShriekBaseChange.{u, 0} (ZMod N) sq 𝔉.jc).app _)).symm) ≪≫ e₁)

end Sheaves

/-- **Geometric core** (PLAN §5): for a locally constant sheaf `𝒢` of finite type of
`ℤ/N`-modules (any `N` invertible in `Ω`; the proof never uses that `N` is prime) on `𝔸ⁿ_Ω`,
`Ω` algebraically closed (countable, so that the schemes lie in every big étale site) with `N`
invertible, there is `D ≠ 0` such that for all `(a, c)` with `D(a, c) ≠ 0` and `{P_{a,c} = 0}`
smooth, `H^e(R f_!(R j_* j⁻¹ 𝒢)) = 0` for `e > n`, `j` the inclusion of the complement of
`{P_{a,c} = 0}`, for every compactification of `𝔸ⁿ_Ω`. -/
theorem exists_ne_zero_forall_isZero_homology_derivedLowerShriek_purityComplex
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Countable Ω] (N : ℕ) [NeZero N]
    (hN : IsUnit (N : Ω)) (n : ℕ)
    (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω))))
    (h𝒢 : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod N)
      (Spec (.of (MvPolynomial (Fin n) Ω))).smallEtaleTopology 𝒢) :
    ∃ D : MvPolynomial (Fin (n + 1)) Ω, D ≠ 0 ∧ ∀ (a : Fin n → Ω) (c : Ω),
      MvPolynomial.eval (Fin.snoc a c : Fin (n + 1) → Ω) D ≠ 0 →
      IsSmoothHypersurface (sectionPoly a c) →
      ∀ (jc : CompactificationOf (Over.mk (affineSpaceMap Ω n))) {U₀ : Scheme.{u}}
        (j : U₀ ⟶ Spec (.of (MvPolynomial (Fin n) Ω))) [IsOpenImmersion j],
        Set.range j.base = ((Spec (.of (MvPolynomial (Fin n) Ω))).basicOpen
          ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) Ω))).inv (sectionPoly a c)) : Set _) →
        ∀ e : ℤ, (n : ℤ) < e →
          IsZero ((DerivedCategory.Plus.homologyFunctor _ e).obj
            ((derivedLowerShriek.{u, 0} (affineSpaceMap Ω n) jc (ZMod N)).obj
              ((purityComplex (ZMod N) j).obj 𝒢))) := by
  obtain ⟨𝔉⟩ := nonempty_universalFamily Ω n
  obtain ⟨D, hD, h⟩ := 𝔉.exists_ne_zero_forall_isZero_inverseImage_homology_𝒦 N hN 𝒢 h𝒢
  exact ⟨D, hD, fun a c hac hP jc U₀ j _ hj e he =>
    𝔉.isZero_homology_derivedLowerShriek_purityComplex a c N hN 𝒢 h𝒢 hP jc j hj e
      (h a c hac e he)⟩

end ZhangWeilII
