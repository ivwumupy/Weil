module

public import ZhangWeilII.Main.Inputs
public import ZhangWeilII.Vanishing.ZModBridge
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LevelDevissage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LevelTorsionLisse
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportTowerExcision
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportFrobeniusRestrictScalars
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTowerSystem
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicFiniteEtaleDirectImageRealizable
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.SurjectiveClosedImmersionWeights
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.SmallEtaleSitePresentation
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineTopCompactSupportRankOne
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierCoefficientVanishing

/-!
# Vanishing below the dimension: from `ℤ/ℓ`-coefficients to lisse `ℓ`-adic sheaves

D. Zhang, *On an elementary proof of Weil II* uses "Artin's vanishing theorem and Poincaré
duality" in the form `H^e_c(X_{k̄}; 𝒢) = 0` for `e < d`, for a lisse `ℓ`-adic sheaf `𝒢` on a smooth
affine scheme `X` of relative dimension `d` over a finite field `k`
(`ZhangWeilII.VanishingBelowDimension`). This file reduces this statement to the same vanishing
for the locally constant sheaves of finite type of `ℤ/ℓ`-modules
(`ZhangWeilII.ZModVanishingBelowDimension`), in two steps.

* *The finite levels.* A locally constant sheaf `G` of finite type of `ℤ/ℓᵐ`-modules sits in the
  short exact sequence `0 → R(G[ℓ]) → G → G / G[ℓ] → 0`, whose first term is the `ℓ`-torsion
  `G[ℓ]`, a locally constant sheaf of finite type of `ℤ/ℓ`-modules, read as a sheaf of
  `ℤ/ℓᵐ`-modules by restriction of scalars `R`, and whose last term is locally constant of finite
  type and killed by one power of `ℓ` less than `G`. The functor `Hⁱ_c(X_{k̄}, -)` is exact in the
  middle on short exact sequences and commutes with restriction of scalars, so the vanishing for
  `G` follows by induction on the exponent of a power of `ℓ` killing `G`.
* *The limit.* `H^e_c(X_{k̄}; 𝒢)` is the rationalization of the limit of the groups
  `H^e_c(X_{k̄}, 𝒢ₙ)`, and the levels `𝒢ₙ` of a lisse `ℓ`-adic sheaf `𝒢` are locally constant
  sheaves of finite type of `ℤ/ℓⁿ⁺¹`-modules.

The statement with `ℤ/ℓ`-coefficients, `ZhangWeilII.ZModVanishingBelowDimension`, is defined in
`ZhangWeilII/Vanishing/ZModBridge.lean`: `Hⁱ_c(X_{k̄}, G) = 0` for `i < d`, for the locally
constant sheaves `G` of finite type of `ℤ/ℓ`-modules on a smooth affine scheme `X` of relative
dimension `d` over a field.

## Main results

* `ZhangWeilII.isZero_compactSupportSheafCohomology_zmodPow_of_lt`: the vanishing for the locally
  constant sheaves of finite type of `ℤ/ℓᵐ`-modules, `m ≥ 1`, over a finite field, from
  `ZhangWeilII.ZModVanishingBelowDimension`.
* `ZhangWeilII.vanishingBelowDimension_of_zmodVanishingBelowDimension`:
  `ZhangWeilII.VanishingBelowDimension` from `ZhangWeilII.ZModVanishingBelowDimension`.

## Implementation notes

The base field is finite in `ZhangWeilII.isZero_compactSupportSheafCohomology_zmodPow_of_lt`,
whereas it is arbitrary in `ZhangWeilII.ZModVanishingBelowDimension`: the exactness in the middle
of `Hⁱ_c(X_{k̄}, -)` on short exact sequences of sheaves,
`Stacks.EtaleCohomology.exact_compactSupportSheafCohomology_map_of_shortExact`, is proved in the
Stacks Project in Lean through the Frobenius-equivariant triangle of `RΓ_c(X_{k̄}, -)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-! ### `Hⁱ_c(X_{k̄}, -)` on short exact sequences of sheaves -/

section Sheaf

variable (Λ : Type) [Ring Λ] {k : Type u} [Field k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar]

/-- The middle term of a short exact sequence of sheaves on a scheme over a finite field has
vanishing `Hⁱ_c(X_{k̄}, -)` as soon as the two outer terms have. -/
theorem isZero_compactSupportSheafCohomology_X₂_of_shortExact [Finite k]
    {T : ShortComplex (EtaleModules.{u, 0} Λ X)} (hT : T.ShortExact) (i : ℤ)
    (h₁ : IsZero ((compactSupportSheafCohomology Λ f j kbar i).obj T.X₁))
    (h₃ : IsZero ((compactSupportSheafCohomology Λ f j kbar i).obj T.X₃)) :
    IsZero ((compactSupportSheafCohomology Λ f j kbar i).obj T.X₂) := by
  have := ModuleCat.subsingleton_of_isZero h₁
  have := ModuleCat.subsingleton_of_isZero h₃
  have hex := exact_compactSupportSheafCohomology_map_of_shortExact Λ f j kbar hT i
  have hzero : ∀ z : (compactSupportSheafCohomology Λ f j kbar i).obj T.X₂, z = 0 := fun z => by
    obtain ⟨a, ha⟩ := (hex z).1 (Subsingleton.elim _ _)
    rw [← ha, Subsingleton.elim a 0, map_zero]
  have : Subsingleton ((compactSupportSheafCohomology Λ f j kbar i).obj T.X₂) :=
    ⟨fun x y => by rw [hzero x, hzero y]⟩
  exact ModuleCat.isZero_of_subsingleton _

end Sheaf

/-! ### The finite levels -/

section Level

open Stacks.EtaleCohomology.LevelChange

/-- **Vanishing below the dimension with `ℤ/ℓᵐ`-coefficients**, `m ≥ 1`, from the vanishing with
`ℤ/ℓ`-coefficients: for a locally constant sheaf `G` of finite type of `ℤ/ℓᵐ`-modules on a smooth
affine scheme `X` of relative dimension `d` over a finite field `k`, `Hⁱ_c(X_{k̄}, G) = 0` for
`i < d`. This is proved by induction on the exponent of a power of `ℓ` killing `G`, along the short
exact sequence `0 → R(G[ℓ]) → G → G / G[ℓ] → 0`. -/
theorem isZero_compactSupportSheafCohomology_zmodPow_of_lt
    (hV : ZModVanishingBelowDimension.{u}) {k : Type u} [Field k] [Finite k] (kbar : Type u)
    [Field kbar] [Algebra k kbar] [IsAlgClosed kbar] {ℓ : ℕ} [Fact ℓ.Prime] {m : ℕ} [NeZero m]
    {X : Scheme.{u}} [IsAffine X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] [IsSeparated f] (d : ℕ) [SmoothOfRelativeDimension d f]
    (hℓ : IsUnit (ℓ : kbar)) (J : CompactificationOf (Over.mk f))
    (G : EtaleModules.{u, 0} (ZMod (ℓ ^ m)) X)
    (hG : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod (ℓ ^ m)) X.smallEtaleTopology G)
    (i : ℤ) (hi : i < d) :
    IsZero ((compactSupportSheafCohomology (ZMod (ℓ ^ m)) f J kbar i).obj G) := by
  have key : ∀ (n : ℕ) (G : EtaleModules.{u, 0} (ZMod (ℓ ^ m)) X),
      Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod (ℓ ^ m)) X.smallEtaleTopology G →
      (ℓ ^ n) • 𝟙 G = 0 →
      IsZero ((compactSupportSheafCohomology (ZMod (ℓ ^ m)) f J kbar i).obj G) := by
    intro n
    induction n with
    | zero =>
      intro G _ hk
      refine isZero_compactSupportSheafCohomology_obj _ f J kbar i ?_
      rw [IsZero.iff_id_eq_zero]
      simpa using hk
    | succ n ih =>
      intro G hG hk
      have hT : (ShortComplex.mk (torsionCounit X G) (cokernel.π (torsionCounit X G))
          (cokernel.condition _)).ShortExact :=
        { exact := ShortComplex.exact_cokernel (torsionCounit X G) }
      refine isZero_compactSupportSheafCohomology_X₂_of_shortExact _ f J kbar hT i ?_ ?_
      · have := subsingleton_compactSupportSheafCohomology_restrictScalars
          (ZMod.castHom (dvd_pow_self_of_neZero (p := ℓ) (m := m)) (ZMod ℓ)) f J kbar _ i
          (ModuleCat.subsingleton_of_isZero
            (hV kbar f d hℓ J _ (isFiniteTypeLocallyConstant_coextend X G hG) i hi))
        exact ModuleCat.isZero_of_subsingleton _
      · exact ih _ (isFiniteTypeLocallyConstant_cokernel_torsionCounit X G hG)
          (pow_nsmul_id_cokernel_counit X G hk)
  exact key m G hG (etaleModules_pow_nsmul_id G)

end Level

/-! ### Lisse `ℓ`-adic sheaves -/

section LAdic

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

/-- The levels of a lisse `ℓ`-adic sheaf, read on Mathlib's small étale site, are locally constant
sheaves of finite type of `ℤ/ℓⁿ⁺¹`-modules. -/
theorem isFiniteTypeLocallyConstant_etaleLevel_of_isLisse (X : B.Scheme) [IsNoetherian X.1]
    (F : LAdicSheaf.{u, u + 1} B X ℓ) (hF : F.IsLisse) (n : ℕ) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod (ℓ ^ (n + 1))) X.1.smallEtaleTopology
      (LAdicSheaf.etaleLevel B X ℓ F n) :=
  (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_functor_iff B X _ _).2
    (LAdicSheaf.isFiniteTypeLocallyConstant_level_of_isLisse F hF n)

/-- **Artin's vanishing theorem and Poincaré duality for lisse `ℓ`-adic sheaves**
(`ZhangWeilII.VanishingBelowDimension`), from the vanishing with `ℤ/ℓ`-coefficients
(`ZhangWeilII.ZModVanishingBelowDimension`): for a lisse `ℓ`-adic sheaf `F` on a smooth affine
scheme `X` of relative dimension `d` over a finite field and `e < d`, every level
`H^e_c(X_{k̄}, Fₙ)` vanishes, hence so do their limit `H^e_c(X_{k̄}, F)` and its rationalization. -/
theorem vanishingBelowDimension_of_zmodVanishingBelowDimension
    (hV : ZModVanishingBelowDimension.{u}) : VanishingBelowDimension B ℓ := by
  intro X _ k _ _ f _ _ _ j kbar _ _ _ _ d _ hℓ F hF e he
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have hℓ' : IsUnit (ℓ : kbar) := by
    refine IsUnit.mk0 _ fun h => hℓ ?_
    rw [← map_natCast (algebraMap k kbar)] at h
    exact (map_eq_zero_iff _ (algebraMap k kbar).injective).1 h
  have hlevel (n : ℕ) : IsZero
      ((LAdicSheaf.geometricCompactlySupportedCohomologySystem B X ℓ f j kbar F e).obj (op n)) := by
    have h := isZero_compactSupportSheafCohomology_zmodPow_of_lt hV (m := n + 1) kbar f d hℓ' j
      (LAdicSheaf.etaleLevel B X ℓ F n)
      (isFiniteTypeLocallyConstant_etaleLevel_of_isLisse B ℓ X F hF n) e he
    exact ((ModuleCat.restrictScalars.{u + 1} (PadicInt.toZModPow (n + 1))).map_isZero h).of_iso
      ((compactSupportFrobeniusFunctor.{u, 0} ℤ_[ℓ] f j kbar ⋙
        DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} ℤ_[ℓ]) e).mapIso
        (LAdicSheaf.padicCoefficientComplexLevelIso B X ℓ F n) ≪≫
      (compactSupportFrobeniusCohomologyGroupRestrictScalarsIso (PadicInt.toZModPow (n + 1)) f j
        kbar (LAdicSheaf.levelComplex B X ℓ F n) e).symm)
  have hlim : IsZero (LAdicSheaf.geometricCompactlySupportedCohomology B X ℓ f j kbar F e) :=
    (IsZero.iff_id_eq_zero _).2 (limit.hom_ext fun n => (hlevel n.unop).eq_of_tgt _ _)
  exact ModuleCat.subsingleton_of_isZero (Functor.map_isZero _ hlim)

end LAdic

end ZhangWeilII
