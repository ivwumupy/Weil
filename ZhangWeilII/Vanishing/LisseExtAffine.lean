module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseDualityOfUnit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishingConnected
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.SeparatedCohomologicalDimensionBound
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SeparatedFiniteType
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PoincareDualityFibrationStepProof
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.SeparatedCohomologicalDimensionBoundProof
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.RelativeCurveDualityReduction
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.BoundaryDivisorDualityComponents
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LowerShriekLowDegreeInputProof
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ProperCurveRelativeDualityInputProof
public import ZhangWeilII.Vanishing.ComponentReduction

/-!
# Vanishing below the dimension on a smooth affine irreducible variety

The paper uses that the exact sequence (†) begins at `Hⁿ_c` "thanks to Artin's vanishing theorem
and Poincaré duality": for a lisse sheaf `F` on a smooth affine `X` of dimension `d` over an
algebraically closed field, `H^i_c(X; F) = 0` for `i < d`. This file proves the two halves of
that sentence for sheaves of `Λ = ℤ/ℓ`-modules, on an irreducible `S`.

* *Artin vanishing.* On a connected smooth affine `W` of dimension `d` over a separably closed
  field, `Ext^n(F, G) = 0` for `n > d`, `F` locally constant of finite type and any `G`. For
  `F = Λ` this is `H^n(W, G) = 0`, Artin's theorem; the general case reduces to it on finite
  étale covers of `W`, which are again smooth affine of dimension `d`.
* *Poincaré duality.* For `S` smooth affine irreducible of dimension `d` over an algebraically
  closed field `K` with `ℓ` invertible in `K`, and `j : S → S̄` a compactification with
  `dim S̄ ≤ d`, the pairing
  `Ext^i_{S̄}(Λ, j_! F) × Ext^{2d-i}_{S̄}(j_! F, j_! Λ) → Ext^{2d}_{S̄}(Λ, j_! Λ) ≅ Λ`
  is perfect. The second group is `Ext^{2d-i}_S(F, Λ)`, as `j_!` is exact and fully faithful with
  an exact right adjoint; it vanishes for `i < d` by Artin vanishing, hence
  `H^i_c(S, F) = Ext^i_{S̄}(Λ, j_! F) = 0` for `i < d`.

Poincaré duality with lisse coefficients is `Stacks.EtaleCohomology.lisseDualityOfUnitInput`; it
consumes Poincaré duality at `Λ` in dimensions `≤ d`,
`Stacks.EtaleCohomology.UnitPoincareDualityUpTo ℓ K d`. The library proves the latter by
induction on the dimension from a statement on a dense open
(`Stacks.EtaleCohomology.PoincareDualityCore`), itself reduced to four inputs on elementary
fibrations; each input is a theorem of the library, and `ZhangWeilII.poincareDualityCore`
assembles them (cohomological dimension, relative duality for curves through the duality along
the boundary divisor and the relative duality of a smooth proper curve, the low-degree direct
images with compact support, and duality with lisse coefficients).

## Main results

* `ZhangWeilII.subsingleton_ext_of_isFiniteTypeLocallyConstant_of_isAffine`: Artin vanishing
  with a lisse sheaf in the source.
* `ZhangWeilII.subsingleton_ext_extensionByZero_of_lt_of_irreducible_of_unitPoincareDualityUpTo`:
  `Ext^i_{S̄}(Λ, j_! F) = 0` for `i < d`, from Poincaré duality at `Λ` in dimensions `≤ d`.
* `ZhangWeilII.poincareDualityCore`, `ZhangWeilII.unitPoincareDualityUpTo`: Poincaré duality at
  `Λ` over an algebraically closed field in which `ℓ` is invertible.
* `ZhangWeilII.subsingleton_ext_extensionByZero_of_lt_of_irreducible`:
  `Ext^i_{S̄}(Λ, j_! F) = 0` for `i < d`, unconditionally.
* `ZhangWeilII.irreducibleExtVanishing`: the same, as the proposition
  `ZhangWeilII.IrreducibleExtVanishing` consumed by the reduction to the irreducible case.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor

universe u

namespace ZhangWeilII

attribute [local instance] moduleCat_hasLimitsOfSize

attribute [-instance] AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives

/-- **Artin vanishing with a lisse sheaf in the source.** Let `W` be a connected smooth affine
scheme of relative dimension `d` over a separably closed field, `F` a locally constant sheaf of
finite type of `ℤ/p`-modules on `W_ét` and `G` any sheaf of `ℤ/p`-modules. Then
`Ext^n(F, G) = 0` for `n > d`.

By `Stacks.EtaleCohomology.subsingleton_ext_of_isFiniteTypeLocallyConstant_of_connectedSpace` it
suffices to see `H^n(T, M) = Ext^n(ℤ/p_T, M) = 0` for every finite étale `T → W`; such a `T` is
affine of dimension `≤ d`, so this is Artin's theorem
(`AlgebraicGeometry.isEtaleCohomologyBound_of_isAffine_of_isSepClosed`). -/
theorem subsingleton_ext_of_isFiniteTypeLocallyConstant_of_isAffine
    {K : Type u} [Field K] [IsSepClosed K] {p : ℕ} [Fact p.Prime] {W : Scheme.{u}}
    (q : W ⟶ Spec (.of K)) (d : ℕ) [SmoothOfRelativeDimension d q] [IsAffine W]
    [ConnectedSpace W] (F G : EtaleModules.{u, 0} (ZMod p) W)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod p) W.smallEtaleTopology F)
    (n : ℕ) (hn : d < n) : Subsingleton (Ext F G n) := by
  refine subsingleton_ext_of_isFiniteTypeLocallyConstant_of_connectedSpace n ?_ F hF G
  intro T π _ _ M
  have : IsAffine T := isAffine_of_isAffineHom π
  have hsm : SmoothOfRelativeDimension d (π ≫ q) := by
    have : SmoothOfRelativeDimension (0 + d) (π ≫ q) := inferInstance
    rwa [zero_add] at this
  have hdim : topologicalKrullDim T ≤ d := by
    rcases isEmpty_or_nonempty T with h | h
    · rw [(topologicalKrullDim_eq_bot_iff_isEmpty _).2 h]
      exact bot_le
    · exact (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d (π ≫ q)).le
  have : Smooth (π ≫ q) := SmoothOfRelativeDimension.smooth d (π ≫ q)
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hH : Subsingleton (Sheaf.H.{u + 1} ((etaleModuleUnderlyingAbelian T (ZMod p)).obj M) n) :=
    isEtaleCohomologyBound_of_isAffine_of_isSepClosed K T (π ≫ q) d hdim _
      (torsionSheafProperty_etaleModuleUnderlyingAbelian_zmod p M) n (by exact_mod_cast hn)
  exact (extForgetSheafHAddEquiv (ZMod p) T M n).toEquiv.subsingleton

/-- **Vanishing below the dimension on a smooth affine irreducible variety, from Poincaré
duality at `Λ`.** Let `K` be algebraically closed, `ℓ` a prime invertible in `K`, `Λ = ℤ/ℓ`,
`S` smooth affine irreducible of relative dimension `d` over `K`, `j : S → S̄` a
compactification with `dim S̄ ≤ d` and `F` a locally constant sheaf of finite type of
`Λ`-modules on `S`. If Poincaré duality at `Λ` holds in dimensions `≤ d`
(`Stacks.EtaleCohomology.UnitPoincareDualityUpTo`), then
`H^i_c(S, F) = Ext^i_{S̄}(Λ, j_! F) = 0` for `i < d`.

Duality with lisse coefficients (`Stacks.EtaleCohomology.lisseDualityOfUnitInput`) embeds this
group into the dual of `Ext^{2d-i}_{S̄}(j_! F, j_! Λ) = Ext^{2d-i}_S(F, Λ)`, which vanishes by
`ZhangWeilII.subsingleton_ext_of_isFiniteTypeLocallyConstant_of_isAffine` as `2d - i > d`. -/
theorem subsingleton_ext_extensionByZero_of_lt_of_irreducible_of_unitPoincareDualityUpTo
    {K : Type u} [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
    {S : Scheme.{u}} (q : S ⟶ Spec (.of K)) (d : ℕ) [SmoothOfRelativeDimension d q]
    [IsAffine S] [IrreducibleSpace S] (hUPD : UnitPoincareDualityUpTo ℓ K d)
    (jS : CompactificationOf (Over.mk q)) (hdim : topologicalKrullDim jS.space ≤ d)
    (F : EtaleModules.{u, 0} (ZMod ℓ) S)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) S.smallEtaleTopology F)
    (i : ℕ) (hi : i < d) :
    Subsingleton (Ext (unitSheaf (X := jS.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj F) i) := by
  have : Smooth q := SmoothOfRelativeDimension.smooth d q
  have : IsNoetherian S := by
    have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian q
    exact ⟨⟩
  have hSN : TopologicalSpace.NoetherianSpace S := IsNoetherian.noetherianSpace
  have := IrreducibleSpace.connectedSpace S
  obtain ⟨e⟩ := (topCohomologyPointClass ℓ K hℓ d S q jS).1
  have hPD := lisseDualityOfUnitInput ℓ K hℓ d hUPD S q jS hdim e.toAddMonoidHom e.injective F
    hF
  have hA9 : Subsingleton (Ext F (unitSheaf (X := S) ℓ) (2 * d - i)) :=
    subsingleton_ext_of_isFiniteTypeLocallyConstant_of_isAffine q d F _ hF (2 * d - i) (by omega)
  have hsub : Subsingleton (Ext ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj F)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj (unitSheaf (X := S) ℓ))
      (2 * d - i)) :=
    (Stacks.ExtAdjunction.mapExtAddHom_bijective
      (etaleModuleExtensionByZeroAdj.{u, 0} (ZMod ℓ) jS.immersion) F (unitSheaf (X := S) ℓ)
      (2 * d - i)).surjective.subsingleton
  have h := (hPD i (2 * d - i) (by omega)).1
  exact ⟨fun x y => h (AddMonoidHom.ext fun z => by
    rw [Subsingleton.elim z 0, map_zero, map_zero])⟩

/-- **Poincaré duality on a dense open** (`Stacks.EtaleCohomology.PoincareDualityCore`), for `k`
algebraically closed and `ℓ` invertible in `k`: the assembly of the inputs of the fibration step
proved in the library. -/
theorem poincareDualityCore (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [IsAlgClosed k]
    (hℓ : IsUnit (ℓ : k)) : PoincareDualityCore ℓ k :=
  poincareDualityCore_of_inputs ℓ hℓ (cohomologicalDimensionInput_of_isAlgClosed ℓ k)
    (relativeCurveDualityInput_of_inputs ℓ k (boundaryDivisorDualityInput ℓ k)
      (properCurveRelativeDualityInput ℓ k))
    (lowerShriekLowDegreeInput ℓ k) (lisseDualityOfUnitInput ℓ k)

/-- **Poincaré duality at `Λ = ℤ/ℓ` in every dimension**, for `k` algebraically closed and `ℓ`
invertible in `k` (`Stacks.EtaleCohomology.UnitPoincareDualityUpTo`). -/
theorem unitPoincareDualityUpTo (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [IsAlgClosed k]
    (hℓ : IsUnit (ℓ : k)) (d : ℕ) : UnitPoincareDualityUpTo ℓ k d :=
  unitPoincareDualityUpTo_of_poincareDualityCoreAt ℓ hℓ d fun e _ =>
    (poincareDualityCore_iff ℓ k).1 (poincareDualityCore ℓ k hℓ) e

/-- **Vanishing below the dimension on a smooth affine irreducible variety.** Let `K` be
algebraically closed, `ℓ` a prime invertible in `K`, `Λ = ℤ/ℓ`, `S` smooth affine irreducible of
relative dimension `d` over `K`, `j : S → S̄` a compactification with `dim S̄ ≤ d` and `F` a
locally constant sheaf of finite type of `Λ`-modules on `S`. Then
`H^i_c(S, F) = Ext^i_{S̄}(Λ, j_! F) = 0` for `i < d`. -/
theorem subsingleton_ext_extensionByZero_of_lt_of_irreducible
    {K : Type u} [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
    {S : Scheme.{u}} (q : S ⟶ Spec (.of K)) (d : ℕ) [SmoothOfRelativeDimension d q]
    [IsAffine S] [IrreducibleSpace S] (jS : CompactificationOf (Over.mk q))
    (hdim : topologicalKrullDim jS.space ≤ d) (F : EtaleModules.{u, 0} (ZMod ℓ) S)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) S.smallEtaleTopology F)
    (i : ℕ) (hi : i < d) :
    Subsingleton (Ext (unitSheaf (X := jS.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj F) i) :=
  subsingleton_ext_extensionByZero_of_lt_of_irreducible_of_unitPoincareDualityUpTo hℓ q d
    (unitPoincareDualityUpTo ℓ K hℓ d) jS hdim F hF i hi

/-- **Vanishing below the dimension in the irreducible case**, in the form
`ZhangWeilII.IrreducibleExtVanishing` consumed by the reduction to the irreducible case
(`ZhangWeilII.subsingleton_ext_extensionByZero_of_lt`). -/
theorem irreducibleExtVanishing : IrreducibleExtVanishing.{u} := by
  intro K _ _ ℓ _ hℓ S q d _ _ _ jS hdim F hF i hi
  exact subsingleton_ext_extensionByZero_of_lt_of_irreducible hℓ q d jS hdim F hF i hi

end ZhangWeilII
