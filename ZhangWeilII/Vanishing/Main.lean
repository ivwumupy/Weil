module

public import ZhangWeilII.Vanishing.LisseExtAffine
public import ZhangWeilII.Vanishing.Levels

/-!
# Artin's vanishing theorem and Poincaré duality

In D. Zhang, *On an elementary proof of Weil II*, the long exact sequence (†) "begins at `Hⁿ_c`
thanks to Artin's vanishing theorem and Poincaré duality": for a lisse sheaf `F` on a smooth
affine scheme `X` of dimension `d`, `H^e_c(X; F) = 0` for `e < d`.

This file assembles the proof of this statement (`ZhangWeilII.VanishingBelowDimension`, stated in
`ZhangWeilII.Main.Inputs`) from its steps:

* `ZhangWeilII.irreducibleExtVanishing` (`Vanishing/LisseExtAffine.lean`): for `S` smooth, affine
  and irreducible of dimension `d` over an algebraically closed field, with a compactification
  `j : S → S̄` of dimension `≤ d`, and `F` a locally constant sheaf of finite type of
  `ℤ/ℓ`-modules, `Ext^i_{S̄}(Λ, j_! F) = 0` for `i < d`: by Poincaré duality on `S̄` this group is
  dual to `Ext^{2d-i}_S(F, Λ)`, which vanishes by Artin's theorem as `2d - i > d`;
* `ZhangWeilII.subsingleton_ext_extensionByZero_of_lt` (`Vanishing/ComponentReduction.lean`): the
  same for any smooth affine `S` and any compactification, by decomposing `S` into its connected
  components;
* `ZhangWeilII.zmodVanishingBelowDimension_of_ext` (`Vanishing/ZModBridge.lean`): the cohomology
  with compact support `H^i_c(X_{k̄}; G)` is `Ext^i_{X̄_{k̄}}(Λ, j_! G)`;
* `ZhangWeilII.vanishingBelowDimension_of_zmodVanishingBelowDimension` (`Vanishing/Levels.lean`):
  dévissage from `ℤ/ℓ` to `ℤ/ℓⁿ`, and passage to the limit and to `ℚ_ℓ`-coefficients.

## Main results

* `ZhangWeilII.vanishingBelowDimension`: `H^e_c(X_{k̄}; F) = 0` for `e < d`, for a lisse `ℓ`-adic
  sheaf `F` on a smooth affine scheme `X` of relative dimension `d` over a finite field in which
  `ℓ` is invertible.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology

universe u

namespace ZhangWeilII

/-- For a smooth affine scheme `S` of relative dimension `d` over an algebraically closed field,
a compactification `j : S → S̄`, and a locally constant sheaf `F` of finite type of
`ℤ/ℓ`-modules, `ℓ` invertible: `Ext^i_{S̄}(Λ, j_! F) = 0` for `i < d`. -/
theorem smoothAffineExtVanishing : SmoothAffineExtVanishing.{u} :=
  fun hℓ _ q d _ _ jS F hF i hi =>
    subsingleton_ext_extensionByZero_of_lt irreducibleExtVanishing hℓ q d jS F hF i hi

/-- For a smooth affine scheme `X` of relative dimension `d` over a field `k` and a locally
constant sheaf `G` of finite type of `ℤ/ℓ`-modules, `ℓ` invertible: `H^i_c(X_{k̄}; G) = 0` for
`i < d`. -/
theorem zmodVanishingBelowDimension : ZModVanishingBelowDimension.{u} :=
  zmodVanishingBelowDimension_of_ext smoothAffineExtVanishing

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

/-- **Artin's vanishing theorem and Poincaré duality**, in the form used in the paper: for a
lisse `ℓ`-adic sheaf `F` on a smooth affine scheme `X` of relative dimension `d` over a finite
field `k` in which `ℓ` is invertible, `H^e_c(X_{k̄}; F) = 0` for `e < d`. -/
theorem vanishingBelowDimension : VanishingBelowDimension B ℓ :=
  vanishingBelowDimension_of_zmodVanishingBelowDimension B ℓ zmodVanishingBelowDimension

end ZhangWeilII
