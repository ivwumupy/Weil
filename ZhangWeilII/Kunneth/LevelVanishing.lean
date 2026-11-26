module

public import ZhangWeilII.Vanishing.Main
public import ZhangWeilII.Geometry.Smooth
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTowerWeights

/-!
# Vanishing below the dimension at every finite level

D. Zhang, *On an elementary proof of Weil II* uses the Künneth formula in the form of a
Frobenius-equivariant injection `H¹_c(𝔸¹; ℰ)^{⊗n} → Hⁿ_c(𝔸ⁿ; ℰ^{⊠n})`. Its proof, by induction on
`n` over a two-factor step, uses for the factor `X = 𝔸ⁿ` (and `X = 𝔸¹`), of dimension `d`, the
vanishing `Hⁱ_c(X_{k̄}, Gₘ) = 0` for `i < d` at *every finite level* `Gₘ` of the lisse `ℓ`-adic
sheaf `G` (hypothesis `(V_d)`), and not only for the rational group `Hⁱ_c(X_{k̄}; G)`.

Artin's vanishing theorem and Poincaré duality (`ZhangWeilII.vanishingBelowDimension`) are proved
in `ZhangWeilII/Vanishing/` level by level; this file records the statement at the finite levels,
for the inverse system `n ↦ H^e_c(X_{k̄}, Fₙ)` defining `H^e_c(X_{k̄}; F)` and for the tower of
levels of `F` on the small étale site of `X`.

## Main results

* `ZhangWeilII.isZero_geometricCompactlySupportedCohomologySystem_obj_of_lt`: every term of the
  inverse system `n ↦ H^e_c(X_{k̄}, Fₙ)` vanishes for `e < d`, for a lisse `ℓ`-adic sheaf `F` on a
  smooth affine scheme `X` of relative dimension `d` over a finite field in which `ℓ` is
  invertible.
* `ZhangWeilII.isZero_compactSupportSheafCohomology_padicTower_of_lt`: the same for the functor
  `Hⁱ_c(X_{k̄}, -)` applied to the tower of levels `LAdicSheaf.padicTower` of `F`: this is `(V_d)`.
* `ZhangWeilII.isZero_compactSupportSheafCohomology_padicTower_affineSpace_of_lt`,
  `ZhangWeilII.isZero_compactSupportSheafCohomology_padicTower_affineLine_of_lt`: `(V_n)` for the
  affine space `𝔸ⁿ_k` and `(V_1)` for the affine line `𝔸¹_k`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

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

/-- **Vanishing below the dimension at every finite level**: for a lisse `ℓ`-adic sheaf `F` on a
smooth affine scheme `X` of relative dimension `d` over a finite field `k` in which `ℓ` is
invertible, every level `H^e_c(X_{k̄}, Fₙ)` of the inverse system computing `H^e_c(X_{k̄}; F)`
vanishes for `e < d`. -/
theorem isZero_geometricCompactlySupportedCohomologySystem_obj_of_lt
    (X : B.Scheme) [IsNoetherian X.1] {k : Type u} [Field k] [Fintype k]
    (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar] [IsAffine X.1] (d : ℕ) [SmoothOfRelativeDimension d f]
    (hℓ : (ℓ : k) ≠ 0) (F : LAdicSheaf.{u, u + 1} B X ℓ) (hF : F.IsLisse)
    (e : ℤ) (he : e < d) (n : ℕ) :
    IsZero
      ((LAdicSheaf.geometricCompactlySupportedCohomologySystem B X ℓ f j kbar F e).obj (op n)) := by
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have hℓ' : IsUnit (ℓ : kbar) := by
    refine IsUnit.mk0 _ fun h => hℓ ?_
    rw [← map_natCast (algebraMap k kbar)] at h
    exact (map_eq_zero_iff _ (algebraMap k kbar).injective).1 h
  have h := isZero_compactSupportSheafCohomology_zmodPow_of_lt zmodVanishingBelowDimension
    (m := n + 1) kbar f d hℓ' j (LAdicSheaf.etaleLevel B X ℓ F n)
    (isFiniteTypeLocallyConstant_etaleLevel_of_isLisse B ℓ X F hF n) e he
  exact ((ModuleCat.restrictScalars.{u + 1} (PadicInt.toZModPow (n + 1))).map_isZero h).of_iso
    ((compactSupportFrobeniusFunctor.{u, 0} ℤ_[ℓ] f j kbar ⋙
      DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} ℤ_[ℓ]) e).mapIso
      (LAdicSheaf.padicCoefficientComplexLevelIso B X ℓ F n) ≪≫
    (compactSupportFrobeniusCohomologyGroupRestrictScalarsIso (PadicInt.toZModPow (n + 1)) f j
      kbar (LAdicSheaf.levelComplex B X ℓ F n) e).symm)

/-- **Vanishing below the dimension for the tower of levels**: for a lisse `ℓ`-adic sheaf `F` on a
smooth affine scheme `X` of relative dimension `d` over a finite field `k` in which `ℓ` is
invertible, `Hⁱ_c(X_{k̄}, Fₘ) = 0` for `i < d` and every level `Fₘ` of `F`, read as a sheaf of
`ℤ_ℓ`-modules on the small étale site of `X` (`LAdicSheaf.padicTower`). This is the hypothesis
`(V_d)` of the two-factor step of the Künneth formula. -/
theorem isZero_compactSupportSheafCohomology_padicTower_of_lt
    (X : B.Scheme) [IsNoetherian X.1] {k : Type u} [Field k] [Fintype k]
    (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar] [IsAffine X.1] (d : ℕ) [SmoothOfRelativeDimension d f]
    (hℓ : (ℓ : k) ≠ 0) (F : LAdicSheaf.{u, u + 1} B X ℓ) (hF : F.IsLisse)
    (m : ℕ) (i : ℤ) (hi : i < d) :
    IsZero ((compactSupportSheafCohomology ℤ_[ℓ] f j kbar i).obj
      ((LAdicSheaf.padicTower B X ℓ F).obj (op m))) :=
  (isZero_geometricCompactlySupportedCohomologySystem_obj_of_lt B ℓ X f j kbar d hℓ F hF i hi
    m).of_iso ((LAdicSheaf.padicTowerCohomologyIso B X ℓ f j kbar F i).app (op m))

/-! ### The affine space and the affine line -/

section AffineSpace

variable {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar] [Algebra k kbar]
  [IsAlgClosure k kbar]

/-- The hypothesis `(V_n)` for the affine space `𝔸ⁿ_k` over a finite field `k` in which `ℓ` is
invertible: `Hⁱ_c(𝔸ⁿ_{k̄}, Fₘ) = 0` for `i < n` and every level `Fₘ` of a lisse `ℓ`-adic sheaf `F`
on `𝔸ⁿ_k`. -/
theorem isZero_compactSupportSheafCohomology_padicTower_affineSpace_of_lt {n : ℕ}
    (j : CompactificationOf (Over.mk (affineSpaceMap k n))) (hℓ : (ℓ : k) ≠ 0)
    (F : LAdicSheaf.{u, u + 1} B (affineSpace B k n) ℓ) (hF : F.IsLisse)
    (m : ℕ) (i : ℤ) (hi : i < n) :
    IsZero ((compactSupportSheafCohomology ℤ_[ℓ] (affineSpaceMap k n) j kbar i).obj
      ((LAdicSheaf.padicTower B (affineSpace B k n) ℓ F).obj (op m))) :=
  isZero_compactSupportSheafCohomology_padicTower_of_lt B ℓ (affineSpace B k n)
    (affineSpaceMap k n) j kbar n hℓ F hF m i hi

/-- The hypothesis `(V_1)` for the affine line `𝔸¹_k` over a finite field `k` in which `ℓ` is
invertible: `Hⁱ_c(𝔸¹_{k̄}, Fₘ) = 0` for `i < 1` and every level `Fₘ` of a lisse `ℓ`-adic sheaf `F`
on `𝔸¹_k`. -/
theorem isZero_compactSupportSheafCohomology_padicTower_affineLine_of_lt
    (j : CompactificationOf (Over.mk (affineLineMap k))) (hℓ : (ℓ : k) ≠ 0)
    (F : LAdicSheaf.{u, u + 1} B (affineLine B k) ℓ) (hF : F.IsLisse)
    (m : ℕ) (i : ℤ) (hi : i < 1) :
    IsZero ((compactSupportSheafCohomology ℤ_[ℓ] (affineLineMap k) j kbar i).obj
      ((LAdicSheaf.padicTower B (affineLine B k) ℓ F).obj (op m))) :=
  isZero_compactSupportSheafCohomology_padicTower_of_lt B ℓ (affineLine B k)
    (affineLineMap k) j kbar 1 hℓ F hF m i (by simpa using hi)

end AffineSpace

end ZhangWeilII
