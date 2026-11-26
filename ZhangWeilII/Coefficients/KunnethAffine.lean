module

public import ZhangWeilII.Coefficients.KunnethBinary

/-! # Künneth injections for all external powers on affine space -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius TensorProduct

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify

variable {B : BigEtaleSite.{u}} {ℓ : ℕ} [Fact ℓ.Prime]
  {E : Type} [Field E] [Algebra ℚ_[ℓ] E] [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]
  [FiniteDimensional ℚ_[ℓ] E] {k : Type u} [Field k] [Fintype k]
  (F : LisseCoefficientModel B (affineLine B k) ℓ E)
  (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

private theorem connectedAffineSpace (n : ℕ) : ConnectedSpace (affineSpace B k n).1 :=
  inferInstanceAs (ConnectedSpace (PrimeSpectrum (MvPolynomial (Fin n) k)))

private theorem connectedAffineLine : ConnectedSpace (affineLine B k).1 :=
  inferInstanceAs (ConnectedSpace (PrimeSpectrum (Polynomial k)))

/-- The external tensor power on affine space, its pointwise product trace, and the
injection from the tensor power of degree-one compactly supported cohomology. -/
theorem hasKunnethPowers (hℓ : ℓ ≠ p) (j : CompactificationOf (Over.mk (affineLineMap k))) :
    HasKunnethPowers E F kbar p q hcard j := by
  intro n hn jₙ
  have : ConnectedSpace (affineLine B k).1 := connectedAffineLine
  have (t : ℕ) : ConnectedSpace (affineSpace B k t).1 := connectedAffineSpace t
  have hchar := natCast_ne_zero_of_ne (k := k) ℓ p hℓ
  apply exists_power_of_binary kbar p q hcard F j _ _ n hn jₙ
  · intro j₂
    exact hasBinaryKunneth_of_pullback (X := affineLine B k) (Y := affineLine B k)
      (U := affineSpace B k 2) kbar p q hcard hℓ (affineLineMap k) (affineLineMap k) (affineSpaceMap k 2)
      (affineSpaceProj B k 2 1) (affineSpaceProj B k 2 0)
      j j j₂ 1 2 (by norm_num) (affineSpaceProj_comp B k 2 1)
      (affineSpaceProj_comp B k 2 0) (isPullback_affineSpaceProj_one_zero B k)
      (fun G hG m i hi => isZero_compactSupportSheafCohomology_padicTower_affineLine_of_lt B ℓ kbar j
        hchar G hG m i (by simpa using hi)) F F
  · intro m G jX jU
    exact hasBinaryKunneth_of_pullback (X := affineSpace B k (m + 2)) (Y := affineLine B k)
      (U := affineSpace B k (m + 3)) kbar p q hcard hℓ (affineSpaceMap k (m + 2)) (affineLineMap k) (affineSpaceMap k (m + 3))
      (affineSpaceTail B k (m + 2))
      (affineSpaceProj B k (m + 3) 0)
      jX j jU (m + 2) (m + 3 : ℕ) (by push_cast; ring) (affineSpaceTail_comp B k (m + 2))
      (affineSpaceProj_zero_comp B k (m + 2)) (isPullback_affineSpaceTail_proj_zero B k (m + 2))
      (isZero_compactSupportSheafCohomology_padicTower_affineSpace_of_lt B ℓ
        kbar jX hchar) G F

end ZhangWeilII.Coefficients
