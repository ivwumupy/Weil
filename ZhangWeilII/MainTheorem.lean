module

public import ZhangWeilII.Coefficients.AlgebraicClosureModel
public import ZhangWeilII.Coefficients.KunnethAffine
public import ZhangWeilII.Coefficients.SectionTheorem

/-!
# Zhang's Theorem 1.1 over the algebraic closure of the coefficient field

For each tensor degree `n ≥ 2`, `Coefficients.hasKunnethPowers` gives an external
power with both the product of the stalk traces and the Frobenius-equivariant
injection from the tensor power of degree-one compactly supported cohomology.
`Coefficients.exists_sectionData_of_externalPower` chooses a hypersurface of
Construction 2.5 after a finite extension of the ground field. The trace estimate
and weak Lefschetz give the weight bound `n * (w + 1) + 3` of Proposition 1.5.
`Coefficients.hasWeightsLE_of_sections` descends this estimate and lets the
tensor degree tend to infinity, giving the bound `w + 1` at the chosen embedding.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII

attribute [local instance] padicIntAlgebraOfRat HasDerivedCategory.standard
  moduleCat_hasLimitsOfSize isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over
  hasWeakSheafify

/-- **Theorem 1.1** of D. Zhang, *On an elementary proof of Weil II*.
Let `F` be a lisse `ℚ̄_ℓ`-sheaf on the affine line over a field of `q = p^e` elements,
with `ℓ ≠ p`. If its stalks have pointwise weight at most `w` for the chosen complex
embedding `ι`, every geometric Frobenius eigenvalue `α` on `H¹_c(𝔸¹_{k̄}, F)` satisfies
`‖ι α‖ ≤ q ^ ((w + 1) / 2)`.

The stalk and cohomology endomorphisms are obtained from the same finite coefficient
model by scalar extension to `ℚ̄_ℓ`. -/
theorem weil_II_affineLine_qbar (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
    {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar] (p e : ℕ) [Fact p.Prime] [CharP k p]
    (hcard : Fintype.card k = p ^ e) (hℓ : ℓ ≠ p)
    (F : LisseQbarSheaf B (affineLine B k) ℓ) (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ)
    (w : ℝ) (hw : F.HasPointwiseWeightLE ι w)
    (j : CompactificationOf (Over.mk (affineLineMap k))) :
    ∀ α : AlgebraicClosure ℚ_[ℓ], Module.End.HasEigenvalue
        (F.frobHc (affineLineMap k) j kbar p e hcard 1) α →
      ‖ι α‖ ≤ (Fintype.card k : ℝ) ^ ((w + 1) / 2) := by
  let M : Coefficients.LisseCoefficientModel B (affineLine B k) ℓ F.E :=
    { O := integralClosure ℤ_[ℓ] F.E, sheaf := F.lattice, isLisse := F.isLisse }
  exact Coefficients.weil_II_of_kunnethPowers F.E M kbar p e hcard j hℓ
    (AlgebraicClosure ℚ_[ℓ]) ι w hw
    (Coefficients.hasKunnethPowers (E := F.E) M kbar p e hcard hℓ j)

end ZhangWeilII
