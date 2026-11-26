module

public import ZhangWeilII.Geometry.AffineSpace
public import ZhangWeilII.Geometry.Hyperplane
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth

/-!
# Smoothness of the affine space and of a smooth hypersurface

D. Zhang's note *On an elementary proof of Weil II* (Construction 2.5) works with the affine space
`𝔸ⁿ` over a finite field, its base change `𝔸ⁿ_{k'}` to a finite extension, and a smooth
hypersurface `Y = {P = 0} ⊂ 𝔸ⁿ_{k'}`. This file records that these schemes are smooth over the
ground field, with their relative dimensions, in the form used by the ℓ-adic formalism
(`AlgebraicGeometry.SmoothOfRelativeDimension`).

## Main results

* `ZhangWeilII.smoothOfRelativeDimension_affineSpaceMap`: `𝔸ⁿ_k ⟶ Spec k` is smooth of relative
  dimension `n`.
* `ZhangWeilII.smoothOfRelativeDimension_affineLineMap`: `𝔸¹_k ⟶ Spec k` is smooth of relative
  dimension `1`.
* `ZhangWeilII.smoothOfRelativeDimension_affineSpaceExtMap`: `𝔸ⁿ_{k'} ⟶ Spec k'` is smooth of
  relative dimension `n`.
* `ZhangWeilII.locally_isStandardSmoothOfRelativeDimension_hypersurface`,
  `ZhangWeilII.smoothOfRelativeDimension_hypersurfaceMap`: if `P` and its partial derivatives
  generate the unit ideal (`ZhangWeilII.IsSmoothHypersurface`), then `Y = {P = 0} ⟶ Spec k` is
  smooth of relative dimension `n - 1`. (For `n = 0` the hypothesis forces `P` to be a unit, `Y`
  is empty and the statement holds with the truncated subtraction `0 - 1 = 0`.)

The underlying schemes of `affineSpace B k n`, `affineLine B k`, `affineSpaceExt B k k' n` and
`hypersurface B k n P` are affine: instance resolution finds this for the form `(_).1`
(`isAffine_affineSpace`, …), and instances are provided for the form `B.inclusion.obj _`
(`isAffine_inclusion_obj_affineSpace`, …), which instance resolution does not unfold.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.Frobenius

universe u

namespace ZhangWeilII

/-! ### The affine space and the affine line -/

section AffineSpace

variable (k : Type u) [Field k] (k' : Type u) [Field k'] [Algebra k k'] (n : ℕ)

/-- **The affine space `𝔸ⁿ_k` is smooth of relative dimension `n` over `k`.** -/
instance smoothOfRelativeDimension_affineSpaceMap :
    SmoothOfRelativeDimension n (affineSpaceMap k n) :=
  smoothOfRelativeDimension_specMap_C k n

/-- The polynomial ring in one variable is standard smooth of relative dimension one. -/
theorem isStandardSmoothOfRelativeDimension_polynomial (R : Type u) [CommRing R] :
    Algebra.IsStandardSmoothOfRelativeDimension 1 R (Polynomial R) :=
  .of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv R (Fin 1))

/-- **The affine line `𝔸¹_k` is smooth of relative dimension `1` over `k`.** -/
instance smoothOfRelativeDimension_affineLineMap :
    SmoothOfRelativeDimension 1 (affineLineMap k) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  change (algebraMap k (Polynomial k)).IsStandardSmoothOfRelativeDimension 1
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact isStandardSmoothOfRelativeDimension_polynomial k

/-- **The affine space `𝔸ⁿ_{k'} = 𝔸ⁿ_k ×_k k'` is smooth of relative dimension `n` over `k'`**
(base change). -/
instance smoothOfRelativeDimension_affineSpaceExtMap :
    SmoothOfRelativeDimension n (affineSpaceExtMap k k' n) :=
  inferInstance

end AffineSpace

/-! ### Smooth hypersurfaces -/

section Hypersurface

variable {k : Type u} [Field k] {n : ℕ} {P : MvPolynomial (Fin n) k}

/-- **Jacobian criterion with relative dimension.** If `P` and its partial derivatives generate
the unit ideal of `k[x₁, …, xₙ]`, then `k[x₁, …, xₙ]/(P)` is, locally on the principal opens
`D(∂ᵢP)` (which cover its spectrum), standard smooth of relative dimension `n - 1` over `k`:
after inverting `∂ᵢP` it is presented by the `n + 1` variables `x₁, …, xₙ, y` and the two
relations `P`, `y · ∂ᵢP - 1`, with invertible Jacobian `∂ᵢP · ∂ᵢP`. -/
theorem locally_isStandardSmoothOfRelativeDimension_hypersurface (hP : IsSmoothHypersurface P) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (n - 1))
      (algebraMap k (MvPolynomial (Fin n) k ⧸ Ideal.span {P})) := by
  classical
  let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span {P}
  let S := MvPolynomial (Fin n) k ⧸ I
  let d (i : Fin n) : S := Ideal.Quotient.mk I (MvPolynomial.pderiv i P)
  refine ⟨Set.range d, hP.span_range_mk_pderiv, ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  let T := Localization.Away (d i)
  let pres : Algebra.PreSubmersivePresentation k S (Fin n) (Fin 1) :=
    (Algebra.PreSubmersivePresentation.naive (v := fun _ : Fin 1 => P) (fun _ => i)
      (Function.injective_of_subsingleton _)).ofAlgEquiv
      (Ideal.quotientEquivAlgOfEq k (by rw [Set.range_const]))
  have hj : pres.jacobian = d i := by
    dsimp only [pres]
    rw [Algebra.PreSubmersivePresentation.jacobian_ofAlgEquiv,
      Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique,
      Algebra.PreSubmersivePresentation.jacobiMatrix_naive]
    rfl
  let sub : Algebra.SubmersivePresentation k T (Unit ⊕ Fin n) (Unit ⊕ Fin 1) :=
    { (Algebra.PreSubmersivePresentation.localizationAway T (d i)).comp pres with
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.PreSubmersivePresentation.localizationAway_jacobian, hj, Algebra.smul_def]
        exact (IsLocalization.Away.algebraMap_isUnit (d i)).mul
          (IsLocalization.Away.algebraMap_isUnit (d i)) }
  refine sub.isStandardSmoothOfRelativeDimension ?_
  simp only [Algebra.Presentation.dimension, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_fin]
  omega

/-- **A smooth hypersurface `Y = {P = 0} ⊂ 𝔸ⁿ_k` is smooth of relative dimension `n - 1` over
`k`**: here `Y` is smooth in the sense of the Jacobian criterion, i.e. `P` and its partial
derivatives generate the unit ideal. (For `n = 0` the scheme `Y` is empty.) -/
theorem smoothOfRelativeDimension_hypersurfaceMap (hP : IsSmoothHypersurface P) :
    SmoothOfRelativeDimension (n - 1) (hypersurfaceMap k n P) :=
  (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (n - 1))).2
    (locally_isStandardSmoothOfRelativeDimension_hypersurface hP)

end Hypersurface

/-! ### The schemes are affine -/

section Affine

variable (B : BigEtaleSite.{u}) (k : Type u) [Field k] [Countable k] (k' : Type u) [Field k']
  [Algebra k k'] [Module.Finite k k'] (n : ℕ)

/-- The affine space `𝔸ⁿ_k` is an affine scheme (found by instance resolution). -/
theorem isAffine_affineSpace : IsAffine (affineSpace B k n).1 := inferInstance

/-- The affine line `𝔸¹_k` is an affine scheme (found by instance resolution). -/
theorem isAffine_affineLine : IsAffine (affineLine B k).1 := inferInstance

/-- The scheme underlying the affine space `𝔸ⁿ_k` is affine (in the form `B.inclusion.obj _`,
which instance resolution does not unfold). -/
instance isAffine_inclusion_obj_affineSpace : IsAffine (B.inclusion.obj (affineSpace B k n)) :=
  isAffine_affineSpace B k n

/-- The scheme underlying the affine line `𝔸¹_k` is affine (in the form `B.inclusion.obj _`). -/
instance isAffine_inclusion_obj_affineLine : IsAffine (B.inclusion.obj (affineLine B k)) :=
  isAffine_affineLine B k

end Affine

end ZhangWeilII
