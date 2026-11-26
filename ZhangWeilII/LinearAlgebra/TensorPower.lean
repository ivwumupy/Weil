module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Eigenvalues of tensor powers

In the proof that Proposition 1.5 implies Theorem 1.1 in D. Zhang, *On an elementary proof of
Weil II*, one uses: if `α` is a Frobenius eigenvalue of `H¹_c(𝔸¹; ℰ)`, then `αⁿ` is a Frobenius
eigenvalue of `H¹_c(𝔸¹; ℰ)^{⊗n}` (and hence, by the Künneth injection, of
`Hⁿ_c(𝔸ⁿ; ℰ^{⊠n})`). This file provides that statement in linear-algebra form, with eigenvalues
read as complex roots of the characteristic polynomial along `ι : K →+* ℂ`.

## Main definitions

* `piTensorSuccEquiv R M n`: the isomorphism `M^{⊗(n+1)} ≃ M^{⊗n} ⊗ M` splitting off the last
  tensor factor. It is natural in `M` (`piTensorSuccEquiv_comp_map`, `piTensorSuccEquiv_map`,
  `piTensorSuccEquiv_conj_map`).

## Main results

* `isRoot_charpoly_kronecker`, `isRoot_charpoly_map_kronecker`: if `z`, `z'` are eigenvalues of
  the square matrices `A`, `B` then `z z'` is an eigenvalue of their Kronecker product.
* `isRoot_charpoly_tensorMap`: if `z`, `z'` are eigenvalues of `φ`, `χ` then `z z'` is an
  eigenvalue of `φ ⊗ χ`.
* `isRoot_charpoly_piTensorMap`: if `z` is an eigenvalue of `φ` then `zⁿ` is an eigenvalue of
  `φ^{⊗n}` on the `n`-fold tensor power `V^{⊗n}`.

The `n`-fold tensor power `V^{⊗n} = ⨂[K] _ : Fin n, V` of a finite-dimensional vector space is
finite-dimensional by the Mathlib instance `PiTensorProduct.finite`.
-/

@[expose] public section

namespace ZhangWeilII

open Polynomial TensorProduct

/-! ### Eigenvalues of Kronecker products -/

section Kronecker

open scoped Kronecker

variable {L m n : Type*} [CommRing L] [IsDomain L] [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- Over an integral domain, the roots of the characteristic polynomial of a square matrix are
its eigenvalues: `z` is a root if and only if `A v = z v` for some nonzero vector `v`. -/
theorem isRoot_charpoly_iff_exists_mulVec_eq_smul {A : Matrix m m L} {z : L} :
    A.charpoly.IsRoot z ↔ ∃ v : m → L, v ≠ 0 ∧ A.mulVec v = z • v := by
  rw [IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    Matrix.smul_mulVec, Matrix.one_mulVec, eq_comm]

/-- If `z` and `z'` are roots of the characteristic polynomials of the square matrices `A` and
`B`, then `z z'` is a root of the characteristic polynomial of their Kronecker product: the
Kronecker product of two eigenvectors is an eigenvector. -/
theorem isRoot_charpoly_kronecker {A : Matrix m m L} {B : Matrix n n L} {z z' : L}
    (hz : A.charpoly.IsRoot z) (hz' : B.charpoly.IsRoot z') :
    (A ⊗ₖ B).charpoly.IsRoot (z * z') := by
  obtain ⟨v, hv, hAv⟩ := isRoot_charpoly_iff_exists_mulVec_eq_smul.1 hz
  obtain ⟨w, hw, hBw⟩ := isRoot_charpoly_iff_exists_mulVec_eq_smul.1 hz'
  refine isRoot_charpoly_iff_exists_mulVec_eq_smul.2 ⟨fun p => v p.1 * w p.2, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
    exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩
  · ext ⟨i, j⟩
    have h₁ := congrFun hAv i
    have h₂ := congrFun hBw j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h₁ h₂
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type]
    calc ∑ a, ∑ b, A i a * B j b * (v a * w b)
        = (∑ a, A i a * v a) * ∑ b, B j b * w b := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = z * z' * (v i * w j) := by rw [h₁, h₂]; ring

/-- The version of `isRoot_charpoly_kronecker` with eigenvalues read along a ring homomorphism
`ι : S →+* L`: if `z` and `z'` are roots of the images under `ι` of the characteristic
polynomials of the square matrices `A` and `B` over `S`, then `z z'` is a root of the image under
`ι` of the characteristic polynomial of their Kronecker product. -/
theorem isRoot_charpoly_map_kronecker {S : Type*} [CommRing S] (ι : S →+* L) {A : Matrix m m S}
    {B : Matrix n n S} {z z' : L} (hz : (A.charpoly.map ι).IsRoot z)
    (hz' : (B.charpoly.map ι).IsRoot z') : ((A ⊗ₖ B).charpoly.map ι).IsRoot (z * z') := by
  have hmap : (A ⊗ₖ B).map ι = A.map ι ⊗ₖ B.map ι := Matrix.ext fun _ _ => map_mul ι _ _
  rw [← Matrix.charpoly_map] at hz hz' ⊢
  rw [hmap]
  exact isRoot_charpoly_kronecker hz hz'

end Kronecker

/-! ### Splitting off the last factor of a tensor power -/

section SuccEquiv

variable (R : Type*) [CommSemiring R] (M : Type*) [AddCommMonoid M] [Module R M] (n : ℕ)

/-- The isomorphism `M^{⊗(n+1)} ≃ M^{⊗n} ⊗ M` splitting off the last tensor factor: it sends
`m₀ ⊗ ⋯ ⊗ mₙ` to `(m₀ ⊗ ⋯ ⊗ mₙ₋₁) ⊗ mₙ`. -/
noncomputable def piTensorSuccEquiv :
    (⨂[R] _ : Fin (n + 1), M) ≃ₗ[R] (⨂[R] _ : Fin n, M) ⊗[R] M :=
  (PiTensorProduct.reindex R (fun _ => M) finSumFinEquiv.symm ≪≫ₗ
      (PiTensorProduct.tmulEquiv R M).symm) ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl R _) (PiTensorProduct.subsingletonEquiv (0 : Fin 1))

variable {R M n}

/-- `piTensorSuccEquiv` sends `m₀ ⊗ ⋯ ⊗ mₙ` to `(m₀ ⊗ ⋯ ⊗ mₙ₋₁) ⊗ mₙ`. -/
@[simp]
theorem piTensorSuccEquiv_tprod (f : Fin (n + 1) → M) :
    piTensorSuccEquiv R M n (PiTensorProduct.tprod R f) =
      (⨂ₜ[R] i : Fin n, f i.castSucc) ⊗ₜ[R] f (Fin.last n) := by
  simp only [piTensorSuccEquiv, LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
    Equiv.symm_symm, PiTensorProduct.tmulEquiv_symm_apply, finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right, congr_tmul, LinearEquiv.refl_apply,
    PiTensorProduct.subsingletonEquiv_apply_tprod]
  rfl

variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- Naturality of `piTensorSuccEquiv`: it intertwines `f^{⊗(n+1)}` with `f^{⊗n} ⊗ f`. -/
theorem piTensorSuccEquiv_comp_map (f : M →ₗ[R] N) :
    (piTensorSuccEquiv R N n).toLinearMap ∘ₗ PiTensorProduct.map (fun _ => f) =
      TensorProduct.map (PiTensorProduct.map fun _ => f) f ∘ₗ
        (piTensorSuccEquiv R M n).toLinearMap := by
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, piTensorSuccEquiv_tprod, TensorProduct.map_tmul]

/-- Naturality of `piTensorSuccEquiv`, applied to an element: it intertwines `f^{⊗(n+1)}` with
`f^{⊗n} ⊗ f`. -/
theorem piTensorSuccEquiv_map (f : M →ₗ[R] N) (x : ⨂[R] _ : Fin (n + 1), M) :
    piTensorSuccEquiv R N n (PiTensorProduct.map (fun _ => f) x) =
      TensorProduct.map (PiTensorProduct.map fun _ => f) f (piTensorSuccEquiv R M n x) :=
  congr($(piTensorSuccEquiv_comp_map f) x)

/-- Under `piTensorSuccEquiv`, the endomorphism `φ^{⊗(n+1)}` corresponds to `φ^{⊗n} ⊗ φ`. -/
theorem piTensorSuccEquiv_conj_map (φ : Module.End R M) :
    (piTensorSuccEquiv R M n).conj (PiTensorProduct.map fun _ => φ) =
      TensorProduct.map (PiTensorProduct.map fun _ => φ) φ :=
  LinearMap.ext fun x => by
    rw [LinearEquiv.conj_apply_apply, piTensorSuccEquiv_map, LinearEquiv.apply_symm_apply]

end SuccEquiv

/-! ### Eigenvalues of tensor products and tensor powers -/

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- If `z` and `z'` are eigenvalues (along `ι`) of `φ` and `χ`, then `z z'` is an eigenvalue of
`φ ⊗ χ`. -/
theorem isRoot_charpoly_tensorMap (ι : K →+* ℂ) {φ : Module.End K V} {χ : Module.End K W}
    {z z' : ℂ} (hz : (φ.charpoly.map ι).IsRoot z) (hz' : (χ.charpoly.map ι).IsRoot z') :
    ((TensorProduct.map φ χ).charpoly.map ι).IsRoot (z * z') := by
  -- Pass to the matrices of `φ`, `χ` in bases `b`, `c`: the matrix of `φ ⊗ χ` in the basis
  -- `b ⊗ c` is their Kronecker product.
  let b := Module.Free.chooseBasis K V
  let c := Module.Free.chooseBasis K W
  rw [← LinearMap.charpoly_toMatrix φ b] at hz
  rw [← LinearMap.charpoly_toMatrix χ c] at hz'
  rw [← LinearMap.charpoly_toMatrix _ (b.tensorProduct c), TensorProduct.toMatrix_map]
  exact isRoot_charpoly_map_kronecker ι hz hz'

/-- If `z` is an eigenvalue (along `ι`) of `φ`, then `zⁿ` is an eigenvalue of `φ^{⊗n}` acting on
the `n`-fold tensor power `V^{⊗n}`. -/
theorem isRoot_charpoly_piTensorMap (ι : K →+* ℂ) {φ : Module.End K V} {z : ℂ}
    (hz : (φ.charpoly.map ι).IsRoot z) (n : ℕ) :
    ((PiTensorProduct.map fun _ : Fin n => φ).charpoly.map ι).IsRoot (z ^ n) := by
  induction n with
  | zero =>
    -- `V^{⊗0}` is a line on which `φ^{⊗0}` is the identity.
    have h : (PiTensorProduct.map fun _ : Fin 0 => φ) = 1 := by
      ext x
      simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
        Module.End.one_apply]
      congr 1
      exact Subsingleton.elim _ _
    have hrank : Module.finrank K (⨂[K] _ : Fin 0, V) = 1 := by
      rw [(PiTensorProduct.isEmptyEquiv (Fin 0)).finrank_eq, Module.finrank_self]
    simp [h, LinearMap.charpoly_one, hrank]
  | succ n ih =>
    -- `φ^{⊗(n+1)}` is conjugate to `φ^{⊗n} ⊗ φ`.
    rw [← (piTensorSuccEquiv K V n).charpoly_conj, piTensorSuccEquiv_conj_map, pow_succ]
    exact isRoot_charpoly_tensorMap ι ih hz

end ZhangWeilII
