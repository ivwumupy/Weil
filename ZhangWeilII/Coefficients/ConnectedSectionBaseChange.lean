module

public import ZhangWeilII.Geometry.AffineSpace
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient

/-! # Connectedness of affine hypersurfaces under field extension -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius
open scoped TensorProduct

universe u

namespace ZhangWeilII

variable {k : Type u} [Field k] {n : ℕ} {P : MvPolynomial (Fin n) k}

private theorem connectedSpecOfDomain (S : Type u) [CommRing S] [IsDomain S] :
    ConnectedSpace (PrimeSpectrum S) := inferInstance

/-- Affine space remains connected after any extension of the ground field. -/
theorem connectedSpace_affineSpace_baseChange (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : ℕ) : ConnectedSpace ↥(pullback (affineSpaceMap k n) (specAlgebraMap k K)) := by
  let A := MvPolynomial (Fin n) k
  let : IsDomain (K ⊗[k] A) :=
    MulEquiv.isDomain _ (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k K).toRingEquiv.toMulEquiv
  let e := pullbackSymmetry (affineSpaceMap k n) (specAlgebraMap k K) ≪≫ pullbackSpecIso k K A
  exact (Scheme.homeoOfIso e).connectedSpace_iff.mpr (connectedSpecOfDomain (K ⊗[k] A))

/-- Connectedness of the ambient affine space after a second field extension, as used
when applying the trace formula over the field of definition of the hyperplane. -/
theorem connectedSpace_affineSpaceExt_baseChange (k k' K : Type u) [Field k] [Field k'] [Field K]
    [Algebra k k'] [Algebra k' K] [Algebra k K] [IsScalarTower k k' K] (n : ℕ) :
    ConnectedSpace ↥(pullback (affineSpaceExtMap k k' n) (specAlgebraMap k' K)) := by
  exact (Scheme.homeoOfIso (fieldBaseChangeExtensionIso (Over.mk (affineSpaceMap k n)) k' K)).connectedSpace_iff.mpr
    (connectedSpace_affineSpace_baseChange k K n)

/-- Base change carries the hypersurface coordinate ring to the quotient by the same
equation with coefficients in the extension. -/
private def hypersurfaceRingBaseChangeEquiv (K : Type u) [Field K] [Algebra k K]
    (P : MvPolynomial (Fin n) k) :
    K ⊗[k] (MvPolynomial (Fin n) k ⧸ Ideal.span {P}) ≃ₐ[K]
      MvPolynomial (Fin n) K ⧸ Ideal.span {MvPolynomial.map (algebraMap k K) P} :=
  (Algebra.TensorProduct.tensorQuotientEquiv K (MvPolynomial (Fin n) k) K _).trans
    (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv k K) (by
      simp only [Ideal.map_span, Set.image_singleton]
      simp [Algebra.TensorProduct.includeRight_apply]))

/-- Irreducibility of the equation over an extension yields connectedness of the
scheme-theoretic base change to that extension. -/
theorem connectedSpace_hypersurface_baseChange_of_irreducible
    (K : Type u) [Field K] [Algebra k K]
    (hP : Irreducible (MvPolynomial.map (algebraMap k K) P)) :
    ConnectedSpace ↥(pullback (hypersurfaceMap k n P) (specAlgebraMap k K)) := by
  let A := MvPolynomial (Fin n) k ⧸ Ideal.span {P}
  let : (Ideal.span {MvPolynomial.map (algebraMap k K) P}).IsPrime :=
    (Ideal.span_singleton_prime hP.ne_zero).2 hP.prime
  let : IsDomain (K ⊗[k] A) :=
    MulEquiv.isDomain _ (hypersurfaceRingBaseChangeEquiv K P).toRingEquiv.toMulEquiv
  let e := pullbackSymmetry (hypersurfaceMap k n P) (specAlgebraMap k K) ≪≫ pullbackSpecIso k K A
  exact (Scheme.homeoOfIso e).connectedSpace_iff.mpr
    (connectedSpecOfDomain (K ⊗[k] A))

end ZhangWeilII
