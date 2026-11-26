module

public import ZhangWeilII.Coefficients.BalancedTensor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationTensor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RestrictScalarsDescent
public import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-! # The balanced summand in matrix coordinates

The restriction of scalars of the Kronecker representation over a finite separable
extension is a direct summand of the Kronecker representation of the restrictions.
The retractions intertwine arbitrary matrices on both factors, including the
coefficient actions and the action of every element of the fundamental group.
-/

@[expose] public noncomputable section

open Stacks.EtaleCohomology TensorProduct Matrix Module

namespace ZhangWeilII.Coefficients

section Basis

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {r s : ℕ}

/-- The product basis, indexed with the convention of `kroneckerRepresentation`. -/
def finTensorBasis (c : Basis (Fin r) K M) (c' : Basis (Fin s) K N) :
    Basis (Fin (r * s)) K (M ⊗[K] N) :=
  (c.tensorProduct c').reindex finProdFinEquiv

theorem toMatrix_finTensorBasis (c : Basis (Fin r) K M) (c' : Basis (Fin s) K N)
    (f : Module.End K M) (g : Module.End K N) :
    LinearMap.toMatrix (finTensorBasis c c') (finTensorBasis c c') (TensorProduct.map f g) =
      kroneckerMonoidHom (LinearMap.toMatrix c c f, LinearMap.toMatrix c' c' g) := by
  ext i j
  simp only [finTensorBasis, kroneckerMonoidHom_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, ← TensorProduct.toMatrix_map c c' c c' f g,
    LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Basis.reindex_apply]

end Basis

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {d : ℕ} (b : Basis (Fin d) F E)

/-- The flattened tower basis used by `restrictScalarsMatrix`. -/
def restrictedFinBasis {M : Type*} [AddCommGroup M] [Module E M] [Module F M]
    [IsScalarTower F E M] {r : ℕ} (c : Basis (Fin r) E M) : Basis (Fin (r * d)) F M :=
  (b.smulTower c).reindex ((Equiv.prodComm _ _).trans finProdFinEquiv)

variable (r s : ℕ)

/-- The coordinates of the tensor of the two restricted representations. -/
def rationalKroneckerBasis : Basis (Fin ((r * d) * (s * d))) F
    ((Fin r → E) ⊗[F] (Fin s → E)) :=
  finTensorBasis (restrictedFinBasis b (Pi.basisFun E (Fin r)))
    (restrictedFinBasis b (Pi.basisFun E (Fin s)))

/-- The coordinates of the restriction of the tensor representation. -/
def coefficientKroneckerBasis : Basis (Fin (r * s * d)) F ((Fin r → E) ⊗[E] (Fin s → E)) :=
  restrictedFinBasis b (finTensorBasis (Pi.basisFun E (Fin r)) (Pi.basisFun E (Fin s)))

/-- The matrix of the canonical balanced quotient. -/
def balancedProjectionMatrix : Matrix (Fin (r * s * d)) (Fin ((r * d) * (s * d))) F :=
  LinearMap.toMatrix (rationalKroneckerBasis b r s) (coefficientKroneckerBasis b r s)
    ((mapOfCompatibleSMul E F E (Fin r → E) (Fin s → E)).restrictScalars F)

variable {r s} (A : Matrix (Fin r) (Fin r) E) (B : Matrix (Fin s) (Fin s) E)

theorem toMatrix_rationalKroneckerBasis :
    LinearMap.toMatrix (rationalKroneckerBasis b r s) (rationalKroneckerBasis b r s)
      (TensorProduct.map (A.toLin'.restrictScalars F) (B.toLin'.restrictScalars F)) =
      kroneckerMonoidHom (restrictScalarsMatrix b A, restrictScalarsMatrix b B) := by
  rw [rationalKroneckerBasis, toMatrix_finTensorBasis]
  simp only [restrictedFinBasis, toMatrix_restrictScalars_smulTower,
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

theorem toMatrix_coefficientKroneckerBasis :
    LinearMap.toMatrix (coefficientKroneckerBasis b r s) (coefficientKroneckerBasis b r s)
      ((TensorProduct.map A.toLin' B.toLin').restrictScalars F) =
      restrictScalarsMatrix b (kroneckerMonoidHom (A, B)) := by
  rw [coefficientKroneckerBasis, restrictedFinBasis, toMatrix_restrictScalars_smulTower,
    toMatrix_finTensorBasis]
  simp only [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

theorem balancedProjectionMatrix_natural :
    balancedProjectionMatrix b r s * kroneckerMonoidHom (restrictScalarsMatrix b A, restrictScalarsMatrix b B) =
      restrictScalarsMatrix b (kroneckerMonoidHom (A, B)) * balancedProjectionMatrix b r s := by
  rw [← toMatrix_rationalKroneckerBasis, ← toMatrix_coefficientKroneckerBasis, balancedProjectionMatrix,
    ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  congr 1
  ext x y
  rfl

/-- The joint action of the two coefficient fields in the raw Kronecker coordinates. -/
def balancedTensorMatrixAction (r s : ℕ) :
    E ⊗[F] E →ₗ[F] Matrix (Fin ((r * d) * (s * d))) (Fin ((r * d) * (s * d))) F :=
  (LinearMap.toMatrix (rationalKroneckerBasis b r s) (rationalKroneckerBasis b r s)).toLinearMap ∘ₗ
    tensorScalarAction F

theorem balancedTensorMatrixAction_tmul (r s : ℕ) (a c : E) :
    balancedTensorMatrixAction b r s (a ⊗ₜ[F] c) =
      kroneckerMonoidHom (restrictScalarsMatrix b (Matrix.scalar (Fin r) a),
        restrictScalarsMatrix b (Matrix.scalar (Fin s) c)) := by
  rw [← toMatrix_rationalKroneckerBasis]
  dsimp only [balancedTensorMatrixAction, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← Matrix.toLin_eq_toLin' (R := E), ← Matrix.toLin_eq_toLin' (R := E),
    Matrix.toLin_scalar, Matrix.toLin_scalar]
  rfl

theorem kroneckerMonoidHom_scalar (r s : ℕ) (a c : E) :
    kroneckerMonoidHom (Matrix.scalar (Fin r) a, Matrix.scalar (Fin s) c) =
      Matrix.scalar (Fin (r * s)) (a * c) := by
  simp only [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, kroneckerMonoidHom_apply,
    Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
  ext i j
  obtain ⟨i, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finProdFinEquiv.surjective j
  simp [Matrix.one_apply, Matrix.reindex_apply, Matrix.submatrix_apply, mul_comm]

theorem balancedProjectionMatrix_scalar (r s : ℕ) (a c : E) :
    balancedProjectionMatrix b r s * balancedTensorMatrixAction b r s (a ⊗ₜ[F] c) =
      restrictScalarsMatrix b (Matrix.scalar (Fin (r * s)) (a * c)) * balancedProjectionMatrix b r s := by
  rw [balancedTensorMatrixAction_tmul, balancedProjectionMatrix_natural, kroneckerMonoidHom_scalar]

theorem balancedTensorMatrixAction_comm (z : E ⊗[F] E) :
    balancedTensorMatrixAction b r s z * kroneckerMonoidHom (restrictScalarsMatrix b A, restrictScalarsMatrix b B) =
      kroneckerMonoidHom (restrictScalarsMatrix b A, restrictScalarsMatrix b B) * balancedTensorMatrixAction b r s z := by
  induction z with
  | tmul a c =>
    rw [balancedTensorMatrixAction_tmul, ← map_mul, ← map_mul]
    congr 1
    apply Prod.ext
    · dsimp only [Prod.fst_mul]
      rw [← restrictScalarsMatrix_mul, ← restrictScalarsMatrix_mul,
        (Matrix.scalar_commute a (fun _ => Commute.all _ _) A).eq]
    · dsimp only [Prod.snd_mul]
      rw [← restrictScalarsMatrix_mul, ← restrictScalarsMatrix_mul,
        (Matrix.scalar_commute c (fun _ => Commute.all _ _) B).eq]
  | add u v hu hv => rw [map_add, add_mul, mul_add, hu, hv]

variable [FiniteDimensional F E] [Algebra.IsSeparable F E] (r s)

/-- The matrix of the section constructed from the separability idempotent. -/
def balancedSectionMatrix : Matrix (Fin ((r * d) * (s * d))) (Fin (r * s * d)) F :=
  LinearMap.toMatrix (coefficientKroneckerBasis b r s) (rationalKroneckerBasis b r s)
    ((balancedTensorSection F).restrictScalars F)

theorem balancedSectionMatrix_mul_projection :
    balancedSectionMatrix b r s * balancedProjectionMatrix b r s =
      LinearMap.toMatrix (rationalKroneckerBasis b r s) (rationalKroneckerBasis b r s)
        (tensorScalarAction F (coefficientDiagonal F E)) := by
  rw [balancedProjectionMatrix, balancedSectionMatrix, ← LinearMap.toMatrix_comp]
  exact congrArg _ (balancedTensorSection_comp_quotient F (M := Fin r → E) (N := Fin s → E))

variable {r s}

theorem balancedSectionMatrix_natural :
    balancedSectionMatrix b r s * restrictScalarsMatrix b (kroneckerMonoidHom (A, B)) =
      kroneckerMonoidHom (restrictScalarsMatrix b A, restrictScalarsMatrix b B) * balancedSectionMatrix b r s := by
  rw [← toMatrix_rationalKroneckerBasis, ← toMatrix_coefficientKroneckerBasis,
    balancedSectionMatrix, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  exact congrArg _ (congrArg (LinearMap.restrictScalars F)
    (balancedTensorSection_natural F A.toLin' B.toLin'))

end ZhangWeilII.Coefficients
