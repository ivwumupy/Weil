module

public import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # The coefficient-field summand of a tensor product

For a finite separable extension `E / F`, the quotient `M ⊗[F] N → M ⊗[E] N` has
a section natural in both `E`-modules. In particular the section commutes with the
tensor product of the two Frobenius maps.
-/

@[expose] public noncomputable section

open TensorProduct
open scoped TensorProduct

namespace ZhangWeilII.Coefficients

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

section Diagonal

variable [FiniteDimensional F E] [Algebra.IsSeparable F E]

theorem exists_coefficientDiagonal :
    ∃ d : E ⊗[F] E, Algebra.TensorProduct.lmul' F d = 1 ∧
      ∀ a : E, ((1 : E) ⊗ₜ[F] a) * d = (a ⊗ₜ[F] (1 : E)) * d := by
  let := Algebra.FormallyUnramified.of_isSeparable F E
  obtain ⟨e, he, hsp⟩ : ∃ e, IsIdempotentElem e ∧
      KaehlerDifferential.ideal F E = E ⊗[F] E ∙ e :=
    (Ideal.isIdempotentElem_iff_of_fg _ (KaehlerDifferential.ideal_fg F E)).mp <|
      (Ideal.cotangent_subsingleton_iff _).mp (inferInstanceAs (Subsingleton (KaehlerDifferential F E)))
  have hem : e ∈ KaehlerDifferential.ideal F E := hsp ▸ Submodule.mem_span_singleton_self _
  refine ⟨1 - e, by simp [show Algebra.TensorProduct.lmul' F e = 0 from hem], fun a => ?_⟩
  have hmem := KaehlerDifferential.one_smul_sub_smul_one_mem_ideal F a
  rw [hsp, Submodule.mem_span_singleton] at hmem
  obtain ⟨u, hu⟩ := hmem
  apply sub_eq_zero.mp
  rw [← sub_mul, ← hu, smul_eq_mul, mul_assoc, mul_sub, mul_one, he.eq, sub_self, mul_zero]

/-- The idempotent cutting out the diagonal in `E ⊗[F] E`. -/
def coefficientDiagonal : E ⊗[F] E := (exists_coefficientDiagonal F E).choose

theorem lmul_coefficientDiagonal :
    Algebra.TensorProduct.lmul' F (coefficientDiagonal F E) = 1 :=
  (exists_coefficientDiagonal F E).choose_spec.1

theorem coefficientDiagonal_balance (a : E) :
    ((1 : E) ⊗ₜ[F] a) * coefficientDiagonal F E =
      (a ⊗ₜ[F] (1 : E)) * coefficientDiagonal F E :=
  (exists_coefficientDiagonal F E).choose_spec.2 a

end Diagonal

section Modules

variable {E} {M N : Type*} [AddCommGroup M] [Module F M] [Module E M] [IsScalarTower F E M]
    [AddCommGroup N] [Module F N] [Module E N] [IsScalarTower F E N]

/-- An element of `E ⊗[F] E` acts on a pure `F`-tensor through its two scalar actions. -/
def evalCoefficientTensor (x : M) (y : N) : E ⊗[F] E →ₗ[F] M ⊗[F] N :=
  TensorProduct.map ((LinearMap.toSpanSingleton E M x).restrictScalars F)
    ((LinearMap.toSpanSingleton E N y).restrictScalars F)

@[simp] theorem evalCoefficientTensor_tmul (x : M) (y : N) (a b : E) :
    evalCoefficientTensor F x y (a ⊗ₜ[F] b) = (a • x) ⊗ₜ[F] (b • y) := rfl

theorem evalCoefficientTensor_mul (x : M) (y : N) (a b : E) (z : E ⊗[F] E) :
    evalCoefficientTensor F x y ((a ⊗ₜ[F] b) * z) =
      evalCoefficientTensor F (a • x) (b • y) z := by
  induction z with
  | tmul u v => simp [Algebra.TensorProduct.tmul_mul_tmul, smul_smul, mul_comm]
  | add u v hu hv => simp [mul_add, hu, hv]

theorem evalCoefficientTensor_smul_left (a : E) (x : M) (y : N) (z : E ⊗[F] E) :
    evalCoefficientTensor F (a • x) y z = a • evalCoefficientTensor F x y z := by
  induction z with
  | tmul u v => simp [smul_tmul', smul_smul, mul_comm]
  | add u v hu hv => simp [hu, hv, smul_add]

/-- The action of the two copies of the coefficient field on the unbalanced tensor product. -/
def tensorScalarAction : E ⊗[F] E →ₗ[F] Module.End F (M ⊗[F] N) :=
  TensorProduct.map₂ (Algebra.lsmul F F M).toLinearMap (Algebra.lsmul F F N).toLinearMap

@[simp] theorem tensorScalarAction_tmul (a b : E) (x : M) (y : N) :
    tensorScalarAction F (a ⊗ₜ[F] b) (x ⊗ₜ[F] y) = (a • x) ⊗ₜ[F] (b • y) := rfl

theorem tensorScalarAction_apply_tmul (z : E ⊗[F] E) (x : M) (y : N) :
    tensorScalarAction F z (x ⊗ₜ[F] y) = evalCoefficientTensor F x y z := by
  induction z with
  | tmul a b => rfl
  | add z z' hz hz' => simp [hz, hz']

variable [FiniteDimensional F E] [Algebra.IsSeparable F E]

/-- The natural `E`-linear splitting of the quotient onto the balanced tensor product. -/
def balancedTensorSection : M ⊗[E] N →ₗ[E] M ⊗[F] N :=
  TensorProduct.lift <| LinearMap.mk₂ E (fun x y => evalCoefficientTensor F x y (coefficientDiagonal F E))
    (fun x x' y => by
      generalize coefficientDiagonal F E = z
      induction z with
      | tmul u v => simp [smul_add, add_tmul]
      | add u v hu hv => simp [hu, hv, add_add_add_comm])
    (fun a x y => evalCoefficientTensor_smul_left F a x y _)
    (fun x y y' => by
      generalize coefficientDiagonal F E = z
      induction z with
      | tmul u v => simp [smul_add, tmul_add]
      | add u v hu hv => simp [hu, hv, add_add_add_comm])
    (fun a x y => by
      have h := congrArg (evalCoefficientTensor F x y) (coefficientDiagonal_balance F E a)
      simpa [evalCoefficientTensor_mul, evalCoefficientTensor_smul_left] using h)

@[simp] theorem balancedTensorSection_tmul (x : M) (y : N) :
    balancedTensorSection F (x ⊗ₜ[E] y) = evalCoefficientTensor F x y (coefficientDiagonal F E) :=
  rfl

omit [FiniteDimensional F E] [Algebra.IsSeparable F E] in
private theorem balance_evalCoefficientTensor (x : M) (y : N) (z : E ⊗[F] E) :
    mapOfCompatibleSMul E F E M N (evalCoefficientTensor F x y z) =
      Algebra.TensorProduct.lmul' F z • x ⊗ₜ[E] y := by
  induction z with
  | tmul a b => exact smul_tmul_smul a b x y
  | add u v hu hv => simp [hu, hv, add_smul]

theorem balancedTensorSection_leftInverse :
    Function.LeftInverse (mapOfCompatibleSMul E F E M N) (balancedTensorSection F) := by
  intro z
  induction z with
  | tmul x y => simp [balance_evalCoefficientTensor, lmul_coefficientDiagonal]
  | add u v hu hv => simpa only [map_add] using congrArg₂ (· + ·) hu hv

/-- Conversely, section after projection is the action of the separability idempotent.
This equality can be transported by a linear functor on representations. -/
theorem balancedTensorSection_comp_quotient :
    (balancedTensorSection F ∘ₗ mapOfCompatibleSMul E F E M N).restrictScalars F =
      tensorScalarAction F (coefficientDiagonal F E) := by
  ext x y
  exact (tensorScalarAction_apply_tmul F _ x y).symm

theorem balancedTensorSection_injective :
    Function.Injective (balancedTensorSection F (E := E) (M := M) (N := N)) :=
  (balancedTensorSection_leftInverse F).injective

variable {M' N' : Type*}
    [AddCommGroup M'] [Module F M'] [Module E M'] [IsScalarTower F E M']
    [AddCommGroup N'] [Module F N'] [Module E N'] [IsScalarTower F E N']

/-- The coefficient-field summand is functorial for a map on each tensor factor. -/
theorem balancedTensorSection_natural (f : M →ₗ[E] M') (g : N →ₗ[E] N') :
    balancedTensorSection F ∘ₗ TensorProduct.map f g =
      AlgebraTensorModule.map f (g.restrictScalars F) ∘ₗ balancedTensorSection F := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change balancedTensorSection F (TensorProduct.map f g (x ⊗ₜ[E] y)) =
    AlgebraTensorModule.map f (g.restrictScalars F) (balancedTensorSection F (x ⊗ₜ[E] y))
  simp only [TensorProduct.map_tmul, balancedTensorSection_tmul]
  generalize coefficientDiagonal F E = z
  induction z with
  | tmul u v => simp
  | add u v hu hv => simp [hu, hv]

/-- Descend an injection after applying an additive functor such as compactly supported
cohomology. The two scalar actions on the unbalanced target are given by `act`.
The maps `p` and `s` come from the quotient and section of the coefficient object.
Their composite on the unbalanced target is the separability idempotent. -/
theorem exists_balancedTensor_injection {W U : Type*} [AddCommGroup W] [Module F W]
    [AddCommGroup U] [Module F U] [Module E U] [IsScalarTower F E U]
    (κ : M ⊗[F] N →ₗ[F] W) (hκ : Function.Injective κ)
    (act : E ⊗[F] E →ₗ[F] Module.End F W)
    (hact : ∀ (a b : E) (x : M) (y : N),
      act (a ⊗ₜ[F] b) (κ (x ⊗ₜ[F] y)) = κ ((a • x) ⊗ₜ[F] (b • y)))
    (p : W →ₗ[F] U) (s : U →ₗ[F] W)
    (hsp : s ∘ₗ p = act (coefficientDiagonal F E))
    (hp : ∀ (a b : E) (w : W), p (act (a ⊗ₜ[F] b) w) = (a * b) • p w)
    (f : Module.End E M) (g : Module.End E N) (h : Module.End E U)
    (fr : Module.End F W)
    (hκfr : κ ∘ₗ TensorProduct.map (f.restrictScalars F) (g.restrictScalars F) = fr ∘ₗ κ)
    (hpfr : p ∘ₗ fr = (h.restrictScalars F) ∘ₗ p) :
    ∃ k : M ⊗[E] N →ₗ[E] U, Function.Injective k ∧ k ∘ₗ TensorProduct.map f g = h ∘ₗ k ∧
      ∀ x y, k (x ⊗ₜ[E] y) = p (κ (x ⊗ₜ[F] y)) := by
  let k := TensorProduct.lift <| LinearMap.mk₂ E (fun x y => p (κ (x ⊗ₜ[F] y)))
    (fun x x' y => by simp [add_tmul])
    (fun a x y => by simpa [hact] using hp a 1 (κ (x ⊗ₜ[F] y)))
    (fun x y y' => by simp [tmul_add])
    (fun a x y => by simpa [hact] using hp 1 a (κ (x ⊗ₜ[F] y)))
  have hk (x : M) (y : N) : k (x ⊗ₜ[E] y) = p (κ (x ⊗ₜ[F] y)) := rfl
  have hdiag (x : M) (y : N) (z : E ⊗[F] E) :
      act z (κ (x ⊗ₜ[F] y)) = κ (evalCoefficientTensor F x y z) := by
    induction z with
    | tmul a b => exact hact a b x y
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  have factor (z : M ⊗[E] N) : s (k z) = κ (balancedTensorSection F z) := by
    induction z with
    | tmul x y =>
      rw [hk, ← LinearMap.comp_apply, hsp, hdiag, balancedTensorSection_tmul]
    | add u v hu hv => simp [hu, hv]
  refine ⟨k, fun x y hxy => balancedTensorSection_injective F (hκ ?_), ?_, hk⟩
  · simpa only [← factor] using congrArg s hxy
  · ext x y
    change k (TensorProduct.map f g (x ⊗ₜ[E] y)) = h (k (x ⊗ₜ[E] y))
    rw [TensorProduct.map_tmul, hk, hk]
    exact (congrArg p (LinearMap.congr_fun hκfr (x ⊗ₜ[F] y))).trans
      (LinearMap.congr_fun hpfr (κ (x ⊗ₜ[F] y)))

end Modules

end ZhangWeilII.Coefficients
