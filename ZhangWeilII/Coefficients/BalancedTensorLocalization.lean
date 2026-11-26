module

public import ZhangWeilII.Coefficients.BalancedTensor
public import Mathlib.RingTheory.Localization.Away.Basic

/-! # Extending the two integral Künneth actions to the coefficient field -/

@[expose] public section

open TensorProduct

namespace ZhangWeilII.Coefficients

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
  (ℓ : ℕ) (hℓ : ℓ ≠ 0)

include hℓ in
private theorem linearMap_ext_of_integral (O : Type*) [CommRing O] [Algebra O E]
    [IsLocalization (Submonoid.powers (ℓ : O)) E] {W : Type*} [AddCommGroup W] [Module F W]
    {T U : E →ₗ[F] W} (h : ∀ o : O, T (algebraMap O E o) = U (algebraMap O E o)) : T = U := by
  apply LinearMap.ext
  intro a
  obtain ⟨⟨o, ⟨_, n, rfl⟩⟩, ho⟩ := IsLocalization.surj (Submonoid.powers (ℓ : O)) a
  have ha : (ℓ ^ n : ℕ) • a = algebraMap O E o := by
    simpa only [nsmul_eq_mul, Nat.cast_pow, map_pow, map_natCast, mul_comm] using ho
  apply smul_right_injective W (show ((ℓ ^ n : ℕ) : F) ≠ 0 by exact_mod_cast pow_ne_zero n hℓ)
  change ((ℓ ^ n : ℕ) : F) • T a = ((ℓ ^ n : ℕ) : F) • U a
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_nsmul, ha, h]

include hℓ in
/-- A Künneth map intertwines both coefficient-field actions if it intertwines both integral
actions. The two integral coefficient rings may be different orders in the same field. -/
theorem tensorAction_equivariant_of_integral (O₁ O₂ : Type*) [CommRing O₁] [CommRing O₂]
    [Algebra O₁ E] [Algebra O₂ E]
    [IsLocalization (Submonoid.powers (ℓ : O₁)) E] [IsLocalization (Submonoid.powers (ℓ : O₂)) E]
    {M N W : Type*} [AddCommGroup M] [Module F M] [Module E M] [IsScalarTower F E M]
    [AddCommGroup N] [Module F N] [Module E N] [IsScalarTower F E N] [AddCommGroup W] [Module F W]
    (κ : M ⊗[F] N →ₗ[F] W) (act : E ⊗[F] E →ₗ[F] Module.End F W)
    (h : ∀ (o : O₁) (p : O₂) (x : M) (y : N),
      act (algebraMap O₁ E o ⊗ₜ[F] algebraMap O₂ E p) (κ (x ⊗ₜ[F] y)) =
        κ ((algebraMap O₁ E o • x) ⊗ₜ[F] (algebraMap O₂ E p • y))) :
    ∀ (a b : E) (x : M) (y : N), act (a ⊗ₜ[F] b) (κ (x ⊗ₜ[F] y)) =
      κ ((a • x) ⊗ₜ[F] (b • y)) := by
  intro a b x y
  let T := (LinearMap.applyₗ (R := F) (κ (x ⊗ₜ[F] y))) ∘ₗ act
  let U := κ ∘ₗ evalCoefficientTensor F x y (E := E)
  have he : T = U := by
    apply TensorProduct.ext
    apply linearMap_ext_of_integral ℓ hℓ O₁
    intro o
    apply linearMap_ext_of_integral ℓ hℓ O₂
    exact fun p => h o p x y
  exact LinearMap.congr_fun he (a ⊗ₜ[F] b)

end ZhangWeilII.Coefficients
