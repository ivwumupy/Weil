module

public import ZhangWeilII.Kunneth.Geometry
public import ZhangWeilII.Kunneth.LevelVanishing
public import ZhangWeilII.LinearAlgebra.TensorPower

/-! # Equivariant injections for tensor powers over a field -/

@[expose] public noncomputable section

open TensorProduct

universe u

namespace ZhangWeilII

/-! ### Tensor powers and injections -/

section LinearAlgebra

variable {K : Type*} [Field K] {V W W' : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

/-- **One more tensor factor.** Let `κ : V^{⊗n} → W` be injective and intertwine `φ^{⊗n}` with
`ψ`, and let `μ : W ⊗ V → W'` be injective and intertwine `ψ ⊗ φ` with `ψ'`. Then
`μ ∘ (κ ⊗ id) : V^{⊗(n+1)} = V^{⊗n} ⊗ V → W'` is injective (over a field, `κ ⊗ id` is injective)
and intertwines `φ^{⊗(n+1)}` with `ψ'`. This is the induction step of the Künneth formula for
the external tensor powers. -/
theorem exists_piTensor_injection_succ (φ : Module.End K V) (ψ : Module.End K W)
    (ψ' : Module.End K W') {n : ℕ} (κ : (⨂[K] _ : Fin n, V) →ₗ[K] W)
    (hκ : Function.Injective κ) (hκφ : κ ∘ₗ PiTensorProduct.map (fun _ => φ) = ψ ∘ₗ κ)
    (μ : W ⊗[K] V →ₗ[K] W') (hμ : Function.Injective μ)
    (hμψ : μ ∘ₗ TensorProduct.map ψ φ = ψ' ∘ₗ μ) :
    ∃ κ' : (⨂[K] _ : Fin (n + 1), V) →ₗ[K] W', Function.Injective κ' ∧
      κ' ∘ₗ PiTensorProduct.map (fun _ => φ) = ψ' ∘ₗ κ' := by
  have h1 : TensorProduct.map κ (LinearMap.id : V →ₗ[K] V) ∘ₗ
      TensorProduct.map (PiTensorProduct.map fun _ => φ) φ =
        TensorProduct.map ψ φ ∘ₗ TensorProduct.map κ LinearMap.id := by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, hκφ, LinearMap.id_comp,
      LinearMap.comp_id]
  refine ⟨μ ∘ₗ TensorProduct.map κ LinearMap.id ∘ₗ (piTensorSuccEquiv K V n).toLinearMap,
    ?_, ?_⟩
  · rw [LinearMap.coe_comp, LinearMap.coe_comp, LinearEquiv.coe_coe]
    exact hμ.comp ((Module.Flat.rTensor_preserves_injective_linearMap (M := V) κ hκ).comp
      (piTensorSuccEquiv K V n).injective)
  · rw [LinearMap.comp_assoc, LinearMap.comp_assoc, piTensorSuccEquiv_comp_map,
      ← LinearMap.comp_assoc _ _ (TensorProduct.map κ LinearMap.id), h1, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc _ _ μ, hμψ, LinearMap.comp_assoc]

/-- **Two tensor factors.** An injective map `μ : V ⊗ V → W'` which intertwines `φ ⊗ φ` with
`ψ'` gives an injective map `V^{⊗2} → W'` which intertwines `φ^{⊗2}` with `ψ'`. This is the base
case of the Künneth formula for the external tensor powers. -/
theorem exists_piTensor_injection_two (φ : Module.End K V) (ψ' : Module.End K W')
    (μ : V ⊗[K] V →ₗ[K] W') (hμ : Function.Injective μ)
    (hμψ : μ ∘ₗ TensorProduct.map φ φ = ψ' ∘ₗ μ) :
    ∃ κ' : (⨂[K] _ : Fin 2, V) →ₗ[K] W', Function.Injective κ' ∧
      κ' ∘ₗ PiTensorProduct.map (fun _ => φ) = ψ' ∘ₗ κ' := by
  refine exists_piTensor_injection_succ φ φ ψ'
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).injective ?_ μ hμ hμψ
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod]

end LinearAlgebra

/-- A prime `ℓ` different from the characteristic `p` of a field `k` is invertible in `k`. -/
theorem natCast_ne_zero_of_ne (ℓ p : ℕ) [Fact ℓ.Prime] [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] (hℓ : ℓ ≠ p) : (ℓ : k) ≠ 0 := fun h =>
  hℓ ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 ((CharP.cast_eq_zero_iff k p ℓ).1 h)).symm

end ZhangWeilII
