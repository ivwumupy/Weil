module

public import ZhangWeilII.WeakLefschetz.Quadric

/-!
# The universal family of hyperplane sections: the affine part

This file defines the maps of the universal family of hyperplane sections (see
`ZhangWeilII.WeakLefschetz.Family` and `ZhangWeilII.WeakLefschetz.Quadric`) that live on the
affine part `𝒳 = D₊(z₀) = 𝔸ⁿ × S` of the universal quadric `𝒳̄`, where `S = Spec Ω[a₁, …, aₙ, c]`
is the space of normalized hyperplanes.

## Main definitions

* `AffineRing Ω n`: the coordinate ring `A[x₁, …, xₙ]` of `𝒳`, `A = Ω[a₁, …, aₙ, c]`.
* `familyK Ω n : Spec A[x] ⟶ 𝒳̄`: the open immersion of the chart `D₊(z₀)`.
* `familyPrx Ω n : Spec A[x] ⟶ 𝔸ⁿ_Ω`: the projection `pr_x`.
* `universalPoly Ω n`: the universal polynomial `P = Q(x) + a₁x₁ + ⋯ + aₙxₙ + c ∈ A[x]`.
* `familyτ Ω n : Spec A[x] ⟶ 𝔸¹_Ω`: the universal equation `τ = P`.
* `familyFib Ω n a c : 𝔸ⁿ_Ω ⟶ Spec A[x]`: the fibre of `𝒳 ⟶ S` over the `Ω`-point `(a, c)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization MvPolynomial
open Stacks.RingTheory.HomogeneousQuotient Stacks.EtaleCohomology

universe u

namespace ZhangWeilII

attribute [local instance] MvPolynomial.gradedAlgebra

variable (Ω : Type u) [Field Ω] (n : ℕ)

/-- The coordinate ring `A[x₁, …, xₙ]` of `𝒳 = 𝔸ⁿ × S`, where `A = Ω[a₁, …, aₙ, c]`. -/
abbrev AffineRing : Type u := MvPolynomial (Fin n) (ParamRing Ω n)

/-- `A[x₁, …, xₙ]` is an `Ω`-algebra of finite type. -/
instance finiteType_affineRing : Algebra.FiniteType Ω (AffineRing Ω n) :=
  Algebra.FiniteType.trans (S := ParamRing Ω n) inferInstance inferInstance

/-- The isomorphism `A[x₁, …, xₙ] ≃ 𝒜_(z₀)` of the chart `D₊(z₀)`: `xᵢ ↦ zᵢ/z₀`. -/
def chartZero : AffineRing Ω n ≃+* ChartRingZero Ω n :=
  chart₀ (quadForm_isHomogeneous Ω n)

/-- The open immersion `K : 𝒳 = Spec A[x₁, …, xₙ] ⟶ 𝒳̄`, the chart `D₊(z₀)` of the universal
quadric. -/
def familyK : Spec (.of (AffineRing Ω n)) ⟶ Xbar Ω n :=
  Spec.map (CommRingCat.ofHom (chartZero Ω n).symm.toRingHom) ≫ ιZero Ω n

/-- `K` is an open immersion. -/
instance isOpenImmersion_familyK : IsOpenImmersion (familyK Ω n) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (chartZero Ω n).symm.toRingHom)) :=
    ⟨Spec.map (CommRingCat.ofHom (chartZero Ω n).toRingHom), by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      simp, by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      simp⟩
  unfold familyK
  infer_instance

/-- The projection `pr_x : 𝒳 = 𝔸ⁿ × S ⟶ 𝔸ⁿ_Ω`, given by the inclusion `Ω[x] ⊆ A[x]`. -/
def familyPrx : Spec (.of (AffineRing Ω n)) ⟶ Spec (.of (MvPolynomial (Fin n) Ω)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap Ω (ParamRing Ω n))))

/-- The universal polynomial `P = Q(x) + a₁x₁ + ⋯ + aₙxₙ + c ∈ A[x₁, …, xₙ]`: its value at the
`Ω`-point `(a, c)` of `S` is the polynomial `sectionPoly a c` of Construction 2.5. -/
def universalPoly : AffineRing Ω n :=
  sectionPoly (fun i : Fin n => (X i.castSucc : ParamRing Ω n)) (X (Fin.last n))

/-- The universal equation `τ = P : 𝒳 ⟶ 𝔸¹_Ω`. -/
def familyτ : Spec (.of (AffineRing Ω n)) ⟶ Purity.affineLine Ω :=
  Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval (R := Ω) fun _ : ULift.{u} (Fin 1) => universalPoly Ω n).toRingHom) ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of Ω)).inv

/-- The fibre of `𝒳 ⟶ S` over the `Ω`-point `(a, c)` of `S`: the morphism
`𝔸ⁿ_Ω ⟶ 𝒳 = 𝔸ⁿ × S`, `x ↦ (x, a, c)`. -/
def familyFib (a : Fin n → Ω) (c : Ω) :
    Spec (.of (MvPolynomial (Fin n) Ω)) ⟶ Spec (.of (AffineRing Ω n)) :=
  Spec.map (CommRingCat.ofHom
    (MvPolynomial.map (MvPolynomial.eval (Fin.snoc a c : Fin (n + 1) → Ω))))

end ZhangWeilII
