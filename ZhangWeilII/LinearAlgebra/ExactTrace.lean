module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Characteristic polynomials and traces in a short exact sequence

For three compatible endomorphisms, a choice of bases presents the middle one by a
block triangular matrix. The characteristic polynomial factors and the trace is additive. -/

@[expose] public section

namespace ZhangWeilII

open Polynomial

variable {K : Type*} [Field K]

section ShortExact

variable {V' V V'' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V''] [Module K V''] [FiniteDimensional K V'']

omit [FiniteDimensional K V'] [FiniteDimensional K V] [FiniteDimensional K V''] in
/-- In a short exact sequence `0 → V' → V → V'' → 0` with compatible endomorphisms, given bases
`b'` of `V'` and `b''` of `V''`, there is a basis of `V` in which the matrix of the middle
endomorphism is block upper triangular, the diagonal blocks being the matrices of the outer
endomorphisms in the bases `b'` and `b''`. -/
theorem exists_basis_toMatrix_eq_fromBlocks_of_exact {ι' ι'' : Type*} [Fintype ι'] [Fintype ι'']
    [DecidableEq ι'] [DecidableEq ι''] (b' : Module.Basis ι' K V') (b'' : Module.Basis ι'' K V'')
    {f : V' →ₗ[K] V} {g : V →ₗ[K] V''}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    {φ' : Module.End K V'} {φ : Module.End K V} {φ'' : Module.End K V''}
    (h₁ : f ∘ₗ φ' = φ ∘ₗ f) (h₂ : g ∘ₗ φ = φ'' ∘ₗ g) :
    ∃ (b : Module.Basis (ι' ⊕ ι'') K V) (B : Matrix ι' ι'' K),
      LinearMap.toMatrix b b φ =
        Matrix.fromBlocks (LinearMap.toMatrix b' b' φ') B 0 (LinearMap.toMatrix b'' b'' φ'') := by
  -- over a field the sequence splits: `e : V ≃ V' × V''` with `f = e⁻¹ ∘ inl` and `g = snd ∘ e`
  obtain ⟨l, hl⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)
  obtain ⟨e, he₁, he₂⟩ := hfg.splitSurjectiveEquiv hf ⟨l, hl⟩
  have hef : ∀ x, e (f x) = (x, 0) := fun x ↦ by rw [he₁]; simp
  have hfe : ∀ x, e.symm (x, 0) = f x := fun x ↦ by rw [he₁]; simp
  have heg : ∀ x, (e x).2 = g x := fun x ↦ by rw [he₂]; simp
  have hge : ∀ y, g (e.symm y) = y.2 := fun y ↦ by rw [he₂]; simp
  have hφf : ∀ x, φ (f x) = f (φ' x) := fun x ↦ (LinearMap.congr_fun h₁ x).symm
  have hgφ : ∀ x, g (φ x) = φ'' (g x) := fun x ↦ LinearMap.congr_fun h₂ x
  -- transport the product basis of `V' × V''` along `e`
  refine ⟨(b'.prod b'').map e.symm, (LinearMap.toMatrix ((b'.prod b'').map e.symm)
    ((b'.prod b'').map e.symm) φ).toBlocks₁₂, ?_⟩
  ext (i | i) (j | j)
  · simp [LinearMap.toMatrix_apply, hfe, hφf, hef]
  · rfl
  · simp [LinearMap.toMatrix_apply, hfe, hφf, hef]
  · simp [LinearMap.toMatrix_apply, heg, hgφ, hge]

/-- In a short exact sequence `0 → V' → V → V'' → 0` with compatible endomorphisms, the
characteristic polynomial of the middle endomorphism is the product of the outer ones. -/
theorem charpoly_eq_mul_of_exact {f : V' →ₗ[K] V} {g : V →ₗ[K] V''}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    {φ' : Module.End K V'} {φ : Module.End K V} {φ'' : Module.End K V''}
    (h₁ : f ∘ₗ φ' = φ ∘ₗ f) (h₂ : g ∘ₗ φ = φ'' ∘ₗ g) :
    φ.charpoly = φ'.charpoly * φ''.charpoly := by
  obtain ⟨b, B, hb⟩ := exists_basis_toMatrix_eq_fromBlocks_of_exact (Module.finBasis K V')
    (Module.finBasis K V'') hf hfg hg h₁ h₂
  rw [← LinearMap.charpoly_toMatrix φ b, hb, Matrix.charpoly_fromBlocks_zero₂₁,
    LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]

/-- The trace of an endomorphism of a finite-dimensional vector space is the negative of the
second-highest coefficient of its characteristic polynomial. -/
theorem trace_eq_neg_charpoly_nextCoeff (φ : Module.End K V) :
    LinearMap.trace K V φ = -φ.charpoly.nextCoeff := by
  rw [LinearMap.trace_eq_matrix_trace K (Module.finBasis K V),
    Matrix.trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix]

/-- Additivity of the trace in a short exact sequence `0 → V' → V → V'' → 0` with compatible
endomorphisms. -/
theorem trace_eq_add_of_exact {f : V' →ₗ[K] V} {g : V →ₗ[K] V''}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    {φ' : Module.End K V'} {φ : Module.End K V} {φ'' : Module.End K V''}
    (h₁ : f ∘ₗ φ' = φ ∘ₗ f) (h₂ : g ∘ₗ φ = φ'' ∘ₗ g) :
    LinearMap.trace K V φ = LinearMap.trace K V' φ' + LinearMap.trace K V'' φ'' := by
  rw [trace_eq_neg_charpoly_nextCoeff φ, trace_eq_neg_charpoly_nextCoeff φ',
    trace_eq_neg_charpoly_nextCoeff φ'', charpoly_eq_mul_of_exact hf hfg hg h₁ h₂,
    φ'.charpoly_monic.nextCoeff_mul φ''.charpoly_monic, neg_add]

end ShortExact

end ZhangWeilII
