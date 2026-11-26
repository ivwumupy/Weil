module

public import ZhangWeilII.LinearAlgebra.Weights

/-!
# The long exact sequence (†), weak Lefschetz, and Lemma 2.1

This file formalizes, at the level of vector spaces with endomorphisms, the cohomological
formalism of Section 2 of D. Zhang, *On an elementary proof of Weil II*.

## The exact sequence (†)

Let `𝒢` be a lisse sheaf on `𝔸ⁿ`, let `i : Y → 𝔸ⁿ` be a smooth hypersurface and `j` the inclusion
of its complement. Relative purity `i^! 𝒢 ≃ i^* 𝒢[-2](-1)` and the triangle
`i_* i^! 𝒢 → 𝒢 → Rj_* j^* 𝒢` give the long exact sequence

`0 → Hⁿ_c(𝔸ⁿ; 𝒢) → Hⁿ_c(𝔸ⁿ; Rj_*j^*𝒢) → Hⁿ⁻¹_c(Y; i^*𝒢(-1)) → Hⁿ⁺¹_c(𝔸ⁿ; 𝒢) → ⋯`   (†)

which begins at `Hⁿ_c` by Artin's vanishing theorem and Poincaré duality. All maps commute with
the geometric Frobenius.

A `GysinSequence A B FA FB` is such a sequence, written with the indexing of the display (†):

* `A i = H^{n+i}_c(𝔸ⁿ; 𝒢)` with Frobenius `FA i`,
* `B i = H^{n-1+i}_c(Y; i^*𝒢(-1))` with Frobenius `FB i`,
* `M i = H^{n+i}_c(𝔸ⁿ; Rj_*j^*𝒢)` with Frobenius `F i`,

and maps `α i : A i → M i`, `β i : M i → B i`, `γ i : B i → A (i + 1)` (the Gysin map), so that

`0 → A 0 → M 0 → B 0 → A 1 → M 1 → B 1 → A 2 → ⋯`

is exact. The outer terms `A`, `B` are parameters; the groups `M` and the maps are the data.

## Main definitions

* `ZhangWeilII.GysinSequence`: the exact sequence (†).
* `ZhangWeilII.GysinSequence.WeakLefschetz`: **Definition 2.3**, `H^e_c(𝔸ⁿ; Rj_*j^*𝒢) = 0` for
  all `e ≠ n`.
* `ZhangWeilII.GysinSequence.pow`: the same sequence with all Frobenius endomorphisms replaced
  by their `m`-th powers.

## Main results

* `GysinSequence.weakLefschetz_iff`: the criterion of Definition 2.3: weak Lefschetz holds if and
  only if the Gysin map `H^{n-1+e}_c(Y; i^*𝒢(-1)) → H^{n+1+e}_c(𝔸ⁿ; 𝒢)` is surjective for `e = 0`
  and bijective for `e > 0`.
* `GysinSequence.sum_trace_eq`: additivity of alternating sums of traces along (†).
* `GysinSequence.hasWeightsLE_of_norm_trace_pow_le`: **Lemma 2.1**.
-/

@[expose] public section

namespace ZhangWeilII

open Finset

universe v

variable {K : Type*} [Field K]

/-- A long exact sequence of the shape (†),

`0 → A 0 → M 0 → B 0 → A 1 → M 1 → B 1 → A 2 → ⋯`,

of vector spaces with compatible endomorphisms. In the paper `A i = H^{n+i}_c(𝔸ⁿ; 𝒢)`,
`M i = H^{n+i}_c(𝔸ⁿ; Rj_*j^*𝒢)` and `B i = H^{n-1+i}_c(Y; i^*𝒢(-1))` for a lisse sheaf `𝒢` on
`𝔸ⁿ` and a smooth hypersurface `i : Y → 𝔸ⁿ` with complement `j`; the endomorphisms are the
geometric Frobenius, and `γ` is the Gysin map. -/
structure GysinSequence (A B : ℕ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]
    (FA : ∀ i, Module.End K (A i)) (FB : ∀ i, Module.End K (B i)) where
  /-- The middle terms: `M i = H^{n+i}_c(𝔸ⁿ; Rj_*j^*𝒢)`. -/
  M : ℕ → Type v
  [addCommGroup : ∀ i, AddCommGroup (M i)]
  [module : ∀ i, Module K (M i)]
  /-- The Frobenius endomorphism of `M i`. -/
  F : ∀ i, Module.End K (M i)
  /-- The map `H^{n+i}_c(𝔸ⁿ; 𝒢) → H^{n+i}_c(𝔸ⁿ; Rj_*j^*𝒢)`. -/
  α : ∀ i, A i →ₗ[K] M i
  /-- The map `H^{n+i}_c(𝔸ⁿ; Rj_*j^*𝒢) → H^{n-1+i}_c(Y; i^*𝒢(-1))`. -/
  β : ∀ i, M i →ₗ[K] B i
  /-- The Gysin map `H^{n-1+i}_c(Y; i^*𝒢(-1)) → H^{n+1+i}_c(𝔸ⁿ; 𝒢)`. -/
  γ : ∀ i, B i →ₗ[K] A (i + 1)
  α_comp : ∀ i, α i ∘ₗ FA i = F i ∘ₗ α i
  β_comp : ∀ i, β i ∘ₗ F i = FB i ∘ₗ β i
  γ_comp : ∀ i, γ i ∘ₗ FB i = FA (i + 1) ∘ₗ γ i
  /-- The sequence begins at `Hⁿ_c`: the first map is injective. -/
  injective_α_zero : Function.Injective (α 0)
  exact_α_β : ∀ i, Function.Exact (α i) (β i)
  exact_β_γ : ∀ i, Function.Exact (β i) (γ i)
  exact_γ_α : ∀ i, Function.Exact (γ i) (α (i + 1))

namespace GysinSequence

attribute [instance] GysinSequence.addCommGroup GysinSequence.module

variable {A B : ℕ → Type v} [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]
  {FA : ∀ i, Module.End K (A i)} {FB : ∀ i, Module.End K (B i)}

/-- The middle terms of (†) are finite-dimensional if the outer terms are. -/
instance finiteDimensional_M (S : GysinSequence A B FA FB) [∀ i, FiniteDimensional K (A i)]
    [∀ i, FiniteDimensional K (B i)] (i : ℕ) : FiniteDimensional K (S.M i) :=
  -- `A i → M i → B i` is exact, and the outer terms are noetherian
  IsNoetherian.iff_fg.mp
    (isNoetherian_of_range_eq_ker (S.α i) (S.β i) (S.exact_α_β i).linearMap_ker_eq.symm)

/-- The middle terms of (†) vanish in the degrees where the outer terms vanish. -/
theorem subsingleton_M (S : GysinSequence A B FA FB) (i : ℕ) [Subsingleton (A i)]
    [Subsingleton (B i)] : Subsingleton (S.M i) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨a, rfl⟩ := (S.exact_α_β i x).mp (Subsingleton.elim _ _)
  rw [Subsingleton.elim a 0, map_zero]

/-! ### Definition 2.3: weak Lefschetz -/

/-- **Definition 2.3.** The *weak Lefschetz theorem* holds for the pair `(Y, 𝒢)` if
`H^e_c(𝔸ⁿ; Rj_*j^*𝒢) = 0` for all `e ≠ n`. (For `e < n` this is automatic, since the sequence
(†) begins at `Hⁿ_c`; with the indexing of (†) the condition is `M i = 0` for all `i ≠ 0`.) -/
def WeakLefschetz (S : GysinSequence A B FA FB) : Prop :=
  ∀ i, i ≠ 0 → Subsingleton (S.M i)

/-- The middle term `M (i + 1)` of (†) vanishes if and only if the Gysin map `γ i` is surjective
and the Gysin map `γ (i + 1)` is injective. -/
theorem subsingleton_M_succ_iff (S : GysinSequence A B FA FB) (i : ℕ) :
    Subsingleton (S.M (i + 1)) ↔
      Function.Surjective (S.γ i) ∧ Function.Injective (S.γ (i + 1)) := by
  constructor
  · intro h
    -- exactness at `A (i + 1)` and at `B (i + 1)`
    refine ⟨fun a ↦ (S.exact_γ_α i a).mp (Subsingleton.elim _ _), ?_⟩
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨x, rfl⟩ := (S.exact_β_γ (i + 1) b).mp hb
    rw [Subsingleton.elim x 0, map_zero]
  · rintro ⟨hsurj, hinj⟩
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    -- `β (i + 1) = 0` since `γ (i + 1)` is injective, and `α (i + 1) = 0` since `γ i` is
    -- surjective; conclude by exactness at `M (i + 1)`
    have hβ : S.β (i + 1) x = 0 :=
      hinj (by rw [(S.exact_β_γ (i + 1)).apply_apply_eq_zero, map_zero])
    obtain ⟨a, rfl⟩ := (S.exact_α_β (i + 1) x).mp hβ
    obtain ⟨b, rfl⟩ := hsurj a
    exact (S.exact_γ_α i).apply_apply_eq_zero b

/-- The criterion of **Definition 2.3**: weak Lefschetz holds for `(Y, 𝒢)` if and only if the
Gysin map `H^{n-1+e}_c(Y; i^*𝒢(-1)) → H^{n+1+e}_c(𝔸ⁿ; 𝒢)` is surjective for `e = 0` and bijective
for `e > 0`. -/
theorem weakLefschetz_iff (S : GysinSequence A B FA FB) :
    S.WeakLefschetz ↔
      Function.Surjective (S.γ 0) ∧ ∀ i, 0 < i → Function.Bijective (S.γ i) := by
  -- weak Lefschetz says that `γ i` is surjective and `γ (i + 1)` is injective for all `i`
  have key : S.WeakLefschetz ↔
      ∀ i, Function.Surjective (S.γ i) ∧ Function.Injective (S.γ (i + 1)) :=
    (Nat.forall_ne_zero_iff _).trans (forall_congr' S.subsingleton_M_succ_iff)
  rw [key]
  constructor
  · intro h
    refine ⟨(h 0).1, fun i hi ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi.ne'
    exact ⟨(h j).2, (h (j + 1)).1⟩
  · rintro ⟨h0, h⟩ i
    refine ⟨?_, (h (i + 1) i.succ_pos).1⟩
    rcases i.eq_zero_or_pos with rfl | hi
    · exact h0
    · exact (h i hi).2

/-! ### Powers of Frobenius -/

/-- The sequence (†) with every Frobenius endomorphism replaced by its `m`-th power. -/
def pow (S : GysinSequence A B FA FB) (m : ℕ) :
    GysinSequence A B (fun i => FA i ^ m) (fun i => FB i ^ m) where
  M := S.M
  F i := S.F i ^ m
  α := S.α
  β := S.β
  γ := S.γ
  α_comp i := (Module.End.commute_pow_left_of_commute (S.α_comp i).symm m).symm
  β_comp i := (Module.End.commute_pow_left_of_commute (S.β_comp i).symm m).symm
  γ_comp i := (Module.End.commute_pow_left_of_commute (S.γ_comp i).symm m).symm
  injective_α_zero := S.injective_α_zero
  exact_α_β := S.exact_α_β
  exact_β_γ := S.exact_β_γ
  exact_γ_α := S.exact_γ_α

/-! ### Alternating sums of traces -/

/-- If `f ∘ φ = ψ ∘ f`, then the kernel of `f` is stable under `φ`. -/
private theorem apply_mem_ker_of_comp_eq {U V : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] {f : U →ₗ[K] V} {φ : Module.End K U} {ψ : Module.End K V}
    (h : f ∘ₗ φ = ψ ∘ₗ f) (x : U) (hx : x ∈ LinearMap.ker f) : φ x ∈ LinearMap.ker f := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [show f (φ x) = ψ (f x) from congr($h x), hx, map_zero]

/-- For linear maps `f : U → V` and `g : V → W` which are exact at `V` and compatible with
endomorphisms `φ` of `U`, `ψ` of `V` and `χ` of `W`, the trace of `φ` is the sum of the traces of
`φ` on `ker f` and of `ψ` on `ker g`: this is the additivity of the trace in the short exact
sequence `0 → ker f → U → ker g → 0`. -/
private theorem trace_eq_trace_ker_add_trace_ker {U V W : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] {f : U →ₗ[K] V} {g : V →ₗ[K] W} (hfg : Function.Exact f g)
    {φ : Module.End K U} {ψ : Module.End K V} {χ : Module.End K W}
    (h₁ : f ∘ₗ φ = ψ ∘ₗ f) (h₂ : g ∘ₗ ψ = χ ∘ₗ g) :
    LinearMap.trace K U φ =
      LinearMap.trace K (LinearMap.ker f) (φ.restrict (apply_mem_ker_of_comp_eq h₁)) +
        LinearMap.trace K (LinearMap.ker g) (ψ.restrict (apply_mem_ker_of_comp_eq h₂)) := by
  have hf : ∀ x, f x ∈ LinearMap.ker g := hfg.apply_apply_eq_zero
  refine trace_eq_add_of_exact (f := (LinearMap.ker f).subtype)
    (g := f.codRestrict (LinearMap.ker g) hf) (Submodule.subtype_injective _) ?_ ?_ ?_ ?_
  · rw [LinearMap.exact_iff, LinearMap.ker_codRestrict, Submodule.range_subtype]
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := (hfg y).mp hy
    exact ⟨x, rfl⟩
  · ext x
    simp
  · ext x
    simpa using congr($h₁ x)

/- The hypothesis `hB` is not needed: the proof below only uses the vanishing of `A N`. It is
kept so that `N` is a bound for all the outer terms of (†), and the linters for unused variables
and unused arguments are disabled. -/
set_option linter.unusedVariables false in
/-- Additivity of the alternating sums of traces along the exact sequence (†). Here `N` is any
bound beyond which the outer terms vanish. In terms of cohomological degrees this reads
`∑_e (-1)^e Tr(F | H^e_c(𝔸ⁿ; Rj_*j^*𝒢)) =
  ∑_e (-1)^e Tr(F | H^e_c(𝔸ⁿ; 𝒢)) - ∑_e (-1)^e Tr(F | H^e_c(Y; i^*𝒢(-1)))`,
since `B i` sits in degree `n - 1 + i`. -/
@[nolint unusedArguments]
theorem sum_trace_eq (S : GysinSequence A B FA FB) [∀ i, FiniteDimensional K (A i)]
    [∀ i, FiniteDimensional K (B i)] (N : ℕ) (hA : ∀ i, N ≤ i → Subsingleton (A i))
    (hB : ∀ i, N ≤ i → Subsingleton (B i)) :
    ∑ i ∈ range N, (-1 : K) ^ i * LinearMap.trace K (S.M i) (S.F i) =
      ∑ i ∈ range N, (-1 : K) ^ i * LinearMap.trace K (A i) (FA i) +
        ∑ i ∈ range N, (-1 : K) ^ i * LinearMap.trace K (B i) (FB i) := by
  -- the kernels of `α i`, `β i` and `γ i` are stable under Frobenius
  have hkα i := apply_mem_ker_of_comp_eq (S.α_comp i)
  have hkβ i := apply_mem_ker_of_comp_eq (S.β_comp i)
  have hkγ i := apply_mem_ker_of_comp_eq (S.γ_comp i)
  -- the traces of Frobenius on these kernels
  let a : ℕ → K := fun i ↦ LinearMap.trace K (LinearMap.ker (S.α i)) ((FA i).restrict (hkα i))
  let μ : ℕ → K := fun i ↦ LinearMap.trace K (LinearMap.ker (S.β i)) ((S.F i).restrict (hkβ i))
  let b : ℕ → K := fun i ↦ LinearMap.trace K (LinearMap.ker (S.γ i)) ((FB i).restrict (hkγ i))
  -- additivity of the trace in the short exact sequences `0 → ker α_i → A_i → ker β_i → 0`,
  -- `0 → ker β_i → M_i → ker γ_i → 0` and `0 → ker γ_i → B_i → ker α_{i+1} → 0`
  have hAi : ∀ i, LinearMap.trace K (A i) (FA i) = a i + μ i := fun i ↦
    trace_eq_trace_ker_add_trace_ker (S.exact_α_β i) (S.α_comp i) (S.β_comp i)
  have hMi : ∀ i, LinearMap.trace K (S.M i) (S.F i) = μ i + b i := fun i ↦
    trace_eq_trace_ker_add_trace_ker (S.exact_β_γ i) (S.β_comp i) (S.γ_comp i)
  have hBi : ∀ i, LinearMap.trace K (B i) (FB i) = b i + a (i + 1) := fun i ↦
    trace_eq_trace_ker_add_trace_ker (S.exact_γ_α i) (S.γ_comp i) (S.α_comp (i + 1))
  -- `ker α_0` is trivial since `α 0` is injective, and `ker α_N` is trivial since `A N = 0`
  have ha : ∀ i, Subsingleton (LinearMap.ker (S.α i)) → a i = 0 := fun i _ ↦ by
    simp only [a, Subsingleton.elim ((FA i).restrict (hkα i)) 0, map_zero]
  have ha0 : a 0 = 0 :=
    ha 0 (Submodule.subsingleton_iff_eq_bot.mpr (LinearMap.ker_eq_bot.mpr S.injective_α_zero))
  have haN : a N = 0 := ha N (have := hA N le_rfl; inferInstance)
  -- the alternating sum telescopes
  calc ∑ i ∈ range N, (-1 : K) ^ i * LinearMap.trace K (S.M i) (S.F i)
    _ = ∑ i ∈ range N, ((-1 : K) ^ i * LinearMap.trace K (A i) (FA i) +
          (-1 : K) ^ i * LinearMap.trace K (B i) (FB i) -
          ((-1 : K) ^ i * a i - (-1 : K) ^ (i + 1) * a (i + 1))) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hAi, hMi, hBi]; ring
    _ = ∑ i ∈ range N, (-1 : K) ^ i * LinearMap.trace K (A i) (FA i) +
          ∑ i ∈ range N, (-1 : K) ^ i * LinearMap.trace K (B i) (FB i) -
          ((-1 : K) ^ 0 * a 0 - (-1 : K) ^ N * a N) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_range_sub' (fun i ↦ (-1 : K) ^ i * a i) N]
    _ = _ := by rw [ha0, haN, mul_zero, mul_zero, sub_zero, sub_zero]

/-- The version of `GysinSequence.sum_trace_eq` for the `m`-th powers of Frobenius. -/
theorem sum_trace_pow_eq (S : GysinSequence A B FA FB) [∀ i, FiniteDimensional K (A i)]
    [∀ i, FiniteDimensional K (B i)] (N : ℕ) (hA : ∀ i, N ≤ i → Subsingleton (A i))
    (hB : ∀ i, N ≤ i → Subsingleton (B i)) (m : ℕ) :
    ∑ i ∈ range N, (-1 : K) ^ i * LinearMap.trace K (S.M i) (S.F i ^ m) =
      ∑ i ∈ range N, (-1 : K) ^ i * LinearMap.trace K (A i) (FA i ^ m) +
        ∑ i ∈ range N, (-1 : K) ^ i * LinearMap.trace K (B i) (FB i ^ m) :=
  (S.pow m).sum_trace_eq N hA hB

/-! ### Lemma 2.1 -/

/-- **Lemma 2.1.** If there are a smooth hypersurface `Y` and a constant `C` such that
`|ι Tr(F^m, Hⁿ_c(𝔸ⁿ; Rj_*j^*𝒢))| ≤ C (q^m)^{W/2}` for all `m ≥ 1`, then `Hⁿ_c(𝔸ⁿ; 𝒢)` has weights
`≤ W`. (In the paper `𝒢 = ℰ^{⊠n}` and `W = n(w+1)+3`.)

The proof is the one of the paper: the power series argument
(`hasWeightsLE_of_norm_trace_pow_le`) bounds the Frobenius eigenvalues on
`Hⁿ_c(𝔸ⁿ; Rj_*j^*𝒢)`, and the injection in (†) transfers the bound to `Hⁿ_c(𝔸ⁿ; 𝒢)`. -/
theorem hasWeightsLE_of_norm_trace_pow_le (S : GysinSequence A B FA FB)
    [∀ i, FiniteDimensional K (A i)] [∀ i, FiniteDimensional K (B i)] {ι : K →+* ℂ}
    {q W C : ℝ} (hq : 0 < q)
    (h : ∀ m : ℕ, 1 ≤ m →
      ‖ι (LinearMap.trace K (S.M 0) (S.F 0 ^ m))‖ ≤ C * (q ^ m) ^ (W / 2)) :
    HasWeightsLE ι q W (FA 0) := by
  -- the power series argument bounds the Frobenius eigenvalues on `Hⁿ_c(𝔸ⁿ; Rj_*j^*𝒢)`
  have hM : HasWeightsLE ι q W (S.F 0) := ZhangWeilII.hasWeightsLE_of_norm_trace_pow_le hq h
  -- the injection in (†) transfers the bound to `Hⁿ_c(𝔸ⁿ; 𝒢)`
  exact hM.of_injective S.injective_α_zero (S.α_comp 0)

end GysinSequence

end ZhangWeilII
