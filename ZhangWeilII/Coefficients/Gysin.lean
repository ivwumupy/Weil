module

public import ZhangWeilII.Cohomology.GysinSequence
public import Mathlib.RingTheory.Localization.Defs

/-!
# The Gysin criterion with coefficients in a field

Definition 2.3 of the paper characterizes weak Lefschetz using the Gysin maps
alone. For the trace argument one may replace the middle group in degree
`d` by the direct sum of `A 0` and the kernel of the first Gysin map.
These two groups are the graded pieces of its Frobenius-stable filtration.
This construction works over the chosen coefficient field.
-/

@[expose] public noncomputable section

namespace ZhangWeilII.GysinSequence

universe u v

variable {E : Type u} [Field E] {A B : ℕ → Type v}
  [∀ i, AddCommGroup (A i)] [∀ i, Module E (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module E (B i)]
  {FA : ∀ i, Module.End E (A i)} {FB : ∀ i, Module.End E (B i)}
  (γ : ∀ i, B i →ₗ[E] A (i + 1))
  (comm : ∀ i, γ i ∘ₗ FB i = FA (i + 1) ∘ₗ γ i)

private def kerFrobenius (i : ℕ) : Module.End E (LinearMap.ker (γ i)) :=
  (FB i).restrict fun x hx => by
    change γ i (FB i x) = 0
    exact (LinearMap.congr_fun (comm i) x).trans (by
      change FA (i + 1) (γ i x) = 0
      rw [show γ i x = 0 from hx, map_zero])

include comm in
/-- The filtration of the only surviving middle group of (†), encoded by its graded pieces. -/
theorem exists_weakLefschetz_of_gysin
    (h₀ : Function.Surjective (γ 0)) (hs : ∀ i, Function.Bijective (γ (i + 1))) :
    ∃ S : GysinSequence A B FA FB, S.WeakLefschetz := by
  let M : ℕ → Type v
    | 0 => A 0 × LinearMap.ker (γ 0)
    | _ + 1 => PUnit
  let : ∀ i, AddCommGroup (M i) := fun i => by cases i <;> dsimp [M] <;> infer_instance
  let : ∀ i, Module E (M i) := fun i => by cases i <;> dsimp [M] <;> infer_instance
  let F : ∀ i, Module.End E (M i)
    | 0 => (FA 0).prodMap (kerFrobenius γ comm 0)
    | _ + 1 => 0
  let α : ∀ i, A i →ₗ[E] M i
    | 0 => LinearMap.inl E _ _
    | _ + 1 => 0
  let β : ∀ i, M i →ₗ[E] B i
    | 0 => (LinearMap.ker (γ 0)).subtype ∘ₗ LinearMap.snd E _ _
    | _ + 1 => 0
  refine ⟨{
    M := M
    F := F
    α := α
    β := β
    γ := γ
    α_comp := ?_
    β_comp := ?_
    γ_comp := comm
    injective_α_zero := ?_
    exact_α_β := ?_
    exact_β_γ := ?_
    exact_γ_α := ?_ }, ?_⟩
  · rintro (_ | i)
    · apply LinearMap.ext
      intro x
      exact Prod.ext rfl (map_zero (kerFrobenius γ comm 0)).symm
    · exact Subsingleton.elim _ _
  · rintro (_ | i)
    · exact LinearMap.ext fun _ => rfl
    · exact LinearMap.ext fun _ => (map_zero (FB _)).symm
  · exact fun _ _ h => congrArg Prod.fst h
  · rintro (_ | i)
    · rintro ⟨a, b⟩
      change (b : B 0) = 0 ↔ ∃ x : A 0, (x, (0 : LinearMap.ker (γ 0))) = (a, b)
      constructor
      · intro hb
        exact ⟨a, Prod.ext rfl (Subtype.ext hb.symm)⟩
      · rintro ⟨x, hx⟩
        exact congrArg Subtype.val (congrArg Prod.snd hx).symm
    · intro x
      exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩
  · rintro (_ | i)
    · intro b
      exact ⟨fun hb => ⟨(0, ⟨b, hb⟩), rfl⟩, fun ⟨⟨_, z⟩, hz⟩ => hz ▸ z.property⟩
    · intro b
      constructor
      · intro hb
        exact ⟨0, (hs i).1 (by simpa using hb.symm)⟩
      · rintro ⟨x, rfl⟩
        exact map_zero _
  · intro i x
    exact ⟨fun _ => (by cases i with
      | zero => exact h₀ x
      | succ i => exact (hs i).2 x), fun _ => rfl⟩
  · rintro (_ | i) hi
    · contradiction
    · exact inferInstanceAs (Subsingleton PUnit)

section Localization

variable {K O : Type*} [Field K] [CommRing O] [Algebra O E]
  (S : Submonoid O) [IsLocalization S E]
  [∀ i, Module K (A i)] [∀ i, Module K (B i)]

include S in
/-- Definition 2.3 over a localized coefficient field. Equivariance of the rational
Gysin maps under the integral action suffices, since denominators act invertibly. -/
theorem exists_weakLefschetz_of_integral_action
    (FK : ∀ i, Module.End K (A i)) (GK : ∀ i, Module.End K (B i))
    (T : GysinSequence A B FK GK) (hT : T.WeakLefschetz)
    (hA : ∀ i x, FA i x = FK i x) (hB : ∀ i x, FB i x = GK i x)
    (hγ : ∀ i (o : O) x, T.γ i (algebraMap O E o • x) = algebraMap O E o • T.γ i x) :
    ∃ U : GysinSequence A B FA FB, U.WeakLefschetz := by
  let γE (i : ℕ) : B i →ₗ[E] A (i + 1) := {
    toFun := T.γ i
    map_add' := (T.γ i).map_add
    map_smul' := by
      intro e x
      obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj S e
      have hs : algebraMap O E s.val ≠ 0 := (IsLocalization.map_units E s).ne_zero
      apply (smul_right_injective _ hs)
      change algebraMap O E s.val • T.γ i (e • x) = algebraMap O E s.val • (e • T.γ i x)
      rw [← hγ i s.val, smul_smul, smul_smul, mul_comm _ e, ha, hγ] }
  have hcomm i : γE i ∘ₗ FB i = FA (i + 1) ∘ₗ γE i := by
    ext x
    change T.γ i (FB i x) = FA (i + 1) (T.γ i x)
    rw [hA, hB]
    exact LinearMap.congr_fun (T.γ_comp i) x
  obtain ⟨h₀, hs⟩ := T.weakLefschetz_iff.mp hT
  exact exists_weakLefschetz_of_gysin γE hcomm h₀ fun i => hs _ i.succ_pos

end Localization

end ZhangWeilII.GysinSequence
