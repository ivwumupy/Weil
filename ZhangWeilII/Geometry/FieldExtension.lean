module

public import ZhangWeilII.LinearAlgebra.Weights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicFieldExtension

/-!
# Passing to a finite extension of the ground field

In D. Zhang, *On an elementary proof of Weil II*, after the proof that Proposition 1.5 implies
Theorem 1.1:

> Note that if we pass to a finite extension of `𝔽_q` of degree `d`, both the size of the ground
> field and the absolute values of the Frobenius eigenvalues are raised to the `d`-th power, so
> taking `d`-th roots recovers the bound over `𝔽_q`. In what follows, we will therefore freely pass
> to finite extensions of `𝔽_q`.

Let `X` be a scheme of finite type over a finite field `k` with `p ^ q` elements, `k'` a finite
extension of `k` inside `k̄` with `p ^ (q (m + 1))` elements (so `d = m + 1`), `X' = X ×_k k'` and
`g : X' → X` the projection. The Stacks Project in Lean provides the identification
`Hⁱ_c(X_{k̄}; F) ≃ Hⁱ_c(X'_{k̄}; g⁻¹F)` and shows that it carries the `d`-th power of the Frobenius of
`k` to the Frobenius of `k'`.

## Main results

* `rationalFieldExtensionCohomologyIso_comm`: the identification of the cohomology groups with
  `ℚ_ℓ`-coefficients intertwines `F ^ d` with the Frobenius of `k'`.
* `exists_card_intermediateField`: the cardinality of a finite subextension `k'` of `k̄/k`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

section

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
  (k' : Type u) [Field k'] [Fintype k'] [Algebra k k'] [Module.Finite k k']
  (kbar : Type u) [Field kbar] [Algebra k kbar] [Algebra k' kbar] [IsScalarTower k k' kbar]
  [IsNoetherian X.1] [IsNoetherian (fieldExtensionScheme B X f k').1]
  (F : LAdicSheaf.{u, u + 1} B X ℓ) (i : ℤ)
  (p q : ℕ) [Fact p.Prime] [CharP k p] [CharP k' p]
  (hcard : Fintype.card k = p ^ q) (m : ℕ) (hcard' : Fintype.card k' = p ^ (q * (m + 1)))

omit [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] in
/-- The identification `Hⁱ_c(X_{k̄}; F ⊗ ℚ_ℓ) ≃ Hⁱ_c(X'_{k̄}; g⁻¹F ⊗ ℚ_ℓ)`, for `X' = X ×_k k'` with
`k'` an extension of degree `m + 1` of `k`, carries the `(m + 1)`-st power of the Frobenius of `k`
to the Frobenius of `k'`. -/
theorem rationalFieldExtensionCohomologyIso_comm :
    (LAdicSheaf.rationalFieldExtensionCohomologyIso B X ℓ f j k' kbar F i).hom.hom ∘ₗ
        (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard F
          i).hom ^ (m + 1) =
      (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B (fieldExtensionScheme B X f k') ℓ
          (pullback.snd f (specAlgebraMap k k')) (compactificationFieldBaseChange f j k') kbar p
          (q * (m + 1)) hcard' (LAdicSheaf.inverseImage (fieldExtensionProj B X f k') F) i).hom ∘ₗ
        (LAdicSheaf.rationalFieldExtensionCohomologyIso B X ℓ f j k' kbar F i).hom.hom := by
  have h := congrArg (ModuleCat.extendScalars.{0, 0, u + 1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map
    (LAdicSheaf.fieldExtensionCohomologyIso_comm B X ℓ f j k' kbar F i p q hcard m hcard')
  rw [Functor.map_comp, Functor.map_comp, map_end_pow] at h
  have hl := congrArg ModuleCat.Hom.hom h
  simp only [ModuleCat.hom_comp] at hl
  have hp : ((End.of (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q
      hcard F i)) ^ (m + 1)).asHom.hom =
      (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard F i).hom ^
        (m + 1) := by
    have h₀ := map_pow (ModuleCat.endRingEquiv
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i))
      (End.of
        (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard F i))
      (m + 1)
    simp only [ModuleCat.endRingEquiv_apply] at h₀
    exact h₀
  rw [← hp]
  exact hl

end

/-- A finite subextension `k'` of `k̄/k`, for a finite field `k` with `p ^ q` elements, has
`p ^ (q (m + 1))` elements, where `m + 1 = [k' : k]`. -/
theorem exists_card_intermediateField {k : Type u} [Field k] [Fintype k] {kbar : Type u}
    [Field kbar] [Algebra k kbar] {p q : ℕ} (hcard : Fintype.card k = p ^ q)
    (k' : IntermediateField k kbar) [FiniteDimensional k k'] [Fintype k'] :
    ∃ m : ℕ, Module.finrank k k' = m + 1 ∧ Fintype.card k' = p ^ (q * (m + 1)) := by
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank k k' = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  exact ⟨m, hm, by rw [Module.card_eq_pow_finrank (K := k) (V := k'), hm, hcard, pow_mul]⟩

end ZhangWeilII
