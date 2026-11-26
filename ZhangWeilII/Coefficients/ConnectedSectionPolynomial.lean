module

public import ZhangWeilII.Geometry.Hyperplane
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-! Absolute irreducibility of the general hyperplane section in Construction 2.5. -/

@[expose] public noncomputable section

namespace ZhangWeilII

open MvPolynomial

private theorem sectionPoly_split {k : Type*} [Field k] {m : ℕ}
    (a : Fin (m + 2) → k) (c : k) :
    sectionPoly a c = (X (0 : Fin (m + 1)).succ + C (a 0)) * X 0 +
      rename Fin.succ (sectionPoly (fun i => a i.succ) c) := by
  simp only [sectionPoly_eq, map_add, map_sum, map_mul, rename_C, rename_X,
    pathForm_succ]
  rw [Fin.sum_univ_succ (f := fun i : Fin (m + 1) =>
    (X i.castSucc : MvPolynomial (Fin (m + 2)) k) * X i.succ)]
  rw [Fin.sum_univ_succ (f := fun i : Fin (m + 2) =>
    (C (a i) : MvPolynomial (Fin (m + 2)) k) * X i)]
  simp only [Fin.castSucc_zero, Fin.succ_castSucc]
  ring

/-- On the coefficient open `c ≠ a₁a₂`, the hyperplane section is irreducible. This
argument applies over every field, including after extension of the coefficients. -/
theorem irreducible_sectionPoly {k : Type*} [Field k] {m : ℕ}
    (a : Fin (m + 2) → k) (c : k) (hc : c ≠ a 0 * a 1) :
    Irreducible (sectionPoly a c) := by
  classical
  let j : Fin (m + 2) := (0 : Fin (m + 1)).succ
  have hj : j ≠ 0 := Fin.succ_ne_zero _
  have hf : Irreducible (X j + C (a 0) : MvPolynomial (Fin (m + 2)) k) := by
    simpa using irreducible_mul_X_add (1 : MvPolynomial (Fin (m + 2)) k) (C (a 0)) j
      one_ne_zero (by simp) (by simp) isRelPrime_one_left
  rw [sectionPoly_split]
  apply irreducible_mul_X_add _ _ 0 hf.ne_zero
  · intro h
    simpa [hj.symm] using vars_add_subset _ _ h
  · intro h
    obtain ⟨i, _, hi⟩ := mem_vars_rename _ _ h
    exact Fin.succ_ne_zero _ hi
  · apply hf.isRelPrime_iff_not_dvd.mpr
    rintro ⟨t, ht⟩
    let x : Fin (m + 2) → k := Fin.cons 0 (Fin.cons (-a 0) 0)
    have hev := congrArg (eval x) ht
    have htail : x ∘ Fin.succ = Fin.cons (-a 0) 0 := by ext i; simp [x]
    rw [eval_rename, htail, eval_sectionPoly] at hev
    simp [sectionFn, pathForm_succ, Fin.sum_univ_succ, x, j] at hev
    apply hc
    linear_combination hev

/-- Construction 2.5 with a geometrically irreducible section. Shrinking the given
coefficient open by `c ≠ a₁a₂` gives one finite extension and one section whose equation
stays irreducible after every coefficient extension. -/
theorem exists_smooth_absolutelyIrreducible_section (k K : Type u) [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] [Algebra.IsAlgebraic k K] (n : ℕ) (hn : 2 ≤ n)
    (D : MvPolynomial (Fin (n + 1)) K) (hD : D ≠ 0) :
    ∃ (k' : IntermediateField k K) (_ : FiniteDimensional k k') (a : Fin n → k') (c : k'),
      eval (fun i => ((Fin.snoc a c : Fin (n + 1) → k') i : K)) D ≠ 0 ∧
      IsSmoothHypersurface (sectionPoly a c) ∧
      Irreducible (sectionPoly a c) ∧
      ∀ (L : Type u) [Field L] [Algebra k' L],
        Irreducible (MvPolynomial.map (algebraMap k' L) (sectionPoly a c)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let T : MvPolynomial (Fin (m + 2 + 1)) K :=
    X (Fin.last (m + 2)) - X (0 : Fin (m + 2)).castSucc * X (1 : Fin (m + 2)).castSucc
  have hT : T ≠ 0 := by
    intro hz
    have he := congrArg (eval (Fin.snoc (0 : Fin (m + 2) → K) 1)) hz
    simp [T] at he
  obtain ⟨k', hk', a, c, hDT, hs⟩ :=
    exists_smooth_section k K (m + 2) (D * T) (mul_ne_zero hD hT)
  rw [map_mul, mul_ne_zero_iff] at hDT
  have hc : c ≠ a 0 * a 1 := by
    intro he
    apply hDT.2
    simp only [T, map_sub, map_mul, eval_X, Fin.snoc_last, Fin.snoc_castSucc, he,
      IntermediateField.coe_mul, sub_self]
  refine ⟨k', hk', a, c, hDT.1, hs, irreducible_sectionPoly a c hc, ?_⟩
  intro L _ _
  rw [map_sectionPoly]
  apply irreducible_sectionPoly
  simpa only [← map_mul, ne_eq, (algebraMap k' L).injective.eq_iff] using hc

end ZhangWeilII
