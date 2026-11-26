module

public import ZhangWeilII.Coefficients.ConnectedSectionBaseChange
public import ZhangWeilII.Coefficients.ConnectedSectionPolynomial
public import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-! # Geometrically connected sections in Construction 2.5 -/

@[expose] public noncomputable section

open AlgebraicGeometry MvPolynomial

universe u

namespace ZhangWeilII

/-- Every prescribed nonempty principal open of the hyperplane parameters admits
a smooth, geometrically connected section over a finite extension of the ground field.
This applies in every tensor degree used in Proposition 1.5. -/
theorem exists_smooth_geometricallyConnected_section (k K : Type u) [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] [Algebra.IsAlgebraic k K] (n : ℕ) (hn : 2 ≤ n)
    (D : MvPolynomial (Fin (n + 1)) K) (hD : D ≠ 0) :
    ∃ (k' : IntermediateField k K) (_ : FiniteDimensional k k') (a : Fin n → k') (c : k'),
      eval (fun i => ((Fin.snoc a c : Fin (n + 1) → k') i : K)) D ≠ 0 ∧
      IsSmoothHypersurface (sectionPoly a c) ∧
      GeometricallyConnected (hypersurfaceMap k' n (sectionPoly a c)) := by
  obtain ⟨k', hk', a, c, hD', hs, _, hi⟩ :=
    exists_smooth_absolutelyIrreducible_section k K n hn D hD
  exact ⟨k', hk', a, c, hD', hs,
    ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.mpr fun L _ _ =>
      connectedSpace_hypersurface_baseChange_of_irreducible L (hi L)⟩⟩

end ZhangWeilII
