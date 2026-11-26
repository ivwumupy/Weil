module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RestrictScalarsRepContinuity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusElementBaseChange

/-! # Transport of a coefficient representation to a different geometric base point -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius Matrix

universe u

namespace ZhangWeilII.Coefficients

variable {X : Scheme.{u}} [ConnectedSpace X] {x : GeometricPoint X} (x' : GeometricPoint X)
  {E : Type*} [Field E] {r : ℕ} (ρ : EtaleFundamentalGroup X x →* GL (Fin r) E)

/-- Transport the monodromy representation to the base point `x'` along an étale path. -/
def rebaseRep : EtaleFundamentalGroup X x' →* GL (Fin r) E :=
  ρ.comp (etaleFundamentalGroupMulEquiv
    (nonempty_finiteEtaleFiberFunctorIso X x' x).some).toMonoidHom

/-- Transport along an étale path preserves continuity after restriction of scalars. -/
theorem continuous_rebaseRep {F : Type*} [Field F] [Algebra F E] {d : ℕ}
    (b : Module.Basis (Fin d) F E) [TopologicalSpace F] [IsTopologicalRing F]
    (hρ : Continuous (restrictScalarsRep b ρ)) :
    Continuous (restrictScalarsRep b (rebaseRep x' ρ)) :=
  hρ.comp (continuous_etaleFundamentalGroupMulEquiv
    (nonempty_finiteEtaleFiberFunctorIso X x' x).some)

variable {k : Type u} [Field k] [Finite k] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]

/-- Changing the base point transports a geometric Frobenius element to a conjugate of the
chosen geometric Frobenius element at the new base point. -/
theorem exists_rebase_geometricFrobeniusFamily_eq_conj
    (s : finiteEtaleFiberFunctor x' ≅ finiteEtaleFiberFunctor x) (y : closedPoints X) :
    ∃ a : EtaleFundamentalGroup X x,
      etaleFundamentalGroupMulEquiv s (geometricFrobeniusFamily f x' y) =
        a * geometricFrobeniusFamily f x y * a⁻¹ := by
  have := finite_residueField f y.1 y.2
  let t := (nonempty_finiteEtaleFiberFunctorIso X (geometricPointAt X y.1) x).some
  let t' := (nonempty_finiteEtaleFiberFunctorIso X (geometricPointAt X y.1) x').some
  let a : EtaleFundamentalGroup X x := Aut.of (t.symm ≪≫ t' ≪≫ s)
  have hpath : t' ≪≫ s = t ≪≫ a.asIso := by
    change _ = t ≪≫ t.symm ≪≫ t' ≪≫ s
    rw [Iso.self_symm_id_assoc]
  have h : etaleFundamentalGroupMulEquiv s (frobeniusDataOfPath x' y t').element =
      a * (frobeniusDataOfPath x y t).element * a⁻¹ := by
    let L : EtaleFundamentalGroup X (geometricPointAt X y.1) :=
      (frobeniusDataOfPath x y t).localElement
    change etaleFundamentalGroupMulEquiv s (etaleFundamentalGroupMulEquiv t' L) = _
    rw [← etaleFundamentalGroupMulEquiv_trans, hpath]
    exact (frobeniusDataOfPath x y t).element_path_trans a
  refine ⟨a, ?_⟩
  change etaleFundamentalGroupMulEquiv s (frobeniusDataOfPath x' y t').element⁻¹ =
    a * (frobeniusDataOfPath x y t).element⁻¹ * a⁻¹
  rw [map_inv, h]
  simp [mul_assoc]

/-- All powers of the local geometric Frobenius have the same trace after base-point transport. -/
theorem trace_rebaseRep_frobenius_pow (y : closedPoints X) (m : ℕ) :
    ((rebaseRep x' ρ (geometricFrobeniusFamily f x' y)).val ^ m).trace =
      ((ρ (geometricFrobeniusFamily f x y)).val ^ m).trace := by
  let s := (nonempty_finiteEtaleFiberFunctorIso X x' x).some
  obtain ⟨a, ha⟩ := exists_rebase_geometricFrobeniusFamily_eq_conj x' f s y
  change ((ρ (etaleFundamentalGroupMulEquiv s (geometricFrobeniusFamily f x' y))).val ^ m).trace = _
  rw [← Units.val_pow_eq_pow_val, ← map_pow, ha, conj_pow, map_mul, map_mul, map_inv, map_pow]
  exact Matrix.trace_units_conj (ρ a) _

/-- A representation pulled back along `f`, using an étale path from the image of `x`
to the base point of `ρ`. -/
def pullbackRep {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y] (f : X ⟶ Y)
    (x : GeometricPoint X) {y : GeometricPoint Y} (ρ : EtaleFundamentalGroup Y y →* GL (Fin r) E) :
    EtaleFundamentalGroup X x →* GL (Fin r) E :=
  (rebaseRep (x.map f) ρ).comp (etaleFundamentalGroupMap f x).toMonoidHom

end ZhangWeilII.Coefficients
