module

public import ZhangWeilII.Kunneth.StepDefs

/-! # The cohomology tower of the integral lattice on the base point -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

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
  [IsNoetherian X.1] {k : Type u} [Field k] [Fintype k]
  (a : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a]
  (ja : CompactificationOf (Over.mk a)) (G : LAdicSheaf.{u, u + 1} B X ℓ)

variable (hG : IsFlatLAdic G) (d : ℕ) (j₀ : CompactificationOf (Over.mk (𝟙 (Spec (.of k)))))
  (kbar : Type u) [Field kbar] [IsAlgClosed kbar] [Algebra k kbar]

/-! ### The tower `Ω` is a strict `ℓ`-adic tower of finite modules, with free levels -/

/-- **The stalks of the sheaves `𝓛_m` at the geometric points of `Spec k` are finite**: they are
finitely generated modules over the finite ring `ℤ/ℓ^(m+1)`. -/
theorem finite_sheafFiber_lattice (s : GeometricPoint (Spec (.of k))) (m : ℕ) :
    Finite (((Scheme.pointSmallEtale s.hom).sheafFiber (A := ModuleCat.{u + 1} ℤ_[ℓ])).obj
      ((lattice B X ℓ a ja G hG d).obj (op m))) := by
  have hfin := finite_sheafFiber_pointSmallEtale _
    (isFiniteTypeLocallyConstant_latticeForm B X ℓ a ja G hG d m) s
  have : Finite (((Scheme.pointSmallEtale s.hom).sheafFiber
      (A := ModuleCat.{u + 1} (ZMod (ℓ ^ (m + 1))))).obj (latticeForm B X ℓ a ja G hG d m)) :=
    Module.finite_of_finite (ZMod (ℓ ^ (m + 1)))
  let e := ((Scheme.pointSmallEtale s.hom).sheafFiber (A := ModuleCat.{u + 1} ℤ_[ℓ])).mapIso
      (latticeFormIso B X ℓ a ja G hG d m).symm ≪≫
    sheafFiberRestrictScalarsIso (PadicInt.toZModPow (p := ℓ) (m + 1)) s
      (latticeForm B X ℓ a ja G hG d m)
  exact Finite.of_equiv (((Scheme.pointSmallEtale s.hom).sheafFiber
      (A := ModuleCat.{u + 1} (ZMod (ℓ ^ (m + 1))))).obj (latticeForm B X ℓ a ja G hG d m))
    e.toLinearEquiv.toEquiv.symm

/-- The modules `Ω_m = H⁰_c(Spec k̄; 𝓛_m)` are finite. -/
theorem finite_latticeModuleTower (m : ℕ) :
    Finite ((latticeModuleTower B X ℓ a ja kbar G hG d j₀).obj (op m)) := by
  have := finite_sheafFiber_lattice B X ℓ a ja G hG d
    (rationalGeometricPoint kbar (inv (𝟙 (Spec (.of k))))) m
  exact Finite.of_equiv _ ((pointCohomologyStalkIso ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar).app
    ((lattice B X ℓ a ja G hG d).obj (op m))).toLinearEquiv.toEquiv.symm

omit [IsAlgClosed kbar] in
/-- The module `Ω_m` is killed by `ℓ^(m+1)`. -/
theorem latticeModuleTower_nsmul_eq_zero (m : ℕ)
    (x : (latticeModuleTower B X ℓ a ja kbar G hG d j₀).obj (op m)) : ℓ ^ (m + 1) • x = 0 :=
  nsmul_eq_zero_of_isStrict (compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0)
    (lattice_isStrict B X ℓ a ja G hG d) m x

/-- The transitions `Ω_{m+1} ⟶ Ω_m` are surjective. -/
theorem surjective_latticeModuleTower_map (m : ℕ) :
    Function.Surjective
      ((latticeModuleTower B X ℓ a ja kbar G hG d j₀).map (homOfLE (Nat.le_succ m)).op) := by
  have := preservesFiniteColimits_compactSupportSheafCohomology_zero ℤ_[ℓ] (𝟙 (Spec (.of k)))
    j₀ kbar
  have := epi_lattice_map B X ℓ a ja G hG d (Nat.le_succ m)
  exact surjective_map_of_epi
    (compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0) _

/-- The kernel of the transition `Ω_{m+1} ⟶ Ω_m` is `ℓ^(m+1) Ω_{m+1}`. -/
theorem exists_eq_nsmul_of_latticeModuleTower_map_eq_zero (m : ℕ)
    (x : (latticeModuleTower B X ℓ a ja kbar G hG d j₀).obj (op (m + 1)))
    (hx : (latticeModuleTower B X ℓ a ja kbar G hG d j₀).map (homOfLE (Nat.le_succ m)).op x = 0) :
    ∃ y, x = ℓ ^ (m + 1) • y := by
  have := preservesFiniteColimits_compactSupportSheafCohomology_zero ℤ_[ℓ] (𝟙 (Spec (.of k)))
    j₀ kbar
  have := preservesFiniteLimits_compactSupportSheafCohomology_zero ℤ_[ℓ] (𝟙 (Spec (.of k)))
    j₀ kbar
  exact exists_eq_nsmul_of_isStrict
    (compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0)
    (lattice_isStrict B X ℓ a ja G hG d) (Nat.le_succ m) x hx

/-- **Under `(V_d)` the module `Ω_m` is free over `ℤ/ℓ^(m+1)`**, in the form
`Stacks.ZModPrimePower.IsPowExact`: an element killed by `ℓ^a`, `a ≤ m + 1`, is a multiple of
`ℓ^(m+1-a)`. -/
theorem isPowExact_latticeModuleTower
    (hV : ∀ (m : ℕ) (i : ℤ), i < d → IsZero ((compactSupportSheafCohomology ℤ_[ℓ] a ja kbar i).obj
      ((LAdicSheaf.padicTower B X ℓ G).obj (op m)))) (m : ℕ) :
    Stacks.ZModPrimePower.IsPowExact ℓ (m + 1)
      ((latticeModuleTower B X ℓ a ja kbar G hG d j₀).obj (op m)) := by
  have := preservesFiniteColimits_compactSupportSheafCohomology_zero ℤ_[ℓ] (𝟙 (Spec (.of k)))
    j₀ kbar
  have := preservesFiniteLimits_compactSupportSheafCohomology_zero ℤ_[ℓ] (𝟙 (Spec (.of k)))
    j₀ kbar
  have := isNoetherianObject_lowerShriekLevelTower B X ℓ a ja G (d + 1) 0
  exact isPowExact_map_stableImageTower
    (compactSupportSheafCohomology ℤ_[ℓ] (𝟙 (Spec (.of k))) j₀ kbar 0)
    (latticeLES B X ℓ a ja G hG d) (lowerShriekLevelTower_annihilated B X ℓ a ja G d)
    (fun n => mono_latticeLES_vT B X ℓ a ja G hG d kbar hV n) m

/-! ### The rational limit -/

variable (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

end ZhangWeilII
