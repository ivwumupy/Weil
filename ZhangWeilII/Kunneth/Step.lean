module

public import ZhangWeilII.Kunneth.StepDefs
public import ZhangWeilII.Kunneth.LatticeLimit
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSheafCohomologyLinear

/-! # Finiteness and torsion bounds for the cohomology towers in the Künneth step -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius
  TensorProduct

universe u

namespace ZhangWeilII

attribute [local instance] hasSheafify_smallEtaleTopology_moduleCat

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-! ### The towers of the levels of an `ℓ`-adic sheaf -/

section Single

variable (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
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
  (X : B.Scheme) [IsNoetherian X.1] {k : Type u} [Field k] [Fintype k]
  (f : X.1 ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

omit [Fintype k] in
/-- The groups `H^i_c(X_k̄; 𝓕_m)` are killed by `ℓ^(m+1)`. -/
theorem cohomologyTower_padicTower_nsmul_eq_zero (F : LAdicSheaf.{u, u + 1} B X ℓ) (i : ℤ)
    (m : ℕ) (x : (cohomologyTower B X ℓ f j kbar (LAdicSheaf.padicTower B X ℓ F) i).obj (op m)) :
    ℓ ^ (m + 1) • x = 0 :=
  haveI := compactSupportSheafCohomology_additive ℤ_[ℓ] f j kbar i
  nsmul_eq_zero_of_isStrict (compactSupportSheafCohomology ℤ_[ℓ] f j kbar i)
    (LAdicSheaf.padicTower_isStrict B X ℓ F) m x

variable [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [IsAlgClosure k kbar]
  (hℓ : ℓ ≠ p)

include hcard hℓ in
/-- The groups `H^i_c(X_k̄; 𝓕_m)` are finite. -/
theorem finite_cohomologyTower_padicTower (F : LAdicSheaf.{u, u + 1} B X ℓ) (i : ℤ) (m : ℕ) :
    Finite ((cohomologyTower B X ℓ f j kbar (LAdicSheaf.padicTower B X ℓ F) i).obj (op m)) :=
  LAdicSheaf.torsionCompactSupportFinitenessInput B ℓ k kbar p q hcard hℓ X f j _
    (LAdicSheaf.isConstructibleEtaleModule_padicTower F m)
    ⟨m + 1, LAdicSheaf.padicTower_annihilated B X ℓ F m⟩ i

include hcard hℓ in
/-- The groups `H^i_c(X_k̄; 𝓕_m ⊗ 𝓖_m)` are finite, for two lisse `ℓ`-adic sheaves `F`, `G`. -/
theorem finite_cohomologyTower_tensorSheafTower (F G : LAdicSheaf.{u, u + 1} B X ℓ)
    (hF : F.IsLisse) (hG : G.IsLisse) (i : ℤ) (m : ℕ) :
    Finite ((cohomologyTower B X ℓ f j kbar (tensorSheafTower F G) i).obj (op m)) :=
  have h := finite_cohomologyTower_padicTower B ℓ X f j kbar p q hcard hℓ
    (tensorSheaf F G hF hG) i m
  @Finite.of_equiv _ _ h (((compactSupportSheafCohomology ℤ_[ℓ] f j kbar i).mapIso
    ((padicTowerTensorSheafIso F G hF hG).app (op m))).toLinearEquiv.toEquiv)

end Single

end ZhangWeilII
