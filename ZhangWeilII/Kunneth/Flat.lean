module

public import ZhangWeilII.Main.Inputs
public import ZhangWeilII.Geometry.TraceFunction
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.HigherDirectImageTopGysinMorphismShriek
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriek
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTorsionFree
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.FlatStalkTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.InverseImageCoefficient
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.EtaleLevelInverseImage
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicFiniteEtaleDirectImageRealizable
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierKernel

/-! # Flat ℓ-adic sheaves and cohomology under isogeny -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-- **Sheafification of presheaves of `ℤ/ℓⁿ⁺¹`-modules on the small étale site of Stacks 021B**,
with the universes written out. When `AlgebraicGeometry.SmallEtale.hasSheafify_moduleSheaf` is
imported (as it is here), instance resolution tries that instance first for this fact and leaves
a universe level undetermined ("stuck at solving universe constraint"). Statements about the
abelian category of the sheaves `F.level n` should therefore be made under
`attribute [local instance] ZhangWeilII.hasSheafify_zmodPow`. -/
theorem hasSheafify_zmodPow (B : BigEtaleSite.{u}) (ℓ : ℕ) (T : B.Scheme) (n : ℕ) :
    HasSheafify (SmallEtale.topology B T.obj T.property)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) :=
  Stacks.ConstantSheaf.hasSheafify_moduleCat_of_univLE.{u + 1, u, 0, u + 1}
    (SmallEtale.topology B T.obj T.property) (ZMod (ℓ ^ (n + 1)))

attribute [local instance] hasSheafify_zmodPow

variable {B : BigEtaleSite.{u}} {X : B.Scheme} {ℓ : ℕ} [Fact ℓ.Prime]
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
  [IsNoetherian X.1]

/-! ### Flat ℓ-adic sheaves -/

/-- An ℓ-adic sheaf `F` is *flat* if each of its levels `Fₙ`, read on Mathlib's small étale site,
is a flat sheaf of `ℤ/ℓⁿ⁺¹`-modules (`CategoryTheory.Abelian.PowExact`). -/
def IsFlatLAdic (F : LAdicSheaf.{u, u + 1} B X ℓ) : Prop :=
  ∀ n : ℕ, Abelian.PowExact ℓ (n + 1) (LAdicSheaf.etaleLevel B X ℓ F n)

/-- The levels of a flat ℓ-adic sheaf are flat as sheaves on the small étale site of Stacks 021B
(the levels `F.level n` themselves, not read on Mathlib's small étale site). -/
theorem IsFlatLAdic.powExact_level {F : LAdicSheaf.{u, u + 1} B X ℓ} (hF : IsFlatLAdic F)
    (n : ℕ) : Abelian.PowExact ℓ (n + 1) (F.level n) := by
  let e := SmallEtale.sheafEquiv B X.1 X.property (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
  have : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact Abelian.PowExact.of_map e.functor
    (zmodSheaf_nsmul_id (SmallEtale.topology B X.1 X.property) (ℓ ^ (n + 1)) (F.level n)) (hF n)

/-- The stalks of the levels of a flat ℓ-adic sheaf at a geometric point are flat
`ℤ/ℓⁿ⁺¹`-modules. -/
theorem IsFlatLAdic.isPowExact_finiteLevelStalk {F : LAdicSheaf.{u, u + 1} B X ℓ}
    (hF : IsFlatLAdic F) (s : GeometricPoint X.1) (n : ℕ) :
    Stacks.ZModPrimePower.IsPowExact ℓ (n + 1) (finiteLevelStalk B X ℓ F s n) :=
  LAdicSheaf.isPowExact_finiteLevelStalk F s n (hF.powExact_level n)

/-! ### Isogenies -/

/-- An *isogeny* between two ℓ-adic sheaves `F₁` and `F₂`: morphisms `hom : F₁ ⟶ F₂` and
`inv : F₂ ⟶ F₁` whose composites in both orders are the multiplication by `ℓᴺ`, where
`N = exponent`. Isogenous sheaves define the same `ℚ_ℓ`-sheaf: they have the same cohomology with
`ℚ_ℓ`-coefficients and the same trace function. -/
structure LAdicIsogeny (F₁ F₂ : LAdicSheaf.{u, u + 1} B X ℓ) where
  /-- The morphism `F₁ ⟶ F₂` of the isogeny. -/
  hom : F₁ ⟶ F₂
  /-- The morphism `F₂ ⟶ F₁` of the isogeny. -/
  inv : F₂ ⟶ F₁
  /-- The exponent `N` such that both composites are the multiplication by `ℓᴺ`. -/
  exponent : ℕ
  /-- `hom ≫ inv` is the multiplication by `ℓᴺ` on `F₁`. -/
  hom_inv : hom ≫ inv = (ℓ ^ exponent) • 𝟙 F₁
  /-- `inv ≫ hom` is the multiplication by `ℓᴺ` on `F₂`. -/
  inv_hom : inv ≫ hom = (ℓ ^ exponent) • 𝟙 F₂

namespace LAdicIsogeny

variable {F₁ F₂ F₃ : LAdicSheaf.{u, u + 1} B X ℓ}

/-- The isogeny of an isomorphism of ℓ-adic sheaves. -/
def ofIso (e : F₁ ≅ F₂) : LAdicIsogeny F₁ F₂ where
  hom := e.hom
  inv := e.inv
  exponent := 0
  hom_inv := by rw [e.hom_inv_id, pow_zero, one_nsmul]
  inv_hom := by rw [e.inv_hom_id, pow_zero, one_nsmul]

end LAdicIsogeny

/-! ### Transfer of cohomology along an isogeny -/

section Cohomology

variable {F₁ F₂ : LAdicSheaf.{u, u + 1} B X ℓ} (e : LAdicIsogeny F₁ F₂)
  {k : Type u} [Field k] (f : X.1 ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar] (i : ℤ)

/-- **The isomorphism `Hⁱ_c(X_{k̄}; F₁) ≃ Hⁱ_c(X_{k̄}; F₂)` of an isogeny** `F₁ ⟶ F₂`: the map
induced by `e.hom` on the cohomology groups with `ℚ_ℓ`-coefficients, which is invertible because
`ℓ` is invertible in `ℚ_ℓ`. -/
def LAdicIsogeny.hcEquiv : Hc B ℓ X f j kbar F₁ i ≃ₗ[ℚ_[ℓ]] Hc B ℓ X f j kbar F₂ i :=
  (LAdicSheaf.rationalGeometricCompactlySupportedCohomologyIsogenyIso B X ℓ f j kbar e.hom e.inv
    e.exponent e.hom_inv e.inv_hom i).toLinearEquiv

variable [Fintype k] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- **The isomorphism of an isogeny commutes with the geometric Frobenius**: it is induced by a
morphism of sheaves, and the Frobenius is a natural transformation. -/
theorem LAdicIsogeny.hcEquiv_comp_frobHc :
    (e.hcEquiv f j kbar i).toLinearMap ∘ₗ frobHc B ℓ X f j kbar p q hcard F₁ i =
      frobHc B ℓ X f j kbar p q hcard F₂ i ∘ₗ (e.hcEquiv f j kbar i).toLinearMap := by
  have h := LAdicSheaf.rationalGeometricCompactlySupportedCohomologyIsogenyIso_hom_pullback B X ℓ
    f j kbar e.hom e.inv e.exponent e.hom_inv e.inv_hom i
    (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] f j kbar p q hcard)
  exact (congrArg ModuleCat.Hom.hom h).symm

/-- The isomorphism of an isogeny commutes with the geometric Frobenius, on elements. -/
theorem LAdicIsogeny.hcEquiv_frobHc_apply (x : Hc B ℓ X f j kbar F₁ i) :
    e.hcEquiv f j kbar i (frobHc B ℓ X f j kbar p q hcard F₁ i x) =
      frobHc B ℓ X f j kbar p q hcard F₂ i (e.hcEquiv f j kbar i x) :=
  LinearMap.congr_fun (e.hcEquiv_comp_frobHc f j kbar i p q hcard) x

end Cohomology

/-! ### Local freeness of the levels -/

section LocallyFree

variable {F : LAdicSheaf.{u, u + 1} B X ℓ}

/-- The stalks of the levels of a flat ℓ-adic sheaf at a geometric point are free
`ℤ/ℓⁿ⁺¹`-modules: they have the bases
`Stacks.EtaleCohomology.LAdicSheaf.flatLevelBasis`. -/
theorem IsFlatLAdic.free_finiteLevelStalk (hF : IsFlatLAdic F) (s : GeometricPoint X.1)
    (n : ℕ) : Module.Free (ZMod (ℓ ^ (n + 1))) (finiteLevelStalk B X ℓ F s n) :=
  Module.Free.of_basis
    (LAdicSheaf.flatLevelBasis F s (fun m => hF.isPowExact_finiteLevelStalk s m) n)

/-- The stalks of the levels of a flat ℓ-adic sheaf at a geometric point are finitely generated
`ℤ/ℓⁿ⁺¹`-modules. -/
theorem IsFlatLAdic.finite_finiteLevelStalk (hF : IsFlatLAdic F) (s : GeometricPoint X.1)
    (n : ℕ) : Module.Finite (ZMod (ℓ ^ (n + 1))) (finiteLevelStalk B X ℓ F s n) :=
  Module.Finite.of_basis
    (LAdicSheaf.flatLevelBasis F s (fun m => hF.isPowExact_finiteLevelStalk s m) n)

/-- **The levels of a lisse flat ℓ-adic sheaf are étale-locally free of finite rank**: the level
`Fₙ`, read on Mathlib's small étale site, is locally constant of finite type because `F` is
lisse, and its stalks at the geometric points are free of finite rank because `F` is flat. -/
theorem isLocallyFreeEtaleModule_etaleLevel (hF : F.IsLisse) (hfl : IsFlatLAdic F) (n : ℕ) :
    IsLocallyFreeEtaleModule (ZMod (ℓ ^ (n + 1))) (LAdicSheaf.etaleLevel B X ℓ F n) := by
  refine isLocallyFreeEtaleModule_of_forall_sheafFiber (ZMod (ℓ ^ (n + 1))) _ ?_ fun s => ?_
  · exact (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_functor_iff B X
      (ZMod (ℓ ^ (n + 1))) _).2 (LAdicSheaf.isFiniteTypeLocallyConstant_level_of_isLisse F hF n)
  · let l := ((sheafEquivCompSheafFiberIso.{u, u + 1, 0} B X (ZMod (ℓ ^ (n + 1))) s).app
      (F.level n)).toLinearEquiv
    have hfree : Module.Free (ZMod (ℓ ^ (n + 1)))
        ((etaleModuleStalkFunctor.{u, u + 1, 0} B X (ZMod (ℓ ^ (n + 1))) s).obj (F.level n)) :=
      hfl.free_finiteLevelStalk s n
    have hfin : Module.Finite (ZMod (ℓ ^ (n + 1)))
        ((etaleModuleStalkFunctor.{u, u + 1, 0} B X (ZMod (ℓ ^ (n + 1))) s).obj (F.level n)) :=
      hfl.finite_finiteLevelStalk s n
    exact ⟨Module.Free.of_equiv l.symm, Module.Finite.equiv l.symm⟩

end LocallyFree

end ZhangWeilII
