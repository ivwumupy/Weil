module

public import ZhangWeilII.Coefficients.Frobenius
public import ZhangWeilII.Geometry.FieldExtension
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveLinearCoinvariants
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.TwistedFieldExtensionCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.InverseImageCoefficient

/-! # Finite ground field extension with coefficients in a finite model

The geometric compactly supported cohomology comparison commutes with each integral
scalar by naturality in the sheaf. Thus it is linear over the localized coefficient
field, where it identifies the degree-th power of Frobenius with the new Frobenius.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  ZhangWeilII.isRightAdjoint_sheafPushforwardContinuous ZhangWeilII.hasWeakSheafify_over
  ZhangWeilII.hasWeakSheafify

variable {B : BigEtaleSite.{u}} {X : B.Scheme} [IsNoetherian X.1] {ℓ : ℕ} [Fact ℓ.Prime]
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] (E : Type) [Field E] [Algebra ℚ_[ℓ] E]
  [Algebra O E] [IsLocalization (Submonoid.powers (ℓ : O)) E]
  (F : LAdicSheaf.CoefficientSheaf B X ℓ O)
  {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
  (j : CompactificationOf (Over.mk f))
  (k' : Type u) [Field k'] [Fintype k'] [Algebra k k'] [Module.Finite k k']
  [IsNoetherian (fieldExtensionScheme B X f k').1]
  (kbar : Type u) [Field kbar] [Algebra k kbar] [Algebra k' kbar] [IsScalarTower k k' kbar]
  (i : ℤ)

local notation "X'" => fieldExtensionScheme B X f k'
local notation "F'" => LAdicSheaf.CoefficientSheaf.inverseImage (fieldExtensionProj B X f k') F
local notation "f'" => pullback.snd f (specAlgebraMap k k')
local notation "j'" => compactificationFieldBaseChange f j k'

/-- The canonical identification of geometric cohomology for a finite extension of ground
fields, as a linear equivalence over the coefficient field. -/
def fieldExtensionLinearEquiv :
    letI := F.rationalCohomologyModule f j kbar i E
    letI := (F').rationalCohomologyModule f' j' kbar i E
    Hc B ℓ X f j kbar F.toLAdicSheaf i ≃ₗ[E] Hc B ℓ X' f' j' kbar (F').toLAdicSheaf i := by
  letI := F.rationalCohomologyModule f j kbar i E
  letI := (F').rationalCohomologyModule f' j' kbar i E
  let e : Hc B ℓ X f j kbar F.toLAdicSheaf i ≃ₗ[ℚ_[ℓ]] Hc B ℓ X' f' j' kbar (F').toLAdicSheaf i :=
    (LAdicSheaf.rationalFieldExtensionCohomologyIso B X ℓ f j k' kbar F.toLAdicSheaf i).toLinearEquiv
  have hT (o : O) (v : Hc B ℓ X f j kbar F.toLAdicSheaf i) :
      e (F.rationalIntegralRingHom f j kbar i o v) = algebraMap O E o • e v := by
    change _ = (F').rationalRingHom f' j' kbar i E (algebraMap O E o) (e v)
    rw [LAdicSheaf.CoefficientSheaf.rationalRingHom_algebraMap_apply]
    have h := congrArg (ModuleCat.extendScalars.{0, 0, u + 1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map
      (LAdicSheaf.fieldExtensionCohomologyIso_hom_naturality B X ℓ f j k' kbar i (F.act o).asHom)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact congrArg (fun a => a.hom v) h
  exact { e.toAddEquiv with
    map_smul' := F.map_rationalRingHom_of_integral f j kbar i E
      (W := Hc B ℓ X' f' j' kbar (F').toLAdicSheaf i) e.toLinearMap.toAddMonoidHom hT }

/-- Over a ground field extension of degree `m + 1`, the coefficient-linear comparison
carries the `(m + 1)`-st power of the old geometric Frobenius to the new Frobenius. -/
theorem fieldExtensionLinearEquiv_frobenius
    (p q : ℕ) [Fact p.Prime] [CharP k p] [CharP k' p]
    (hcard : Fintype.card k = p ^ q) (m : ℕ) (hcard' : Fintype.card k' = p ^ (q * (m + 1))) :
    letI := F.rationalCohomologyModule f j kbar i E
    letI := (F').rationalCohomologyModule f' j' kbar i E
    let e := fieldExtensionLinearEquiv E F f j k' kbar i
    e.toLinearMap ∘ₗ (frobHc E F f j kbar p q hcard i) ^ (m + 1) =
      frobHc E F' f' j' kbar p (q * (m + 1)) hcard' i ∘ₗ e.toLinearMap := by
  let := F.rationalCohomologyModule f j kbar i E
  let := (F').rationalCohomologyModule f' j' kbar i E
  refine LinearMap.ext fun v => ?_
  have h := LinearMap.congr_fun (rationalFieldExtensionCohomologyIso_comm B X ℓ f j k' kbar
    F.toLAdicSheaf i p q hcard m hcard') v
  simp only [LinearMap.comp_apply, Module.End.pow_apply] at h ⊢
  exact h

/-- A Frobenius-equivariant injection into cohomology over the original field gives
the injection for a section chosen over a degree-`m + 1` extension. -/
theorem exists_injective_fieldExtension {V : Type*} [AddCommGroup V] [Module E V]
    (φ : Module.End E V) (p q : ℕ) [Fact p.Prime] [CharP k p] [CharP k' p]
    (hcard : Fintype.card k = p ^ q) (m : ℕ) (hcard' : Fintype.card k' = p ^ (q * (m + 1))) :
    letI := F.rationalCohomologyModule f j kbar i E
    letI := (F').rationalCohomologyModule f' j' kbar i E
    ∀ κ : V →ₗ[E] Hc B ℓ X f j kbar F.toLAdicSheaf i, Function.Injective κ →
      κ ∘ₗ φ = frobHc E F f j kbar p q hcard i ∘ₗ κ →
      ∃ κ' : V →ₗ[E] Hc B ℓ X' f' j' kbar (F').toLAdicSheaf i, Function.Injective κ' ∧
        κ' ∘ₗ φ ^ (m + 1) = frobHc E F' f' j' kbar p (q * (m + 1)) hcard' i ∘ₗ κ' := by
  let := F.rationalCohomologyModule f j kbar i E
  let := (F').rationalCohomologyModule f' j' kbar i E
  intro κ hinj hκ
  let e := fieldExtensionLinearEquiv E F f j k' kbar i
  refine ⟨e.toLinearMap ∘ₗ κ, e.injective.comp hinj, ?_⟩
  have hp := (Module.End.commute_pow_left_of_commute hκ.symm (m + 1)).symm
  rw [LinearMap.comp_assoc, hp, ← LinearMap.comp_assoc,
    fieldExtensionLinearEquiv_frobenius E F f j k' kbar i p q hcard m hcard', LinearMap.comp_assoc]

end ZhangWeilII.Coefficients
