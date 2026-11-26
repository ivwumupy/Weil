module

public import ZhangWeilII.Coefficients.GysinBoundary
public import ZhangWeilII.Coefficients.Gysin
public import ZhangWeilII.Coefficients.PuritySupport
public import ZhangWeilII.Coefficients.Frobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.InverseImageCoefficient

/-! # Weak Lefschetz for the compactly supported cohomology of a coefficient sheaf -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  ZhangWeilII.isRightAdjoint_sheafPushforwardContinuous ZhangWeilII.hasWeakSheafify_over
  ZhangWeilII.hasWeakSheafify

variable {B : BigEtaleSite.{u}} {X Y : B.Scheme} [IsNoetherian X.1] [IsNoetherian Y.1]
  {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  (E : Type) [Field E] [Algebra O E]
  [IsLocalization (Submonoid.powers (ℓ : O)) E]
  (F : LAdicSheaf.CoefficientSheaf B X ℓ O) (hF : F.toLAdicSheaf.IsLisse)
  {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [QuasiCompact f] [IsSeparated f] (i : Y ⟶ X) [IsClosedImmersion (B.inclusion.map i)]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  [IsAlgClosure k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
  [NeZero (ℓ : k)] (hℓ : ℓ ≠ p) {U : Scheme.{u}} (jU : U ⟶ X.1) [IsOpenImmersion jU]
  (R : CochainComplex.Plus (EtaleModules.{u, 0} ℤ_[ℓ] U) ⥤
    CochainComplex.Plus (EtaleModules.{u, 0} ℤ_[ℓ] U))
  (α : 𝟭 _ ⟶ R) (hα : ∀ K, QuasiIso (α.app K).hom) (hR : ∀ K n, Injective ((R.obj K).obj.X n))
  (hi : HasSmoothLocalEquations k (B.inclusion.map i))
  (hj : Set.range jU.base = (Set.range (B.inclusion.map i).base)ᶜ) (d : ℕ)

local notation "fY" => B.inclusion.map i ≫ f
local notation "jY" => j.restrictClosed (B.inclusion.map i)
local notation "G" => twistNegOne (fY) (LAdicSheaf.CoefficientSheaf.inverseImage i F) (hF.inverseImage i)

set_option maxHeartbeats 800000 in
/-- The integral coefficient actions commute with the rational geometric Gysin boundary for
a smooth hypersurface, via the functoriality of the purity construction before passage to limits. -/
theorem gysinSequence_γ_integral (h0 : Subsingleton (Hc B ℓ Y (fY) (jY) kbar (G).toLAdicSheaf
    ((d : ℤ) - 2))) (s : ℕ) (o : O)
    (x : Hc B ℓ Y (fY) (jY) kbar (G).toLAdicSheaf ((d : ℤ) - 1 + s)) :
    (gysinSequence B X Y ℓ f i j kbar p q hcard jU R α hα hR hF hi hj hℓ d h0).γ s
        ((G).rationalIntegralRingHom (fY) (jY) kbar ((d : ℤ) - 1 + s) o x) =
      F.rationalIntegralRingHom f j kbar ((d : ℤ) + (s + 1 : ℕ)) o
        ((gysinSequence B X Y ℓ f i j kbar p q hcard jU R α hα hR hF hi hj hℓ d h0).γ s x) := by
  let φ := (F.act o).asHom
  let ψ := ((G).act o).asHom
  let unitIso := fun a => isIso_unit_padicTower_of_hasSmoothLocalEquations B ℓ k
    (NeZero.ne (ℓ : k)).isUnit f (B.inclusion.map i) hi jU hj F.toLAdicSheaf hF a
  let upper := fun a r hr => isZero_rightDerived_padicTower_of_hasSmoothLocalEquations B ℓ k
    (NeZero.ne (ℓ : k)).isUnit f (B.inclusion.map i) hi jU hj F.toLAdicSheaf hF a r hr
  let purity := purityTowerIso B X Y ℓ f i jU hF hi hj
  have H := gysinTowerγ_naturality B X Y ℓ f j kbar jU R α hα hR F.toLAdicSheaf i
    (G).toLAdicSheaf p q hcard unitIso upper purity φ ψ unitIso upper purity
    (purityTowerIso_naturality f i jU hi hj hF hF φ)
    ((d : ℤ) - 1 + s) ((d : ℤ) + (s + 1 : ℕ)) (by push_cast; ring)
  have H' := congrArg (rationalLim.{u + 1} (ℓ := ℓ)).map H
  rw [Functor.map_comp, Functor.map_comp] at H'
  exact congrArg (fun a => a.hom x) H'

include hi hj hα hR hℓ in
set_option maxHeartbeats 800000 in
/-- Definition 2.3 for a coefficient sheaf. Vanishing of the open pushforward in degrees
above the dimension yields a weak Lefschetz sequence over the localized coefficient field. -/
theorem exists_weakLefschetz_of_open_vanishing
    (h0 : Subsingleton (Hc B ℓ Y (fY) (jY) kbar (G).toLAdicSheaf ((d : ℤ) - 2)))
    (hM : ∀ e : ℤ, (d : ℤ) < e → Subsingleton ((rationalLim.{u + 1} (ℓ := ℓ)).obj
      (openPushforwardSystem B X ℓ f j kbar jU R F.toLAdicSheaf e))) :
    letI (e : ℕ) := F.rationalCohomologyModule f j kbar ((d : ℤ) + e) E
    letI (e : ℕ) := (G).rationalCohomologyModule (fY) (jY) kbar ((d : ℤ) - 1 + e) E
    ∃ S : GysinSequence (K := E)
      (fun e : ℕ => Hc B ℓ X f j kbar F.toLAdicSheaf ((d : ℤ) + e))
      (fun e : ℕ => Hc B ℓ Y (fY) (jY) kbar (G).toLAdicSheaf ((d : ℤ) - 1 + e))
      (fun e => frobHc E F f j kbar p q hcard ((d : ℤ) + e))
      (fun e => frobHc E G (fY) (jY) kbar p q hcard ((d : ℤ) - 1 + e)), S.WeakLefschetz := by
  let (e : ℕ) := F.rationalCohomologyModule f j kbar ((d : ℤ) + e) E
  let (e : ℕ) := (G).rationalCohomologyModule (fY) (jY) kbar ((d : ℤ) - 1 + e) E
  let T := gysinSequence B X Y ℓ f i j kbar p q hcard jU R α hα hR hF hi hj hℓ d h0
  apply GysinSequence.exists_weakLefschetz_of_integral_action (E := E) (K := ℚ_[ℓ])
    (A := fun e : ℕ => Hc B ℓ X f j kbar F.toLAdicSheaf ((d : ℤ) + e))
    (B := fun e : ℕ => Hc B ℓ Y (fY) (jY) kbar (G).toLAdicSheaf ((d : ℤ) - 1 + e))
    (FA := fun e => frobHc E F f j kbar p q hcard ((d : ℤ) + e))
    (FB := fun e => frobHc E G (fY) (jY) kbar p q hcard ((d : ℤ) - 1 + e))
    (Submonoid.powers (ℓ : O)) _ _ T
    (gysinSequence_weakLefschetz B X Y ℓ f i j kbar p q hcard jU R α hα hR hF hi hj hℓ d h0 hM)
    (fun _ _ => rfl) (fun _ _ => rfl)
  intro s o x
  change T.γ s ((G).rationalRingHom (fY) (jY) kbar _ E (algebraMap O E o) x) =
    F.rationalRingHom f j kbar _ E (algebraMap O E o) (T.γ s x)
  rw [LAdicSheaf.CoefficientSheaf.rationalRingHom_algebraMap_apply,
    LAdicSheaf.CoefficientSheaf.rationalRingHom_algebraMap_apply]
  exact gysinSequence_γ_integral F hF f i j kbar p q hcard hℓ jU R α hα hR hi hj d h0 s o x

end ZhangWeilII.Coefficients
