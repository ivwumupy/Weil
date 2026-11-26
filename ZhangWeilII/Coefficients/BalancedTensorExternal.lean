module

public import ZhangWeilII.Coefficients.BalancedTensorPullback
public import ZhangWeilII.Coefficients.BalancedTensorRaw
public import ZhangWeilII.Coefficients.BalancedTensorSheafMap

/-! # The external tensor product of integral representation lattices -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over
  hasWeakSheafify

variable {B : BigEtaleSite.{u}} {X Y U : B.Scheme} [ConnectedSpace X.1] [ConnectedSpace Y.1]
  [ConnectedSpace U.1] [IsNoetherian X.1] [IsNoetherian Y.1] [IsNoetherian U.1]
  {ℓ : ℕ} [Fact ℓ.Prime] (g : U ⟶ X) (h : U ⟶ Y)
  {x : GeometricPoint X.1} {y : GeometricPoint Y.1} (u : GeometricPoint U.1)
  (tx : finiteEtaleFiberFunctor x ≅ finiteEtaleFiberFunctor (u.map g.hom))
  (ty : finiteEtaleFiberFunctor y ≅ finiteEtaleFiberFunctor (u.map h.hom))
  {r s : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℤ_[ℓ]) (hρ : Continuous ρ)
  (σ : EtaleFundamentalGroup Y.1 y →* GL (Fin s) ℤ_[ℓ]) (hσ : Continuous σ)

set_option quotPrecheck false
local notation "ShX" => integralRepresentationSheaf B X x
local notation "ShY" => integralRepresentationSheaf B Y y
local notation "ShU" => integralRepresentationSheaf B U u
local notation "lisX" => representationLAdicSheaf_isLisse B X x (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x)
local notation "lisY" => representationLAdicSheaf_isLisse B Y y (canonicalFiniteLocallyConstantAbelianSheafEquivalence B Y y)
local notation "lisU" => representationLAdicSheaf_isLisse B U u (canonicalFiniteLocallyConstantAbelianSheafEquivalence B U u)
local notation "gx" => pullbackGroupMap g u tx
local notation "hy" => pullbackGroupMap h u ty
local notation "ρu" => ρ.comp (gx).toMonoidHom
local notation "σu" => σ.comp (hy).toMonoidHom
local notation "hρu" => hρ.comp (gx).continuous
local notation "hσu" => hσ.comp (hy).continuous
local notation "τ" => kroneckerRepresentation ρu σu
local notation "hτ" => continuous_kroneckerRepresentation ρu σu hρu hσu
local notation "lg" => (lisX ρ hρ).inverseImage g
local notation "lh" => (lisY σ hσ).inverseImage h

/-- For the external tensor on `U`, pullback and the tensor product correspond to
composition on fundamental groups and the Kronecker product. This identification
intertwines both integral commutants for the same choice of isomorphism. -/
theorem exists_externalTensor_kroneckerRepresentation_iso :
    ∃ e : tensorSheaf (LAdicSheaf.inverseImage g (ShX ρ hρ)) (LAdicSheaf.inverseImage h (ShY σ hσ))
        lg lh ≅ ShU τ hτ,
      ∀ (A : Matrix (Fin r) (Fin r) ℤ_[ℓ]) (hA : ∀ z, A * (ρ z).val = (ρ z).val * A)
        (C : Matrix (Fin s) (Fin s) ℤ_[ℓ]) (hC : ∀ z, C * (σ z).val = (σ z).val * C),
        tensorSheafMap lg lg lh lh
            (LAdicSheaf.inverseImageMap g (integralRepresentationEnd B X x hρ A hA))
            (LAdicSheaf.inverseImageMap h (integralRepresentationEnd B Y y hσ C hC)) ≫ e.hom =
          e.hom ≫ integralRepresentationEnd B U u hτ (kroneckerMonoidHom (A, C))
            (kronecker_commutes ρu σu A (fun z => hA (gx z)) C (fun z => hC (hy z))) := by
  obtain ⟨e, he⟩ := exists_tensorSheaf_kroneckerRepresentation_iso B U u ρu hρu σu hσu
  let ex := representationLatticePullbackIso g u tx hρ
  let ey := representationLatticePullbackIso h u ty hσ
  let t := tensorSheafCongr lg (lisU ρu hρu) lh (lisU σu hσu) ex ey
  refine ⟨t ≪≫ e, fun A hA C hC => ?_⟩
  have h₁ := tensorSheafCongr_natural lg (lisU ρu hρu) lh (lisU σu hσu) ex ey
    (representationLatticePullbackIso_natural g u tx hρ hρ A hA)
    (representationLatticePullbackIso_natural h u ty hσ hσ C hC)
  have h₂ := he A (fun z => hA (gx z)) C (fun z => hC (hy z))
  exact ((CommSq.mk h₁).horiz_comp (CommSq.mk h₂.symm)).w.symm

end ZhangWeilII.Coefficients
