module

public import ZhangWeilII.Coefficients.KunnethRational
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RepresentationLAdicSheafLevels

/-! # Passing a tensor comparison of monodromy modules to the integral sheaf towers -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology

namespace ZhangWeilII.Coefficients

universe u

attribute [local instance] hasSheafify_smallEtaleTopology_moduleCat
  Sheaf.monoidalCategory isMonoidal_W_etaleModules moduleCat_hasLimitsOfSize

variable (B : BigEtaleSite.{u}) (X : B.Scheme) [ConnectedSpace X.1] (x : GeometricPoint X.1)
  {ℓ : ℕ} [Fact ℓ.Prime]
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

/-- The integral lisse sheaf with the given integral monodromy representation. -/
abbrev integralRepresentationSheaf {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℤ_[ℓ])
    (hρ : Continuous ρ) :=
  representationLAdicSheaf B X x (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x) ρ hρ

/-- The sheaf endomorphism of an integral matrix commuting with monodromy. -/
abbrev integralRepresentationEnd {r : ℕ} {ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℤ_[ℓ]}
    (hρ : Continuous ρ) (A : Matrix (Fin r) (Fin r) ℤ_[ℓ])
    (hA : ∀ g, A * (ρ g).val = (ρ g).val * A) :=
  representationLAdicSheafMap B X x (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x)
    hρ hρ A hA

/-- The corresponding finite étale sheaf with its original coefficient ring. -/
abbrev integralRepresentationEtaleLevel {r : ℕ}
    (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℤ_[ℓ]) (hρ : Continuous ρ) (n : ℕ) :=
  (lisseEtaleSheaf B X x (ZMod (ℓ ^ (n + 1)))).obj (levelModule.{u+1,u+1} ρ hρ (n + 1))

/-- The finite étale sheaf map of the reduction of an integral intertwiner. -/
abbrev integralRepresentationEtaleEnd {r : ℕ} {ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℤ_[ℓ]}
    (hρ : Continuous ρ) (A : Matrix (Fin r) (Fin r) ℤ_[ℓ])
    (hA : ∀ g, A * (ρ g).val = (ρ g).val * A) (n : ℕ) :=
  (lisseEtaleSheaf B X x (ZMod (ℓ ^ (n + 1)))).map (levelModuleHom hρ hρ A hA (n + 1))

private theorem tensorIso_square {C : Type*} [Category* C] [MonoidalCategory C] {A B A' B' : C}
    (a : A ≅ A') (b : B ≅ B') {f : A ⟶ A} {g : B ⟶ B} {f' : A' ⟶ A'} {g' : B' ⟶ B'}
    (hf : f ≫ a.hom = a.hom ≫ f') (hg : g ≫ b.hom = b.hom ≫ g') :
    (f ⊗ₘ g) ≫ (a ⊗ᵢ b).hom = (a ⊗ᵢ b).hom ≫ (f' ⊗ₘ g') := by
  change (f ⊗ₘ g) ≫ (a.hom ⊗ₘ b.hom) = (a.hom ⊗ₘ b.hom) ≫ (f' ⊗ₘ g')
  rw [tensorHom_comp_tensorHom, hf, hg, tensorHom_comp_tensorHom]

variable {r s t : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℤ_[ℓ]) (hρ : Continuous ρ)
  (σ : EtaleFundamentalGroup X.1 x →* GL (Fin s) ℤ_[ℓ]) (hσ : Continuous σ)
  (τ : EtaleFundamentalGroup X.1 x →* GL (Fin t) ℤ_[ℓ]) (hτ : Continuous τ)

local notation "Sh" => integralRepresentationSheaf B X x
local notation "act" => integralRepresentationEnd B X x
local notation "lev" => integralRepresentationEtaleLevel B X x
local notation "levAct" => integralRepresentationEtaleEnd B X x
local notation "lis" => representationLAdicSheaf_isLisse B X x
  (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x)
local notation "Tw" => LAdicSheaf.padicTower B X ℓ
local notation "TwMap" => LAdicSheaf.padicTowerMap
local notation "levIso" => padicTowerRepresentationLAdicSheafIso B X x

/-- A tensor comparison of reduction modules gives the corresponding comparison
on an integral level of the geometric tensor sheaf. -/
def rawTensorTowerLevelIso (n : ℕ)
    (θ : lev ρ hρ n ⊗ lev σ hσ n ≅ lev τ hτ n) :
    (Tw (tensorSheaf (Sh ρ hρ) (Sh σ hσ) (lis ρ hρ) (lis σ hσ))).obj (op n) ≅
      (Tw (Sh τ hτ)).obj (op n) :=
  (padicTowerTensorSheafIso _ _ (lis ρ hρ) (lis σ hσ)).app (op n) ≪≫
    ((levIso ρ hρ n) ⊗ᵢ (levIso σ hσ n)) ≪≫
    Bridge.etaleModuleRestrictScalarsTensorIso (Bridge.toZModPow_surjective ℓ n) _ _ ≪≫
    (etaleModuleRestrictScalars (PadicInt.toZModPow (n + 1)) X.1).mapIso θ ≪≫
    (levIso τ hτ n).symm

/-- Separate coefficient matrices acting naturally on the finite pairing still commute
with its comparison in the two integral towers. -/
theorem rawTensorTowerLevelIso_natural (n : ℕ)
    (θ : lev ρ hρ n ⊗ lev σ hσ n ≅ lev τ hτ n)
    (A : Matrix (Fin r) (Fin r) ℤ_[ℓ]) (hA : ∀ g, A * (ρ g).val = (ρ g).val * A)
    (D : Matrix (Fin s) (Fin s) ℤ_[ℓ]) (hD : ∀ g, D * (σ g).val = (σ g).val * D)
    (T : Matrix (Fin t) (Fin t) ℤ_[ℓ]) (hT : ∀ g, T * (τ g).val = (τ g).val * T)
    (hθ : (levAct hρ A hA n ⊗ₘ levAct hσ D hD n) ≫ θ.hom = θ.hom ≫ levAct hτ T hT n) :
    (TwMap (tensorSheafMap (lis ρ hρ) (lis ρ hρ) (lis σ hσ) (lis σ hσ)
      (act hρ A hA) (act hσ D hD))).app (op n) ≫
        (rawTensorTowerLevelIso B X x ρ hρ σ hσ τ hτ n θ).hom =
      (rawTensorTowerLevelIso B X x ρ hρ σ hσ τ hτ n θ).hom ≫ (TwMap (act hτ T hT)).app (op n) := by
  let S := etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (n + 1)) X.1
  have hsource := NatTrans.congr_app (tensorSheafMap_naturality (B := B) (X := X) (ℓ := ℓ) (lis ρ hρ) (lis ρ hρ) (lis σ hσ) (lis σ hσ) (act hρ A hA)
    (act hσ D hD)) (op n)
  have h₁ := padicTowerRepresentationLAdicSheafIso_naturality B X x hρ hρ A hA n
  have h₂ := padicTowerRepresentationLAdicSheafIso_naturality B X x hσ hσ D hD n
  have h₃ := padicTowerRepresentationLAdicSheafIso_naturality B X x hτ hτ T hT n
  apply iso_trans_hom_comm _ _ _ _ _ hsource
  apply iso_trans_hom_comm _ _ _ _ _ (tensorIso_square _ _ h₁ h₂)
  apply iso_trans_hom_comm _ _ _ _ _ (tensorHom_comp_etaleModuleRestrictScalarsTensorHom
    (PadicInt.toZModPow (p := ℓ) (n + 1)) _ _)
  apply iso_trans_hom_comm _ _ _ _ _ ((S.map_comp _ _).symm.trans <|
    (congrArg S.map hθ).trans (S.map_comp _ _))
  exact moduleCat_iso_hom_comm_of_inv_comm (levIso τ hτ n).symm _ _ h₃.symm

end ZhangWeilII.Coefficients
