module

public import ZhangWeilII.Main.Instances
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationBasePoint
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationInverseImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationLevelPowExact
public import ZhangWeilII.Kunneth.Flat

/-! # Pulling back integral representation lattices from arbitrary geometric base points -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over
  hasWeakSheafify

variable {B : BigEtaleSite.{u}} {X Y : B.Scheme} [ConnectedSpace X.1] [ConnectedSpace Y.1]
  [IsNoetherian X.1] [IsNoetherian Y.1] {ℓ : ℕ} [Fact ℓ.Prime] (f : Y ⟶ X)
  {x : GeometricPoint X.1} (y : GeometricPoint Y.1)
  (t : finiteEtaleFiberFunctor x ≅ finiteEtaleFiberFunctor (y.map f.hom))

/-- The homomorphism on fundamental groups of a morphism with an étale path identifying
the geometric base point of its target with the image of the chosen source base point. -/
def pullbackGroupMap : EtaleFundamentalGroup Y.1 y →ₜ* EtaleFundamentalGroup X.1 x :=
  (etaleFundamentalGroupBasePointHom t).comp (etaleFundamentalGroupMap f.hom y)

variable {r s : ℕ} {ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℤ_[ℓ]} (hρ : Continuous ρ)

theorem isFlatLAdic_representationLattice :
    IsFlatLAdic (representationLAdicSheaf B X x (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x)
      ρ hρ) :=
  powExact_etaleLevel_representationLAdicSheaf B X x ρ hρ

/-- Pulling back an integral representation sheaf along a morphism and its path is canonically
isomorphic to the sheaf of the pulled-back integral representation. -/
def representationLatticePullbackIso :
    LAdicSheaf.inverseImage f (representationLAdicSheaf B X x
      (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x) ρ hρ) ≅
    representationLAdicSheaf B Y y (canonicalFiniteLocallyConstantAbelianSheafEquivalence B Y y)
      (ρ.comp (pullbackGroupMap f y t).toMonoidHom) (hρ.comp (pullbackGroupMap f y t).continuous) :=
  (LAdicSheaf.inverseImageFunctor (ℓ := ℓ) f).mapIso (representationLAdicSheafBasePointIso B X t hρ) ≪≫
    representationLAdicSheafInverseImageIso B f y (ρ.comp (etaleFundamentalGroupBasePointHom t).toMonoidHom)
      (hρ.comp (etaleFundamentalGroupBasePointHom t).continuous)

variable {σ : EtaleFundamentalGroup X.1 x →* GL (Fin s) ℤ_[ℓ]} (hσ : Continuous σ)
    (A : Matrix (Fin s) (Fin r) ℤ_[ℓ]) (hA : ∀ g, A * (ρ g).val = (σ g).val * A)

/-- The same rectangular intertwiner acts on the transported lattice at every finite level.
In particular each integral coefficient action commutes with pullback and path transport. -/
theorem representationLatticePullbackIso_natural :
    (representationLatticePullbackIso f y t hρ).hom ≫ representationLAdicSheafMap B Y y
      (canonicalFiniteLocallyConstantAbelianSheafEquivalence B Y y)
      (ρ := ρ.comp (pullbackGroupMap f y t).toMonoidHom)
      (ρ' := σ.comp (pullbackGroupMap f y t).toMonoidHom)
      (hρ.comp (pullbackGroupMap f y t).continuous) (hσ.comp (pullbackGroupMap f y t).continuous) A
      (fun g => hA (pullbackGroupMap f y t g)) =
    LAdicSheaf.inverseImageMap f (representationLAdicSheafMap B X x
      (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x) hρ hσ A hA) ≫
      (representationLatticePullbackIso f y t hσ).hom := by
  let φ := etaleFundamentalGroupBasePointHom t
  let F := LAdicSheaf.inverseImageFunctor (ℓ := ℓ) f
  let ρ' := ρ.comp φ.toMonoidHom
  let σ' := σ.comp φ.toMonoidHom
  let β := (nonempty_pullback_inverse_iso B f y).some
  let hA' g := hA (φ g)
  have hb := representationLAdicSheafResIso_hom_naturality B X _ _ φ
    (canonicalFiniteLocallyConstantAbelianSheafEquivalenceBasePointInverseIso B X t) hρ hσ A hA
  have hi := representationLAdicSheafInverseImageHom_naturality B f y β ρ' (ρ' := σ')
    (hρ.comp φ.continuous) (hσ.comp φ.continuous) A hA'
  exact ((F.map_commSq (CommSq.mk hb)).horiz_comp (CommSq.mk hi)).w

end ZhangWeilII.Coefficients
