module

public import ZhangWeilII.Coefficients.ProjectionExtZero
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LocallyFreeProjectionFormula

/-! # Coefficient naturality of extension by zero in a compactification -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

universe u

namespace Stacks.EtaleCohomology

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal

variable {Λ : Type} [CommRing Λ]

local instance {S : Scheme.{u}} (V : S.Etale) :
    HasWeakSheafify (S.smallEtaleTopology.over V) (ModuleCat.{u + 1} Λ) :=
  haveI := Stacks.ConstantSheaf.hasSheafify_moduleCat.{u + 1, u, 0, u + 1}
    (S.smallEtaleTopology.over V) Λ
  inferInstance

private theorem inverseImage_congr_hom_naturality {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    {N N' : EtaleModules.{u, 0} Λ Y} (b : N ⟶ N') :
    (etaleModuleInverseImage.{u, 0} Λ f).map b ≫
        (eqToIso (congrArg (fun a => (etaleModuleInverseImage.{u, 0} Λ a).obj N') h)).hom =
      (eqToIso (congrArg (fun a => (etaleModuleInverseImage.{u, 0} Λ a).obj N) h)).hom ≫
        (etaleModuleInverseImage.{u, 0} Λ g).map b := by
  subst g
  simp

/-- Pullback through a compactification commutes with morphisms of the coefficient sheaf. -/
@[reassoc]
theorem etaleModuleInverseImageCompactificationIso_hom_naturality
    {X Y : Scheme.{u}} (f : X ⟶ Y) (j : CompactificationOf (Over.mk f))
    {N N' : EtaleModules.{u, 0} Λ Y} (b : N ⟶ N') :
    (etaleModuleInverseImage.{u, 0} Λ f).map b ≫ (etaleModuleInverseImageCompactificationIso f j N').hom =
      (etaleModuleInverseImageCompactificationIso f j N).hom ≫
        (etaleModuleInverseImage.{u, 0} Λ j.immersion).map ((etaleModuleInverseImage.{u, 0} Λ j.toBase).map b) := by
  unfold etaleModuleInverseImageCompactificationIso
  simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
  have hc := inverseImage_congr_hom_naturality (f := f) (g := j.immersion ≫ j.toBase)
    (Over.w j.obj.hom).symm b
  rw [← Category.assoc, hc, Category.assoc]
  exact congrArg (_ ≫ ·) ((etaleModuleInverseImageCompIso Λ j.immersion j.toBase).hom.naturality b)

/-- The compactification's extension-by-zero comparison commutes with morphisms of locally
free coefficient sheaves. -/
@[reassoc]
theorem etaleModuleCompactificationExtensionByZeroProjectionIso_hom_naturality_right
    {X Y : Scheme.{u}} (f : X ⟶ Y) (j : CompactificationOf (Over.mk f))
    (M : EtaleModules.{u, 0} Λ X) {N N' : EtaleModules.{u, 0} Λ Y}
    (hN : Stacks.ConstantSheaf.IsLocallyConstantWith Λ Y.smallEtaleTopology
      (fun E => Module.Free Λ E ∧ Module.Finite Λ E) N)
    (hN' : Stacks.ConstantSheaf.IsLocallyConstantWith Λ Y.smallEtaleTopology
      (fun E => Module.Free Λ E ∧ Module.Finite Λ E) N') (b : N ⟶ N') :
    (etaleModuleExtensionByZero.{u, 0} Λ j.immersion).map (M ◁ (etaleModuleInverseImage.{u, 0} Λ f).map b) ≫
        (etaleModuleCompactificationExtensionByZeroProjectionIso f j N' hN').hom.app M =
      (etaleModuleCompactificationExtensionByZeroProjectionIso f j N hN).hom.app M ≫
        (etaleModuleExtensionByZero.{u, 0} Λ j.immersion).obj M ◁
          (etaleModuleInverseImage.{u, 0} Λ j.toBase).map b := by
  let g := etaleModuleInverseImage.{u, 0} Λ j.toBase
  let R := etaleModuleInverseImage.{u, 0} Λ j.immersion
  let L := etaleModuleExtensionByZero.{u, 0} Λ j.immersion
  let adj := (etaleModuleExtensionByZeroAdj.{u, 0} Λ j.immersion).ofNatIsoRight
    (etaleModuleInverseImageRestrictionIso.{u, 0} Λ j.immersion).symm
  let := etaleModuleInverseImageDualExactPairing j.toBase N hN
  let := etaleModuleInverseImageDualExactPairing j.toBase N' hN'
  let e := etaleModuleInverseImageCompactificationIso (Λ := Λ) f j
  let p := adj.tensorRightProjectionIsoOfMonoidalRight (g.obj N) (g.obj (etaleModuleDual N))
  let p' := adj.tensorRightProjectionIsoOfMonoidalRight (g.obj N') (g.obj (etaleModuleDual N'))
  change L.map (M ◁ (etaleModuleInverseImage.{u, 0} Λ f).map b) ≫
      L.map (M ◁ (e N').hom) ≫ p'.hom.app M =
    (L.map (M ◁ (e N).hom) ≫ p.hom.app M) ≫ L.obj M ◁ g.map b
  have h := adj.tensorRightProjectionIsoOfMonoidalRight_hom_naturality_right M
    (g.obj (etaleModuleDual N)) (g.obj (etaleModuleDual N')) (g.map b)
  change L.map (M ◁ R.map (g.map b)) ≫ p'.hom.app M = p.hom.app M ≫ L.obj M ◁ g.map b at h
  rw [Category.assoc, ← h, ← L.map_comp_assoc, ← L.map_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
  exact congrArg (fun k => L.map (M ◁ k) ≫ p'.hom.app M)
    (etaleModuleInverseImageCompactificationIso_hom_naturality f j b)

end Stacks.EtaleCohomology
