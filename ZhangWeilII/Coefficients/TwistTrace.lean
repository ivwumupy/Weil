module

public import ZhangWeilII.Coefficients.Frobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.TwistNegOneTrace

/-! # Naturality of the stalk pairing used to trivialize the Tate twist -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Kummer Opposite

universe u

namespace ZhangWeilII.Coefficients

/-- Evaluation of the internal Hom against a root of unity commutes with a morphism of
coefficient sheaves on geometric stalks. -/
theorem twistPairing_naturality {X : Scheme.{u}} (t : GeometricPoint X) (N : ℕ) [NeZero N]
    {F G : EtaleModules.{u, 0} (ZMod N) X} (f : F ⟶ G)
    (v : ToType ((Scheme.pointSmallEtale t.hom).presheafFiber.obj
      (twistNegOneModule.{u, 0} X N F).obj))
    (m : ToType ((Scheme.pointSmallEtale t.hom).presheafFiber.obj
      (rootsOfUnityModule.{u, 0} X N).obj)) :
    fiberPairing (Scheme.pointSmallEtale t.hom) (fun U a b => twistNegOneModulePairing.{u, 0} X N G U a b)
        ((Scheme.pointSmallEtale t.hom).presheafFiber.map (twistNegOneModuleMap.{u, 0} X N f).hom v) m =
      (Scheme.pointSmallEtale t.hom).presheafFiber.map f.hom
        (fiberPairing (Scheme.pointSmallEtale t.hom)
          (fun U a b => twistNegOneModulePairing.{u, 0} X N F U a b) v m) := by
  let Φ := Scheme.pointSmallEtale t.hom
  have h := fiberPairing_presheafFiber_map Φ
    (fun U a b => twistNegOneModulePairing.{u, 0} X N F U a b)
    (twistNegOneModulePairing_naturality.{u, 0} X N F)
    (fun U a b => twistNegOneModulePairing.{u, 0} X N G U a b)
    (twistNegOneModulePairing_naturality.{u, 0} X N G)
    (twistNegOneModuleMap.{u, 0} X N f).hom (𝟙 _) f.hom (fun _ _ _ => rfl) v m
  simpa only [CategoryTheory.Functor.map_id, ModuleCat.id_apply] using h

end ZhangWeilII.Coefficients
