module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleFlatTensorExact
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkFlatTensorExact
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricFrobeniusStalk
public import StacksFrontier.CategoryTheory.Sites.Modules.ModuleSheafHomEvaluation
public import StacksFrontier.CategoryTheory.Sites.Modules.SheafTensorDescFiber
public import Mathlib.LinearAlgebra.Trace

/-! # Stalks of tensor products and their naturality -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry Opposite
  GrothendieckTopology Stacks.EtaleCohomology

universe u

namespace ZhangWeilII

/-- Limits of the size of the site in the large-universe module category. -/
local instance stalkTensor_hasLimitsOfSize (Λ : Type) [Ring Λ] :
    HasLimitsOfSize.{u, u} (ModuleCat.{u + 1} Λ) :=
  ModuleCat.hasLimitsOfSize.{u, u, u + 1, 0}

/-- Colimits of the size of the site in the large-universe module category. -/
local instance stalkTensor_hasColimitsOfSize (Λ : Type) [Ring Λ] :
    HasColimitsOfSize.{u, u} (ModuleCat.{u + 1} Λ) :=
  ModuleCat.hasColimitsOfSize.{u + 1, 0, u, u} Λ

/-- Sheafification of presheaves of `Λ`-modules on the small étale site, pinned at the module
universe `u + 1`. Some library files declare a universe-polymorphic instance of this
(`Stacks.EtaleCohomology.TorsionModules.hasSheafify_smallEtaleTopology_moduleCat`) on which
instance search gets stuck; this instance answers first. -/
local instance (priority := 3000) stalkTensor_hasSheafify (Λ : Type) [Ring Λ] (Y : Scheme.{u}) :
    HasSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ) :=
  etaleModules_hasSheafify.{u, 0} Λ Y

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  AlgebraicGeometry.moduleCat_preservesColimits_tensorLeft
  AlgebraicGeometry.moduleCat_preservesColimits_tensorRight

variable {X : Scheme.{u}} {Λ : Type} [CommRing Λ]

/-- **The stalk of a tensor product of étale sheaves of modules is the tensor product of the
stalks**: the monoidal structure of the stalk functor at a point `Φ` of the small étale site, as
a `Λ`-linear equivalence. -/
def stalkTensorEquiv (Φ : Point.{u} X.smallEtaleTopology) (A A' : EtaleModules.{u, 0} Λ X) :
    TensorProduct Λ (Φ.presheafFiber.obj A.obj : ModuleCat.{u + 1} Λ)
        (Φ.presheafFiber.obj A'.obj : ModuleCat.{u + 1} Λ) ≃ₗ[Λ]
      (Φ.presheafFiber.obj (A ⊗ A').obj : ModuleCat.{u + 1} Λ) :=
  (Functor.Monoidal.μIso (Φ.sheafFiber (A := ModuleCat.{u + 1} Λ)) A A').toLinearEquiv

/-- **The germ formula**: for a morphism `b : A ⊗ A' ⟶ H`, the stalk of `b` sends the tensor
product of the germs of `a` and `a'` to the germ of `b (a ⊗ a')`. -/
theorem stalkTensorEquiv_germ (Φ : Point.{u} X.smallEtaleTopology)
    {A A' H : EtaleModules.{u, 0} Λ X} (b : A ⊗ A' ⟶ H) (U : X.Etale) (x : Φ.fiber.obj U)
    (a : A.obj.obj (op U)) (a' : A'.obj.obj (op U)) :
    (Φ.presheafFiber.map b.hom).hom (stalkTensorEquiv Φ A A'
        ((Φ.toPresheafFiber U x A.obj).hom a ⊗ₜ[Λ] (Φ.toPresheafFiber U x A'.obj).hom a')) =
      (Φ.toPresheafFiber U x H.obj).hom (Sheaf.tensorBilinear b (op U) a a') := by
  have h := Sheaf.sheafFiber_tensorDesc_tmul.{u, u + 1, u, u + 1, 0} Φ (Sheaf.tensorBilinear b)
    (fun f a c => Sheaf.tensorBilinear_naturality b f a c) U x a a'
  rw [← Sheaf.eq_tensorDesc b] at h
  exact h

/-- **The germ formula for pure tensors**: `stalkTensorEquiv` sends the tensor product of the
germs of `a` and `a'` to the germ of the section `a ⊗ a'` of `A ⊗ A'`, written
`Sheaf.tensorBilinear (𝟙 (A ⊗ A')) (op U) a a'` in the library. -/
theorem stalkTensorEquiv_germ_tmul (Φ : Point.{u} X.smallEtaleTopology)
    (A A' : EtaleModules.{u, 0} Λ X) (U : X.Etale) (x : Φ.fiber.obj U)
    (a : A.obj.obj (op U)) (a' : A'.obj.obj (op U)) :
    stalkTensorEquiv Φ A A'
        ((Φ.toPresheafFiber U x A.obj).hom a ⊗ₜ[Λ] (Φ.toPresheafFiber U x A'.obj).hom a') =
      (Φ.toPresheafFiber U x (A ⊗ A').obj).hom
        (Sheaf.tensorBilinear (𝟙 (A ⊗ A')) (op U) a a') := by
  refine Eq.trans ?_ (stalkTensorEquiv_germ Φ (𝟙 (A ⊗ A')) U x a a')
  exact (ConcreteCategory.congr_hom
    ((Φ.sheafFiber (A := ModuleCat.{u + 1} Λ)).map_id (A ⊗ A')) _).symm

/-- **Naturality of `stalkTensorEquiv`** in both sheaves. -/
theorem stalkTensorEquiv_naturality (Φ : Point.{u} X.smallEtaleTopology)
    {A B A' B' : EtaleModules.{u, 0} Λ X} (f : A ⟶ B) (g : A' ⟶ B')
    (z : TensorProduct Λ (Φ.presheafFiber.obj A.obj : ModuleCat.{u + 1} Λ)
      (Φ.presheafFiber.obj A'.obj : ModuleCat.{u + 1} Λ)) :
    (Φ.presheafFiber.map (f ⊗ₘ g).hom).hom (stalkTensorEquiv Φ A A' z) =
      stalkTensorEquiv Φ B B' (TensorProduct.map (Φ.presheafFiber.map f.hom).hom
        (Φ.presheafFiber.map g.hom).hom z) :=
  (ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.μ_natural (Φ.sheafFiber (A := ModuleCat.{u + 1} Λ)) f g) z).symm

/-- The forgetful functor of `ModuleCat.{u + 1} Λ` preserves filtered colimits of size `u`. -/
theorem preservesFilteredColimitsOfSize_forget_moduleCat (Λ : Type) [Ring Λ] :
    PreservesFilteredColimitsOfSize.{u, u} (forget (ModuleCat.{u + 1} Λ)) :=
  have : PreservesFilteredColimitsOfSize.{u + 1, u + 1} (forget (ModuleCat.{u + 1} Λ)) :=
    comp_preservesFilteredColimits (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat)
      (forget AddCommGrpCat)
  preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1, u, u} _

/-- Two elements of the stalks of two presheaves of modules at a point of the small étale site
are the germs of two sections over a common neighbourhood. -/
theorem exists_germ_pair (Φ : Point.{u} X.smallEtaleTopology)
    (P P' : X.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ) (z : (Φ.presheafFiber.obj P : ModuleCat.{u + 1} Λ))
    (z' : (Φ.presheafFiber.obj P' : ModuleCat.{u + 1} Λ)) :
    ∃ (U : X.Etale) (x : Φ.fiber.obj U) (a : P.obj (op U)) (a' : P'.obj (op U)),
      (Φ.toPresheafFiber U x P).hom a = z ∧ (Φ.toPresheafFiber U x P').hom a' = z' := by
  have := preservesFilteredColimitsOfSize_forget_moduleCat.{u} Λ
  obtain ⟨U, x, a, rfl⟩ := Φ.toPresheafFiber_jointly_surjective z
  obtain ⟨U', x', a', rfl⟩ := Φ.toPresheafFiber_jointly_surjective z'
  obtain ⟨W, f, f', -⟩ := @IsCofilteredOrEmpty.cone_objs Φ.fiber.Elements _ _
    (Φ.fiber.elementsMk U x) (Φ.fiber.elementsMk U' x')
  refine ⟨W.obj, W.val, (P.map f.hom.op).hom a, (P'.map f'.hom.op).hom a', ?_, ?_⟩
  · exact (Φ.toPresheafFiber_w_apply f.hom W.val P a).trans
      (congrArg (fun y => (Φ.toPresheafFiber U y P).hom a) f.map_val)
  · exact (Φ.toPresheafFiber_w_apply f'.hom W.val P' a').trans
      (congrArg (fun y => (Φ.toPresheafFiber U' y P').hom a') f'.map_val)

/-- The action of a morphism of points on the stalk of a presheaf of modules sends the germ of a
section at `x` to its germ at the image of `x`. -/
theorem pointHom_germ {Φ₁ Φ₂ : Point.{u} X.smallEtaleTopology} (φ : Φ₁ ⟶ Φ₂)
    (P : X.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ) (U : X.Etale) (x : Φ₂.fiber.obj U)
    (a : P.obj (op U)) :
    (φ.presheafFiber.app P).hom ((Φ₂.toPresheafFiber U x P).hom a) =
      (Φ₁.toPresheafFiber U (φ.hom.app U x) P).hom a :=
  ConcreteCategory.congr_hom (Φ₂.toPresheafFiber_presheafFiberDesc _ _ U x) a

/-- **(St) A morphism of points acts on the stalk of a tensor product as the tensor product of
its actions on the stalks.** -/
theorem stalkTensorEquiv_pointHom {Φ₁ Φ₂ : Point.{u} X.smallEtaleTopology} (φ : Φ₁ ⟶ Φ₂)
    (A A' : EtaleModules.{u, 0} Λ X)
    (z : TensorProduct Λ (Φ₂.presheafFiber.obj A.obj : ModuleCat.{u + 1} Λ)
      (Φ₂.presheafFiber.obj A'.obj : ModuleCat.{u + 1} Λ)) :
    (φ.presheafFiber.app (A ⊗ A').obj).hom (stalkTensorEquiv Φ₂ A A' z) =
      stalkTensorEquiv Φ₁ A A' (TensorProduct.map (φ.presheafFiber.app A.obj).hom
        (φ.presheafFiber.app A'.obj).hom z) := by
  suffices h : (φ.presheafFiber.app (A ⊗ A').obj).hom ∘ₗ (stalkTensorEquiv Φ₂ A A').toLinearMap =
      (stalkTensorEquiv Φ₁ A A').toLinearMap ∘ₗ TensorProduct.map (φ.presheafFiber.app A.obj).hom
        (φ.presheafFiber.app A'.obj).hom from LinearMap.congr_fun h z
  refine TensorProduct.ext' fun z₁ z₂ => ?_
  obtain ⟨U, x, a, a', rfl, rfl⟩ := exists_germ_pair Φ₂ A.obj A'.obj z₁ z₂
  exact ((congrArg (φ.presheafFiber.app (A ⊗ A').obj).hom
    (stalkTensorEquiv_germ_tmul Φ₂ A A' U x a a')).trans
      (pointHom_germ φ (A ⊗ A').obj U x _)).trans
    ((stalkTensorEquiv_germ_tmul Φ₁ A A' U (φ.hom.app U x) a a').symm.trans
      (congrArg₂ (fun p q => stalkTensorEquiv Φ₁ A A' (p ⊗ₜ[Λ] q))
        (pointHom_germ φ A.obj U x a).symm (pointHom_germ φ A'.obj U x a').symm))

end ZhangWeilII
