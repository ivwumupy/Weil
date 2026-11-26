module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.InverseImageRestrictScalarsMonoidal
public import Mathlib.NumberTheory.Padics.RingHoms

/-! # Forms of étale module sheaves over quotient rings and their tensor products -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite AlgebraicGeometry
open Stacks.EtaleCohomology

universe u

namespace ZhangWeilII

namespace Bridge

/-! ### Modules over a quotient ring -/

section Algebra

variable {Λ Λ' : Type*} [Ring Λ] [Ring Λ'] (ρ : Λ →+* Λ')

/-- The `Λ'`-module structure on a `Λ`-module killed by the kernel of a surjective morphism of
rings `ρ : Λ →+* Λ'`: the scalar `ρ r` acts as `r`. -/
@[implicit_reducible]
def moduleOfSurjective (hρ : Function.Surjective ρ) (M : Type*) [AddCommGroup M] [Module Λ M]
    (hM : ∀ r : Λ, ρ r = 0 → ∀ x : M, r • x = 0) : Module Λ' M :=
  letI : SMul Λ' M := ⟨fun c x ↦ Function.surjInv hρ c • x⟩
  hρ.moduleLeft ρ fun c x ↦ by
    change Function.surjInv hρ (ρ c) • x = c • x
    rw [← sub_eq_zero, ← sub_smul]
    exact hM _ (by rw [map_sub, Function.surjInv_eq hρ, sub_self]) x

/-- In the `Λ'`-module structure `ZhangWeilII.Bridge.moduleOfSurjective`, the scalar `ρ r` acts
as `r`. -/
theorem moduleOfSurjective_smul (hρ : Function.Surjective ρ) (M : Type*) [AddCommGroup M]
    [Module Λ M] (hM : ∀ r : Λ, ρ r = 0 → ∀ x : M, r • x = 0) (r : Λ) (x : M) :
    letI := moduleOfSurjective ρ hρ M hM
    ρ r • x = r • x := by
  change Function.surjInv hρ (ρ r) • x = r • x
  rw [← sub_eq_zero, ← sub_smul]
  exact hM _ (by rw [map_sub, Function.surjInv_eq hρ, sub_self]) x

end Algebra

/-! ### The `Λ'`-form of a sheaf of `Λ`-modules killed by the kernel of `Λ → Λ'` -/

section Form

variable {Λ Λ' : Type} [Ring Λ] [Ring Λ'] (ρ : Λ →+* Λ') {X : Scheme.{u}}

/-- The sheaves of `Λ`-modules on the small étale site of `X` all of whose sections are killed
by the kernel of `ρ : Λ →+* Λ'`. -/
def killedByKer (X : Scheme.{u}) : ObjectProperty (EtaleModules.{u, 0} Λ X) :=
  fun A ↦ ∀ r : Λ, ρ r = 0 → ∀ (U : X.Etaleᵒᵖ) (x : A.obj.obj U), r • x = 0

variable {ρ} (hρ : Function.Surjective ρ)

/-- The `Λ'`-module structure on the sections of a sheaf of `Λ`-modules killed by the kernel of
the surjection `ρ : Λ →+* Λ'`. -/
@[implicit_reducible]
def sectionsModule {A : EtaleModules.{u, 0} Λ X} (hA : killedByKer ρ X A) (U : X.Etaleᵒᵖ) :
    Module Λ' (A.obj.obj U) :=
  moduleOfSurjective ρ hρ _ fun r hr ↦ hA r hr U

/-- In `ZhangWeilII.Bridge.sectionsModule`, the scalar `ρ r` acts as `r`. -/
theorem sectionsModule_smul {A : EtaleModules.{u, 0} Λ X} (hA : killedByKer ρ X A)
    (U : X.Etaleᵒᵖ) (r : Λ) (x : A.obj.obj U) :
    letI := sectionsModule hρ hA U
    ρ r • x = r • x :=
  moduleOfSurjective_smul ρ hρ _ _ r x

/-- The underlying presheaf of `Λ'`-modules of `ZhangWeilII.Bridge.form`: the sections of `A`
with the `Λ'`-module structures `ZhangWeilII.Bridge.sectionsModule`. -/
def formPresheaf {A : EtaleModules.{u, 0} Λ X} (hA : killedByKer ρ X A) :
    X.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ' :=
  letI (U : X.Etaleᵒᵖ) : Module Λ' (A.obj.obj U) := sectionsModule hρ hA U
  { obj U := ModuleCat.of Λ' (A.obj.obj U)
    map {U V} i := ModuleCat.ofHom
      { toFun := (A.obj.map i).hom
        map_add' := map_add _
        map_smul' := fun c x ↦ by
          obtain ⟨r, rfl⟩ := hρ c
          exact (congrArg _ (sectionsModule_smul hρ hA U r x)).trans
            (((A.obj.map i).hom.map_smul r x).trans
              (sectionsModule_smul hρ hA V r _).symm) }
    map_id U := by ext x; exact ConcreteCategory.congr_hom (A.obj.map_id U) x
    map_comp i j := by ext x; exact ConcreteCategory.congr_hom (A.obj.map_comp i j) x }

/-- The sections of `ZhangWeilII.Bridge.formPresheaf` with scalars restricted along `ρ` are the
sections of `A`: the identity map is `Λ`-linear. -/
def formSectionsEquiv {A : EtaleModules.{u, 0} Λ X} (hA : killedByKer ρ X A) (U : X.Etaleᵒᵖ) :
    ((ModuleCat.restrictScalars.{u + 1} ρ).obj ((formPresheaf hρ hA).obj U)) ≃ₗ[Λ]
      A.obj.obj U where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' r x := sectionsModule_smul hρ hA U r x
  left_inv _ := rfl
  right_inv _ := rfl

/-- Restricting the scalars of `ZhangWeilII.Bridge.formPresheaf` gives back the presheaf
underlying `A`: the components are identity maps. -/
def formPresheafIso {A : EtaleModules.{u, 0} Λ X} (hA : killedByKer ρ X A) :
    formPresheaf hρ hA ⋙ ModuleCat.restrictScalars.{u + 1} ρ ≅ A.obj :=
  NatIso.ofComponents (fun U ↦ (formSectionsEquiv hρ hA U).toModuleIso)
    (fun i ↦ by ext x; rfl)

/-- **The `Λ'`-form** of a sheaf `A` of `Λ`-modules killed by the kernel of the surjection
`ρ : Λ →+* Λ'`: the same sections, on which `ρ r` acts as `r`. -/
def form {A : EtaleModules.{u, 0} Λ X} (hA : killedByKer ρ X A) : EtaleModules.{u, 0} Λ' X :=
  haveI : HasLimitsOfSize.{u, u + 1} (ModuleCat.{u + 1} Λ') :=
    ModuleCat.hasLimitsOfSize.{u, u + 1, u + 1, 0}
  haveI : ReflectsLimitsOfSize.{u, u + 1} (ModuleCat.restrictScalars.{u + 1} ρ) :=
    reflectsLimits_of_reflectsIsomorphisms
  ⟨formPresheaf hρ hA,
    Presheaf.isSheaf_of_isSheaf_comp _ _ (ModuleCat.restrictScalars.{u + 1} ρ)
      ((Presheaf.isSheaf_of_iso_iff (formPresheafIso hρ hA)).2 A.property)⟩

/-- **Restricting the scalars of the `Λ'`-form of `A` gives back `A`**; the components of this
isomorphism are identity maps. -/
def formIso {A : EtaleModules.{u, 0} Λ X} (hA : killedByKer ρ X A) :
    (etaleModuleRestrictScalars ρ X).obj (form hρ hA) ≅ A :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (formPresheafIso hρ hA)

/-- A morphism between sheaves of `Λ`-modules killed by the kernel of `ρ` is a morphism between
their `Λ'`-forms: the same maps on sections. -/
def formMap {A B : EtaleModules.{u, 0} Λ X} (hA : killedByKer ρ X A) (hB : killedByKer ρ X B)
    (φ : A ⟶ B) : form hρ hA ⟶ form hρ hB :=
  letI (U : X.Etaleᵒᵖ) : Module Λ' (A.obj.obj U) := sectionsModule hρ hA U
  letI (U : X.Etaleᵒᵖ) : Module Λ' (B.obj.obj U) := sectionsModule hρ hB U
  ObjectProperty.homMk
    { app := fun U ↦ ModuleCat.ofHom (X := A.obj.obj U) (Y := B.obj.obj U)
        { toFun := (φ.hom.app U).hom
          map_add' := map_add _
          map_smul' := fun c x ↦ by
            obtain ⟨r, rfl⟩ := hρ c
            exact (congrArg _ (sectionsModule_smul hρ hA U r x)).trans
              (((φ.hom.app U).hom.map_smul r x).trans
                (sectionsModule_smul hρ hB U r _).symm) }
      naturality := fun U V f ↦ by
        ext x
        exact ConcreteCategory.congr_hom (φ.hom.naturality f) x }

/-- The isomorphism `ZhangWeilII.Bridge.formIso` is natural. -/
theorem map_formMap_comp_formIso_hom {A B : EtaleModules.{u, 0} Λ X} (hA : killedByKer ρ X A)
    (hB : killedByKer ρ X B) (φ : A ⟶ B) :
    (etaleModuleRestrictScalars ρ X).map (formMap hρ hA hB φ) ≫ (formIso hρ hB).hom =
      (formIso hρ hA).hom ≫ φ := by
  ext U x
  rfl

/-- **The `Λ'`-form functor** on the sheaves of `Λ`-modules killed by the kernel of the
surjection `ρ : Λ →+* Λ'`. -/
def formFunctor : (killedByKer ρ X).FullSubcategory ⥤ EtaleModules.{u, 0} Λ' X where
  obj A := form hρ A.property
  map φ := formMap hρ _ _ φ.hom
  map_id A := by ext U x; rfl
  map_comp φ ψ := by ext U x; rfl

/-- **Restriction of scalars of the `Λ'`-form is the identity**, naturally. -/
def formFunctorIso :
    formFunctor (X := X) hρ ⋙ etaleModuleRestrictScalars ρ X ≅ (killedByKer ρ X).ι :=
  NatIso.ofComponents (fun A ↦ formIso hρ A.property)
    (fun φ ↦ map_formMap_comp_formIso_hom hρ _ _ φ.hom)

end Form

/-! ### Restriction of scalars along a surjection is fully faithful -/

section FullyFaithful

variable {Λ Λ' : Type} [Ring Λ] [Ring Λ'] (ρ : Λ →+* Λ') {X : Scheme.{u}}

/-- The restriction of scalars of a sheaf of `Λ'`-modules is killed by the kernel of `ρ`. -/
theorem killedByKer_restrictScalars (B : EtaleModules.{u, 0} Λ' X) :
    killedByKer ρ X ((etaleModuleRestrictScalars ρ X).obj B) := fun r hr U x ↦ by
  change ρ r • (show B.obj.obj U from x) = 0
  rw [hr, zero_smul]

variable {ρ}

/-- **Restriction of scalars along a surjective morphism of rings is fully faithful**: a
`Λ`-linear morphism between sheaves of `Λ'`-modules is `Λ'`-linear; the preimage of a morphism
has the same components. -/
def etaleModuleRestrictScalarsFullyFaithful (hρ : Function.Surjective ρ) (X : Scheme.{u}) :
    (etaleModuleRestrictScalars ρ X).FullyFaithful where
  preimage {A B} φ := ObjectProperty.homMk
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := (φ.hom.app U).hom
          map_add' := map_add (φ.hom.app U).hom
          map_smul' := fun l x ↦ by
            obtain ⟨r, rfl⟩ := hρ l
            exact (φ.hom.app U).hom.map_smul r x }
      naturality := fun U V f ↦ by
        ext x
        exact ConcreteCategory.congr_hom (φ.hom.naturality f) x }
  map_preimage φ := by ext U x; rfl
  preimage_map ψ := by ext U x; rfl

/-- **Restriction of scalars along a surjective morphism of rings is full.** -/
theorem etaleModuleRestrictScalars_full (hρ : Function.Surjective ρ) (X : Scheme.{u}) :
    (etaleModuleRestrictScalars ρ X).Full :=
  (etaleModuleRestrictScalarsFullyFaithful hρ X).full

/-- The `Λ'`-form of a monomorphism is a monomorphism. -/
theorem mono_formMap (hρ : Function.Surjective ρ) {A B : EtaleModules.{u, 0} Λ X}
    (hA : killedByKer ρ X A) (hB : killedByKer ρ X B) (φ : A ⟶ B) [Mono φ] :
    Mono (formMap hρ hA hB φ) := by
  have h : (etaleModuleRestrictScalars ρ X).map (formMap hρ hA hB φ) =
      (formIso hρ hA).hom ≫ φ ≫ (formIso hρ hB).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, map_formMap_comp_formIso_hom]
  have : Mono ((etaleModuleRestrictScalars ρ X).map (formMap hρ hA hB φ)) := by
    rw [h]; infer_instance
  exact (etaleModuleRestrictScalars ρ X).mono_of_mono_map this

end FullyFaithful

/-! ### Sheaves of `ℤ_ℓ`-modules killed by `ℓ^(M+1)` -/

section Padic

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (M : ℕ)

/-- The sheaves of `ℤ_ℓ`-modules on the small étale site of `X` killed by `ℓ^(M+1)`. -/
def killedByPow : ObjectProperty (EtaleModules.{u, 0} ℤ_[ℓ] X) :=
  fun A ↦ ℓ ^ (M + 1) • 𝟙 A = 0

/-- The sheaves killed by `ℓ^(M+1)` are killed by a positive integer: the hypothesis of the
library's statements on torsion sheaves, such as
`Stacks.EtaleCohomology.lowerShriekHomologyBaseChangeIso`. -/
theorem killedByPow_exists_pos (Q : EtaleModules.{u, 0} ℤ_[ℓ] X) (hQ : killedByPow ℓ X M Q) :
    ∃ m : ℕ, 0 < m ∧ m • 𝟙 Q = 0 :=
  ⟨ℓ ^ (M + 1), pow_pos (Fact.out : ℓ.Prime).pos _, hQ⟩

variable {ℓ X M} in
/-- A sheaf of `ℤ_ℓ`-modules is killed by `ℓ^(M+1)` if and only if all its sections are killed
by the kernel of `ℤ_ℓ → ℤ/ℓ^(M+1)`. -/
theorem killedByPow_iff_killedByKer (A : EtaleModules.{u, 0} ℤ_[ℓ] X) :
    killedByPow ℓ X M A ↔ killedByKer (PadicInt.toZModPow (p := ℓ) (M + 1)) X A := by
  constructor
  · intro h r hr U x
    have hx : (ℓ ^ (M + 1) : ℕ) • x = 0 :=
      congrArg (fun f : A ⟶ A ↦ (f.hom.app U).hom x) h
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1
      (show r ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ (M + 1)} by
        rw [← PadicInt.ker_toZModPow]; exact hr)
    rw [mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hx, smul_zero]
  · intro h
    ext U x
    have hx := h ((ℓ ^ (M + 1) : ℕ) : ℤ_[ℓ]) (by rw [map_natCast, ZMod.natCast_self]) U x
    rw [Nat.cast_smul_eq_nsmul] at hx
    exact hx

/-- The reduction `ℤ_ℓ → ℤ/ℓ^(M+1)` is surjective. -/
theorem toZModPow_surjective : Function.Surjective (PadicInt.toZModPow (p := ℓ) (M + 1)) :=
  ZMod.ringHom_surjective _

/-- The sections of a sheaf of `ℤ_ℓ`-modules killed by `ℓ^(M+1)` are killed by the kernel of
`ℤ_ℓ → ℤ/ℓ^(M+1)`. -/
theorem killedByPow_le :
    killedByPow ℓ X M ≤ killedByKer (PadicInt.toZModPow (p := ℓ) (M + 1)) X :=
  fun A h ↦ (killedByPow_iff_killedByKer A).1 h

/-- **The `ℤ/ℓ^(M+1)`-form** of the sheaves of `ℤ_ℓ`-modules killed by `ℓ^(M+1)`, as a
functor: the same sections and the same maps, with the residue class of `r : ℤ_ℓ` acting as
`r`. -/
def zmodForm :
    (killedByPow ℓ X M).FullSubcategory ⥤ EtaleModules.{u, 0} (ZMod (ℓ ^ (M + 1))) X :=
  ObjectProperty.ιOfLE (killedByPow_le ℓ X M) ⋙ formFunctor (toZModPow_surjective ℓ M)

/-- **Restricting the scalars of the `ℤ/ℓ^(M+1)`-form of a sheaf of `ℤ_ℓ`-modules killed by
`ℓ^(M+1)` gives back the sheaf**, naturally. -/
def zmodFormIso :
    zmodForm ℓ X M ⋙ etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) X ≅
      (killedByPow ℓ X M).ι :=
  NatIso.ofComponents
    (fun A ↦ formIso (toZModPow_surjective ℓ M) (killedByPow_le ℓ X M _ A.property))
    (fun φ ↦ map_formMap_comp_formIso_hom (toZModPow_surjective ℓ M) _ _ φ.hom)

/-- Restriction of scalars along `ℤ_ℓ → ℤ/ℓ^(M+1)` is full. -/
instance etaleModuleRestrictScalars_toZModPow_full :
    (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) X).Full :=
  etaleModuleRestrictScalars_full (toZModPow_surjective ℓ M) X

variable {ℓ X M} in
/-- An additive functor carries sheaves killed by `ℓ^(M+1)` to sheaves killed by `ℓ^(M+1)`. -/
theorem killedByPow_obj_of_additive {Y : Scheme.{u}}
    (F : EtaleModules.{u, 0} ℤ_[ℓ] X ⥤ EtaleModules.{u, 0} ℤ_[ℓ] Y) [F.Additive]
    {A : EtaleModules.{u, 0} ℤ_[ℓ] X} (hA : killedByPow ℓ X M A) :
    killedByPow ℓ Y M (F.obj A) := by
  change ℓ ^ (M + 1) • 𝟙 (F.obj A) = 0
  rw [← F.map_id, ← F.map_nsmul, (hA : ℓ ^ (M + 1) • 𝟙 A = 0), F.map_zero]

end Padic

/-! ### The lax structure of restriction of scalars along a surjection is an isomorphism -/

section Tensor

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {ρ : Λ →+* Λ'} {X : Scheme.{u}}

/-- Multiplication by a scalar, as an endomorphism of a sheaf of modules over a commutative
ring. -/
def smulEnd (r : Λ) (T : EtaleModules.{u, 0} Λ X) : T ⟶ T :=
  ObjectProperty.homMk
    { app := fun U ↦ ModuleCat.ofHom (r • LinearMap.id)
      naturality := fun U V f ↦ by
        ext x
        exact ((T.obj.map f).hom.map_smul r x).symm }

/-- The tensor product of a sheaf killed by the kernel of `ρ` with any sheaf is killed by the
kernel of `ρ`. -/
theorem killedByKer_tensor_left {F : EtaleModules.{u, 0} Λ X} (hF : killedByKer ρ X F)
    (G : EtaleModules.{u, 0} Λ X) : killedByKer ρ X (F ⊗ G) := by
  intro r hr U x
  have h : smulEnd r (F ⊗ G) = 0 := by
    refine sheafTensor_hom_ext fun V a c ↦ ?_
    rw [sheafTensorBilinear_eq_app, sheafTensorBilinear_eq_app (0 : F ⊗ G ⟶ F ⊗ G)]
    change r • Sheaf.tensorBilinear (𝟙 (F ⊗ G)) V a c = 0
    rw [← LinearMap.map_smul₂, hF r hr V a, LinearMap.map_zero₂]
  exact congrArg (fun f : F ⊗ G ⟶ F ⊗ G ↦ (f.hom.app U).hom x) h

variable (hρ : Function.Surjective ρ) (A B : EtaleModules.{u, 0} Λ' X)

variable (ρ) in
/-- The tensor product over `Λ` of two sheaves of `Λ'`-modules is killed by the kernel of
`ρ`. -/
theorem killedByKer_tensor_restrictScalars :
    killedByKer ρ X ((etaleModuleRestrictScalars ρ X).obj A ⊗
      (etaleModuleRestrictScalars ρ X).obj B) :=
  killedByKer_tensor_left (killedByKer_restrictScalars ρ A) _

/-- The `Λ'`-form of the tensor product over `Λ` of two sheaves of `Λ'`-modules. -/
abbrev tensorForm : EtaleModules.{u, 0} Λ' X :=
  form hρ (killedByKer_tensor_restrictScalars ρ A B)

/-- The pure tensors `a ⊗ b` of `res_ρ A ⊗_Λ res_ρ B`, as a `Λ'`-bilinear map with values in
its `Λ'`-form. -/
def tensorFormBilinear (U : X.Etaleᵒᵖ) :
    A.obj.obj U →ₗ[Λ'] B.obj.obj U →ₗ[Λ'] (tensorForm hρ A B).obj.obj U :=
  LinearMap.mk₂ Λ'
    (fun a c ↦ Sheaf.tensorBilinear (𝟙 ((etaleModuleRestrictScalars ρ X).obj A ⊗
      (etaleModuleRestrictScalars ρ X).obj B)) U a c)
    (fun a a' c ↦ (Sheaf.tensorBilinear (𝟙 ((etaleModuleRestrictScalars ρ X).obj A ⊗
      (etaleModuleRestrictScalars ρ X).obj B)) U).map_add₂ a a' c)
    (fun l a c ↦ by
      obtain ⟨r, rfl⟩ := hρ l
      exact ((Sheaf.tensorBilinear (𝟙 ((etaleModuleRestrictScalars ρ X).obj A ⊗
        (etaleModuleRestrictScalars ρ X).obj B)) U).map_smul₂ r a c).trans
          (sectionsModule_smul hρ (killedByKer_tensor_restrictScalars ρ A B) U r _).symm)
    (fun a c c' ↦ (Sheaf.tensorBilinear (𝟙 ((etaleModuleRestrictScalars ρ X).obj A ⊗
      (etaleModuleRestrictScalars ρ X).obj B)) U a).map_add c c')
    (fun l a c ↦ by
      obtain ⟨r, rfl⟩ := hρ l
      exact ((Sheaf.tensorBilinear (𝟙 ((etaleModuleRestrictScalars ρ X).obj A ⊗
        (etaleModuleRestrictScalars ρ X).obj B)) U a).map_smul r c).trans
          (sectionsModule_smul hρ (killedByKer_tensor_restrictScalars ρ A B) U r _).symm)

/-- The morphism from `A ⊗_{Λ'} B` to the `Λ'`-form of `res_ρ A ⊗_Λ res_ρ B` sending `a ⊗ b`
to `a ⊗ b`. -/
def tensorFormDesc : A ⊗ B ⟶ tensorForm hρ A B :=
  Sheaf.tensorDesc.{u + 1, u, u + 1, 0} (tensorFormBilinear hρ A B)
    (fun f a c ↦ Sheaf.tensorBilinear_naturality
      (𝟙 ((etaleModuleRestrictScalars ρ X).obj A ⊗ (etaleModuleRestrictScalars ρ X).obj B))
      f a c)

/-- The inverse of the lax structure of restriction of scalars along a surjection:
`res_ρ (A ⊗_{Λ'} B) ⟶ res_ρ A ⊗_Λ res_ρ B`, `a ⊗ b ↦ a ⊗ b`. -/
def etaleModuleRestrictScalarsTensorInv :
    (etaleModuleRestrictScalars ρ X).obj (A ⊗ B) ⟶
      (etaleModuleRestrictScalars ρ X).obj A ⊗ (etaleModuleRestrictScalars ρ X).obj B :=
  (etaleModuleRestrictScalars ρ X).map (tensorFormDesc hρ A B) ≫
    (formIso hρ (killedByKer_tensor_restrictScalars ρ A B)).hom

/-- The inverse of the lax structure of restriction of scalars along a surjection sends the
pure tensor `a ⊗ b` of `A ⊗_{Λ'} B` to the pure tensor `a ⊗ b` of `res_ρ A ⊗_Λ res_ρ B`. -/
theorem etaleModuleRestrictScalarsTensorInv_app_tensorBilinear (U : X.Etaleᵒᵖ)
    (a : A.obj.obj U) (c : B.obj.obj U) :
    ((etaleModuleRestrictScalarsTensorInv hρ A B).hom.app U).hom
        (Sheaf.tensorBilinear (𝟙 (A ⊗ B)) U a c) =
      Sheaf.tensorBilinear (𝟙 ((etaleModuleRestrictScalars ρ X).obj A ⊗
        (etaleModuleRestrictScalars ρ X).obj B)) U a c := by
  have h := sheafTensorBilinear_eq_app (tensorFormDesc hρ A B) U a c
  have h' := sheafTensorBilinear_tensorDesc (tensorFormBilinear hρ A B)
    (fun f a c ↦ Sheaf.tensorBilinear_naturality
      (𝟙 ((etaleModuleRestrictScalars ρ X).obj A ⊗ (etaleModuleRestrictScalars ρ X).obj B))
      f a c) U a c
  exact h.symm.trans h'

/-- The lax structure of restriction of scalars along a surjection followed by its inverse is
the identity. -/
theorem etaleModuleRestrictScalarsTensorHom_comp_inv :
    etaleModuleRestrictScalarsTensorHom ρ A B ≫ etaleModuleRestrictScalarsTensorInv hρ A B =
      𝟙 _ := by
  refine sheafTensor_hom_ext fun U a c ↦ ?_
  rw [sheafTensorBilinear_comp, tensorBilinear_etaleModuleRestrictScalarsTensorHom]
  exact etaleModuleRestrictScalarsTensorInv_app_tensorBilinear hρ A B U a c

/-- The inverse of the lax structure of restriction of scalars along a surjection followed by
the lax structure is the identity. -/
theorem etaleModuleRestrictScalarsTensorInv_comp_hom :
    etaleModuleRestrictScalarsTensorInv hρ A B ≫ etaleModuleRestrictScalarsTensorHom ρ A B =
      𝟙 _ := by
  have := etaleModuleRestrictScalars_full hρ X
  obtain ⟨g, hg⟩ := (etaleModuleRestrictScalars ρ X).map_surjective
    ((formIso hρ (killedByKer_tensor_restrictScalars ρ A B)).hom ≫
      etaleModuleRestrictScalarsTensorHom ρ A B)
  have hid : tensorFormDesc hρ A B ≫ g = 𝟙 (A ⊗ B) := by
    refine sheafTensor_hom_ext fun U a c ↦ ?_
    rw [sheafTensorBilinear_comp]
    have h' := sheafTensorBilinear_tensorDesc (tensorFormBilinear hρ A B)
      (fun f a c ↦ Sheaf.tensorBilinear_naturality
        (𝟙 ((etaleModuleRestrictScalars ρ X).obj A ⊗ (etaleModuleRestrictScalars ρ X).obj B))
        f a c) U a c
    have hg' : (g.hom.app U).hom (tensorFormBilinear hρ A B U a c) =
        ((etaleModuleRestrictScalarsTensorHom ρ A B).hom.app U).hom
          (Sheaf.tensorBilinear (𝟙 ((etaleModuleRestrictScalars ρ X).obj A ⊗
            (etaleModuleRestrictScalars ρ X).obj B)) U a c) :=
      ConcreteCategory.congr_hom (congrArg (fun t ↦ t.hom.app U) hg) _
    have h₁ := sheafTensorBilinear_eq_app (etaleModuleRestrictScalarsTensorHom ρ A B) U a c
    have h₂ := tensorBilinear_etaleModuleRestrictScalarsTensorHom ρ A B U a c
    exact (congrArg (g.hom.app U).hom h').trans (hg'.trans (h₁.symm.trans h₂))
  rw [etaleModuleRestrictScalarsTensorInv, Category.assoc, ← hg, ← Functor.map_comp, hid,
    CategoryTheory.Functor.map_id]

/-- **The isomorphism `res_ρ A ⊗_Λ res_ρ B ≅ res_ρ (A ⊗_{Λ'} B)`** for a surjective morphism
of rings `ρ : Λ →+* Λ'`; its morphism is the lax structure
`Stacks.EtaleCohomology.etaleModuleRestrictScalarsTensorHom`. -/
@[simps]
def etaleModuleRestrictScalarsTensorIso :
    (etaleModuleRestrictScalars ρ X).obj A ⊗ (etaleModuleRestrictScalars ρ X).obj B ≅
      (etaleModuleRestrictScalars ρ X).obj (A ⊗ B) where
  hom := etaleModuleRestrictScalarsTensorHom ρ A B
  inv := etaleModuleRestrictScalarsTensorInv hρ A B
  hom_inv_id := etaleModuleRestrictScalarsTensorHom_comp_inv hρ A B
  inv_hom_id := etaleModuleRestrictScalarsTensorInv_comp_hom hρ A B

/-- The isomorphism `res_ρ A ⊗_Λ res_ρ N ≅ res_ρ (A ⊗_{Λ'} N)`, naturally in `A`. -/
def etaleModuleRestrictScalarsTensorRightIso (N : EtaleModules.{u, 0} Λ' X) :
    etaleModuleRestrictScalars ρ X ⋙ tensorRight ((etaleModuleRestrictScalars ρ X).obj N) ≅
      tensorRight N ⋙ etaleModuleRestrictScalars ρ X :=
  NatIso.ofComponents (fun A ↦ etaleModuleRestrictScalarsTensorIso hρ A N) fun {A A'} φ ↦ by
    have h := tensorHom_comp_etaleModuleRestrictScalarsTensorHom ρ φ (𝟙 N)
    rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h
    exact h

/-- **On the sheaves killed by the kernel of the surjection `ρ`, tensoring over `Λ` with
`res_ρ N` is tensoring the `Λ'`-form with `N`**: `A ⊗_Λ res_ρ N ≅ res_ρ (form A ⊗_{Λ'} N)`,
naturally in `A`. -/
def formTensorRightIso (N : EtaleModules.{u, 0} Λ' X) :
    (killedByKer ρ X).ι ⋙ tensorRight ((etaleModuleRestrictScalars ρ X).obj N) ≅
      formFunctor hρ ⋙ tensorRight N ⋙ etaleModuleRestrictScalars ρ X :=
  Functor.isoWhiskerRight (formFunctorIso hρ).symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (etaleModuleRestrictScalarsTensorRightIso hρ N)

include hρ in
/-- **Tensoring with `res_ρ N` preserves monomorphisms between sheaves killed by the kernel of
the surjection `ρ`** as soon as tensoring with `N` preserves monomorphisms. -/
theorem mono_whiskerRight_restrictScalars {F F' : EtaleModules.{u, 0} Λ X}
    (hF : killedByKer ρ X F) (hF' : killedByKer ρ X F') (φ : F ⟶ F') [Mono φ]
    (N : EtaleModules.{u, 0} Λ' X) [(tensorRight N).PreservesMonomorphisms] :
    Mono (φ ▷ (etaleModuleRestrictScalars ρ X).obj N) := by
  let φ' : (⟨F, hF⟩ : (killedByKer ρ X).FullSubcategory) ⟶ ⟨F', hF'⟩ := ObjectProperty.homMk φ
  have hnat := (formTensorRightIso hρ N).hom.naturality φ'
  have h₁ : Mono (formMap hρ hF hF' φ) := mono_formMap hρ hF hF' φ
  have h₂ : Mono ((formFunctor hρ ⋙ tensorRight N ⋙ etaleModuleRestrictScalars ρ X).map φ') := by
    change Mono ((etaleModuleRestrictScalars ρ X).map
      ((tensorRight N).map (formMap hρ hF hF' φ)))
    infer_instance
  have h₃ : Mono (((killedByKer ρ X).ι ⋙ tensorRight
      ((etaleModuleRestrictScalars ρ X).obj N)).map φ' ≫
        (formTensorRightIso hρ N).hom.app ⟨F', hF'⟩) := by
    rw [hnat]
    have : IsIso ((formTensorRightIso hρ N).hom.app ⟨F, hF⟩) :=
      ((formTensorRightIso hρ N).app ⟨F, hF⟩).isIso_hom
    exact mono_comp' (IsIso.mono_of_iso _) h₂
  exact @mono_of_mono _ _ _ _ _ (φ ▷ (etaleModuleRestrictScalars ρ X).obj N)
    ((formTensorRightIso hρ N).hom.app ⟨F', hF'⟩) h₃

end Tensor

/-! ### Tensor products of sheaves of `ℤ_ℓ`-modules killed by `ℓ^(M+1)` -/

section PadicTensor

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (M : ℕ)

variable {ℓ X M} in
/-- The tensor product of a sheaf killed by `ℓ^(M+1)` with any sheaf is killed by `ℓ^(M+1)`. -/
theorem killedByPow_tensor_left {A : EtaleModules.{u, 0} ℤ_[ℓ] X} (hA : killedByPow ℓ X M A)
    (G : EtaleModules.{u, 0} ℤ_[ℓ] X) : killedByPow ℓ X M (A ⊗ G) :=
  (killedByPow_iff_killedByKer _).2
    (killedByKer_tensor_left ((killedByPow_iff_killedByKer _).1 hA) G)

/-- **On the sheaves of `ℤ_ℓ`-modules killed by `ℓ^(M+1)`, tensoring over `ℤ_ℓ` with the
restriction of scalars of a sheaf `N` of `ℤ/ℓ^(M+1)`-modules is tensoring the `ℤ/ℓ^(M+1)`-form
with `N`**: `A ⊗ res N ≅ res (zmodForm A ⊗ N)`, naturally in `A`. -/
def zmodFormTensorRightIso (N : EtaleModules.{u, 0} (ZMod (ℓ ^ (M + 1))) X) :
    (killedByPow ℓ X M).ι ⋙ tensorRight
        ((etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) X).obj N) ≅
      zmodForm ℓ X M ⋙ tensorRight N ⋙
        etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) X :=
  Functor.isoWhiskerRight (zmodFormIso ℓ X M).symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (etaleModuleRestrictScalarsTensorRightIso (toZModPow_surjective ℓ M) N)

variable {ℓ X M} in
/-- **Tensoring with a sheaf with a `ℤ/ℓ^(M+1)`-form `N` such that `- ⊗ N` preserves
monomorphisms preserves the monomorphisms between sheaves of `ℤ_ℓ`-modules killed by
`ℓ^(M+1)`.** -/
theorem mono_whiskerRight_restrictScalars_of_killedByPow {A A' : EtaleModules.{u, 0} ℤ_[ℓ] X}
    (hA : killedByPow ℓ X M A) (hA' : killedByPow ℓ X M A') (φ : A ⟶ A') [Mono φ]
    (N : EtaleModules.{u, 0} (ZMod (ℓ ^ (M + 1))) X) [(tensorRight N).PreservesMonomorphisms] :
    Mono (φ ▷ (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (M + 1)) X).obj N) :=
  mono_whiskerRight_restrictScalars (toZModPow_surjective ℓ M) (killedByPow_le ℓ X M _ hA)
    (killedByPow_le ℓ X M _ hA') φ N

end PadicTensor

end Bridge

end ZhangWeilII
