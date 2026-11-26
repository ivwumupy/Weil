module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Vanishing
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import StacksFrontier.Algebra.Module.Injective.ZModPrimePower
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicLimitWeights
public import StacksFrontier.Homology.Perfect.ZModPrimePowerReduction

/-! # Tensor products of ℓ-adic towers and their rational inverse limits -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology TensorProduct

universe v

namespace ZhangWeilII

/-! ### König's lemma for towers -/

section Koenig

variable {R : Type*} [Ring R] {D T : ℕᵒᵖ ⥤ ModuleCat.{v} R} (FD : D ⟶ D) (FT : T ⟶ T)

/-- A family of maps `ϑ m : D_m ⟶ T_m` for `m ≤ M` between the levels of two towers of modules
with endomorphisms `FD`, `FT` is a *truncated injective equivariant morphism of towers* if the
maps are injective, commute with the transition maps `D_{m+1} ⟶ D_m`, `T_{m+1} ⟶ T_m` for
`m + 1 ≤ M`, and commute with the endomorphisms. -/
structure IsTruncatedTowerHom (M : ℕ)
    (ϑ : ∀ m : ℕ, m ≤ M → (D.obj (op m) ⟶ T.obj (op m))) : Prop where
  /-- The maps are injective. -/
  injective : ∀ m hm, Function.Injective (ϑ m hm)
  /-- The maps commute with the transition maps. -/
  comm : ∀ m (hm : m + 1 ≤ M), D.map (homOfLE (Nat.le_succ m)).op ≫ ϑ m (Nat.le_of_succ_le hm) =
    ϑ (m + 1) hm ≫ T.map (homOfLE (Nat.le_succ m)).op
  /-- The maps commute with the endomorphisms. -/
  equivariant : ∀ m hm, FD.app (op m) ≫ ϑ m hm = ϑ m hm ≫ FT.app (op m)

end Koenig

/-! ### Elements of towers of modules and of their limits -/

section Elements

variable {R : Type*} [Ring R]

/-- Transition maps of a tower of modules compose, elementwise. -/
private theorem tower_map_map (S : ℕᵒᵖ ⥤ ModuleCat.{v} R) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (x : S.obj (op k)) :
    S.map (homOfLE hij).op (S.map (homOfLE hjk).op x) = S.map (homOfLE (hij.trans hjk)).op x := by
  rw [← ConcreteCategory.comp_apply, ← S.map_comp]
  rfl

/-- The transition map of a tower of modules from a level to itself is the identity. -/
private theorem tower_map_self (S : ℕᵒᵖ ⥤ ModuleCat.{v} R) (i : ℕ) (x : S.obj (op i)) :
    S.map (homOfLE (le_refl i)).op x = x := by
  have h : S.map (homOfLE (le_refl i)).op = 𝟙 _ := S.map_id _
  rw [h]
  rfl

/-- A family of elements of the levels of a tower which is compatible with the one-step
transition maps is compatible with all transition maps. -/
private theorem tower_map_of_succ (S : ℕᵒᵖ ⥤ ModuleCat.{v} R) (x : ∀ m : ℕ, S.obj (op m))
    (hx : ∀ m, S.map (homOfLE (Nat.le_succ m)).op (x (m + 1)) = x m) {m n : ℕ} (h : m ≤ n) :
    S.map (homOfLE h).op (x n) = x m := by
  induction n, h using Nat.le_induction with
  | base => exact tower_map_self S m _
  | succ n hmn ih => rw [← tower_map_map S hmn (Nat.le_succ n), hx, ih]

/-- Elements of the limit of a tower of modules are determined by their components. -/
private theorem tower_limit_ext (S : ℕᵒᵖ ⥤ ModuleCat.{v} R) (x y : (limit S : ModuleCat.{v} R))
    (h : ∀ m : ℕ, limit.π S (op m) x = limit.π S (op m) y) : x = y :=
  Concrete.limit_ext S x y fun n => h n.unop

/-- A compatible family of elements of the levels of a tower of modules comes from an element
of the limit. -/
private theorem exists_limit_π_eq (S : ℕᵒᵖ ⥤ ModuleCat.{v} R) (x : ∀ m : ℕ, S.obj (op m))
    (hx : ∀ m, S.map (homOfLE (Nat.le_succ m)).op (x (m + 1)) = x m) :
    ∃ y : (limit S : ModuleCat.{v} R), ∀ m, limit.π S (op m) y = x m := by
  let t : (S ⋙ forget (ModuleCat.{v} R)).sections :=
    ⟨fun n => x n.unop, fun {m n} φ => tower_map_of_succ S x hx (leOfHom φ.unop)⟩
  refine ⟨(Types.isLimitEquivSections (isLimitOfPreserves (forget (ModuleCat.{v} R))
    (limit.isLimit S))).symm t, fun m => ?_⟩
  simpa using Types.isLimitEquivSections_symm_apply
    (isLimitOfPreserves (forget (ModuleCat.{v} R)) (limit.isLimit S)) t (op m)

end Elements

/-! ### Freeness of strict towers inside a tower with an injective Verschiebung -/

section Verschiebung

variable {R : Type*} [Ring R] {ℓ : ℕ} {Ω A : ℕᵒᵖ ⥤ ModuleCat.{v} R}

/-- In a tower with surjective one-step transition maps, all transition maps are surjective. -/
private theorem surjective_tower_map
    (hsurj : ∀ m : ℕ, Function.Surjective (Ω.map (homOfLE (Nat.le_succ m)).op)) (m a : ℕ) :
    Function.Surjective (Ω.map (homOfLE (Nat.le_add_right m a)).op) := by
  induction a with
  | zero => exact fun x => ⟨x, tower_map_self Ω m x⟩
  | succ a ih =>
    intro x
    obtain ⟨y, rfl⟩ := ih x
    obtain ⟨z, rfl⟩ := hsurj (m + a) y
    exact ⟨z, (tower_map_map Ω _ _ z).symm⟩

/-- In a strict `ℓ`-adic tower, the kernel of the transition map `Ω_{m+a} → Ω_m` is contained in
`ℓ^(m+1) Ω_{m+a}`. -/
private theorem exists_eq_pow_smul_of_tower_map_eq_zero
    (hsurj : ∀ m : ℕ, Function.Surjective (Ω.map (homOfLE (Nat.le_succ m)).op))
    (hker : ∀ (m : ℕ) (x : Ω.obj (op (m + 1))),
      Ω.map (homOfLE (Nat.le_succ m)).op x = 0 → ∃ y, x = ℓ ^ (m + 1) • y)
    (m a : ℕ) (z : Ω.obj (op (m + a)))
    (hz : Ω.map (homOfLE (Nat.le_add_right m a)).op z = 0) : ∃ y, z = ℓ ^ (m + 1) • y := by
  induction a with
  | zero => exact ⟨0, by rw [smul_zero, ← hz, tower_map_self Ω m z]⟩
  | succ a ih =>
    obtain ⟨y, hy⟩ := ih (Ω.map (homOfLE (Nat.le_succ (m + a))).op z)
      (by rw [tower_map_map]; exact hz)
    obtain ⟨y', rfl⟩ := hsurj (m + a) y
    obtain ⟨w, hw⟩ := hker (m + a) (z - ℓ ^ (m + 1) • y')
      (by rw [map_sub, map_nsmul, hy, sub_self])
    refine ⟨y' + ℓ ^ a • w, ?_⟩
    rw [smul_add, smul_smul, ← pow_add, show m + 1 + a = m + a + 1 by omega, ← hw]
    abel

/-- In a tower with an injective Verschiebung, an element of `A_{m+a}` killed by `ℓ^a` maps to
zero in `A_m`. -/
private theorem tower_map_eq_zero_of_pow_smul_eq_zero
    (v : ∀ m : ℕ, A.obj (op m) ⟶ A.obj (op (m + 1))) (hv : ∀ m : ℕ, Function.Injective (v m))
    (htv : ∀ m : ℕ, A.map (homOfLE (Nat.le_succ m)).op ≫ v m = ℓ • 𝟙 _) (m a : ℕ)
    (w : A.obj (op (m + a))) (hw : ℓ ^ a • w = 0) :
    A.map (homOfLE (Nat.le_add_right m a)).op w = 0 := by
  induction a with
  | zero =>
    rw [pow_zero, one_smul] at hw
    rw [hw, map_zero]
  | succ a ih =>
    have h1 : v (m + a) (A.map (homOfLE (Nat.le_succ (m + a))).op w) = ℓ • w := by
      have := ConcreteCategory.congr_hom (htv (m + a)) w
      simpa using this
    have h2 : ℓ ^ a • A.map (homOfLE (Nat.le_succ (m + a))).op w = 0 := by
      apply hv (m + a)
      rw [map_nsmul, h1, map_zero, smul_smul, ← pow_succ]
      exact hw
    rw [← tower_map_map A (Nat.le_add_right m a) (Nat.le_succ (m + a)) w]
    exact ih _ h2

/-- **(L2).** Let `Ω` be a strict `ℓ`-adic tower of modules: the transition maps `Ω_{m+1} → Ω_m`
are surjective with kernel contained in `ℓ^(m+1) Ω_{m+1}`. Assume that `Ω` has a levelwise
injective morphism into a tower `A` carrying injective maps `v m : A_m ⟶ A_{m+1}` (a
*Verschiebung*) whose composites `A_{m+1} ⟶ A_m ⟶ A_{m+1}` with the transition maps are
multiplication by `ℓ`. Then every `Ω_m` is free over `ℤ/ℓ^(m+1)`, in the form
`Stacks.ZModPrimePower.IsPowExact ℓ (m + 1) Ω_m`: an element killed by `ℓ^a`, `a ≤ m + 1`, is a
multiple of `ℓ^(m+1-a)`. -/
theorem isPowExact_of_injective_verschiebung
    (hsurj : ∀ m : ℕ, Function.Surjective (Ω.map (homOfLE (Nat.le_succ m)).op))
    (hker : ∀ (m : ℕ) (x : Ω.obj (op (m + 1))),
      Ω.map (homOfLE (Nat.le_succ m)).op x = 0 → ∃ y, x = ℓ ^ (m + 1) • y)
    (ι : Ω ⟶ A) (hι : ∀ m : ℕ, Function.Injective (ι.app (op m)))
    (v : ∀ m : ℕ, A.obj (op m) ⟶ A.obj (op (m + 1))) (hv : ∀ m : ℕ, Function.Injective (v m))
    (htv : ∀ m : ℕ, A.map (homOfLE (Nat.le_succ m)).op ≫ v m = ℓ • 𝟙 _) (m : ℕ) :
    Stacks.ZModPrimePower.IsPowExact ℓ (m + 1) (Ω.obj (op m)) := by
  intro a ha x hx
  -- lift `x` to `x'` in `Ω_{m+a}`; then `ℓ^a x' = ℓ^(m+1) y`
  obtain ⟨x', rfl⟩ := surjective_tower_map hsurj m a x
  obtain ⟨y, hy⟩ := exists_eq_pow_smul_of_tower_map_eq_zero hsurj hker m a (ℓ ^ a • x')
    (by rw [map_nsmul, hx])
  have hz : ℓ ^ a • (x' - ℓ ^ (m + 1 - a) • y) = 0 := by
    rw [smul_sub, smul_smul, ← pow_add, Nat.add_sub_cancel' ha, hy, sub_self]
  -- `x' - ℓ^(m+1-a) y` is killed by `ℓ^a`, hence maps to zero in `A_m`, hence in `Ω_m`
  have h1 : A.map (homOfLE (Nat.le_add_right m a)).op
      (ι.app (op (m + a)) (x' - ℓ ^ (m + 1 - a) • y)) = 0 :=
    tower_map_eq_zero_of_pow_smul_eq_zero v hv htv m a _ (by rw [← map_nsmul, hz, map_zero])
  have h2 : Ω.map (homOfLE (Nat.le_add_right m a)).op (x' - ℓ ^ (m + 1 - a) • y) = 0 := by
    apply hι m
    rw [map_zero, ← h1]
    exact NatTrans.naturality_apply ι (homOfLE (Nat.le_add_right m a)).op _
  refine ⟨Ω.map (homOfLE (Nat.le_add_right m a)).op y, ?_⟩
  rw [map_sub, map_nsmul, sub_eq_zero] at h2
  exact h2.symm

/-- **From the exactness property to freeness.** A finite module over `ℤ/ℓ^(n+1)` in which every
element killed by `ℓ^a` is a multiple of `ℓ^(n+1-a)` (`Stacks.ZModPrimePower.IsPowExact`) is
free: it is flat and finite over a local ring. This converts the conclusion of
`ZhangWeilII.isPowExact_of_injective_verschiebung`, transported along an additive isomorphism by
`Stacks.ZModPrimePower.IsPowExact.of_addEquiv`, into `Module.Free`. -/
theorem free_of_isPowExact {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ} {M : Type*} [AddCommGroup M]
    [Module (ZMod (ℓ ^ (n + 1))) M] [Finite M]
    (hM : Stacks.ZModPrimePower.IsPowExact ℓ (n + 1) M) : Module.Free (ZMod (ℓ ^ (n + 1))) M := by
  have : Fact (1 < ℓ ^ (n + 1)) :=
    ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : ℓ.Prime).one_lt⟩
  have : IsLocalRing (ZMod (ℓ ^ (n + 1))) :=
    IsLocalRing.of_surjective' (PadicInt.toZModPow (n + 1)) (ZMod.ringHom_surjective _)
  have : Module.Finite (ZMod (ℓ ^ (n + 1))) M := Module.Finite.of_finite
  have : Module.Flat (ZMod (ℓ ^ (n + 1))) M := Stacks.ZModPrimePower.flat_of_isPowExact hM
  exact Module.free_of_flat_of_isLocalRing

end Verschiebung

/-! ### The tensor product of two towers -/

section TensorTower

variable {R : Type*} [CommRing R]

/-- The tower `m ↦ Ω_m ⊗[R] V_m` of the tensor products (of the underlying modules) of the
levels of two towers of `R`-modules, with the tensor products of the transition maps. -/
def tensorTower (Ω V : ℕᵒᵖ ⥤ ModuleCat.{v} R) : ℕᵒᵖ ⥤ ModuleCat.{v} R where
  obj m := ModuleCat.of R (Ω.obj m ⊗[R] V.obj m)
  map f := ModuleCat.ofHom (TensorProduct.map (Ω.map f).hom (V.map f).hom)
  map_id m := by
    ext : 1
    simp
  map_comp f g := by
    ext : 1
    simp [TensorProduct.map_comp]

/-- The morphism of towers `m ↦ f_m ⊗ g_m : Ω_m ⊗ V_m ⟶ Ω'_m ⊗ V'_m` induced by two morphisms
of towers. -/
def tensorTowerMap {Ω Ω' V V' : ℕᵒᵖ ⥤ ModuleCat.{v} R} (f : Ω ⟶ Ω') (g : V ⟶ V') :
    tensorTower Ω V ⟶ tensorTower Ω' V' where
  app m := ModuleCat.ofHom (TensorProduct.map (f.app m).hom (g.app m).hom)
  naturality m m' φ := by
    ext : 1
    change TensorProduct.map (f.app m').hom (g.app m').hom ∘ₗ
        TensorProduct.map (Ω.map φ).hom (V.map φ).hom =
      TensorProduct.map (Ω'.map φ).hom (V'.map φ).hom ∘ₗ
        TensorProduct.map (f.app m).hom (g.app m).hom
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, ← ModuleCat.hom_comp,
      ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, f.naturality,
      g.naturality]

/-- The cone over the tower `m ↦ Ω_m ⊗ V_m` with apex `(lim Ω) ⊗ (lim V)`, given by the tensor
products of the projections. -/
def limTensorCone (Ω V : ℕᵒᵖ ⥤ ModuleCat.{v} R) : Cone (tensorTower Ω V) where
  pt := ModuleCat.of R ((limit Ω : ModuleCat.{v} R) ⊗[R] (limit V : ModuleCat.{v} R))
  π :=
    { app := fun m => ModuleCat.ofHom (TensorProduct.map (limit.π Ω m).hom (limit.π V m).hom)
      naturality := fun m m' φ => by
        ext : 1
        change TensorProduct.map (limit.π Ω m').hom (limit.π V m').hom ∘ₗ LinearMap.id =
          TensorProduct.map (Ω.map φ).hom (V.map φ).hom ∘ₗ
            TensorProduct.map (limit.π Ω m).hom (limit.π V m).hom
        rw [← TensorProduct.map_comp, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, limit.w,
          limit.w, LinearMap.comp_id] }

/-- **The canonical map `(lim Ω) ⊗ (lim V) ⟶ lim (Ω ⊗ V)`** for two towers of modules. -/
def limTensorMap (Ω V : ℕᵒᵖ ⥤ ModuleCat.{v} R) :
    ModuleCat.of R ((limit Ω : ModuleCat.{v} R) ⊗[R] (limit V : ModuleCat.{v} R)) ⟶
      limit (tensorTower Ω V) :=
  limit.lift _ (limTensorCone Ω V)

/-- The components of the canonical map `(lim Ω) ⊗ (lim V) ⟶ lim (Ω ⊗ V)`. -/
theorem limTensorMap_π (Ω V : ℕᵒᵖ ⥤ ModuleCat.{v} R) (m : ℕᵒᵖ) :
    limTensorMap Ω V ≫ limit.π (tensorTower Ω V) m =
      ModuleCat.ofHom (TensorProduct.map (limit.π Ω m).hom (limit.π V m).hom) :=
  limit.lift_π _ m

/-- The canonical map `(lim Ω) ⊗ (lim V) ⟶ lim (Ω ⊗ V)` is natural in the two towers. -/
theorem limTensorMap_naturality {Ω Ω' V V' : ℕᵒᵖ ⥤ ModuleCat.{v} R} (f : Ω ⟶ Ω') (g : V ⟶ V') :
    limTensorMap Ω V ≫ limMap (tensorTowerMap f g) =
      ModuleCat.ofHom (TensorProduct.map (limMap f).hom (limMap g).hom) ≫ limTensorMap Ω' V' := by
  refine limit.hom_ext fun m => ?_
  rw [Category.assoc, limMap_π, ← Category.assoc, limTensorMap_π, Category.assoc, limTensorMap_π]
  ext : 1
  change TensorProduct.map (f.app m).hom (g.app m).hom ∘ₗ
      TensorProduct.map (limit.π Ω m).hom (limit.π V m).hom =
    TensorProduct.map (limit.π Ω' m).hom (limit.π V' m).hom ∘ₗ
      TensorProduct.map (limMap f).hom (limMap g).hom
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, ← ModuleCat.hom_comp,
    ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, limMap_π, limMap_π]

end TensorTower

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-! ### Injectivity in the limit -/

/-- Extension of scalars from `ℤ_ℓ` to `ℚ_ℓ` preserves injectivity, `ℚ_ℓ` being flat. -/
theorem injective_extendScalars_padic {M N : ModuleCat.{v} ℤ_[ℓ]} (f : M ⟶ N)
    (hf : Function.Injective f) :
    Function.Injective ((ModuleCat.extendScalars.{0, 0, v} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map f) := by
  have : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
  change Function.Injective (LinearMap.lTensor ℚ_[ℓ] f.hom)
  exact Module.Flat.lTensor_preserves_injective_linearMap f.hom hf

/-- The limit of a levelwise injective morphism of towers of modules is injective. -/
theorem injective_limMap {D T : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]} (ϑ : D ⟶ T)
    (h : ∀ m : ℕ, Function.Injective (ϑ.app (op m))) : Function.Injective (limMap ϑ) := by
  have : ∀ n : ℕᵒᵖ, Mono (ϑ.app n) := fun n => (ModuleCat.mono_iff_injective _).2 (h n.unop)
  exact (ModuleCat.mono_iff_injective _).1 inferInstance

/-! ### Bases modulo `ℓ^n` -/

section PowBasis

variable (ℓ) in
/-- A family `b : Fin r → M` in a `ℤ_ℓ`-module is a *basis modulo `ℓ^n`* if it generates `M` and
the coefficients of every linear relation `∑ i, c i • b i = 0` are divisible by `ℓ^n`. If `M` is
killed by `ℓ^n`, this says that `b` is a basis of `M` over `ℤ/ℓ^n`. -/
structure IsPowBasis {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] {r : ℕ} (n : ℕ)
    (b : Fin r → M) : Prop where
  /-- The family generates the module. -/
  exists_eq_sum : ∀ x : M, ∃ c : Fin r → ℤ_[ℓ], x = ∑ i, c i • b i
  /-- The coefficients of a linear relation are divisible by `ℓ^n`. -/
  dvd_of_sum_eq_zero : ∀ c : Fin r → ℤ_[ℓ], ∑ i, c i • b i = 0 → ∀ i, (ℓ : ℤ_[ℓ]) ^ n ∣ c i

variable {M M' : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] [AddCommGroup M'] [Module ℤ_[ℓ] M']
  {r : ℕ}

/-- A basis modulo `ℓ^n` generates the module. -/
theorem IsPowBasis.span_eq_top {n : ℕ} {b : Fin r → M} (hb : IsPowBasis ℓ n b) :
    Submodule.span ℤ_[ℓ] (Set.range b) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨c, rfl⟩ := hb.exists_eq_sum x
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Lifting bases.** Let `t : M' → M` be a linear map whose kernel is contained in
`ℓ^(n+1) M'`, where `M'` is killed by `ℓ^(n+2)` and the elements of `M'` killed by `ℓ^(n+1)` are
multiples of `ℓ`. Then any lift of a basis of `M` modulo `ℓ^(n+1)` is a basis of `M'` modulo
`ℓ^(n+2)`. -/
theorem IsPowBasis.lift {n : ℕ} (t : M' →ₗ[ℤ_[ℓ]] M)
    (hker : ∀ x, t x = 0 → ∃ y, x = (ℓ : ℤ_[ℓ]) ^ (n + 1) • y)
    (hkill : ∀ x : M', (ℓ : ℤ_[ℓ]) ^ (n + 2) • x = 0)
    (hexact : ∀ x : M', (ℓ : ℤ_[ℓ]) ^ (n + 1) • x = 0 → ∃ y, x = (ℓ : ℤ_[ℓ]) • y)
    {b : Fin r → M} (hb : IsPowBasis ℓ (n + 1) b) {b' : Fin r → M'} (hb' : ∀ i, t (b' i) = b i) :
    IsPowBasis ℓ (n + 2) b' := by
  have ht : ∀ c : Fin r → ℤ_[ℓ], t (∑ i, c i • b' i) = ∑ i, c i • b i := fun c => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hb']
  have hstep : ∀ x : M', ∃ (c : Fin r → ℤ_[ℓ]) (y : M'),
      x = ∑ i, c i • b' i + (ℓ : ℤ_[ℓ]) ^ (n + 1) • y := by
    intro x
    obtain ⟨c, hc⟩ := hb.exists_eq_sum (t x)
    obtain ⟨y, hy⟩ := hker (x - ∑ i, c i • b' i) (by rw [map_sub, ht, hc, sub_self])
    exact ⟨c, y, by rw [← hy, add_sub_cancel]⟩
  refine ⟨fun x => ?_, fun c hc i => ?_⟩
  · obtain ⟨c, y, rfl⟩ := hstep x
    obtain ⟨c', y', rfl⟩ := hstep y
    refine ⟨fun i => c i + (ℓ : ℤ_[ℓ]) ^ (n + 1) * c' i, ?_⟩
    have hz : (ℓ : ℤ_[ℓ]) ^ (n + 1) • (ℓ : ℤ_[ℓ]) ^ (n + 1) • y' = 0 := by
      rw [smul_smul, ← pow_add, show n + 1 + (n + 1) = n + (n + 2) by omega, pow_add, mul_smul,
        hkill, smul_zero]
    rw [smul_add, hz, add_zero, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [add_smul, mul_smul]
  · -- `c = ℓ^(n+1) d`, then `∑ d i • b' i = ℓ y` and `d ≡ ℓ e` modulo `ℓ^(n+1)`
    choose d hd using hb.dvd_of_sum_eq_zero c (by rw [← ht, hc, map_zero])
    have hx : (ℓ : ℤ_[ℓ]) ^ (n + 1) • ∑ j, d j • b' j = 0 := by
      rw [← hc, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hd j, mul_smul]
    obtain ⟨y, hy⟩ := hexact _ hx
    obtain ⟨e, he⟩ := hb.exists_eq_sum (t y)
    have hde : ∑ j, (d j - (ℓ : ℤ_[ℓ]) * e j) • b j = 0 := by
      have h : ∑ j, d j • b j = (ℓ : ℤ_[ℓ]) • ∑ j, e j • b j := by rw [← ht, hy, map_smul, he]
      rw [Finset.smul_sum] at h
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => by rw [sub_smul, mul_smul]
    have h3 : (ℓ : ℤ_[ℓ]) ∣ d i - (ℓ : ℤ_[ℓ]) * e i :=
      (dvd_pow_self _ (Nat.succ_ne_zero n)).trans (hb.dvd_of_sum_eq_zero _ hde i)
    have h2 : (ℓ : ℤ_[ℓ]) ∣ d i := by
      have := dvd_add h3 (dvd_mul_right (ℓ : ℤ_[ℓ]) (e i))
      rwa [sub_add_cancel] at this
    rw [hd i, pow_succ (ℓ : ℤ_[ℓ]) (n + 1)]
    exact mul_dvd_mul_left _ h2

/-- A finite `ℤ_ℓ`-module killed by `ℓ` has a basis modulo `ℓ`: it is a finite-dimensional vector
space over the residue field. -/
theorem exists_isPowBasis_one [Finite M] (hM : ∀ x : M, (ℓ : ℤ_[ℓ]) • x = 0) :
    ∃ (r : ℕ) (b : Fin r → M), IsPowBasis ℓ 1 b := by
  have hT : Module.IsTorsionBy ℤ_[ℓ] M (ℓ : ℤ_[ℓ]) := fun x => hM x
  have : (Ideal.span {(ℓ : ℤ_[ℓ])}).IsMaximal := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    exact IsLocalRing.maximalIdeal.isMaximal _
  let : Field (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}) := Ideal.Quotient.field _
  let : Module (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}) M := hT.module
  let B := Module.finBasis (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}) M
  have hsmul : ∀ (c : Fin _ → ℤ_[ℓ]),
      ∑ i, Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ])}) (c i) • B i = ∑ i, c i • B i :=
    fun c => Finset.sum_congr rfl fun i _ => hT.mk_smul (c i) (B i)
  refine ⟨_, fun i => B i, fun x => ?_, fun c hc i => ?_⟩
  · choose c hc using fun i => Ideal.Quotient.mk_surjective (B.repr x i)
    refine ⟨c, ?_⟩
    rw [← hsmul]
    simp_rw [hc]
    exact (B.sum_repr x).symm
  · rw [← hsmul] at hc
    have h0 := Fintype.linearIndependent_iff.1 B.linearIndependent _ hc i
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    rwa [pow_one]

/-- Multiplication by the `ℓ`-adic integer `ℓ^k` is multiplication by the natural number
`ℓ^k`. -/
private theorem padic_pow_smul (k : ℕ) (x : M) : (ℓ : ℤ_[ℓ]) ^ k • x = ℓ ^ k • x := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

/-- **Compatible bases of a strict `ℓ`-adic tower with free levels**: a strict `ℓ`-adic tower
`Ω` with `Ω_0` finite and `Ω_m` free over `ℤ/ℓ^(m+1)` has a family of bases `b m` of the `Ω_m`
modulo `ℓ^(m+1)` which is compatible with the transition maps. -/
theorem exists_compatible_isPowBasis {Ω : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]}
    (hΩfin : Finite (Ω.obj (op 0)))
    (hΩkill : ∀ (m : ℕ) (x : Ω.obj (op m)), ℓ ^ (m + 1) • x = 0)
    (hΩsurj : ∀ m : ℕ, Function.Surjective (Ω.map (homOfLE (Nat.le_succ m)).op))
    (hΩker : ∀ (m : ℕ) (x : Ω.obj (op (m + 1))),
      Ω.map (homOfLE (Nat.le_succ m)).op x = 0 → ∃ y, x = ℓ ^ (m + 1) • y)
    (hΩfree : ∀ m : ℕ, Stacks.ZModPrimePower.IsPowExact ℓ (m + 1) (Ω.obj (op m))) :
    ∃ (r : ℕ) (b : ∀ m : ℕ, Fin r → Ω.obj (op m)),
      (∀ m i, Ω.map (homOfLE (Nat.le_succ m)).op (b (m + 1) i) = b m i) ∧
        ∀ m, IsPowBasis ℓ (m + 1) (b m) := by
  obtain ⟨r, b₀, hb₀⟩ := exists_isPowBasis_one (M := Ω.obj (op 0)) (fun x => by
    have := hΩkill 0 x
    rwa [zero_add, pow_one, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ]] at this)
  let b : ∀ m : ℕ, Fin r → Ω.obj (op m) := fun m =>
    Nat.rec (motive := fun m => Fin r → Ω.obj (op m)) b₀
      (fun m bm i => (hΩsurj m (bm i)).choose) m
  have hb : ∀ m i, Ω.map (homOfLE (Nat.le_succ m)).op (b (m + 1) i) = b m i := fun m i =>
    (hΩsurj m (b m i)).choose_spec
  refine ⟨r, b, hb, fun m => ?_⟩
  induction m with
  | zero => exact hb₀
  | succ m ih =>
    refine IsPowBasis.lift (n := m) (Ω.map (homOfLE (Nat.le_succ m)).op).hom (fun x hx => ?_)
      (fun x => ?_) (fun x hx => ?_) ih (hb m)
    · obtain ⟨y, hy⟩ := hΩker m x hx
      exact ⟨y, by rw [padic_pow_smul, hy]⟩
    · rw [padic_pow_smul]
      exact hΩkill (m + 1) x
    · rw [padic_pow_smul] at hx
      obtain ⟨y, hy⟩ := hΩfree (m + 1) (m + 1) (by omega) x hx
      refine ⟨y, ?_⟩
      rw [← hy, show m + 1 + 1 - (m + 1) = 1 by omega, pow_one, Nat.cast_smul_eq_nsmul]

/-- If the family `b` generates `M`, every element of `M ⊗ N` is of the form `∑ i, b i ⊗ v i`. -/
theorem exists_eq_sum_tmul {b : Fin r → M}
    (hb : ∀ x : M, ∃ c : Fin r → ℤ_[ℓ], x = ∑ i, c i • b i) {N : Type*} [AddCommGroup N]
    [Module ℤ_[ℓ] N] (z : M ⊗[ℤ_[ℓ]] N) : ∃ v : Fin r → N, z = ∑ i, b i ⊗ₜ[ℤ_[ℓ]] v i := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨c, rfl⟩ := hb x
    refine ⟨fun i => c i • y, ?_⟩
    rw [TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun i _ => TensorProduct.smul_tmul _ _ _
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨v₁, rfl⟩ := h₁
    obtain ⟨v₂, rfl⟩ := h₂
    exact ⟨fun i => v₁ i + v₂ i, by simp_rw [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩

/-- The tensor product of two finite `ℤ_ℓ`-modules is finite. -/
theorem finite_tensorProduct {N : Type*} [AddCommGroup N] [Module ℤ_[ℓ] N] [Finite M]
    [Finite N] : Finite (M ⊗[ℤ_[ℓ]] N) := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin M
  have hb : ∀ x : M, ∃ c : Fin k → ℤ_[ℓ], x = ∑ i, c i • e.symm i := fun x =>
    ⟨Pi.single (e x) 1, by simp [Pi.single_apply]⟩
  exact Finite.of_surjective (fun v : Fin k → N => ∑ i, e.symm i ⊗ₜ[ℤ_[ℓ]] v i) fun z =>
    let ⟨v, hv⟩ := exists_eq_sum_tmul hb z
    ⟨v, hv.symm⟩

/-- The levels of the tensor product of two towers of finite `ℤ_ℓ`-modules are finite. -/
theorem finite_tensorTower_obj {Ω V : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]} (m : ℕᵒᵖ)
    (hΩ : Finite (Ω.obj m)) (hV : Finite (V.obj m)) : Finite ((tensorTower Ω V).obj m) :=
  finite_tensorProduct (M := Ω.obj m) (N := V.obj m)

/-- For a basis `b` of `M` modulo `ℓ^n` and a module `N` killed by `ℓ^n`, the coefficients `v i`
of an element `∑ i, b i ⊗ v i` of `M ⊗ N` are unique. -/
theorem IsPowBasis.eq_zero_of_sum_tmul_eq_zero {n : ℕ} {b : Fin r → M} (hb : IsPowBasis ℓ n b)
    {N : Type*} [AddCommGroup N] [Module ℤ_[ℓ] N] (hN : ∀ y : N, (ℓ : ℤ_[ℓ]) ^ n • y = 0)
    (v : Fin r → N) (hv : ∑ i, b i ⊗ₜ[ℤ_[ℓ]] v i = 0) (i : Fin r) : v i = 0 := by
  obtain ⟨k, a, y, hvy, ha⟩ :=
    TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero ℤ_[ℓ] hb.span_eq_top hv
  rw [hvy i]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨d, hd⟩ := hb.dvd_of_sum_eq_zero (fun i => a i j) (ha j) i
  rw [hd, mul_comm, mul_smul, hN, smul_zero]

/-- **Completeness of `ℤ_ℓ`**: a sequence `c m` with `c (m + 1) ≡ c m` modulo `ℓ^(m+1)` has a
limit `L`, with `L ≡ c m` modulo `ℓ^(m+1)`. -/
theorem exists_padic_limit (c : ℕ → ℤ_[ℓ])
    (hc : ∀ m, (ℓ : ℤ_[ℓ]) ^ (m + 1) ∣ c (m + 1) - c m) :
    ∃ L : ℤ_[ℓ], ∀ m, (ℓ : ℤ_[ℓ]) ^ (m + 1) ∣ L - c m := by
  have hmem : ∀ (k : ℕ) (x : ℤ_[ℓ]),
      x ∈ (IsLocalRing.maximalIdeal ℤ_[ℓ] ^ k • ⊤ : Submodule ℤ_[ℓ] ℤ_[ℓ]) ↔
        (ℓ : ℤ_[ℓ]) ^ k ∣ x := by
    intro k x
    rw [smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
  have hle : ∀ m n, m ≤ n → (ℓ : ℤ_[ℓ]) ^ (m + 1) ∣ c n - c m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have := dvd_add ((pow_dvd_pow _ (Nat.succ_le_succ hmn)).trans (hc n)) ih
      rwa [sub_add_sub_cancel] at this
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := IsLocalRing.maximalIdeal ℤ_[ℓ]) (M := ℤ_[ℓ])
    inferInstance (f := c) (fun {m n} hmn => by
      rw [SModEq.sub_mem, hmem, ← neg_sub, dvd_neg]
      exact (pow_dvd_pow (ℓ : ℤ_[ℓ]) (Nat.le_succ m)).trans (hle m n hmn))
  refine ⟨L, fun m => ?_⟩
  have h1 := hL (m + 1)
  rw [SModEq.sub_mem, hmem] at h1
  have := dvd_sub (hc m) h1
  rwa [sub_sub_sub_cancel_left] at this

/-- **The limit of a strict `ℓ`-adic tower with free levels is generated by lifts of compatible
bases**: if `b m` are compatible bases of the `Ω_m` modulo `ℓ^(m+1)` and the `e i` are elements of
`lim Ω` with components `b m i`, then every element of `lim Ω` is a linear combination of the
`e i`. This uses the completeness of `ℤ_ℓ`. -/
theorem exists_eq_sum_smul_of_compatible_isPowBasis {Ω : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]}
    (b : ∀ m : ℕ, Fin r → Ω.obj (op m))
    (hb : ∀ m i, Ω.map (homOfLE (Nat.le_succ m)).op (b (m + 1) i) = b m i)
    (hbasis : ∀ m, IsPowBasis ℓ (m + 1) (b m))
    (hΩkill : ∀ (m : ℕ) (x : Ω.obj (op m)), ℓ ^ (m + 1) • x = 0)
    (e : Fin r → (limit Ω : ModuleCat.{v} ℤ_[ℓ])) (he : ∀ m i, limit.π Ω (op m) (e i) = b m i)
    (x : (limit Ω : ModuleCat.{v} ℤ_[ℓ])) : ∃ c : Fin r → ℤ_[ℓ], x = ∑ i, c i • e i := by
  choose c hc using fun m => (hbasis m).exists_eq_sum (limit.π Ω (op m) x)
  have hdvd : ∀ m i, (ℓ : ℤ_[ℓ]) ^ (m + 1) ∣ c (m + 1) i - c m i := by
    intro m
    refine (hbasis m).dvd_of_sum_eq_zero (fun i => c (m + 1) i - c m i) ?_
    have h1 : Ω.map (homOfLE (Nat.le_succ m)).op (limit.π Ω (op (m + 1)) x) =
        limit.π Ω (op m) x := by
      rw [← ConcreteCategory.comp_apply, limit.w]
    rw [hc (m + 1), hc m, map_sum] at h1
    simp_rw [map_smul, hb] at h1
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, h1, sub_self]
  choose L hL using fun i => exists_padic_limit (fun m => c m i) (fun m => hdvd m i)
  refine ⟨L, tower_limit_ext Ω _ _ fun m => ?_⟩
  rw [map_sum, hc m]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨d, hd⟩ := hL i m
  rw [map_smul, he, eq_add_of_sub_eq' hd, add_smul, mul_comm, mul_smul, padic_pow_smul, hΩkill,
    smul_zero, add_zero]

end PowBasis

/-! ### The limit of a tensor product of towers -/

/-- **(lim⊗), integrally.** Let `Ω` be a strict `ℓ`-adic tower of `ℤ_ℓ`-modules with free levels:
`Ω_0` is finite, `Ω_m` is killed by `ℓ^(m+1)`, the transition maps `Ω_{m+1} → Ω_m` are surjective
with kernel `ℓ^(m+1) Ω_{m+1}`, and `Ω_m` is free over `ℤ/ℓ^(m+1)` in the form
`Stacks.ZModPrimePower.IsPowExact ℓ (m + 1) Ω_m`. Let `V` be a tower with `V_m` killed by
`ℓ^(m+1)`. Then the canonical map `(lim Ω) ⊗ (lim V) ⟶ lim (Ω ⊗ V)` is bijective. -/
theorem bijective_limTensorMap {Ω V : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]}
    (hΩfin : Finite (Ω.obj (op 0)))
    (hΩkill : ∀ (m : ℕ) (x : Ω.obj (op m)), ℓ ^ (m + 1) • x = 0)
    (hΩsurj : ∀ m : ℕ, Function.Surjective (Ω.map (homOfLE (Nat.le_succ m)).op))
    (hΩker : ∀ (m : ℕ) (x : Ω.obj (op (m + 1))),
      Ω.map (homOfLE (Nat.le_succ m)).op x = 0 → ∃ y, x = ℓ ^ (m + 1) • y)
    (hΩfree : ∀ m : ℕ, Stacks.ZModPrimePower.IsPowExact ℓ (m + 1) (Ω.obj (op m)))
    (hVkill : ∀ (m : ℕ) (x : V.obj (op m)), ℓ ^ (m + 1) • x = 0) :
    Function.Bijective (limTensorMap Ω V) := by
  obtain ⟨r, b, hb, hbasis⟩ := exists_compatible_isPowBasis hΩfin hΩkill hΩsurj hΩker hΩfree
  choose e he using fun i => exists_limit_π_eq Ω (fun m => b m i) (fun m => hb m i)
  have hspan := exists_eq_sum_smul_of_compatible_isPowBasis b hb hbasis hΩkill e
    (fun m i => he i m)
  have hV : ∀ (m : ℕ) (y : V.obj (op m)), (ℓ : ℤ_[ℓ]) ^ (m + 1) • y = 0 := fun m y => by
    rw [padic_pow_smul]
    exact hVkill m y
  -- the components of the image of `∑ i, e i ⊗ w i`
  have hμ : ∀ (w : Fin r → (limit V : ModuleCat.{v} ℤ_[ℓ])) (m : ℕ),
      limit.π (tensorTower Ω V) (op m) (limTensorMap Ω V (∑ i, e i ⊗ₜ[ℤ_[ℓ]] w i)) =
        ∑ i, b m i ⊗ₜ[ℤ_[ℓ]] limit.π V (op m) (w i) := by
    intro w m
    rw [← ConcreteCategory.comp_apply, limTensorMap_π]
    change TensorProduct.map (limit.π Ω (op m)).hom (limit.π V (op m)).hom
      (∑ i, e i ⊗ₜ[ℤ_[ℓ]] w i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [TensorProduct.map_tmul]
      exact congrArg (· ⊗ₜ[ℤ_[ℓ]] _) (he i m)
  constructor
  · refine (injective_iff_map_eq_zero (limTensorMap Ω V).hom).2 fun z hz => ?_
    obtain ⟨w, rfl⟩ := exists_eq_sum_tmul hspan z
    have hw : ∀ i, w i = 0 := fun i => tower_limit_ext V _ _ fun m => by
      have h := hμ w m
      rw [show limTensorMap Ω V (∑ i, e i ⊗ₜ[ℤ_[ℓ]] w i) = 0 from hz, map_zero] at h
      rw [map_zero]
      exact (hbasis m).eq_zero_of_sum_tmul_eq_zero (hV m) _ h.symm i
    exact Finset.sum_eq_zero fun i _ => by rw [hw i, TensorProduct.tmul_zero]
  · intro p
    -- the coordinates of the components of `p` form compatible families
    choose c hc using fun m => exists_eq_sum_tmul (hbasis m).exists_eq_sum
      (limit.π (tensorTower Ω V) (op m) p : Ω.obj (op m) ⊗[ℤ_[ℓ]] V.obj (op m))
    have hcc : ∀ m i, V.map (homOfLE (Nat.le_succ m)).op (c (m + 1) i) = c m i := by
      intro m i
      have h1 : (tensorTower Ω V).map (homOfLE (Nat.le_succ m)).op
          (limit.π (tensorTower Ω V) (op (m + 1)) p) = limit.π (tensorTower Ω V) (op m) p := by
        rw [← ConcreteCategory.comp_apply, limit.w]
      have h2 : ∑ i, b m i ⊗ₜ[ℤ_[ℓ]]
          (V.map (homOfLE (Nat.le_succ m)).op (c (m + 1) i) - c m i) = 0 := by
        simp_rw [TensorProduct.tmul_sub]
        rw [Finset.sum_sub_distrib, sub_eq_zero, ← hc m, ← h1, hc (m + 1)]
        change _ = TensorProduct.map (Ω.map (homOfLE (Nat.le_succ m)).op).hom
          (V.map (homOfLE (Nat.le_succ m)).op).hom (∑ i, b (m + 1) i ⊗ₜ[ℤ_[ℓ]] c (m + 1) i)
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [TensorProduct.map_tmul]
          exact congrArg (· ⊗ₜ[ℤ_[ℓ]] _) (hb m i).symm
      exact sub_eq_zero.1 ((hbasis m).eq_zero_of_sum_tmul_eq_zero (hV m) _ h2 i)
    choose w hw using fun i => exists_limit_π_eq V (fun m => c m i) (fun m => hcc m i)
    refine ⟨∑ i, e i ⊗ₜ[ℤ_[ℓ]] w i, tower_limit_ext _ _ _ fun m => ?_⟩
    rw [hμ w m]
    exact (Finset.sum_congr rfl fun i _ => by rw [hw i m]).trans (hc m).symm

/-! ### Rational limits -/

variable [HasLimitsOfShape ℕᵒᵖ (ModuleCat.{v} ℤ_[ℓ])]

/-- **Injectivity in the limit.** A levelwise injective morphism of towers of `ℤ_ℓ`-modules
induces an injective map of rational limits `(lim D) ⊗ ℚ_ℓ → (lim T) ⊗ ℚ_ℓ`. -/
theorem injective_rationalLim_map {D T : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]} (ϑ : D ⟶ T)
    (h : ∀ m : ℕ, Function.Injective (ϑ.app (op m))) :
    Function.Injective ((rationalLim (ℓ := ℓ)).map ϑ) :=
  injective_extendScalars_padic _ (injective_limMap ϑ h)

/-! ### The rational limit of a tensor product of towers -/

/-- **The canonical `ℚ_ℓ`-linear map `rationalLim Ω ⊗ rationalLim V → rationalLim (Ω ⊗ V)`** for
two towers of `ℤ_ℓ`-modules: the extension of scalars of `ZhangWeilII.limTensorMap`. -/
def rationalLimTensorMap (Ω V : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]) :
    ((rationalLim (ℓ := ℓ)).obj Ω) ⊗[ℚ_[ℓ]] ((rationalLim (ℓ := ℓ)).obj V) →ₗ[ℚ_[ℓ]]
      (rationalLim (ℓ := ℓ)).obj (tensorTower Ω V) :=
  ((ModuleCat.extendScalars.{0, 0, v} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map (limTensorMap Ω V)).hom ∘ₗ
    (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ_[ℓ] ℚ_[ℓ]
      (limit Ω : ModuleCat.{v} ℤ_[ℓ]) (limit V : ModuleCat.{v} ℤ_[ℓ])).symm.toLinearMap

/-- The canonical map `rationalLim Ω ⊗ rationalLim V → rationalLim (Ω ⊗ V)` on pure tensors. -/
theorem rationalLimTensorMap_tmul (Ω V : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]) (a b : ℚ_[ℓ])
    (x : (limit Ω : ModuleCat.{v} ℤ_[ℓ])) (y : (limit V : ModuleCat.{v} ℤ_[ℓ])) :
    rationalLimTensorMap Ω V ((a ⊗ₜ[ℤ_[ℓ]] x) ⊗ₜ[ℚ_[ℓ]] (b ⊗ₜ[ℤ_[ℓ]] y)) =
      (a * b) ⊗ₜ[ℤ_[ℓ]] (limTensorMap Ω V (x ⊗ₜ[ℤ_[ℓ]] y)) := by
  change ((ModuleCat.extendScalars.{0, 0, v} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map (limTensorMap Ω V)).hom
    ((TensorProduct.AlgebraTensorModule.distribBaseChange ℤ_[ℓ] ℚ_[ℓ] _ _).symm
      ((a ⊗ₜ x) ⊗ₜ (b ⊗ₜ y))) = _
  rw [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul]
  rfl

/-- Two linear maps out of `rationalLim Ω ⊗ rationalLim V` are equal if they agree on the pure
tensors `(a ⊗ x) ⊗ (b ⊗ y)`. -/
private theorem rationalLim_tensor_ext {Ω V : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]} {P : Type*}
    [AddCommGroup P] [Module ℚ_[ℓ] P]
    {F G : ((rationalLim (ℓ := ℓ)).obj Ω) ⊗[ℚ_[ℓ]] ((rationalLim (ℓ := ℓ)).obj V) →ₗ[ℚ_[ℓ]] P}
    (h : ∀ (a b : ℚ_[ℓ]) (x : (limit Ω : ModuleCat.{v} ℤ_[ℓ]))
      (y : (limit V : ModuleCat.{v} ℤ_[ℓ])),
      F ((a ⊗ₜ[ℤ_[ℓ]] x) ⊗ₜ[ℚ_[ℓ]] (b ⊗ₜ[ℤ_[ℓ]] y)) =
        G ((a ⊗ₜ[ℤ_[ℓ]] x) ⊗ₜ[ℚ_[ℓ]] (b ⊗ₜ[ℤ_[ℓ]] y))) : F = G := by
  refine TensorProduct.ext' fun u w => ?_
  refine TensorProduct.inductionOn (motive := fun u => F (u ⊗ₜ w) = G (u ⊗ₜ w)) u
    (fun a x => ?_) (fun u₁ u₂ h₁ h₂ => ?_)
  · refine TensorProduct.inductionOn (motive := fun w => F ((a ⊗ₜ x) ⊗ₜ w) = G ((a ⊗ₜ x) ⊗ₜ w))
      w (fun b y => ?_) (fun w₁ w₂ h₁ h₂ => ?_)
    · exact h a b x y
    · have e := TensorProduct.tmul_add (R := ℚ_[ℓ]) (M := (rationalLim (ℓ := ℓ)).obj Ω)
        (N := (rationalLim (ℓ := ℓ)).obj V) (a ⊗ₜ x) w₁ w₂
      exact ((congrArg F e).trans (map_add F _ _)).trans ((congrArg₂ (· + ·) h₁ h₂).trans
        ((congrArg G e).trans (map_add G _ _)).symm)
  · have e := TensorProduct.add_tmul (R := ℚ_[ℓ]) (M := (rationalLim (ℓ := ℓ)).obj Ω)
      (N := (rationalLim (ℓ := ℓ)).obj V) u₁ u₂ w
    exact ((congrArg F e).trans (map_add F _ _)).trans ((congrArg₂ (· + ·) h₁ h₂).trans
      ((congrArg G e).trans (map_add G _ _)).symm)

/-- The canonical map `rationalLim Ω ⊗ rationalLim V → rationalLim (Ω ⊗ V)` is natural in the two
towers. In particular it intertwines `rationalLim.map FΩ ⊗ rationalLim.map FV` with
`rationalLim.map (FΩ ⊗ FV)` for endomorphisms `FΩ`, `FV` of the towers. -/
theorem rationalLimTensorMap_naturality {Ω Ω' V V' : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]} (f : Ω ⟶ Ω')
    (g : V ⟶ V') :
    rationalLimTensorMap Ω' V' ∘ₗ TensorProduct.map ((rationalLim (ℓ := ℓ)).map f).hom
        ((rationalLim (ℓ := ℓ)).map g).hom =
      ((rationalLim (ℓ := ℓ)).map (tensorTowerMap f g)).hom ∘ₗ rationalLimTensorMap Ω V := by
  refine rationalLim_tensor_ext fun a b x y => ?_
  have h : limMap (tensorTowerMap f g) (limTensorMap Ω V (x ⊗ₜ[ℤ_[ℓ]] y)) =
      limTensorMap Ω' V' (limMap f x ⊗ₜ[ℤ_[ℓ]] limMap g y) :=
    congrArg (fun φ => φ.hom (x ⊗ₜ[ℤ_[ℓ]] y)) (limTensorMap_naturality f g)
  refine (rationalLimTensorMap_tmul Ω' V' a b (limMap f x) (limMap g y)).trans ?_
  rw [← h]
  exact (congrArg ((rationalLim (ℓ := ℓ)).map (tensorTowerMap f g)).hom
    (rationalLimTensorMap_tmul Ω V a b x y)).symm

/-- **(lim⊗).** For a strict `ℓ`-adic tower `Ω` of `ℤ_ℓ`-modules with free levels (see
`ZhangWeilII.bijective_limTensorMap`) and a tower `V` with `V_m` killed by `ℓ^(m+1)`, the
canonical map `rationalLim Ω ⊗ rationalLim V → rationalLim (Ω ⊗ V)` is bijective. -/
theorem bijective_rationalLimTensorMap {Ω V : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]}
    (hΩfin : Finite (Ω.obj (op 0)))
    (hΩkill : ∀ (m : ℕ) (x : Ω.obj (op m)), ℓ ^ (m + 1) • x = 0)
    (hΩsurj : ∀ m : ℕ, Function.Surjective (Ω.map (homOfLE (Nat.le_succ m)).op))
    (hΩker : ∀ (m : ℕ) (x : Ω.obj (op (m + 1))),
      Ω.map (homOfLE (Nat.le_succ m)).op x = 0 → ∃ y, x = ℓ ^ (m + 1) • y)
    (hΩfree : ∀ m : ℕ, Stacks.ZModPrimePower.IsPowExact ℓ (m + 1) (Ω.obj (op m)))
    (hVkill : ∀ (m : ℕ) (x : V.obj (op m)), ℓ ^ (m + 1) • x = 0) :
    Function.Bijective (rationalLimTensorMap (ℓ := ℓ) Ω V) := by
  have h := bijective_limTensorMap hΩfin hΩkill hΩsurj hΩker hΩfree hVkill
  have : IsIso (limTensorMap Ω V) := (ConcreteCategory.isIso_iff_bijective _).2 h
  exact (ConcreteCategory.bijective_of_isIso
    ((ModuleCat.extendScalars.{0, 0, v} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map (limTensorMap Ω V))).comp
    (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ_[ℓ] ℚ_[ℓ] _ _).symm.bijective

end ZhangWeilII
