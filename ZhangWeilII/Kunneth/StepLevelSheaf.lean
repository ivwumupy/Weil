module

public import ZhangWeilII.Kunneth.StepSheaf
public import ZhangWeilII.Kunneth.KunnethPoint

/-! # Injectivity and compatibility of maps between truncated cohomology towers -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius
  TensorProduct

universe u v

namespace ZhangWeilII

/-! ### Truncated morphisms of towers -/

section General

variable {R : Type*} [Ring R] {D T T' : ℕᵒᵖ ⥤ ModuleCat.{v} R} {FD : D ⟶ D} {FT : T ⟶ T}
  {FT' : T' ⟶ T'} {M : ℕ}

/-- Truncated injective equivariant morphisms of towers compose. -/
theorem IsTruncatedTowerHom.comp {ϑ : ∀ m : ℕ, m ≤ M → (D.obj (op m) ⟶ T.obj (op m))}
    {ϑ' : ∀ m : ℕ, m ≤ M → (T.obj (op m) ⟶ T'.obj (op m))}
    (h : IsTruncatedTowerHom FD FT M ϑ) (h' : IsTruncatedTowerHom FT FT' M ϑ') :
    IsTruncatedTowerHom FD FT' M fun m hm => ϑ m hm ≫ ϑ' m hm where
  injective m hm := by
    intro x y hxy
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hxy
    exact h.injective m hm (h'.injective m hm hxy)
  comm m hm := by
    rw [← Category.assoc, h.comm m hm, Category.assoc, h'.comm m hm, Category.assoc]
  equivariant m hm := by
    rw [← Category.assoc, h.equivariant m hm, Category.assoc, h'.equivariant m hm,
      Category.assoc]

end General

/-! ### Tensor products with a quotient -/

section Algebra

variable {R : Type*} [CommRing R] {A A' V : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup A'] [Module R A'] [AddCommGroup V] [Module R V]

/-- If `π : A → A'` is surjective with kernel contained in `c A` and `c V = 0`, then
`π ⊗ id : A ⊗ V → A' ⊗ V` is bijective. -/
theorem bijective_map_id_of_ker_le (π : A →ₗ[R] A') (c : ℕ) (hπ : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ y, x = c • y) (hV : ∀ v : V, c • v = 0) :
    Function.Bijective (TensorProduct.map π (LinearMap.id : V →ₗ[R] V)) := by
  refine ⟨?_, TensorProduct.map_surjective hπ Function.surjective_id⟩
  have hex := rTensor_exact V (LinearMap.exact_subtype_ker_map π) hπ
  have hzero : ∀ w, LinearMap.rTensor V (LinearMap.ker π).subtype w = 0 := fun w => by
    induction w using TensorProduct.inductionOn with
    | tmul x v =>
      obtain ⟨y, hy⟩ := hker x.1 x.2
      rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, hy, ← Nat.cast_smul_eq_nsmul R,
        TensorProduct.smul_tmul, Nat.cast_smul_eq_nsmul, hV, TensorProduct.tmul_zero]
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨w, rfl⟩ := (hex z).1 hz
  exact hzero w

end Algebra

/-! ### Towers `m ↦ A ⊗ V_m` with a constant first factor -/

section ConstTower

variable {R : Type*} [CommRing R] {Ω V : ℕᵒᵖ ⥤ ModuleCat.{v} R} (FΩ : Ω ⟶ Ω) (FV : V ⟶ V)
  (M : ℕ)

/-- The map `Ω_M ⊗ V_m ⟶ Ω_m ⊗ V_m` induced by the transition map `Ω_M ⟶ Ω_m`. -/
def tensorTowerConstMap (Ω V : ℕᵒᵖ ⥤ ModuleCat.{v} R) {m M : ℕ} (hm : m ≤ M) :
    (tensorTower ((Functor.const ℕᵒᵖ).obj (Ω.obj (op M))) V).obj (op m) ⟶
      (tensorTower Ω V).obj (op m) :=
  ModuleCat.ofHom (TensorProduct.map (Ω.map (homOfLE hm).op).hom LinearMap.id)

/-- The maps `Ω_M ⊗ V_m ⟶ Ω_m ⊗ V_m`, `m ≤ M`, form a truncated equivariant morphism of
towers as soon as they are injective. -/
theorem isTruncatedTowerHom_tensorTowerConstMap
    (hinj : ∀ m (hm : m ≤ M), Function.Injective (tensorTowerConstMap Ω V hm)) :
    IsTruncatedTowerHom (tensorTowerMap ((Functor.const ℕᵒᵖ).map (FΩ.app (op M))) FV)
      (tensorTowerMap FΩ FV) M fun _ hm => tensorTowerConstMap Ω V hm where
  injective := hinj
  comm m hm := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    change Ω.map (homOfLE _).op x ⊗ₜ[R] V.map _ y = Ω.map _ (Ω.map _ x) ⊗ₜ[R] V.map _ y
    rw [← ConcreteCategory.comp_apply, ← Ω.map_comp]
    rfl
  equivariant m hm := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    change Ω.map (homOfLE hm).op (FΩ.app (op M) x) ⊗ₜ[R] FV.app (op m) y =
      FΩ.app (op m) (Ω.map (homOfLE hm).op x) ⊗ₜ[R] FV.app (op m) y
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, FΩ.naturality]

/-- **Truncated morphisms out of `A ⊗ V_m`, from linear maps on `V_m ⊗ A`.** A family of
injective linear maps `Φ_m : V_m ⊗ A → W_m`, `m ≤ M`, compatible with the transition maps of the
towers `V`, `W` and carrying `FV ⊗ FA` to `FW`, gives after swapping the factors a truncated
injective equivariant morphism from the tower `m ↦ A ⊗ V_m` to `W`. -/
theorem isTruncatedTowerHom_comp_comm {A : ModuleCat.{v} R} {W : ℕᵒᵖ ⥤ ModuleCat.{v} R}
    (FA : A ⟶ A) (FW : W ⟶ W)
    (Φ : ∀ m : ℕ, m ≤ M → (V.obj (op m) ⊗[R] A →ₗ[R] W.obj (op m)))
    (hinj : ∀ m hm, Function.Injective (Φ m hm))
    (hnat : ∀ m (hm : m + 1 ≤ M) (z : V.obj (op (m + 1)) ⊗[R] A),
      W.map (homOfLE (Nat.le_succ m)).op (Φ (m + 1) hm z) = Φ m (Nat.le_of_succ_le hm)
        (TensorProduct.map (V.map (homOfLE (Nat.le_succ m)).op).hom LinearMap.id z))
    (hF : ∀ m hm (z : V.obj (op m) ⊗[R] A),
      FW.app (op m) (Φ m hm z) = Φ m hm (TensorProduct.map (FV.app (op m)).hom FA.hom z)) :
    IsTruncatedTowerHom (tensorTowerMap ((Functor.const ℕᵒᵖ).map FA) FV) FW M
      fun m hm => ModuleCat.ofHom (Φ m hm ∘ₗ (TensorProduct.comm R A (V.obj (op m))).toLinearMap)
    where
  injective m hm := (hinj m hm).comp (TensorProduct.comm R A (V.obj (op m))).injective
  comm m hm := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    exact (hnat m hm (y ⊗ₜ[R] x)).symm
  equivariant m hm := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    exact (hF m hm (y ⊗ₜ[R] x)).symm

end ConstTower

attribute [local instance] hasSheafify_smallEtaleTopology_moduleCat

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-! ### Maps induced on `Hⁱ_c` by morphisms of sheaves -/

section Sheaf

variable (Λ : Type) [Ring Λ] {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p]
  (hcard : Fintype.card k = p ^ q)

include p q hcard in
/-- **`H^{i+1}_c(X_k̄; μ)` is injective for a monomorphism `μ` of sheaves whose cokernel has
`Hⁱ_c = 0`**: the long exact cohomology sequence of `0 → A → A' → coker μ → 0`. -/
theorem injective_compactSupportSheafCohomology_map_of_mono {A A' : EtaleModules.{u, 0} Λ X}
    (μ : A ⟶ A') [Mono μ] (i i' : ℤ) (hi : i + 1 = i')
    (h : IsZero ((compactSupportSheafCohomology Λ f j kbar i).obj (cokernel μ))) :
    Function.Injective ((compactSupportSheafCohomology Λ f j kbar i').map μ).hom := by
  let S : ShortComplex (EtaleModules.{u, 0} Λ X) :=
    ShortComplex.mk μ (cokernel.π μ) (cokernel.condition μ)
  have hS : S.ShortExact :=
    { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel μ)
      mono_f := inferInstanceAs (Mono μ)
      epi_g := inferInstanceAs (Epi (cokernel.π μ)) }
  have hex := exact_compactSupportComplex_δ_f Λ f j kbar p q hcard
    (sheafSingleShortComplex_shortExact Λ hS) (plus_single Λ S.X₁) (plus_single Λ S.X₂)
    (plus_single Λ S.X₃) i i' hi
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (hex x).1 hx
  rw [(ModuleCat.subsingleton_of_isZero h).elim y 0, map_zero]

/-- **Truncated morphisms of towers of cohomology groups induced by morphisms of sheaves**: a
family of morphisms of sheaves `μ_m : P_m ⟶ Q_m`, `m ≤ M`, compatible with the transition maps
of two towers of sheaves and injective on `Hⁱ_c`, induces a truncated injective equivariant
morphism between the towers `Hⁱ_c(X_k̄; P_m)` and `Hⁱ_c(X_k̄; Q_m)`: the Frobenius is natural. -/
theorem isTruncatedTowerHom_compactSupportSheafCohomology_map
    {P Q : ℕᵒᵖ ⥤ EtaleModules.{u, 0} Λ X} (i : ℤ) (M : ℕ)
    (μ : ∀ m : ℕ, m ≤ M → (P.obj (op m) ⟶ Q.obj (op m)))
    (hinj : ∀ m hm, Function.Injective
      ((compactSupportSheafCohomology Λ f j kbar i).map (μ m hm)).hom)
    (hnat : ∀ m (hm : m + 1 ≤ M), P.map (homOfLE (Nat.le_succ m)).op ≫
      μ m (Nat.le_of_succ_le hm) = μ (m + 1) hm ≫ Q.map (homOfLE (Nat.le_succ m)).op) :
    IsTruncatedTowerHom
      (Functor.whiskerLeft P (compactSupportSheafFrobenius Λ f j kbar p q hcard i))
      (Functor.whiskerLeft Q (compactSupportSheafFrobenius Λ f j kbar p q hcard i)) M
      fun m hm => (compactSupportSheafCohomology Λ f j kbar i).map (μ m hm) where
  injective := hinj
  comm m hm := by
    change (compactSupportSheafCohomology Λ f j kbar i).map _ ≫
        (compactSupportSheafCohomology Λ f j kbar i).map _ =
      (compactSupportSheafCohomology Λ f j kbar i).map _ ≫
        (compactSupportSheafCohomology Λ f j kbar i).map _
    rw [← Functor.map_comp, ← Functor.map_comp, hnat m hm]
  equivariant m hm :=
    ((compactSupportSheafFrobenius Λ f j kbar p q hcard i).naturality (μ m hm)).symm

end Sheaf

variable (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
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
  {X Y U : B.Scheme} [IsNoetherian X.1] [IsNoetherian Y.1] [IsNoetherian U.1]
  {k : Type u} [Field k] [Fintype k]
  (a : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a]
  (f : Y.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  [IsAffine Y.1] [Nonempty Y.1] [SmoothOfRelativeDimension 1 f]
  (g : U ⟶ X) (h : U ⟶ Y)
  [LocallyOfFiniteType (B.inclusion.map h)] [QuasiCompact (B.inclusion.map h)]
  [IsSeparated (B.inclusion.map h)]
  (ja : CompactificationOf (Over.mk a)) (jf : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
  (G : LAdicSheaf.{u, u + 1} B X ℓ) (E' : LAdicSheaf.{u, u + 1} B Y ℓ) (d : ℕ)
  (u : U.1 ⟶ Spec (.of k)) [LocallyOfFiniteType u] [QuasiCompact u] [IsSeparated u]
  (jU : CompactificationOf (Over.mk u))
  (j₀ : CompactificationOf (Over.mk (𝟙 (Spec (.of k)))))

omit [AlgebraicGeometry.IsAffine Y.1] [Nonempty Y.1] in
/-- The level `𝓔_m` of an ℓ-adic sheaf is killed by `ℓ^(M+1)` for `m ≤ M`. -/
theorem killedByPow_padicTower_of_le {m M : ℕ} (hm : m ≤ M) :
    Bridge.killedByPow ℓ Y.1 M ((LAdicSheaf.padicTower B Y ℓ E').obj (op m)) := by
  change ℓ ^ (M + 1) • 𝟙 _ = 0
  have h : ℓ ^ (M + 1) = ℓ ^ (M - m) * ℓ ^ (m + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h, mul_nsmul']
  exact (congrArg (ℓ ^ (M - m) • ·) (LAdicSheaf.padicTower_annihilated B Y ℓ E' m)).trans
    (nsmul_zero _)

end ZhangWeilII
