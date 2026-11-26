module

public import ZhangWeilII.Kunneth.StepLevelSheaf
public import ZhangWeilII.Coefficients.LatticeAction

/-!
# Endomorphisms at the two ends of the finite-level Künneth comparison

The inverse of the tensor of a lattice transition with the identity is natural
in both towers. The Leray edge injection for a tower of torsion sheaves commutes
with every endomorphism of each individual level.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius
  TensorProduct

universe u v

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

section Tensor

variable {R : Type*} [CommRing R] {Ω V : ℕᵒᵖ ⥤ ModuleCat.{v} R}
  (FΩ : Ω ⟶ Ω) (FV : V ⟶ V) (M : ℕ)

/-- The inverse lattice transition on a tensor product commutes with every pair
of endomorphisms of the two towers, for a single choice of the inverse. -/
theorem exists_isTruncatedTowerHom_tensorTower_const_natural (c : ℕ → ℕ)
    (hsurj : ∀ m (hm : m ≤ M), Function.Surjective (Ω.map (homOfLE hm).op))
    (hker : ∀ m (hm : m ≤ M) (x : Ω.obj (op M)),
      Ω.map (homOfLE hm).op x = 0 → ∃ y, x = c m • y)
    (hV : ∀ m, m ≤ M → ∀ v : V.obj (op m), c m • v = 0) :
    ∃ ϑ : ∀ m : ℕ, m ≤ M → ((tensorTower Ω V).obj (op m) ⟶
        (tensorTower ((Functor.const ℕᵒᵖ).obj (Ω.obj (op M))) V).obj (op m)),
      IsTruncatedTowerHom (tensorTowerMap FΩ FV)
          (tensorTowerMap ((Functor.const ℕᵒᵖ).map (FΩ.app (op M))) FV) M ϑ ∧
        ∀ m hm (A : Ω ⟶ Ω) (B : V ⟶ V), (tensorTowerMap A B).app (op m) ≫ ϑ m hm =
          ϑ m hm ≫ (tensorTowerMap ((Functor.const ℕᵒᵖ).map (A.app (op M))) B).app (op m) := by
  have hbij : ∀ m (hm : m ≤ M), Function.Bijective (tensorTowerConstMap Ω V hm) :=
    fun m hm => bijective_map_id_of_ker_le _ (c m) (hsurj m hm) (hker m hm) (hV m hm)
  have hiso : ∀ m (hm : m ≤ M), IsIso (tensorTowerConstMap Ω V hm) := fun m hm =>
    (ConcreteCategory.isIso_iff_bijective _).2 (hbij m hm)
  have forward (A : Ω ⟶ Ω) (B : V ⟶ V) :=
    isTruncatedTowerHom_tensorTowerConstMap A B M fun m hm => (hbij m hm).1
  have equivariant (m : ℕ) (hm : m ≤ M) (A : Ω ⟶ Ω) (B : V ⟶ V) :
      (tensorTowerMap A B).app (op m) ≫ inv (tensorTowerConstMap Ω V hm) =
        inv (tensorTowerConstMap Ω V hm) ≫
          (tensorTowerMap ((Functor.const ℕᵒᵖ).map (A.app (op M))) B).app (op m) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact ((forward A B).equivariant m hm).symm
  refine ⟨fun _ hm => inv (tensorTowerConstMap Ω V hm), ⟨?_, ?_, fun m hm =>
    equivariant m hm FΩ FV⟩, equivariant⟩
  · exact fun m hm => (ConcreteCategory.bijective_of_isIso (inv (tensorTowerConstMap Ω V hm))).1
  · intro m hm
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact ((forward FΩ FV).comm m hm).symm

end Tensor

variable (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
  {Y U : B.Scheme} [IsNoetherian Y.1] [IsNoetherian U.1]
  {k : Type u} [Field k] [Fintype k]
  (f : Y.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (h : U ⟶ Y)
  [LocallyOfFiniteType (B.inclusion.map h)] [QuasiCompact (B.inclusion.map h)]
  [IsSeparated (B.inclusion.map h)] (jf : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
  (d : ℕ) (u : U.1 ⟶ Spec (.of k)) (jU : CompactificationOf (Over.mk u))
  (jh : CompactificationOf (Over.mk (B.inclusion.map h)))

/-- The same family of truncated Leray edge injections intertwines every
endomorphism at every torsion level. -/
theorem exists_isTruncatedTowerHom_lerayEdge_natural (hh : B.inclusion.map h ≫ f = u)
    (𝓣 : ℕᵒᵖ ⥤ EtaleModules.{u, 0} ℤ_[ℓ] U.1)
    (hT : ∀ m : ℕ, IsLPowerTorsion ℓ U.1 (𝓣.obj (op m)))
    (hd : ∀ m : ℕ, LowerShriekHomologyIsZeroBelow B ℓ h jh d ⟨𝓣.obj (op m), hT m⟩)
    (e : ℤ) (he : (d : ℤ) + 1 = e) (M : ℕ) :
    ∃ ϑ : ∀ m : ℕ, m ≤ M →
        ((cohomologyTower B Y ℓ f jf kbar
          (𝓣 ⋙ lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh d) 1).obj (op m) ⟶
          (cohomologyTower B U ℓ u jU kbar 𝓣 e).obj (op m)),
      IsTruncatedTowerHom
          (cohomologyTowerFrobenius B Y ℓ f jf kbar p q hcard
            (𝓣 ⋙ lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh d) 1)
          (cohomologyTowerFrobenius B U ℓ u jU kbar p q hcard 𝓣 e) M ϑ ∧
        ∀ m hm (s : 𝓣.obj (op m) ⟶ 𝓣.obj (op m)),
          (compactSupportSheafCohomology ℤ_[ℓ] f jf kbar 1).map
              ((lowerShriekHomology ℤ_[ℓ] (B.inclusion.map h) jh d).map s) ≫ ϑ m hm =
            ϑ m hm ≫ (compactSupportSheafCohomology ℤ_[ℓ] u jU kbar e).map s := by
  subst hh he
  obtain ⟨jU', edge, -, hnat, hF, hinj, -⟩ := exists_lerayEdge B ℓ h jh f jf kbar p q hcard
  let T (m : ℕ) : (IsLPowerTorsion ℓ U.1).FullSubcategory := ⟨𝓣.obj (op m), hT m⟩
  let c := compactSupportTorsionCompactificationIso ℓ (B.inclusion.map h ≫ f) kbar jU' jU
    ((d : ℤ) + 1)
  have natural {m m' : ℕ} (s : T m ⟶ T m') :=
    (CommSq.vert_comp ⟨hnat d 1 (d + 1) rfl (T m) (T m') s (hd m) (hd m')⟩
      ⟨c.hom.naturality s⟩).w
  refine ⟨fun m _ => edge d 1 (d + 1) rfl (T m) (hd m) ≫ c.hom.app (T m),
    ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩, fun m hm s => ?_⟩
  · exact (ConcreteCategory.bijective_of_isIso (c.hom.app (T m))).1.comp
      (hinj d 1 (d + 1) rfl (T m) (hd m) le_rfl)
  · exact natural (ObjectProperty.homMk (𝓣.map (homOfLE (Nat.le_succ m)).op))
  · have h₁ := hF d 1 (d + 1) rfl (T m) (hd m)
    have h₂ := NatTrans.congr_app (compactSupportTorsionCompactificationIso_hom_frobenius ℓ
      (B.inclusion.map h ≫ f) kbar jU' jU p q hcard ((d : ℤ) + 1)) (T m)
    exact (CommSq.vert_comp ⟨h₁⟩ ⟨h₂⟩).w
  · exact natural (ObjectProperty.homMk s)

end ZhangWeilII.Coefficients
