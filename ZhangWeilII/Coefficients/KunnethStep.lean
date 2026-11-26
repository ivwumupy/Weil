module

public import ZhangWeilII.Coefficients.KunnethRational
public import ZhangWeilII.Coefficients.LatticeActionLimit
public import ZhangWeilII.Coefficients.KunnethTower

/-! # Simultaneous equivariance for the geometric Künneth step -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CategoryTheory.LAdicTower
  AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius
  TensorProduct

universe u v

namespace ZhangWeilII.Coefficients

attribute [local instance] hasSheafify_smallEtaleTopology_moduleCat
  Sheaf.monoidalCategory isMonoidal_W_etaleModules HasDerivedCategory.standard
  moduleCat_hasLimitsOfSize

section Towers

variable {ℓ : ℕ} [Fact ℓ.Prime] [HasLimitsOfShape ℕᵒᵖ (ModuleCat.{v} ℤ_[ℓ])]
  {Ω V T : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]}

/-- Retain Frobenius and the endomorphisms of the two factors in the same inverse limit. -/
private theorem rationalLim_injection {I : Type*}
    (A : Ω ⟶ Ω) (B : V ⟶ V) (C : T ⟶ T)
    (A' : I → (Ω ⟶ Ω)) (B' : I → (V ⟶ V)) (C' : I → (T ⟶ T))
    (hΩ : ∀ m : ℕ, Finite (Ω.obj (op m))) (hV : ∀ m : ℕ, Finite (V.obj (op m)))
    (hT : ∀ m : ℕ, Finite (T.obj (op m))) (ht : Function.Injective (rationalLimTensorMap Ω V))
    (h : ∀ M, ∃ ϑ : ∀ m : ℕ, m ≤ M → ((tensorTower Ω V).obj (op m) ⟶ T.obj (op m)),
        IsTruncatedTowerHom (tensorTowerMap A B) C M ϑ ∧ ∀ m hm i,
          (tensorTowerMap (A' i) (B' i)).app (op m) ≫ ϑ m hm = ϑ m hm ≫ (C' i).app (op m)) :
    ∃ κ : ((rationalLim (ℓ := ℓ)).obj Ω) ⊗[ℚ_[ℓ]] ((rationalLim (ℓ := ℓ)).obj V) →ₗ[ℚ_[ℓ]]
        (rationalLim (ℓ := ℓ)).obj T, Function.Injective κ ∧
      κ ∘ₗ TensorProduct.map ((rationalLim (ℓ := ℓ)).map A).hom ((rationalLim (ℓ := ℓ)).map B).hom =
        ((rationalLim (ℓ := ℓ)).map C).hom ∘ₗ κ ∧
      ∀ i, κ ∘ₗ TensorProduct.map ((rationalLim (ℓ := ℓ)).map (A' i)).hom
        ((rationalLim (ℓ := ℓ)).map (B' i)).hom = ((rationalLim (ℓ := ℓ)).map (C' i)).hom ∘ₗ κ := by
  obtain ⟨κ, hi, hk⟩ := exists_rationalLim_tensor_injection_equivariant (I := Option I)
    (fun o => o.elim A A') (fun o => o.elim B B') (fun o => o.elim C C') hΩ hV hT ht (by
      intro M
      obtain ⟨ϑ, hϑ, hcoeff⟩ := h M
      refine ⟨ϑ, ⟨hϑ.injective, hϑ.comm, fun m hm => by simp⟩, fun m hm => ?_⟩
      intro o
      cases o with
      | none => exact hϑ.equivariant m hm
      | some i => exact hcoeff m hm i)
  exact ⟨κ, hi, hk none, fun i => hk (some i)⟩

end Towers

/-- Transport the intertwining relation for each of a family of endomorphisms through
the same three equivalences. -/
private theorem conjugate_injection_comm {K : Type*} [CommRing K] {A B C A' B' C' : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B'] [AddCommGroup C']
    [Module K C'] (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B') (eC : C ≃ₗ[K] C')
    {φ : A →ₗ[K] A} {ψ : B →ₗ[K] B} {ω : C →ₗ[K] C}
    {φ' : A' →ₗ[K] A'} {ψ' : B' →ₗ[K] B'} {ω' : C' →ₗ[K] C'}
    {κ : A ⊗[K] B →ₗ[K] C}
    (hA : ∀ x, eA (φ x) = φ' (eA x)) (hB : ∀ x, eB (ψ x) = ψ' (eB x))
    (hC : ∀ x, eC (ω x) = ω' (eC x)) (hκ : κ ∘ₗ TensorProduct.map φ ψ = ω ∘ₗ κ) :
    let k := eC.toLinearMap ∘ₗ κ ∘ₗ (TensorProduct.congr eA eB).symm.toLinearMap
    k ∘ₗ TensorProduct.map φ' ψ' = ω' ∘ₗ k := by
  refine TensorProduct.ext' fun x y => ?_
  obtain ⟨x, rfl⟩ := eA.surjective x
  obtain ⟨y, rfl⟩ := eB.surjective y
  have h := congrArg eC (LinearMap.congr_fun hκ (x ⊗ₜ[K] y))
  simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe, ← hA, ← hB,
    TensorProduct.congr_symm_tmul, LinearEquiv.symm_apply_apply, ← hC] using h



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
  (g : U ⟶ X) (h : U ⟶ Y)
  (ja : CompactificationOf (Over.mk a)) (jf : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
  (G : LAdicSheaf.{u, u + 1} B X ℓ) (E' : LAdicSheaf.{u, u + 1} B Y ℓ) (d : ℕ)
  (u : U.1 ⟶ Spec (.of k)) [LocallyOfFiniteType u] [QuasiCompact u] [IsSeparated u]
  (jU : CompactificationOf (Over.mk u))


/-- Pass the simultaneous finite-level geometric Künneth maps to rational compactly
supported cohomology. The resulting injection retains every integral endomorphism
of each factor as well as geometric Frobenius. -/
theorem exists_kunneth_injection_of_truncations
    (hℓ : ℓ ≠ p) (hG : G.IsLisse) (hGfl : IsFlatLAdic G) (hE' : E'.IsLisse)
    (hV : ∀ (m : ℕ) (i : ℤ), i < d → IsZero
      ((compactSupportSheafCohomology ℤ_[ℓ] a ja kbar i).obj
        ((LAdicSheaf.padicTower B X ℓ G).obj (op m)))) (e : ℤ)
    (j₀ : CompactificationOf (Over.mk (𝟙 (Spec (.of k)))))
    (htrunc : ∀ M : ℕ, ∃ ϑ : ∀ m : ℕ, m ≤ M →
        ((tensorTower (latticeModuleTower B X ℓ a ja kbar G hGfl d j₀)
            (cohomologyTower B Y ℓ f jf kbar (LAdicSheaf.padicTower B Y ℓ E') 1)).obj (op m) ⟶
          (cohomologyTower B U ℓ u jU kbar (tensorSheafTower (LAdicSheaf.inverseImage g G)
            (LAdicSheaf.inverseImage h E')) e).obj (op m)),
      IsTruncatedTowerHom
        (tensorTowerMap (latticeModuleTowerFrobenius B X ℓ a ja kbar p q hcard G hGfl d j₀)
          (cohomologyTowerFrobenius B Y ℓ f jf kbar p q hcard (LAdicSheaf.padicTower B Y ℓ E') 1))
        (cohomologyTowerFrobenius B U ℓ u jU kbar p q hcard
          (tensorSheafTower (LAdicSheaf.inverseImage g G) (LAdicSheaf.inverseImage h E')) e) M ϑ ∧
      ∀ m hm (φ : G ⟶ G) (ψ : E' ⟶ E'),
        (tensorTowerMap (latticeModuleTowerEnd B X ℓ a ja G hGfl d j₀ kbar φ)
          (Functor.whiskerRight (LAdicSheaf.padicTowerMap ψ)
            (compactSupportSheafCohomology ℤ_[ℓ] f jf kbar 1))).app (op m) ≫ ϑ m hm =
        ϑ m hm ≫ (Functor.whiskerRight (towerTensorMap
          (LAdicSheaf.padicTowerMap (LAdicSheaf.inverseImageMap g φ))
          (LAdicSheaf.padicTowerMap (LAdicSheaf.inverseImageMap h ψ)))
          (compactSupportSheafCohomology ℤ_[ℓ] u jU kbar e)).app (op m)) :
    ∃ κ : Hc B ℓ X a ja kbar G d ⊗[ℚ_[ℓ]] Hc B ℓ Y f jf kbar E' 1 →ₗ[ℚ_[ℓ]]
        Hc B ℓ U u jU kbar (tensorSheaf (LAdicSheaf.inverseImage g G)
          (LAdicSheaf.inverseImage h E') (hG.inverseImage g) (hE'.inverseImage h)) e,
      Function.Injective κ ∧
        κ ∘ₗ TensorProduct.map (frobHc B ℓ X a ja kbar p q hcard G d)
            (frobHc B ℓ Y f jf kbar p q hcard E' 1) =
          frobHc B ℓ U u jU kbar p q hcard (tensorSheaf (LAdicSheaf.inverseImage g G)
            (LAdicSheaf.inverseImage h E') (hG.inverseImage g) (hE'.inverseImage h)) e ∘ₗ κ ∧
      ∀ (φ : G ⟶ G) (ψ : E' ⟶ E'), κ ∘ₗ TensorProduct.map (hcMap a ja kbar φ d)
        (hcMap f jf kbar ψ 1) = hcMap u jU kbar (tensorSheafMap _ _ _ _
          (LAdicSheaf.inverseImageMap g φ) (LAdicSheaf.inverseImageMap h ψ)) e ∘ₗ κ := by
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  let A := latticeModuleTowerFrobenius B X ℓ a ja kbar p q hcard G hGfl d j₀
  let D := cohomologyTowerFrobenius B Y ℓ f jf kbar p q hcard (LAdicSheaf.padicTower B Y ℓ E') 1
  let T := cohomologyTowerFrobenius B U ℓ u jU kbar p q hcard
    (tensorSheafTower (LAdicSheaf.inverseImage g G) (LAdicSheaf.inverseImage h E')) e
  let I := (G ⟶ G) × (E' ⟶ E')
  let S (i : I) := latticeModuleTowerEnd B X ℓ a ja G hGfl d j₀ kbar i.1
  let V (i : I) := Functor.whiskerRight (LAdicSheaf.padicTowerMap i.2)
    (compactSupportSheafCohomology ℤ_[ℓ] f jf kbar 1)
  let W (i : I) := Functor.whiskerRight (towerTensorMap
    (LAdicSheaf.padicTowerMap (LAdicSheaf.inverseImageMap g i.1))
    (LAdicSheaf.padicTowerMap (LAdicSheaf.inverseImageMap h i.2)))
    (compactSupportSheafCohomology ℤ_[ℓ] u jU kbar e)
  obtain ⟨κ₀, hi, hκ, hκ'⟩ := rationalLim_injection A D T S V W
    (finite_latticeModuleTower B X ℓ a ja G hGfl d j₀ kbar)
    (finite_cohomologyTower_padicTower B ℓ Y f jf kbar p q hcard hℓ E' 1)
    (finite_cohomologyTower_tensorSheafTower B ℓ U u jU kbar p q hcard hℓ _ _
      (hG.inverseImage g) (hE'.inverseImage h) e)
    (bijective_rationalLimTensorMap (finite_latticeModuleTower B X ℓ a ja G hGfl d j₀ kbar 0)
      (latticeModuleTower_nsmul_eq_zero B X ℓ a ja G hGfl d j₀ kbar)
      (surjective_latticeModuleTower_map B X ℓ a ja G hGfl d j₀ kbar)
      (exists_eq_nsmul_of_latticeModuleTower_map_eq_zero B X ℓ a ja G hGfl d j₀ kbar)
      (isPowExact_latticeModuleTower B X ℓ a ja G hGfl d j₀ kbar hV)
      (cohomologyTower_padicTower_nsmul_eq_zero B ℓ Y f jf kbar E' 1)).injective (by
        intro M
        obtain ⟨ϑ, hϑ, hEnd⟩ := htrunc M
        exact ⟨ϑ, hϑ, fun m hm i => hEnd m hm i.1 i.2⟩)
  obtain ⟨eΩ, hΩ, hΩ'⟩ := exists_rationalLim_latticeModuleTower_equiv_natural
    B X ℓ a ja G hGfl d j₀ kbar p q hcard
  obtain ⟨eV, hV, hV'⟩ := exists_rationalLim_padicTower_equiv_natural
    B ℓ Y f jf kbar p q hcard E' 1
  obtain ⟨eT, hT, hT'⟩ := exists_rationalLim_tensorSheaf_equiv_natural
    B ℓ U u jU kbar p q hcard _ _ (hG.inverseImage g) (hE'.inverseImage h) e
  exact ⟨_, eT.injective.comp (hi.comp (TensorProduct.congr eΩ eV).symm.injective),
    conjugate_injection_comm eΩ eV eT hΩ hV hT hκ, fun φ ψ =>
    conjugate_injection_comm eΩ eV eT (hΩ' φ) (hV' ψ) (hT' _ _) (hκ' (φ, ψ))⟩

end ZhangWeilII.Coefficients
