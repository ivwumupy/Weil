module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.TwistNegOne
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicCoefficientExtension
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.HigherDirectImageShriekBaseChangeIsogeny
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.TwistNegOnePrecompPowComparison

/-! # The action of the coefficient ring on the Tate twist in the Gysin sequence -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Kummer Stacks.InverseSystem Opposite

universe u

namespace ZhangWeilII

attribute [local instance] neZero_pow_of_fact_prime neZero_natCast_pow moduleCat_hasLimitsOfSize

private theorem twistMap_comp {X : Scheme.{u}} {N : ℕ} [NeZero N]
    {A B C : EtaleModules.{u, 0} (ZMod N) X} (f : A ⟶ B) (g : B ⟶ C) :
    twistNegOneModuleMap.{u, 0} X N (f ≫ g) = twistNegOneModuleMap.{u, 0} X N f ≫ twistNegOneModuleMap.{u, 0} X N g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

private theorem twistPrecomp_naturality {X : Scheme.{u}} (ℓ N N' : ℕ) (h : ℓ * N = N')
    [NeZero N] [NeZero N'] {A B : EtaleModules.{u, 0} (ZMod N) X} (f : A ⟶ B) :
    (sheafCompose X.smallEtaleTopology (zmodRestrict.{u, 0} ℓ N N' h)).map (twistNegOneModuleMap.{u, 0} X N f) ≫
        twistNegOnePrecompPow.{u, 0} X ℓ N N' h B =
      twistNegOnePrecompPow.{u, 0} X ℓ N N' h A ≫ twistNegOneModuleMap.{u, 0} X N'
        ((sheafCompose X.smallEtaleTopology (zmodRestrict.{u, 0} ℓ N N' h)).map f) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

private theorem eq_of_comp_iso {C : Type*} [Category* C] {U V W : C}
    {a b : U ⟶ V} (p : V ⟶ W) (hp : IsIso p) (h : a ≫ p = b ≫ p) : a = b :=
  (cancel_mono p).1 h

private theorem cancelTransition {C : Type*} [Category* C] {U V A B C' D : C}
    {a : U ⟶ V} {s : V ⟶ B} {t : U ⟶ A} {b : A ⟶ B} {p : A ⟶ C'} {q : B ⟶ D}
    {v : C' ⟶ D} {g : V ⟶ D} {f : U ⟶ C'}
    (hq : IsIso q) (h₁ : s ≫ q = g) (h₂ : b ≫ q = p ≫ v) (h₃ : t ≫ p = f)
    (h₄ : a ≫ g = f ≫ v) : a ≫ s = t ≫ b := by
  apply eq_of_comp_iso q hq
  rw [Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc, h₃, h₄]

private theorem twistTransition_naturality {X : Scheme.{u}} (ℓ N N' : ℕ) (h : ℓ * N = N')
    [NeZero N] [NeZero N'] {k : Type u} [Field k] (fX : X ⟶ Spec (.of k)) [NeZero (N' : k)]
    {A B : EtaleModules.{u, 0} (ZMod N) X} {A' B' : EtaleModules.{u, 0} (ZMod N') X}
    (f : A ⟶ B) (g : A' ⟶ B')
    (t : A' ⟶ (sheafCompose X.smallEtaleTopology (zmodRestrict.{u, 0} ℓ N N' h)).obj A)
    (s : B' ⟶ (sheafCompose X.smallEtaleTopology (zmodRestrict.{u, 0} ℓ N N' h)).obj B)
    (hs : g ≫ s = t ≫ (sheafCompose X.smallEtaleTopology (zmodRestrict.{u, 0} ℓ N N' h)).map f) :
    twistNegOneModuleMap.{u, 0} X N' g ≫ twistNegOneModuleTransition X ℓ N N' h B fX B' s =
      twistNegOneModuleTransition X ℓ N N' h A fX A' t ≫
        (sheafCompose X.smallEtaleTopology (zmodRestrict.{u, 0} ℓ N N' h)).map
          (twistNegOneModuleMap.{u, 0} X N f) := by
  refine cancelTransition (isIso_twistNegOnePrecompPow.{u, 0} X ℓ N N' h B fX)
    (twistNegOneModuleTransition_comp_precompPow.{u, 0} X ℓ N N' h B fX _ s)
    (twistPrecomp_naturality ℓ N N' h f)
    (twistNegOneModuleTransition_comp_precompPow.{u, 0} X ℓ N N' h A fX _ t) ?_
  exact (twistMap_comp g s).symm.trans ((congrArg (twistNegOneModuleMap.{u, 0} X N') hs).trans
    (twistMap_comp t _))

variable {B : BigEtaleSite.{u}} {X : B.Scheme} {ℓ : ℕ}
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property) (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.1 X.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian X.1] [Fact ℓ.Prime]
  {k : Type u} [Field k] (fX : X.1 ⟶ Spec (.of k)) [NeZero (ℓ : k)]
  {F G H : LAdicSheaf.{u, u + 1} B X ℓ}

/-- A morphism of coefficient lattices on the finite étale-module level. -/
abbrev twistEtaleLevelMap (φ : F ⟶ G) (n : ℕ) :
    LAdicSheaf.etaleLevel B X ℓ F n ⟶ LAdicSheaf.etaleLevel B X ℓ G n :=
  (SmallEtale.sheafEquiv B X.1 X.property (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))).functor.map
    (φ.app n)

private theorem levelMap_transition (φ : F ⟶ G) (n : ℕ) :
    twistEtaleLevelMap φ (n + 1) ≫ LAdicSheaf.etaleTransition B X ℓ G n =
      LAdicSheaf.etaleTransition B X ℓ F n ≫
        (etaleModuleRestrictScalars (levelCast ℓ n) X.1).map (twistEtaleLevelMap φ n) := by
  unfold twistEtaleLevelMap LAdicSheaf.etaleTransition
  rw [← Category.assoc, ← Functor.map_comp, φ.naturality n, Functor.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg (_ ≫ ·) ((sheafEquivRestrictScalarsIso B X.1 X.property
    (levelCast ℓ n)).inv.naturality (φ.app n))

/-- Postcomposition on the Hom sheaves commutes with the transition of the Tate twist. -/
theorem twistLevelMap_transition (φ : F ⟶ G) (n : ℕ) :
    twistNegOneModuleMap.{u, 0} X.1 _ (twistEtaleLevelMap φ (n+1)) ≫ LAdicSheaf.twistNegOneTransition fX G n =
      LAdicSheaf.twistNegOneTransition fX F n ≫
        (etaleModuleRestrictScalars (levelCast ℓ n) X.1).map
          (twistNegOneModuleMap.{u, 0} X.1 _ (twistEtaleLevelMap φ n)) := by
  exact twistTransition_naturality ℓ _ _ (mul_pow_succ_eq ℓ n) fX
    (twistEtaleLevelMap φ n) (twistEtaleLevelMap φ (n + 1))
    (LAdicSheaf.etaleTransition B X ℓ F n) (LAdicSheaf.etaleTransition B X ℓ G n)
    (levelMap_transition φ n)

/-- The morphism of Tate-twisted towers induced by a morphism of lattices. -/
def twistTowerMap (φ : F ⟶ G) :
    LAdicSheaf.twistNegOneTower fX F ⟶ LAdicSheaf.twistNegOneTower fX G :=
  NatTrans.ofOpSequence
    (fun n => (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (n + 1)) X.1).map
      (twistNegOneModuleMap.{u, 0} X.1 _ (twistEtaleLevelMap φ n)))
    (fun n => by
      let r := PadicInt.toZModPow (p := ℓ) (n + 1 + 1)
      let s := PadicInt.toZModPow (p := ℓ) (n + 1)
      let c := etaleModuleRestrictScalarsComp r (levelCast ℓ n) s (toZModPow_succ_comp ℓ n) X.1
      let w := twistNegOneModuleMap.{u, 0} X.1 _ (twistEtaleLevelMap φ n)
      have h₁ := congrArg (etaleModuleRestrictScalars r X.1).map (twistLevelMap_transition fX φ n)
      rw [Functor.map_comp, Functor.map_comp] at h₁
      have h₂ := c.hom.naturality w
      rw [LAdicSheaf.twistNegOneTower_map_succ, LAdicSheaf.twistNegOneTower_map_succ]
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h₂.symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans
            (Category.assoc _ _ _)))))

/-- A morphism of lisse sheaves induces a morphism of their Tate twists. -/
def twistNegOneMap (hF : F.IsLisse) (hG : G.IsLisse) (φ : F ⟶ G) :
    LAdicSheaf.twistNegOne fX hF ⟶ LAdicSheaf.twistNegOne fX hG :=
  LAdicSheaf.homOfPadicTower ((LAdicSheaf.padicTowerTwistNegOneIso fX hF).hom ≫
    twistTowerMap fX φ ≫ (LAdicSheaf.padicTowerTwistNegOneIso fX hG).inv)

private theorem twistTowerMap_id (F : LAdicSheaf.{u, u + 1} B X ℓ) :
    twistTowerMap fX (𝟙 F) = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  change (etaleModuleRestrictScalars _ _).map (twistNegOneModuleMap _ _
    (twistEtaleLevelMap (𝟙 F) n.unop)) = 𝟙 _
  refine Eq.trans (congrArg (etaleModuleRestrictScalars
    (PadicInt.toZModPow (p := ℓ) (n.unop + 1)) X.1).map ?_) (CategoryTheory.Functor.map_id _ _)
  change twistNegOneModuleMap.{u, 0} X.1 (ℓ ^ (n.unop + 1))
    ((SmallEtale.sheafEquiv B X.1 X.property
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n.unop + 1))))).functor.map (𝟙 _)) = _
  rw [CategoryTheory.Functor.map_id]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  rfl

private theorem twistTowerMap_comp (φ : F ⟶ G) (ψ : G ⟶ H) :
    twistTowerMap fX (φ ≫ ψ) = twistTowerMap fX φ ≫ twistTowerMap fX ψ := by
  apply NatTrans.ext
  funext n
  change (etaleModuleRestrictScalars _ _).map (twistNegOneModuleMap _ _
    (twistEtaleLevelMap (φ ≫ ψ) n.unop)) = _ ≫ _
  change _ = (etaleModuleRestrictScalars _ _).map _ ≫ (etaleModuleRestrictScalars _ _).map _
  rw [← Functor.map_comp, ← twistMap_comp]
  congr 2
  exact Functor.map_comp _ _ _

/-- Twisting preserves composition of morphisms. -/
theorem twistNegOneMap_comp (hF : F.IsLisse) (hG : G.IsLisse) (hH : H.IsLisse)
    (φ : F ⟶ G) (ψ : G ⟶ H) :
    twistNegOneMap fX hF hH (φ ≫ ψ) = twistNegOneMap fX hF hG φ ≫ twistNegOneMap fX hG hH ψ := by
  apply LAdicSheaf.padicTowerMap_injective
  simp only [twistNegOneMap, LAdicSheaf.padicTowerMap_comp, LAdicSheaf.padicTowerMap_homOfPadicTower,
    twistTowerMap_comp, Category.assoc, Iso.inv_hom_id_assoc]

private theorem twistTowerMap_add (φ ψ : F ⟶ G) :
    twistTowerMap fX (φ + ψ) = twistTowerMap fX φ + twistTowerMap fX ψ := by
  apply NatTrans.ext
  funext n
  let j := n.unop
  let T := SmallEtale.sheafEquiv B X.1 X.property (ModuleCat.{u + 1} (ZMod (ℓ ^ (j + 1))))
  have := Equivalence.additive_functor' T
  let R := etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (j + 1)) X.1
  have hadd : twistEtaleLevelMap (φ + ψ) j = twistEtaleLevelMap φ j + twistEtaleLevelMap ψ j :=
    T.functor.map_add (f := φ.app j) (g := ψ.app j)
  change R.map (twistNegOneModuleMap _ _ (twistEtaleLevelMap (φ + ψ) j)) =
    R.map _ + R.map _
  rw [hadd]
  refine (congrArg R.map ?_).trans (R.map_add (f := twistNegOneModuleMap.{u, 0} X.1 _
    (twistEtaleLevelMap φ j)) (g := twistNegOneModuleMap.{u, 0} X.1 _ (twistEtaleLevelMap ψ j)))
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

/-- Twisting preserves the identity on a lisse sheaf. -/
theorem twistNegOneMap_id (hF : F.IsLisse) :
    twistNegOneMap fX hF hF (𝟙 F) = 𝟙 _ := by
  apply LAdicSheaf.padicTowerMap_injective
  simp only [twistNegOneMap, LAdicSheaf.padicTowerMap_homOfPadicTower, twistTowerMap_id,
    LAdicSheaf.padicTowerMap_id, Category.id_comp, Iso.hom_inv_id]

/-- Twisting is additive on morphisms of lisse sheaves. -/
theorem twistNegOneMap_add (hF : F.IsLisse) (hG : G.IsLisse) (a b : F ⟶ G) :
    twistNegOneMap fX hF hG (a + b) = twistNegOneMap fX hF hG a + twistNegOneMap fX hF hG b := by
  apply LAdicSheaf.padicTowerMap_injective
  rw [LAdicSheaf.padicTowerMap_add]
  simp only [twistNegOneMap, LAdicSheaf.padicTowerMap_homOfPadicTower,
    twistTowerMap_add, Preadditive.add_comp, Preadditive.comp_add]

/-- The action on the Tate twist of each endomorphism of the coefficient lattice. -/
def twistNegOneEndRingHom (hF : F.IsLisse) :
    End F →+* End (LAdicSheaf.twistNegOne fX hF) :=
  RingHom.mk' {
    toFun := fun a => End.of (twistNegOneMap fX hF hF a.asHom)
    map_one' := End.ext (twistNegOneMap_id fX hF)
    map_mul' := fun a b => End.ext (twistNegOneMap_comp fX hF hF hF b.asHom a.asHom) }
    (fun a b => End.ext (twistNegOneMap_add fX hF hF a.asHom b.asHom))

/-- The Tate twist of a lisse sheaf with its coefficient-ring action. -/
def Coefficients.twistNegOne {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
    (F : LAdicSheaf.CoefficientSheaf B X ℓ O) (hF : F.toLAdicSheaf.IsLisse) :
    LAdicSheaf.CoefficientSheaf B X ℓ O where
  toLAdicSheaf := LAdicSheaf.twistNegOne fX hF
  act := (twistNegOneEndRingHom fX hF).comp F.act

end ZhangWeilII
