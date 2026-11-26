module

public import ZhangWeilII.Coefficients.TwistTrace
public import ZhangWeilII.Coefficients.TwistLevelNatural

/-! # Naturality of the integral stalk comparison for the Tate twist -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Kummer Opposite

universe u

namespace ZhangWeilII.Coefficients

private theorem stalkComparison_naturality {C D T : Type*} [Category* C] [Category* D] [Category* T]
    (e : C ≌ D) (p : C ⥤ T) (q : D ⥤ T) (η : e.functor ⋙ q ≅ p)
    {A B : C} {U V : D} (a : A ⟶ e.inverse.obj U) (b : B ⟶ e.inverse.obj V)
    (f : A ⟶ B) (g : U ⟶ V) (h : f ≫ b = a ≫ e.inverse.map g) :
    p.map f ≫ p.map b ≫ η.inv.app _ ≫ q.map (e.counit.app V) =
      (p.map a ≫ η.inv.app _ ≫ q.map (e.counit.app U)) ≫ q.map g := by
  rw [← Category.assoc, ← p.map_comp, h, p.map_comp, Category.assoc,
    reassoc_of% (η.inv.naturality (e.inverse.map g))]
  simp only [Category.assoc, ← q.map_comp]
  exact congrArg (fun z => p.map a ≫ η.inv.app _ ≫ q.map z) (e.counit.naturality g)

attribute [local instance] neZero_pow_of_fact_prime neZero_natCast_pow moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify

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
  {F G : LAdicSheaf.{u, u + 1} B X ℓ} (hF : F.IsLisse) (hG : G.IsLisse) (φ : F ⟶ G)
  (t : GeometricPoint X.1)

set_option maxHeartbeats 1200000 in
/-- The finite-level stalk comparison for the Tate twist is natural in the lisse sheaf. -/
theorem twistStalkMap_naturality (n : ℕ)
    (v : finiteLevelStalk B X ℓ (LAdicSheaf.twistNegOne fX hF) t n) :
    LAdicSheaf.twistStalkMap fX hG t n ((finiteLevelStalkMap (twistNegOneMap fX hF hG φ) t n) v) =
      (finiteLevelStalkMap φ t n) (LAdicSheaf.twistStalkMap fX hF t n v) := by
  let e := SmallEtale.sheafEquiv B X.1 X.property (ModuleCat.{u + 1} (ZMod (ℓ ^ (n+1))))
  let p := etaleModuleStalkFunctor.{u, u + 1, 0} B X (ZMod (ℓ ^ (n+1))) t
  let q := (Scheme.pointSmallEtale t.hom).sheafFiber (A := ModuleCat.{u+1} (ZMod (ℓ ^ (n+1))))
  let η := sheafEquivCompSheafFiberIso.{u, u + 1, 0} B X (ZMod (ℓ ^ (n+1))) t
  let γ := twistNegOneModuleMap.{u,0} X.1 _ (twistEtaleLevelMap φ n)
  have hs : (LAdicSheaf.twistNegOneStalkIso fX hG t n).hom
      ((finiteLevelStalkMap (twistNegOneMap fX hF hG φ) t n) v) =
        q.map γ ((LAdicSheaf.twistNegOneStalkIso fX hF t n).hom v) :=
    ConcreteCategory.congr_hom (stalkComparison_naturality e p q η _ _ _ _
      (twistNegOneMap_app_comp_strictTowerLevelTwistIso fX hF hG φ n)) v
  let v' := (LAdicSheaf.twistNegOneStalkIso fX hF t n).hom v
  have hp : LAdicSheaf.twistPairingGen fX (F := G) t n (q.map γ v') =
      q.map (twistEtaleLevelMap φ n) (LAdicSheaf.twistPairingGen fX t n v') :=
    twistPairing_naturality t _ (twistEtaleLevelMap φ n) v' (LAdicSheaf.twistGen ℓ fX t n)
  unfold LAdicSheaf.twistStalkMap
  rw [hs]
  refine (congrArg (η.hom.app (G.level n)) hp).trans ?_
  exact ConcreteCategory.congr_hom (η.hom.naturality (φ.app n))
    (LAdicSheaf.twistPairingGen fX t n v')

/-- Trivializing the Tate twist at a geometric point commutes with sheaf morphisms on
the integral stalk. -/
theorem twistStalkEquiv_naturality
    (v : LAdicSheaf.stalk B X ℓ (LAdicSheaf.twistNegOne fX hF) t) :
    LAdicSheaf.twistStalkEquiv fX hG t (LAdicSheaf.stalkMap (twistNegOneMap fX hF hG φ) t v) =
      LAdicSheaf.stalkMap φ t (LAdicSheaf.twistStalkEquiv fX hF t v) :=
  Subtype.ext (funext fun n => twistStalkMap_naturality fX hF hG φ t n (v.1 n))

end ZhangWeilII.Coefficients
