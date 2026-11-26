module

public import ZhangWeilII.Coefficients.GysinTwist

/-! # Naturality of the comparison at each finite level of the Tate twist -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Kummer Stacks.InverseSystem

universe u

namespace ZhangWeilII

attribute [local instance] neZero_pow_of_fact_prime neZero_natCast_pow moduleCat_hasLimitsOfSize

private lemma square_under_equivalence {C D : Type*} [Category* C] [Category* D]
    (e : C ≌ D) {A B : C} {T S : D} (a : A ≅ e.inverse.obj T) (b : B ≅ e.inverse.obj S)
    (φ : A ⟶ B) (g : T ⟶ S)
    (h : e.functor.map φ =
      (e.functor.mapIso a ≪≫ e.counitIso.app T).hom ≫ g ≫
        (e.functor.mapIso b ≪≫ e.counitIso.app S).inv) :
    φ ≫ b.hom = a.hom ≫ e.inverse.map g := by
  rw [← Category.assoc] at h
  have h' := (Iso.eq_comp_inv _).1 h
  have hnat : e.functor.map (e.inverse.map g) ≫ (e.counitIso.app S).hom =
      (e.counitIso.app T).hom ≫ g := e.counitIso.hom.naturality g
  apply e.functor.map_injective
  apply (cancel_mono (e.counitIso.app S).hom).1
  simpa only [CategoryTheory.Functor.map_comp, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    Category.assoc, hnat] using h'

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
  {F G : LAdicSheaf.{u, u + 1} B X ℓ}

/-- The finite-level map of Tate twists agrees with postcomposition on internal Hom
under the comparison with the small étale site. -/
theorem twistNegOneMap_app_comp_strictTowerLevelTwistIso
    (hF : F.IsLisse) (hG : G.IsLisse) (φ : F ⟶ G) (n : ℕ) :
    (twistNegOneMap fX hF hG φ).app n ≫ (LAdicSheaf.strictTowerLevelTwistIso fX G n).hom =
      (LAdicSheaf.strictTowerLevelTwistIso fX F n).hom ≫
        (SmallEtale.sheafEquiv B X.1 X.property (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))).inverse.map
          (twistNegOneModuleMap.{u, 0} X.1 _ (twistEtaleLevelMap φ n)) := by
  let ψ := twistNegOneMap fX hF hG φ
  let γ := twistTowerMap fX φ
  let U := SmallEtale.sheafEquiv B X.1 X.property (ModuleCat.{u + 1} ℤ_[ℓ])
  let a := padicLevelOfStrictTowerIso (LAdicSheaf.twistNegOneTower fX F)
    (LAdicSheaf.twistNegOneTower_isStrict fX F)
    (fun i => isConstructibleModuleSheaf_of_isFiniteTypeLocallyConstant B X _ _
      (LAdicSheaf.isFiniteTypeLocallyConstant_strictTowerLevel_twist fX hF i)) n
  let b := padicLevelOfStrictTowerIso (LAdicSheaf.twistNegOneTower fX G)
    (LAdicSheaf.twistNegOneTower_isStrict fX G)
    (fun i => isConstructibleModuleSheaf_of_isFiniteTypeLocallyConstant B X _ _
      (LAdicSheaf.isFiniteTypeLocallyConstant_strictTowerLevel_twist fX hG i)) n
  have h := LAdicSheaf.sheafEquiv_map_padicLevelMap_homOfPadicTower
    ((LAdicSheaf.padicTowerTwistNegOneIso fX hF).hom ≫ γ ≫
      (LAdicSheaf.padicTowerTwistNegOneIso fX hG).inv) n
  have h' := square_under_equivalence U a b (LAdicSheaf.padicLevelMap ψ n) (γ.app (op n)) h
  ext V x
  exact congrArg (fun p => (p.hom.app V).hom x) h'

end ZhangWeilII
