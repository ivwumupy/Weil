module

public import ZhangWeilII.Coefficients.GysinTwist
public import ZhangWeilII.Gysin.ChartPurityClass

/-! # Naturality of the Kummer purity morphism in the coefficient sheaf -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.EtaleCohomology.Purity Stacks.Kummer

universe u w

namespace ZhangWeilII.Coefficients

attribute [local instance] neZero_pow_of_fact_prime neZero_natCast_pow moduleCat_hasLimitsOfSize
attribute [-instance] AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives

private lemma map_square {C D : Type*} [Category* C] [Category* D] (T : C ⥤ D)
    {A B C' D' : C} {a : A ⟶ B} {b : B ⟶ D'} {c : A ⟶ C'} {d : C' ⟶ D'} (h : a ≫ b = c ≫ d) :
    T.map a ≫ T.map b = T.map c ≫ T.map d := by rw [← T.map_comp, h, T.map_comp]

private lemma paste {C : Type*} [Category* C] {A A' B B' D D' P P' : C}
    {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'} {p : P ⟶ P'} {f : A ⟶ B} {f' : A' ⟶ B'}
    {g : B ⟶ D} {g' : B' ⟶ D'} {e : P ≅ D} {e' : P' ≅ D'}
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ d) (he : p ≫ e'.hom = e.hom ≫ d) :
    a ≫ f' ≫ g' ≫ e'.inv = (f ≫ g ≫ e.inv) ≫ p := by
  have h : e.inv ≫ p = d ≫ e'.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, he, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hf, reassoc_of% hg, Category.assoc, Category.assoc, h]

variable {B : BigEtaleSite.{u}} {U : B.Scheme} {ℓ : ℕ}
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) ]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B U.1 U.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) ]
  [IsNoetherian U.1] [Fact ℓ.Prime]
  {U₀ : Scheme.{u}} (j : U₀ ⟶ U.1) [IsOpenImmersion j]
  [HasDerivedCategory.{w} (Sheaf (smallEtaleTopology U₀) Ab.{u + 1})]
  [HasDerivedCategory.{w} (Sheaf (smallEtaleTopology U.1) Ab.{u + 1})]
  (h₀ : IsUnit ((ℓ : ℕ) : Γ(U₀, ⊤))) (hU : IsUnit ((ℓ : ℕ) : Γ(U.1, ⊤)))
  {Z : Scheme.{u}} (i : Z ⟶ U.1) [IsClosedImmersion i] (hj : Set.range j.base ⊆ (Set.range i.base)ᶜ)
  (hc : ∀ x : U.1, ∃ (V : U.1.Opens) (t : Γ(U.1, V)), x ∈ V ∧ IsLocalEquation i V t)
  {k : Type u} [Field k] (f : U.1 ⟶ Spec (.of k)) [NeZero (ℓ : k)]
  {F G : LAdicSheaf.{u,u+1} B U ℓ}

set_option maxHeartbeats 1200000 in
/-- A morphism of coefficient lattices commutes with the fundamental-class map at every level. -/
theorem purityTowerMap_naturality (φ : F ⟶ G) :
    twistTowerMap f φ ≫ purityTowerMap j G h₀ hU i hj hc f =
      purityTowerMap j F h₀ hU i hj hc f ≫ Functor.whiskerRight (LAdicSheaf.padicTowerMap φ)
        (etaleModuleRestriction.{u, 0} ℤ_[ℓ] j ⋙ (etaleModuleDirectImage.{u, 0} ℤ_[ℓ] j).rightDerived 1) := by
  apply NatTrans.ext
  funext a
  obtain ⟨n⟩ := a
  simp only [NatTrans.comp_app, purityTowerMap_app]
  apply (etaleModuleForgetAb.{u, 0} ℤ_[ℓ] U.1).map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    etaleModuleForgetAb_map_purityTowerLevelMap, etaleModuleForgetAb_map_purityTowerLevelMap]
  let w := twistEtaleLevelMap φ n
  have hclass := moduleSheafHomMap_comp_higherDirectImageClassMap j 1
    (isTerminal_opensToEtale_top U.1) (kummerDivisorPullbackSection j (ℓ ^ (n + 1))
      (by rw [Nat.cast_pow]; exact h₀.pow _) (by rw [Nat.cast_pow]; exact hU.pow _) i hj hc) w
  have hcomp := (sheafEquivRestrictScalarsIso B U.1 U.property
    (PadicInt.toZModPow (p := ℓ) (n + 1))).hom.naturality (φ.app n)
  have hcomp' := map_square ((etaleModuleForgetAb.{u, 0} ℤ_[ℓ] U.1) ⋙ smallEtalePullbackAb j ⋙
    (smallEtalePushforwardAb j).rightDerived 1) hcomp
  have hforget := etaleModuleForgetHigherDirectImageRestrictionIso_hom_naturality ℤ_[ℓ] j 1
    ((LAdicSheaf.padicTowerMap φ).app (op n))
  exact paste hclass hcomp' hforget

end ZhangWeilII.Coefficients
