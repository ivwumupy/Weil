module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.DirectImageExcision
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.TensorBaseChangeOverFieldFiniteType

/-!
# Vanishing of higher direct images in a product situation

This file belongs to the proof of Deligne's weak Lefschetz theorem (Theorem 2.4 of the paper) in
the situation of Construction 2.5. On the charts at infinity of the universal family of
hyperplane sections, the family is a product `T × 𝔸¹` and the sheaf under consideration is pulled
back from `T`; the commutation of the extension by zero at infinity with the derived direct image
then needs the following vanishing statement.

Let `Ω` be a field, `N ≥ 1` an integer invertible in `Ω`, and `T`, `L`, `G` schemes of finite
type over `Ω` with a morphism `g : G ⟶ L`. Put `TL = T ×_Ω L` and `TG = TL ×_L G`, with
projections `p : TL ⟶ T` and `h : TG ⟶ TL`. For a sheaf `E` of `ℤ/N`-modules on `T` and a
commutative square `k ≫ p = pZ ≫ ι` with `ι : Z ⟶ T` and `k : ZL ⟶ TL`,

`ι⁻¹E = 0 ⟹ k⁻¹R^q h_*((h ≫ p)⁻¹E) = 0` for all `q`.

Indeed [Stacks, Tag 0F1N] at the structure sheaf of `G` gives
`Rh_*(h⁻¹p⁻¹E) ≅ p⁻¹E ⊗^L (f')⁻¹Rg_*(ℤ/N)` on `TL`, and the inverse image along `k` of the
right-hand side is `pZ⁻¹ι⁻¹E ⊗^L k⁻¹(f')⁻¹Rg_*(ℤ/N) = 0`.

## Main results

* `ZhangWeilII.isZero_pullback_pushforward_pullback_of_isPullback`: the vanishing in the derived
  categories `D(-_étale, ℤ/N)` of sheaves of modules over the constant sheaf of rings, where
  Tag 0F1N lives (`Stacks.EtaleCohomology.EtaleCoefficients.DerivedModules`).
* `ZhangWeilII.isZero_pullbackAb_rightDerived_pushforwardAb_of_isPullback`: the vanishing for
  the abelian sheaf underlying a sheaf of modules over the constant sheaf of rings `ℤ/N`.
* `ZhangWeilII.isZero_inverseImage_rightDerived_directImage_of_isPullback`: the vanishing for
  sheaves of `ℤ/N`-modules (`Stacks.EtaleCohomology.EtaleModules`).

## Implementation notes

Three models of sheaves of `ℤ/N`-modules on the small étale site are involved: modules over the
constant sheaf of rings on a small model of the site (the model of Tag 0F1N), abelian sheaves
annihilated by `N`, and sheaves with values in `ModuleCat (ZMod N)` (the model of the rest of the
project). The statement is transported through abelian sheaves: forgetting the module structure
commutes with inverse images and with (derived) direct images in both module models, it is
conservative, and every abelian sheaf annihilated by `N` underlies a module over the constant
sheaf of rings (`Stacks.EtaleCohomology.EtaleCoefficients.mem_essImage_etaleToSheaf_iff`).

## References

* [Stacks Project, Tag 0F1N](https://stacks.math.columbia.edu/tag/0F1N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
  Stacks.EtaleCohomology Stacks.EtaleCohomology.EtaleCoefficients

attribute [local instance] HasDerivedCategory.standard

universe u

namespace ZhangWeilII

/-! ### The vanishing in `D(-_étale, ℤ/N)` -/

/-- **Product vanishing in `D(-_étale, ℤ/N)`**, from [Stacks, Tag 0F1N] at the structure sheaf:
for `X' = X ×_K S'`, `Y = X' ×_{S'} T` (all of finite type over the field `K`, `N` invertible in
`K`) and a commutative square `k ≫ p = pZ ≫ ι`, if `ι⁻¹E = 0` then
`k⁻¹Rh_*((h ≫ p)⁻¹E) = 0`. Indeed `Rh_*(h⁻¹p⁻¹E) ≅ p⁻¹E ⊗^L (f')⁻¹Rg_*Λ` and
`k⁻¹p⁻¹E ≅ pZ⁻¹ι⁻¹E = 0`. -/
theorem isZero_pullback_pushforward_pullback_of_isPullback (K : Type u) [Field K] (N : ℕ)
    [NeZero N] (hN : IsUnit (N : K)) {X X' Y S' T Z ZL : Scheme.{u}} (πX : X ⟶ Spec (.of K))
    (πS : S' ⟶ Spec (.of K)) (g : T ⟶ S') [LocallyOfFiniteType πX] [QuasiCompact πX]
    [LocallyOfFiniteType πS] [QuasiCompact πS] [LocallyOfFiniteType (g ≫ πS)]
    [QuasiCompact (g ≫ πS)] (p : X' ⟶ X) (f' : X' ⟶ S') (hX' : IsPullback p f' πX πS)
    (h : Y ⟶ X') (e : Y ⟶ T) (hY : IsPullback h e f' g) (ι : Z ⟶ X) (k : ZL ⟶ X')
    (pZ : ZL ⟶ Z) (hk : k ≫ p = pZ ≫ ι) (E : DerivedModules (ULift.{u + 1} (ZMod N)) X)
    (hE : IsZero ((pullback (ULift.{u + 1} (ZMod N)) ι).obj E)) :
    IsZero ((pullback (ULift.{u + 1} (ZMod N)) k).obj
      ((pushforward (ULift.{u + 1} (ZMod N)) h).obj
        ((pullback (ULift.{u + 1} (ZMod N)) (h ≫ p)).obj E))) := by
  set Λ := ULift.{u + 1} (ZMod N)
  set A := (pullback Λ p).obj E
  have hiso := isIso_tensorBaseChangeMap_of_finiteType K N hN πX πS p f' h e g hX' hY E
    (unit Λ T)
  -- `k⁻¹A = 0`
  have hA : IsZero ((pullback Λ k).obj A) :=
    ((pullback Λ pZ).map_isZero hE).of_iso
      ((pullbackCompIso Λ k p).app E ≪≫ (pullbackCongr Λ hk).app E ≪≫
        ((pullbackCompIso Λ pZ ι).app E).symm)
  -- `h⁻¹A ⊗ e⁻¹Λ ≅ h⁻¹A`
  have ρ : ((tensor Λ Y).obj ((pullback Λ h).obj A)).obj ((pullback Λ e).obj (unit Λ T)) ≅
      (pullback Λ h).obj A :=
    ((tensor Λ Y).obj ((pullback Λ h).obj A)).mapIso (pullbackUnitIso Λ e) ≪≫
      (Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.rightUnitorNatIso
        ⟨(ringedTopos Λ Y).C, (ringedTopos Λ Y).J, (ringedTopos Λ Y).O⟩
        (Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
          (ringedTopos Λ Y).O)).app ((pullback Λ h).obj A)
  set B := (pullback Λ f').obj ((pushforward Λ g).obj (unit Λ T))
  -- `Rh_*h⁻¹A ≅ A ⊗ B`, by Tag 0F1N
  have i₁ : (pushforward Λ h).obj ((pullback Λ h).obj A) ≅ ((tensor Λ X').obj A).obj B :=
    (pushforward Λ h).mapIso ρ.symm ≪≫
      (asIso (tensorBaseChangeMap Λ f' g h e hY.w A (unit Λ T))).symm
  have i₂ : (pullback Λ k).obj (((tensor Λ X').obj A).obj B) ≅
      ((tensor Λ ZL).obj ((pullback Λ k).obj A)).obj ((pullback Λ k).obj B) :=
    (pullbackTensorIso Λ k).app (A, B)
  have i₃ : ((tensor Λ ZL).obj ((pullback Λ k).obj A)).obj ((pullback Λ k).obj B) ≅
      ((tensor Λ ZL).obj ((pullback Λ k).obj B)).obj ((pullback Λ k).obj A) :=
    (Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.tensorFlipSlotIso
      ⟨(ringedTopos Λ ZL).C, (ringedTopos Λ ZL).J, (ringedTopos Λ ZL).O⟩
      (Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct (ringedTopos Λ ZL).O)
      ((pullback Λ k).obj A)).app ((pullback Λ k).obj B)
  have hz : IsZero (((tensor Λ ZL).obj ((pullback Λ k).obj B)).obj ((pullback Λ k).obj A)) :=
    ((tensor Λ ZL).obj ((pullback Λ k).obj B)).map_isZero hA
  exact hz.of_iso ((pullback Λ k).mapIso ((pushforward Λ h).mapIso
    ((pullbackCompIso Λ h p).app E).symm ≪≫ i₁) ≪≫ i₂ ≪≫ i₃)

/-! ### From `D(-_étale, ℤ/N)` to abelian sheaves -/

/-- The underlying complex of abelian sheaves detects zero objects of `D(X_étale, Λ)`. -/
theorem isZero_of_isZero_forgetDerived_obj (Λ : Type (u + 1)) [CommRing Λ] (X : Scheme.{u})
    {K : DerivedModules Λ X} (hK : IsZero ((forgetDerived Λ X).obj K)) : IsZero K := by
  have h₁ : IsIso ((forgetDerived Λ X).map (0 : K ⟶ K)) :=
    ⟨⟨0, hK.eq_of_src _ _, hK.eq_of_src _ _⟩⟩
  have h₂ : IsIso (0 : K ⟶ K) := (isIso_iff_isIso_forgetDerived_map Λ X _).2 h₁
  rw [IsZero.iff_id_eq_zero]
  exact (IsIso.hom_inv_id (0 : K ⟶ K)).symm.trans zero_comp

/-- The underlying complex of abelian sheaves detects zero objects of `D⁺(X_étale, Λ)`. -/
theorem isZero_ι_obj_of_isZero_forgetDerivedPlus_obj (Λ : Type (u + 1)) [CommRing Λ]
    (X : Scheme.{u}) {K : DerivedCategory.Plus (SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (ringedTopos Λ X).O))}
    (hK : IsZero ((forgetDerivedPlus Λ X).obj K)) : IsZero (DerivedCategory.Plus.ι.obj K) :=
  isZero_of_isZero_forgetDerived_obj Λ X (DerivedCategory.Plus.ι.map_isZero hK)

/-- If the underlying complex of abelian sheaves of `K ∈ D⁺(Y_étale, ℤ/N)` is an abelian sheaf
`A` placed in degree zero, then that of `f⁻¹K` is `f⁻¹A` placed in degree zero. -/
def forgetDerivedPlusPullbackPlusObjSingleIso (N : ℕ) {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : DerivedCategory.Plus (SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (ringedTopos (ULift.{u + 1} (ZMod N)) Y).O)))
    (A : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})
    (i : (forgetDerivedPlus (ULift.{u + 1} (ZMod N)) Y).obj K ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj A) :
    (forgetDerivedPlus (ULift.{u + 1} (ZMod N)) X).obj (pullbackPlusObj N f K) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj ((smallEtalePullbackAb f).obj A) :=
  forgetDerivedPlusPullbackPlusObjIso N f K ≪≫
    (smallEtalePullbackAb f).rightDerivedFunctorPlus.mapIso i ≪≫
    ((Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso (smallEtalePullbackAb f)
      0).app A).symm

/-- If the underlying complex of abelian sheaves of `K ∈ D⁺(X_étale, Λ)` is an abelian sheaf `A`
placed in degree zero, then the `q`-th cohomology sheaf of the underlying complex of `Rf_*K` is
`R^q f_*A`. -/
def homologyForgetDerivedPushforwardIso (Λ : Type (u + 1)) [CommRing Λ] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (K : DerivedCategory.Plus (SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (ringedTopos Λ X).O)))
    (A : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (i : (forgetDerivedPlus Λ X).obj K ≅ (DerivedCategory.Plus.singleFunctor _ 0).obj A)
    (q : ℕ) :
    (DerivedCategory.homologyFunctor _ (q : ℤ)).obj
        ((forgetDerived Λ Y).obj ((pushforward Λ f).obj (DerivedCategory.Plus.ι.obj K))) ≅
      ((smallEtalePushforwardAb f).rightDerived q).obj A :=
  (DerivedCategory.homologyFunctor _ (q : ℤ)).mapIso ((pushforwardForgetPlusIso Λ f).app K) ≪≫
    (DerivedCategory.Plus.homologyFunctor _ (q : ℤ)).mapIso
      ((smallEtalePushforwardAb f).rightDerivedFunctorPlus.mapIso i) ≪≫
    ((Stacks.DerivedIndexing.rightDerivedIso (smallEtalePushforwardAb f) q).app A).symm

/-- The `i`-th cohomology sheaf of the underlying complex of abelian sheaves of `f⁻¹W`, for
`W ∈ D(Y_étale, ℤ/N)`, is `f⁻¹` of that of `W`. -/
def homologyForgetDerivedPullbackIso (N : ℕ) {X Y : Scheme.{u}} (f : X ⟶ Y)
    (W : DerivedModules (ULift.{u + 1} (ZMod N)) Y) (i : ℤ) :
    (DerivedCategory.homologyFunctor _ i).obj
        ((forgetDerived (ULift.{u + 1} (ZMod N)) X).obj
          ((pullback (ULift.{u + 1} (ZMod N)) f).obj W)) ≅
      (smallEtalePullbackAb f).obj ((DerivedCategory.homologyFunctor _ i).obj
        ((forgetDerived (ULift.{u + 1} (ZMod N)) Y).obj W)) :=
  (DerivedCategory.homologyFunctor _ i).mapIso ((pullbackForgetIso N f).app W) ≪≫
    (StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso
      (smallEtalePullbackAb f) i).app _

/-- **Product vanishing for the abelian sheaves underlying sheaves of `ℤ/N̲`-modules**: in the
situation of `isZero_pullback_pushforward_pullback_of_isPullback`, for a sheaf of `ℤ/N̲`-modules
`M` on `X` with underlying abelian sheaf `F`, if `ι⁻¹F = 0` then `k⁻¹R^q h_*((h ≫ p)⁻¹F) = 0`.
The vanishing in `D(-_étale, ℤ/N)` at `M` placed in degree zero is read on cohomology sheaves
of underlying complexes of abelian sheaves. -/
theorem isZero_pullbackAb_rightDerived_pushforwardAb_of_isPullback (K : Type u) [Field K]
    (N : ℕ) [NeZero N] (hN : IsUnit (N : K)) {X X' Y S' T Z ZL : Scheme.{u}}
    (πX : X ⟶ Spec (.of K)) (πS : S' ⟶ Spec (.of K)) (g : T ⟶ S') [LocallyOfFiniteType πX]
    [QuasiCompact πX] [LocallyOfFiniteType πS] [QuasiCompact πS] [LocallyOfFiniteType (g ≫ πS)]
    [QuasiCompact (g ≫ πS)] (p : X' ⟶ X) (f' : X' ⟶ S') (hX' : IsPullback p f' πX πS)
    (h : Y ⟶ X') (e : Y ⟶ T) (hY : IsPullback h e f' g) (ι : Z ⟶ X) (k : ZL ⟶ X')
    (pZ : ZL ⟶ Z) (hk : k ≫ p = pZ ≫ ι)
    (M : SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf
      (ringedTopos (ULift.{u + 1} (ZMod N)) X).O))
    (hM : IsZero ((smallEtalePullbackAb ι).obj
      ((etaleToSheaf (ULift.{u + 1} (ZMod N)) X).obj M))) (q : ℕ) :
    IsZero ((smallEtalePullbackAb k).obj (((smallEtalePushforwardAb h).rightDerived q).obj
      ((smallEtalePullbackAb (h ≫ p)).obj
        ((etaleToSheaf (ULift.{u + 1} (ZMod N)) X).obj M)))) := by
  set Λ := ULift.{u + 1} (ZMod N)
  let K₀ := singlePlus N X M
  have hE : IsZero ((pullback Λ ι).obj (DerivedCategory.Plus.ι.obj K₀)) :=
    isZero_ι_obj_of_isZero_forgetDerivedPlus_obj Λ Z (K := pullbackPlusObj N ι K₀)
      (((DerivedCategory.Plus.singleFunctor _ 0).map_isZero hM).of_iso
        (forgetDerivedPlusPullbackPlusObjSingleIso N ι K₀ _ (forgetDerivedPlusSingleIso N X M)))
  have hz := isZero_pullback_pushforward_pullback_of_isPullback K N hN πX πS g p f' hX' h e hY
    ι k pZ hk _ hE
  have hz' := (DerivedCategory.homologyFunctor _ (q : ℤ)).map_isZero
    ((forgetDerived Λ ZL).map_isZero hz)
  have hz'' := hz'.of_iso (homologyForgetDerivedPullbackIso N k _ (q : ℤ)).symm
  exact hz''.of_iso ((smallEtalePullbackAb k).mapIso
    (homologyForgetDerivedPushforwardIso Λ h (pullbackPlusObj N (h ≫ p) K₀) _
      (forgetDerivedPlusPullbackPlusObjSingleIso N (h ≫ p) K₀ _
        (forgetDerivedPlusSingleIso N X M)) q)).symm

/-! ### From abelian sheaves to sheaves of `ℤ/N`-modules -/

/-- Forgetting the module structure commutes with inverse image, the inverse image of abelian
sheaves being `Stacks.EtaleCohomology.smallEtalePullbackAb`. -/
def inverseImageCompForgetAbIso (Λ : Type) [Ring Λ] {X Y : Scheme.{u}} (f : X ⟶ Y) :
    etaleModuleInverseImage.{u, 0} Λ f ⋙ etaleModuleForgetAb.{u, 0} Λ X ≅
      etaleModuleForgetAb.{u, 0} Λ Y ⋙ smallEtalePullbackAb f :=
  (etaleModuleForgetInverseImageIso.{u, 0} Λ f).symm ≪≫
    Functor.isoWhiskerLeft _ (smallEtalePullbackAbIsoEtaleAbelianInverseImage f).symm

/-- (S3) Product vanishing, from Stacks 0F1N: for `T`, `L`, `G` of finite type over a field `Ω`,
`N` invertible in `Ω`, `TL = T ×_Ω L`, `TG = TL ×_L G`, and a commutative square
`k ≫ p = pZ ≫ ι`, if `ι⁻¹ E = 0` then `k⁻¹ R^q h_* ((h ≫ p)⁻¹ E) = 0` for all `q`. -/
theorem isZero_inverseImage_rightDerived_directImage_of_isPullback (Ω : Type u) [Field Ω] (N : ℕ)
    [NeZero N] (hN : IsUnit (N : Ω)) {T L G TL TG Z ZL : Scheme.{u}} (πT : T ⟶ Spec (.of Ω))
    (πL : L ⟶ Spec (.of Ω)) (g : G ⟶ L) [LocallyOfFiniteType πT] [QuasiCompact πT]
    [LocallyOfFiniteType πL] [QuasiCompact πL] [LocallyOfFiniteType (g ≫ πL)]
    [QuasiCompact (g ≫ πL)] (p : TL ⟶ T) (f' : TL ⟶ L) (hTL : IsPullback p f' πT πL)
    (h : TG ⟶ TL) (e : TG ⟶ G) (hTG : IsPullback h e f' g) (ι : Z ⟶ T) (k : ZL ⟶ TL)
    (pZ : ZL ⟶ Z) (hk : k ≫ p = pZ ≫ ι) (E : EtaleModules.{u, 0} (ZMod N) T)
    (hE : IsZero ((etaleModuleInverseImage.{u, 0} (ZMod N) ι).obj E)) (q : ℕ) :
    IsZero ((etaleModuleInverseImage.{u, 0} (ZMod N) k).obj
      (((etaleModuleDirectImage.{u, 0} (ZMod N) h).rightDerived q).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod N) (h ≫ p)).obj E))) := by
  set F := (etaleModuleForgetAb.{u, 0} (ZMod N) T).obj E
  -- `F` is the underlying abelian sheaf of a sheaf of `ℤ/N̲`-modules `M` on the small model
  have hF : N • 𝟙 F = 0 :=
    (etaleModuleForgetAb_zmod_essImage_iff N T F).1 (Functor.obj_mem_essImage _ E)
  obtain ⟨M, ⟨eM⟩⟩ := (mem_essImage_etaleToSheaf_iff N T F).2 hF
  have hM : IsZero ((smallEtalePullbackAb ι).obj
      ((etaleToSheaf (ULift.{u + 1} (ZMod N)) T).obj M)) :=
    ((etaleModuleForgetAb.{u, 0} (ZMod N) Z).map_isZero hE).of_iso
      ((smallEtalePullbackAb ι).mapIso eM ≪≫
        ((inverseImageCompForgetAbIso (ZMod N) ι).app E).symm)
  have hz := isZero_pullbackAb_rightDerived_pushforwardAb_of_isPullback Ω N hN πT πL g p f' hTL
    h e hTG ι k pZ hk M hM q
  -- the underlying abelian sheaf of the object in question is `k⁻¹R^q h_*((h ≫ p)⁻¹F)`
  refine isZero_of_isZero_etaleModuleForget_obj (ZMod N) ZL (hz.of_iso ?_)
  exact (inverseImageCompForgetAbIso (ZMod N) k).app _ ≪≫
    (smallEtalePullbackAb k).mapIso
      (etaleModuleForgetRightDerivedDirectImageIso (ZMod N) h _ q ≪≫
        ((smallEtalePushforwardAb h).rightDerived q).mapIso
          ((inverseImageCompForgetAbIso (ZMod N) (h ≫ p)).app E ≪≫
            (smallEtalePullbackAb (h ≫ p)).mapIso eM.symm))

end ZhangWeilII
