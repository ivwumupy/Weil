module

public import ZhangWeilII.Coefficients.KunnethRational
public import ZhangWeilII.Main.Instances

/-! # Functoriality of tensor products of lisse sheaves -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over
  hasWeakSheafify Sheaf.monoidalCategory isMonoidal_W_etaleModules

variable {B : BigEtaleSite.{u}} {X : B.Scheme} [IsNoetherian X.1] {ℓ : ℕ} [Fact ℓ.Prime]
  {F F' F'' G G' G'' : LAdicSheaf.{u, u + 1} B X ℓ}
  (hF : F.IsLisse) (hF' : F'.IsLisse) (hF'' : F''.IsLisse)
  (hG : G.IsLisse) (hG' : G'.IsLisse) (hG'' : G''.IsLisse)

@[simp] theorem tensorSheafMap_id :
    tensorSheafMap hF hF hG hG (𝟙 _) (𝟙 _) = 𝟙 _ := by
  apply LAdicSheaf.padicTowerMap_injective
  simp [tensorSheafMap, LAdicSheaf.padicTowerMap_homOfPadicTower,
    LAdicSheaf.padicTowerMap_id, towerTensorMap_id]

theorem tensorSheafMap_comp (a : F ⟶ F') (a' : F' ⟶ F'') (b : G ⟶ G') (b' : G' ⟶ G'') :
    tensorSheafMap hF hF'' hG hG'' (a ≫ a') (b ≫ b') =
      tensorSheafMap hF hF' hG hG' a b ≫ tensorSheafMap hF' hF'' hG' hG'' a' b' := by
  apply LAdicSheaf.padicTowerMap_injective
  simp [tensorSheafMap, LAdicSheaf.padicTowerMap_homOfPadicTower,
    LAdicSheaf.padicTowerMap_comp, towerTensorMap_comp]

/-- Isomorphisms of the two sheaves induce an isomorphism of their integral tensor product. -/
def tensorSheafCongr (a : F ≅ F') (b : G ≅ G') :
    tensorSheaf F G hF hG ≅ tensorSheaf F' G' hF' hG' where
  hom := tensorSheafMap hF hF' hG hG' a.hom b.hom
  inv := tensorSheafMap hF' hF hG' hG a.inv b.inv
  hom_inv_id := by rw [← tensorSheafMap_comp]; simp
  inv_hom_id := by rw [← tensorSheafMap_comp]; simp

/-- Endomorphisms on either factor are carried through the tensor comparison. -/
theorem tensorSheafCongr_natural (a : F ≅ F') (b : G ≅ G')
    {φ : F ⟶ F} {φ' : F' ⟶ F'} {ψ : G ⟶ G} {ψ' : G' ⟶ G'}
    (ha : a.hom ≫ φ' = φ ≫ a.hom) (hb : b.hom ≫ ψ' = ψ ≫ b.hom) :
    (tensorSheafCongr hF hF' hG hG' a b).hom ≫ tensorSheafMap hF' hF' hG' hG' φ' ψ' =
      tensorSheafMap hF hF hG hG φ ψ ≫ (tensorSheafCongr hF hF' hG hG' a b).hom := by
  change tensorSheafMap _ _ _ _ _ _ ≫ _ = _ ≫ tensorSheafMap _ _ _ _ _ _
  rw [← tensorSheafMap_comp, ← tensorSheafMap_comp, ha, hb]

end ZhangWeilII.Coefficients
