module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PoincareDualityInduction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.StratumPurityDuality
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CurveLisseLevelDuality
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.PrimaryVanishing
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.RestrictToDenseOpen
public import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.LowerShriekCompactification
public import StacksFrontier.Topology.Noetherian.LocallyConnected

/-!
# Vanishing below the dimension: reduction to the irreducible case

The paper uses that the exact sequence (†) begins at `Hⁿ_c` "thanks to Artin's vanishing theorem
and Poincaré duality": for a lisse sheaf `F` on a smooth affine `X` of dimension `d` over an
algebraically closed field, `H^i_c(X; F) = 0` for `i < d`. With `j : S → S̄` a compactification
and `Λ = ℤ/ℓ`, the group `H^i_c(S; F)` is `Ext^i_{S̄}(Λ, j_! F)`.

Poincaré duality gives this vanishing when `S` is irreducible and `dim S̄ ≤ d`. That statement is
`ZhangWeilII.IrreducibleExtVanishing`; it is a hypothesis of the results of this file, which
remove both restrictions.

* *One connected component.* Let `W` be an open and closed connected subscheme of `S`. It is
  affine, and irreducible since it is smooth and connected, and its closure `W̄` in `S̄` (the
  scheme-theoretic image) is a compactification of `W` of dimension `≤ d`. With `ι : W̄ → S̄` the
  closed immersion and `t : W → W̄`, one has `(W → S̄)_! G ≅ ι_* t_! G`, and
  `Ext^i_{S̄}(Λ, ι_* M)` embeds into `Ext^i_{W̄}(Λ, M)` since `ι⁻¹ ⊣ ι_*` are exact and
  `ι⁻¹ Λ = Λ`.
* *All of `S`.* The scheme `S` is Noetherian, so it has finitely many connected components, all
  open and closed. By induction over a finite set of components, the relative Mayer--Vietoris
  sequence shows that `j_! F` is built from the `j_! j_{W!} F|_W`, where `W` runs over the
  connected components.

## Main definitions

* `ZhangWeilII.IrreducibleExtVanishing`: the vanishing `Ext^i_{S̄}(Λ, j_! F) = 0` for `i < d`, for
  `S` smooth affine irreducible of relative dimension `d` over an algebraically closed field,
  `dim S̄ ≤ d` and `F` locally constant of finite type.

## Main results

* `ZhangWeilII.subsingleton_ext_extensionByZero_comp_of_connected`,
  `ZhangWeilII.subsingleton_ext_extensionByZero_extensionByZero_of_connected`: the vanishing for
  the extension by zero from an open and closed connected subscheme, for any compactification.
* `ZhangWeilII.subsingleton_ext_extensionByZero_of_lt`: the vanishing for `S` smooth affine of
  relative dimension `d`, any compactification and `F` locally constant of finite type.

Both are proved from `ZhangWeilII.IrreducibleExtVanishing`, taken as a hypothesis.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor

universe u

namespace ZhangWeilII

attribute [local instance] moduleCat_hasLimitsOfSize

attribute [-instance] AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives

/-- **The vanishing below the dimension in the irreducible case**, as a statement: for `K`
algebraically closed, `ℓ` a prime invertible in `K`, `S` smooth affine irreducible of relative
dimension `d` over `K`, a compactification `j : S → S̄` with `dim S̄ ≤ d` and a locally constant
sheaf of finite type `F` of `ℤ/ℓ`-modules on `S`,
`H^i_c(S, F) = Ext^i_{S̄}(Λ, j_! F) = 0` for `i < d`. -/
def IrreducibleExtVanishing : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime] (_ : IsUnit (ℓ : K))
    {S : Scheme.{u}} (q : S ⟶ Spec (.of K)) (d : ℕ) [SmoothOfRelativeDimension d q] [IsAffine S]
    [IrreducibleSpace S] (jS : CompactificationOf (Over.mk q))
    (_ : topologicalKrullDim jS.space ≤ d) (F : EtaleModules.{u, 0} (ZMod ℓ) S)
    (_ : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) S.smallEtaleTopology F)
    (i : ℕ) (_ : i < d),
    Subsingleton (Ext (unitSheaf (X := jS.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj F) i)

/-- An open subscheme of an affine scheme which is also closed is affine. -/
theorem isAffine_opens_of_isClosed {S : Scheme.{u}} [IsAffine S] (W : S.Opens)
    (hW : IsClosed (W : Set S)) : IsAffine W := by
  have : IsClosedImmersion W.ι :=
    .of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact hW)
  exact isAffine_of_isAffineHom W.ι

/-- `H^i(X̄, ι_* M) = 0` as soon as `H^i(T̄, M) = 0`, for a closed immersion `ι : T̄ → X̄`: the
functors `ι⁻¹ ⊣ ι_*` are exact and `ι⁻¹ Λ = Λ`. -/
theorem subsingleton_ext_unitSheaf_directImage_of_isClosedImmersion {ℓ : ℕ} [Fact ℓ.Prime]
    {X Tb : Scheme.{u}} (ι : Tb ⟶ X) [IsClosedImmersion ι]
    (M : EtaleModules.{u, 0} (ZMod ℓ) Tb) (i : ℕ)
    (h : Subsingleton (Ext (unitSheaf (X := Tb) ℓ) M i)) :
    Subsingleton (Ext (unitSheaf (X := X) ℓ)
      ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) ι).obj M) i) := by
  let adj := etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) ι
  have := etaleModuleInverseImage_preservesFiniteLimits.{u, 0} (ZMod ℓ) ι
  have := etaleModuleInverseImage_preservesFiniteColimits.{u, 0} (ZMod ℓ) ι
  have : PreservesFiniteColimits (etaleModuleDirectImage.{u, 0} (ZMod ℓ) ι) :=
    etaleModuleDirectImage_preservesFiniteColimits_of_isIntegralHom (ZMod ℓ) ι
  refine Function.Injective.subsingleton
    (f := fun x => (Ext.mk₀ (unitSheafInverseImageIsoOfClosed ι).inv).comp
      (Stacks.ExtAdjunction.extMap adj (unitSheaf (X := X) ℓ) M i x) (zero_add i)) ?_
  exact (Stacks.ExtAdjunction.precomp_mk₀_bijective_of_isIso _ _).1.comp
    (Stacks.ExtAdjunction.extMap_bijective adj _ _ i).1

/-- **The vanishing below the dimension for one connected component**: let `S` be smooth affine
of relative dimension `d` over an algebraically closed field, `j : S → S̄` any compactification,
`W` an open and closed connected subscheme of `S` and `G` a locally constant sheaf of finite type
on `W`. Then `Ext^i_{S̄}(Λ, (W → S̄)_! G) = 0` for `i < d`.

The closure `W̄` of `W` in `S̄` is a compactification of the irreducible `W` of dimension `≤ d`,
where `ZhangWeilII.IrreducibleExtVanishing` applies, and `(W → S̄)_! G` is the direct image of
`(W → W̄)_! G` along the closed immersion `W̄ → S̄`. -/
theorem subsingleton_ext_extensionByZero_comp_of_connected
    (hirr : IrreducibleExtVanishing.{u})
    {K : Type u} [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
    {S : Scheme.{u}} (q : S ⟶ Spec (.of K)) (d : ℕ) [SmoothOfRelativeDimension d q] [IsAffine S]
    (jS : CompactificationOf (Over.mk q)) (W : S.Opens) [ConnectedSpace W]
    (hW : IsClosed (W : Set S)) (G : EtaleModules.{u, 0} (ZMod ℓ) W)
    (hG : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ)
      W.toScheme.smallEtaleTopology G)
    (i : ℕ) (hi : i < d) :
    Subsingleton (Ext (unitSheaf (X := jS.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) (W.ι ≫ jS.immersion)).obj G) i) := by
  have : IsAffine W := isAffine_opens_of_isClosed W hW
  have hsm : SmoothOfRelativeDimension d (W.ι ≫ q) := by
    have : SmoothOfRelativeDimension (0 + d) (W.ι ≫ q) := inferInstance
    rwa [zero_add] at this
  have : SmoothOfRelativeDimension d (𝟙 (W : Scheme.{u}) ≫ W.ι ≫ q) := by
    rwa [Category.id_comp]
  have : Smooth (W.ι ≫ q) := SmoothOfRelativeDimension.smooth d _
  have : IrreducibleSpace W :=
    irreducibleSpace_of_smooth_of_connectedSpace_of_compactSpace (W.ι ≫ q)
  have : QuasiCompact (W.ι ≫ q) := quasiCompact_of_compactSpace _
  let J₀ := jS.restrictOpen W.ι
  let Jc := J₀.restrictClosed (𝟙 (W : Scheme.{u}))
  have hdim : topologicalKrullDim Jc.space ≤ d :=
    topologicalKrullDim_restrictClosed_space_le q jS W.ι (𝟙 _) d
  have h₁ := hirr hℓ (𝟙 (W : Scheme.{u}) ≫ W.ι ≫ q) d Jc hdim G hG i hi
  let t : (W : Scheme.{u}) ⟶ Jc.space := Jc.immersion
  let ιb : Jc.space ⟶ jS.space := J₀.closedSpaceι (𝟙 (W : Scheme.{u}))
  have hιb : IsClosedImmersion ιb := isClosedImmersion_restrictOpen_closedSpaceι q jS W.ι (𝟙 _)
  have sq : IsPullback (𝟙 (W : Scheme.{u})) t (W.ι ≫ jS.immersion) ιb :=
    J₀.isPullback_restrictClosed (𝟙 (W : Scheme.{u}))
  have h₂ := subsingleton_ext_unitSheaf_directImage_of_isClosedImmersion ιb
    ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) t).obj G) i h₁
  let e := etaleModuleExtensionByZeroDirectImageIso.{u, 0} (ZMod ℓ) (𝟙 (W : Scheme.{u})) t
    (W.ι ≫ jS.immersion) ιb sq
  let e' : (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) (W.ι ≫ jS.immersion)).obj G ≅
      (etaleModuleDirectImage.{u, 0} (ZMod ℓ) ιb).obj
        ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) t).obj G) :=
    ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) (W.ι ≫ jS.immersion)).mapIso
      ((etaleModuleDirectImageIdIso.{u, 0} (ZMod ℓ) (W : Scheme.{u})).app G)).symm ≪≫ e.app G
  exact LevelChange.subsingleton_ext_of_iso (Iso.refl _) e' i

section Helpers

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] [HasExt D]

/-- `Ext^q(X, G(A ⊞ B)) = 0` when `Ext^q(X, G(A)) = 0` and `Ext^q(X, G(B)) = 0`, for an additive
functor `G`. -/
theorem subsingleton_ext_map_biprod (G : C ⥤ D) [G.Additive] (X : D) (A B : C) {q : ℕ}
    (hA : Subsingleton (Ext X (G.obj A) q)) (hB : Subsingleton (Ext X (G.obj B) q)) :
    Subsingleton (Ext X (G.obj (A ⊞ B)) q) := by
  let S := ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) biprod.snd biprod.inl_snd
  have hS : S.Splitting :=
    { r := biprod.fst
      s := biprod.inr
      f_r := biprod.inl_fst
      s_g := biprod.inr_snd
      id := biprod.total }
  have : Subsingleton (Ext X (S.map G).X₁ q) := hA
  have : Subsingleton (Ext X (S.map G).X₃ q) := hB
  exact subsingleton_ext_X₂_of_shortExact (hS.map G).shortExact X q

/-- `Ext^q(X, G(S.X₃)) = 0` for a short exact sequence `S` with `S.X₁ = 0` once
`Ext^q(X, G(S.X₂)) = 0`: the map `S.X₂ ⟶ S.X₃` is then an isomorphism. -/
theorem subsingleton_ext_map_X₃_of_shortExact_of_isZero (G : C ⥤ D) {S : ShortComplex C}
    (hS : S.ShortExact) (h₁ : IsZero S.X₁) (X : D) {q : ℕ}
    (h₂ : Subsingleton (Ext X (G.obj S.X₂) q)) : Subsingleton (Ext X (G.obj S.X₃) q) := by
  have := hS.exact.mono_g (h₁.eq_of_src _ _)
  have := hS.epi_g
  have : IsIso S.g := isIso_of_mono_of_epi _
  exact LevelChange.subsingleton_ext_of_iso (Iso.refl X) (G.mapIso (asIso S.g)).symm q

end Helpers

/-- **The vanishing below the dimension for one connected component**, in the form
`Ext^i_{S̄}(Λ, j_! j_{W!} G) = 0` for `i < d`: this is
`ZhangWeilII.subsingleton_ext_extensionByZero_comp_of_connected`, as extension by zero
composes. -/
theorem subsingleton_ext_extensionByZero_extensionByZero_of_connected
    (hirr : IrreducibleExtVanishing.{u})
    {K : Type u} [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
    {S : Scheme.{u}} (q : S ⟶ Spec (.of K)) (d : ℕ) [SmoothOfRelativeDimension d q] [IsAffine S]
    (jS : CompactificationOf (Over.mk q)) (W : S.Opens) [ConnectedSpace W]
    (hW : IsClosed (W : Set S)) (G : EtaleModules.{u, 0} (ZMod ℓ) W)
    (hG : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ)
      W.toScheme.smallEtaleTopology G)
    (i : ℕ) (hi : i < d) :
    Subsingleton (Ext (unitSheaf (X := jS.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj
        ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) W.ι).obj G)) i) := by
  have h := subsingleton_ext_extensionByZero_comp_of_connected hirr hℓ q d jS W hW G hG i hi
  exact LevelChange.subsingleton_ext_of_iso (Iso.refl _)
    ((etaleModuleExtensionByZeroCompIso.{u, 0} (ZMod ℓ) W.ι jS.immersion).app G).symm i

/-- **The vanishing below the dimension for the part of a sheaf on one connected component**:
for `F` locally constant of finite type on `S` and `W` an open and closed connected subscheme of
`S`, `Ext^i_{S̄}(Λ, j_! j_{W!} F|_W) = 0` for `i < d`. -/
theorem subsingleton_ext_extensionByZero_extensionByZeroOfRestriction_of_connected
    (hirr : IrreducibleExtVanishing.{u})
    {K : Type u} [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
    {S : Scheme.{u}} (q : S ⟶ Spec (.of K)) (d : ℕ) [SmoothOfRelativeDimension d q] [IsAffine S]
    (jS : CompactificationOf (Over.mk q)) (W : S.Opens) [ConnectedSpace W]
    (hW : IsClosed (W : Set S)) (F : EtaleModules.{u, 0} (ZMod ℓ) S)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) S.smallEtaleTopology F)
    (i : ℕ) (hi : i < d) :
    Subsingleton (Ext (unitSheaf (X := jS.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj
        ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) W.ι).obj F)) i) := by
  have hFW : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ)
      W.toScheme.smallEtaleTopology ((etaleModuleRestriction.{u, 0} (ZMod ℓ) W.ι).obj F) :=
    Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_congr _ (ZMod ℓ)
      ((etaleModuleInverseImageRestrictionIso.{u, 0} (ZMod ℓ) W.ι).app F)
      (isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom W.ι (ZMod ℓ) F hF)
  exact subsingleton_ext_extensionByZero_extensionByZero_of_connected hirr hℓ q d jS W hW _ hFW
    i hi

/-- In a space with finitely many connected components, every union of components is open. -/
theorem isOpen_preimage_connectedComponentsMk_of_finite {α : Type*} [TopologicalSpace α]
    [Finite (_root_.ConnectedComponents α)] (T : Set (_root_.ConnectedComponents α)) :
    IsOpen (ConnectedComponents.mk ⁻¹' T) := by
  rw [← Set.biUnion_of_singleton T, Set.preimage_iUnion₂]
  refine isOpen_biUnion fun c _ ↦ ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponents_preimage_singleton]
  exact Stacks.AlgebraicGeometry.ProperGeomConnected.isOpen_connectedComponent_of_finite x

/-- **The vanishing below the dimension** ("Artin's vanishing theorem and Poincaré duality"), from
the irreducible case: for `K` algebraically closed, `ℓ` a prime invertible in `K`, `S` smooth
affine of relative dimension `d` over `K`, *any* compactification `j : S → S̄` and a locally
constant sheaf of finite type `F` of `ℤ/ℓ`-modules on `S`,
`H^i_c(S, F) = Ext^i_{S̄}(Λ, j_! F) = 0` for `i < d`.

The connected components `W` of the Noetherian `S` are open and closed, and `j_! F` is built from
the `j_! j_{W!} F|_W` (the relative Mayer--Vietoris sequence
`Stacks.EtaleCohomology.Purity.shortExact_relativeCover`, by induction over a finite set of
components), to which
`ZhangWeilII.subsingleton_ext_extensionByZero_extensionByZeroOfRestriction_of_connected`
applies. -/
theorem subsingleton_ext_extensionByZero_of_lt (hirr : IrreducibleExtVanishing.{u})
    {K : Type u} [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
    {S : Scheme.{u}} (q : S ⟶ Spec (.of K)) (d : ℕ) [SmoothOfRelativeDimension d q] [IsAffine S]
    (jS : CompactificationOf (Over.mk q)) (F : EtaleModules.{u, 0} (ZMod ℓ) S)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) S.smallEtaleTopology F)
    (i : ℕ) (hi : i < d) :
    Subsingleton (Ext (unitSheaf (X := jS.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj F) i) := by
  have : Smooth q := SmoothOfRelativeDimension.smooth d q
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian q
  have : IsNoetherian S := ⟨⟩
  have : TopologicalSpace.NoetherianSpace S := IsNoetherian.noetherianSpace
  have : Finite (_root_.ConnectedComponents S) :=
    TopologicalSpace.NoetherianSpace.finite_connectedComponents S
  have : DecidableEq (_root_.ConnectedComponents S) := Classical.decEq _
  have := Fintype.ofFinite (_root_.ConnectedComponents S)
  let jSS := etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion
  let WS : Set (_root_.ConnectedComponents S) → S.Opens :=
    fun T ↦ ⟨_, isOpen_preimage_connectedComponentsMk_of_finite T⟩
  have hmem : ∀ (T : Set (_root_.ConnectedComponents S)) (x : S),
      x ∈ WS T ↔ ConnectedComponents.mk x ∈ T := fun _ _ ↦ Iff.rfl
  have hone : ∀ c : _root_.ConnectedComponents S, Subsingleton (Ext
      (unitSheaf (X := jS.space) ℓ) (jSS.obj
        ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) (WS {c}).ι).obj F)) i) := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have hWc : ((WS {ConnectedComponents.mk x} : S.Opens) : Set S) = connectedComponent x :=
      connectedComponents_preimage_singleton
    have : ConnectedSpace (WS {ConnectedComponents.mk x}) := by
      have h := isConnected_connectedComponent (x := x)
      rw [← hWc] at h
      exact isConnected_iff_connectedSpace.1 h
    have hcl : IsClosed ((WS {ConnectedComponents.mk x} : S.Opens) : Set S) := by
      rw [hWc]
      exact isClosed_connectedComponent
    exact subsingleton_ext_extensionByZero_extensionByZeroOfRestriction_of_connected hirr hℓ q d
      jS _ hcl F hF i hi
  have hfin : ∀ T : Finset (_root_.ConnectedComponents S), Subsingleton (Ext
      (unitSheaf (X := jS.space) ℓ) (jSS.obj
        ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) (WS ↑T).ι).obj F)) i) := by
    intro T
    induction T using Finset.cons_induction with
    | empty =>
      exact subsingleton_ext_of_isZero_right _ (jSS.map_isZero
        (isZero_etaleModuleExtensionByZeroOfRestriction_of_forall_notMem (ZMod ℓ)
          (WS ↑(∅ : Finset (_root_.ConnectedComponents S)))
          (fun x hx ↦ by simpa using (hmem _ x).1 hx) F)) i
    | cons c T hc ih =>
      have hsup : WS ↑(Finset.cons c T hc) = WS {c} ⊔ WS ↑T := by
        ext x
        rw [TopologicalSpace.Opens.coe_sup, Set.mem_union]
        change ConnectedComponents.mk x ∈ (↑(Finset.cons c T hc) : Set _) ↔
          ConnectedComponents.mk x ∈ ({c} : Set _) ∨ ConnectedComponents.mk x ∈ (↑T : Set _)
        simp only [Finset.coe_cons, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
      have hinf : ∀ x : S, x ∉ WS {c} ⊓ WS ↑T := by
        intro x hx
        rw [TopologicalSpace.Opens.mem_inf, hmem, hmem] at hx
        rw [Set.mem_singleton_iff.1 hx.1] at hx
        exact hc hx.2
      rw [hsup]
      exact subsingleton_ext_map_X₃_of_shortExact_of_isZero jSS
        (Purity.shortExact_relativeCover (ZMod ℓ) (WS {c}) (WS ↑T) F)
        (isZero_etaleModuleExtensionByZeroOfRestriction_of_forall_notMem (ZMod ℓ) _ hinf F) _
        (subsingleton_ext_map_biprod jSS _ _ _ (hone c) ih)
  have := isIso_etaleModuleExtensionByZeroAdj_counit_of_forall_mem (ZMod ℓ)
    (WS ↑(Finset.univ : Finset (_root_.ConnectedComponents S)))
    (fun x ↦ (hmem _ x).2 (Finset.mem_coe.2 (Finset.mem_univ _))) F
  have := hfin Finset.univ
  exact LevelChange.subsingleton_ext_of_iso (Iso.refl _) (jSS.mapIso
    (asIso ((etaleModuleExtensionByZeroAdj.{u, 0} (ZMod ℓ)
      (WS ↑(Finset.univ : Finset (_root_.ConnectedComponents S))).ι).counit.app F))).symm i

end ZhangWeilII

end
