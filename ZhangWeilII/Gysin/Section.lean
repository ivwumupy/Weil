module

public import ZhangWeilII.Gysin.Sequence
public import ZhangWeilII.Gysin.SectionChart
public import ZhangWeilII.Geometry.Smooth
public import ZhangWeilII.Vanishing.Main

/-!
# The complement and lower cohomological vanishing of a smooth hypersurface

A smooth hypersurface in affine `n`-space is smooth and affine of dimension `n - 1`.
Artin vanishing and Poincaré duality show that its compactly supported cohomology with
lisse coefficients vanishes below this degree. This is the initial vanishing for the
Gysin sequence in Construction 2.5.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace ZhangWeilII

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-! ### The open complement of a closed subscheme -/

section Complement

variable {X Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i]

/-- The open complement of the image of a closed immersion `i : Y ⟶ X`, an open subset of `X`. -/
def closedComplement : X.Opens :=
  ⟨(Set.range i.base)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- The image of the inclusion of the open complement of a closed immersion `i` is the complement
of the image of `i`. -/
theorem range_closedComplement_ι :
    Set.range (closedComplement i).ι.base = (Set.range i.base)ᶜ :=
  (closedComplement i).range_ι

end Complement

/-! ### The hypersurface `Y ⊂ 𝔸ⁿ_{k'}` -/

section Hypersurface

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
  {k : Type u} [Field k] [Fintype k] (k' : Type u) [Field k'] [Fintype k'] [Algebra k k']
  (kbar : Type u) [Field kbar] [Algebra k' kbar] [IsAlgClosure k' kbar]
  (p q' : ℕ) [Fact p.Prime] [CharP k' p] (hcard' : Fintype.card k' = p ^ q') [NeZero (ℓ : k')]
  (hℓ : ℓ ≠ p) {n : ℕ} (P : MvPolynomial (Fin n) k') (hP : IsSmoothHypersurface P)

include hP in
/-- **The exact sequence (†) begins at `Hⁿ_c`**: for a smooth hypersurface `Y = {P = 0}` of
`𝔸ⁿ_{k'}` and a lisse sheaf `F` on `Y`, `H^e_c(Y_k̄; F) = 0` for `e < n - 1`, by Artin's vanishing
theorem and Poincaré duality (`ZhangWeilII.vanishingBelowDimension`): `Y` is smooth and affine of
dimension `n - 1`. -/
theorem subsingleton_Hc_hypersurface_of_lt
    (jY : CompactificationOf (Over.mk
      (B.inclusion.map (hypersurfaceι B k k' n P) ≫ affineSpaceExtMap k k' n)))
    (F : LAdicSheaf.{u, u + 1} B (hypersurface B k' n P) ℓ) (hF : F.IsLisse) (e : ℤ)
    (he : e < (n : ℤ) - 1) :
    Subsingleton (Hc B ℓ (hypersurface B k' n P)
      (B.inclusion.map (hypersurfaceι B k k' n P) ≫ affineSpaceExtMap k k' n) jY kbar F e) := by
  have hLFT : LocallyOfFiniteType
      (B.inclusion.map (hypersurfaceι B k k' n P) ≫ affineSpaceExtMap k k' n) := by
    rw [hypersurfaceι_comp]
    infer_instance
  have hsm : SmoothOfRelativeDimension (n - 1)
      (B.inclusion.map (hypersurfaceι B k k' n P) ≫ affineSpaceExtMap k k' n) := by
    rw [hypersurfaceι_comp]
    exact smoothOfRelativeDimension_hypersurfaceMap hP
  exact vanishingBelowDimension B ℓ (hypersurface B k' n P) k'
    (B.inclusion.map (hypersurfaceι B k k' n P) ≫ affineSpaceExtMap k k' n) jY kbar (n - 1)
    (NeZero.ne _) F hF e (by omega)

variable (k) in
/-- The open complement `U = 𝔸ⁿ_{k'} ∖ Y` of the hypersurface `Y = {P = 0}` of `𝔸ⁿ_{k'}`, an open
subset of `𝔸ⁿ_{k'}`; the inclusion `j : U ⟶ 𝔸ⁿ_{k'}` of the paper is its inclusion
`(hypersurfaceComplement B k k' P).ι`. -/
abbrev hypersurfaceComplement : (affineSpaceExt B k k' n).1.Opens :=
  closedComplement (B.inclusion.map (hypersurfaceι B k k' n P))

/-- The image of the inclusion `j : U ⟶ 𝔸ⁿ_{k'}` of the complement of the hypersurface `Y` is the
complement of the image of `Y`. -/
theorem range_hypersurfaceComplement_ι :
    Set.range (hypersurfaceComplement B k k' P).ι.base =
      (Set.range (hypersurfaceι B k k' n P).hom.base)ᶜ :=
  range_closedComplement_ι (B.inclusion.map (hypersurfaceι B k k' n P))

end Hypersurface

end ZhangWeilII
