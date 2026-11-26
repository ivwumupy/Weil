module

public import ZhangWeilII.Coefficients.Frobenius
public import ZhangWeilII.Kunneth.Main

/-! # Iteration of the coefficient-linear geometric Künneth map -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.Frobenius TensorProduct

universe u

namespace ZhangWeilII.Coefficients

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  isRightAdjoint_sheafPushforwardContinuous hasWeakSheafify_over hasWeakSheafify

variable {B : BigEtaleSite.{u}} {ℓ : ℕ} [Fact ℓ.Prime]
  {E : Type} [Field E] [Algebra ℤ_[ℓ] E]

/-- A lisse integral model with rational coefficient field `E`. Different tensor powers
may have different integral coefficient rings. -/
structure LisseCoefficientModel (B : BigEtaleSite.{u}) (X : B.Scheme) [IsNoetherian X.1]
    (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra ℤ_[ℓ] E] where
  O : Type
  [commRing : CommRing O]
  [algebraInt : Algebra ℤ_[ℓ] O]
  [algebraE : Algebra O E]
  [tower : IsScalarTower ℤ_[ℓ] O E]
  [localization : IsLocalization (Submonoid.powers (ℓ : O)) E]
  sheaf : LAdicSheaf.CoefficientSheaf B X ℓ O
  isLisse : sheaf.toLAdicSheaf.IsLisse

attribute [instance] LisseCoefficientModel.commRing LisseCoefficientModel.algebraInt
  LisseCoefficientModel.algebraE LisseCoefficientModel.tower LisseCoefficientModel.localization

namespace LisseCoefficientModel

variable {X : B.Scheme} [IsNoetherian X.1] (G : LisseCoefficientModel B X ℓ E)
  {k : Type u} [Field k] (f : X.1 ⟶ Spec (.of k))
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]

abbrev Hc (i : ℤ) := ZhangWeilII.Hc B ℓ X f j kbar G.sheaf.toLAdicSheaf i

instance (i : ℤ) : Module E (G.Hc f j kbar i) := G.sheaf.rationalCohomologyModule f j kbar i E

abbrev frobenius [Fintype k] (p q : ℕ) [Fact p.Prime] [CharP k p]
    (hcard : Fintype.card k = p ^ q) (i : ℤ) : Module.End E (G.Hc f j kbar i) :=
  frobHc E G.sheaf f j kbar p q hcard i

abbrev traceAt {K : Type u} [Field K] [Finite K] (y : Spec (.of K) ⟶ X.1) : E :=
  frobeniusTraceAt E G.sheaf y

end LisseCoefficientModel

variable {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar] [Algebra k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- The cohomological Künneth injection and the product trace formula for the same
external power, with an integral model allowed to vary with the tensor degree. -/
def HasKunnethPowers (E : Type) [Field E] [Algebra ℤ_[ℓ] E]
    (F : LisseCoefficientModel B (affineLine B k) ℓ E)
    (kbar : Type u) [Field kbar] [Algebra k kbar]
    (p e : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ e)
    (j : CompactificationOf (Over.mk (affineLineMap k))) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (jₙ : CompactificationOf (Over.mk (affineSpaceMap k n))),
    ∃ G : LisseCoefficientModel B (affineSpace B k n) ℓ E,
      (∀ (K : Type u) [Field K] [Finite K] (y : Spec (.of K) ⟶ (affineSpace B k n).1),
        G.traceAt y = ∏ i, F.traceAt (y ≫ B.inclusion.map (affineSpaceProj B k n i))) ∧
      ∃ κ : (⨂[E] _ : Fin n, F.Hc (affineLineMap k) j kbar 1) →ₗ[E]
          G.Hc (affineSpaceMap k n) jₙ kbar n, Function.Injective κ ∧
        κ ∘ₗ PiTensorProduct.map (fun _ : Fin n => F.frobenius (affineLineMap k) j kbar p e hcard 1) =
          G.frobenius (affineSpaceMap k n) jₙ kbar p e hcard n ∘ₗ κ

/-- The geometric two-factor formula includes the pointwise trace identity for the
same target as the cohomological injection. -/
def HasBinaryKunneth {X Y U : B.Scheme} [IsNoetherian X.1] [IsNoetherian Y.1]
    [IsNoetherian U.1] (a : X.1 ⟶ Spec (.of k)) (f : Y.1 ⟶ Spec (.of k))
    (u : U.1 ⟶ Spec (.of k)) (g : U ⟶ X) (h : U ⟶ Y)
    (G : LisseCoefficientModel B X ℓ E) (F : LisseCoefficientModel B Y ℓ E)
    (jX : CompactificationOf (Over.mk a)) (jY : CompactificationOf (Over.mk f))
    (jU : CompactificationOf (Over.mk u)) (d : ℕ) (e : ℤ) : Prop :=
  ∃ H : LisseCoefficientModel B U ℓ E,
    (∀ (K : Type _) [Field K] [Finite K] (y : Spec (.of K) ⟶ U.1),
      H.traceAt y = G.traceAt (y ≫ B.inclusion.map g) * F.traceAt (y ≫ B.inclusion.map h)) ∧
    ∃ μ : G.Hc a jX kbar d ⊗[E] F.Hc f jY kbar 1 →ₗ[E] H.Hc u jU kbar e,
      Function.Injective μ ∧ μ ∘ₗ TensorProduct.map (G.frobenius a jX kbar p q hcard d)
        (F.frobenius f jY kbar p q hcard 1) = H.frobenius u jU kbar p q hcard e ∘ₗ μ

/-- Apply the same geometric two-factor formula at every step, retaining the integral model,
its trace function, and the Frobenius-equivariant injection. -/
theorem exists_power_of_binary
    (F : LisseCoefficientModel B (affineLine B k) ℓ E)
    (j : CompactificationOf (Over.mk (affineLineMap k)))
    (two : ∀ j₂, HasBinaryKunneth kbar p q hcard (affineLineMap k) (affineLineMap k)
      (affineSpaceMap k 2) (affineSpaceProj B k 2 1) (affineSpaceProj B k 2 0) F F j j j₂ 1 2)
    (succ : ∀ (m : ℕ) (G : LisseCoefficientModel B (affineSpace B k (m + 2)) ℓ E) jX jU,
      HasBinaryKunneth kbar p q hcard (affineSpaceMap k (m + 2)) (affineLineMap k)
        (affineSpaceMap k (m + 2 + 1)) (affineSpaceTail B k (m + 2))
        (affineSpaceProj B k (m + 2 + 1) 0) G F jX j jU (m + 2) (m + 2 + 1 : ℕ))
    (n : ℕ) (hn : 2 ≤ n) (jₙ : CompactificationOf (Over.mk (affineSpaceMap k n))) :
    ∃ G : LisseCoefficientModel B (affineSpace B k n) ℓ E,
      (∀ (K : Type _) [Field K] [Finite K] (y : Spec (.of K) ⟶ (affineSpace B k n).1),
        G.traceAt y = ∏ i, F.traceAt (y ≫ B.inclusion.map (affineSpaceProj B k n i))) ∧
      ∃ κ : (⨂[E] _ : Fin n, F.Hc (affineLineMap k) j kbar 1) →ₗ[E]
          G.Hc (affineSpaceMap k n) jₙ kbar n, Function.Injective κ ∧
        κ ∘ₗ PiTensorProduct.map (fun _ => F.frobenius (affineLineMap k) j kbar p q hcard 1) =
          G.frobenius (affineSpaceMap k n) jₙ kbar p q hcard n ∘ₗ κ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction m with
  | zero =>
    obtain ⟨G, ht, μ, hμ, hF⟩ := two jₙ
    refine ⟨G, fun K _ _ y => ?_, exists_piTensor_injection_two _ _ μ hμ hF⟩
    rw [prod_comp_affineSpaceProj_two, mul_comm]
    exact ht K y
  | succ m ih =>
    obtain ⟨jX⟩ : Nonempty (CompactificationOf (Over.mk (affineSpaceMap k (m + 2)))) :=
      IsCofiltered.nonempty
    obtain ⟨G, ht, κ, hκ, hF⟩ := ih jX
    obtain ⟨H, ht', μ, hμ, hF'⟩ := succ m G jX jₙ
    refine ⟨H, fun K _ _ y => ?_, exists_piTensor_injection_succ _ _ _ κ hκ hF μ hμ hF'⟩
    rw [prod_comp_affineSpaceProj_succ, mul_comm, ← ht K]
    exact ht' K y

end ZhangWeilII.Coefficients
