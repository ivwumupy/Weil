module

public import ZhangWeilII.Gysin.SectionChart
public import ZhangWeilII.Geometry.Hyperplane
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.PurityComplexRestrictScalars
public import StacksFrontier.AlgebraicGeometry.Duality.CompactlySupportedCohomology.CompactificationShriek

/-!
# The universal family of hyperplane sections: interface

Deligne's weak Lefschetz theorem (Theorem 2.4 of D. Zhang, *On an elementary proof of Weil II*,
cited there from Katz, *Affine cohomological transforms, perversity and monodromy*, Cor. A.5) is
proved in this project for the situation of Construction 2.5 by Deligne's argument ("extension by
zero at infinity commutes with `Rj_*` for a general hyperplane"), carried out on the universal
family of hyperplane sections `{Q(x) + a·x + c = 0}` of `𝔸ⁿ`, parametrized by
`S = Spec Ω[a₁,…,aₙ,c]`.

This file contains the interface between the geometry of the universal family and the
sheaf-theoretic arguments: the structure `UniversalFamily Ω n` records the compactification
`𝒳̄ = Proj (A[z₀,…,z_{n+1}]/(z₀z_{n+1} − Q))` of `𝒳 = 𝔸ⁿ × S` over `S`, the universal
equation `τ = Q(x) + a·x + c`, the affine open `𝒰̄ = D₊(h)` (`h` the universal hyperplane), and
the charts `D₊(zᵢ) ≅ Tᵢ × 𝔸¹` in which the pair `(𝒳̄, 𝒰̄)` is a product near infinity.

## Main definitions

* `UniversalFamily Ω n`: the data of the universal family.
* `UniversalFamily.jc`: the compactification `𝒳 ⊂ 𝒳̄ → S`.
* `UniversalFamily.𝒦`: the complex `R p_! (R J_* J⁻¹ pr_x⁻¹ 𝒢)` on `S`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.EtaleCohomology.Purity

universe u

namespace ZhangWeilII

/-- The universal family of hyperplane sections over `S = Spec Ω[a₁,…,aₙ,c]`, as
abstract data; it is constructed from `Proj (A[z₀..z_{n+1}]/(z₀z_{n+1} − Q))` in
`ZhangWeilII.WeakLefschetz.QuadricAssembly`. -/
structure UniversalFamily (Ω : Type u) [Field Ω] (n : ℕ) where
  /-- `𝒳̄ = Proj 𝒜` with `p̄ : 𝒳̄ → S`, proper. -/
  Xbar : Scheme.{u}
  pbar : Xbar ⟶ Spec (.of (MvPolynomial (Fin (n + 1)) Ω))
  proper : IsProper pbar
  /-- `𝒳 = D₊(z₀) = Spec RX`, a literal spectrum (so that it lies in every big site). -/
  RX : Type u
  [commRing : CommRing RX]
  [algebra : Algebra Ω RX]
  [finiteType : Algebra.FiniteType Ω RX]
  K : Spec (.of RX) ⟶ Xbar
  K_open : IsOpenImmersion K
  /-- `pr_x : 𝒳 → 𝔸ⁿ_Ω`, and `𝒳 = 𝔸ⁿ_Ω ×_Ω S`. -/
  prx : Spec (.of RX) ⟶ Spec (.of (MvPolynomial (Fin n) Ω))
  X_prod : IsPullback prx (K ≫ pbar) (affineSpaceMap Ω n) (affineSpaceMap Ω (n + 1))
  /-- The universal equation `τ = Q(x) + a·x + c : 𝒳 → 𝔸¹_Ω`, a smooth morphism. -/
  τ : Spec (.of RX) ⟶ Purity.affineLine Ω
  τ_smooth : Smooth τ
  /-- `𝒰̄ = D₊(h)`: affine, of dimension `≤ 2n + 1` (relative dimension `n` over `S`). -/
  Ubar : Scheme.{u}
  Jbar : Ubar ⟶ Xbar
  Jbar_open : IsOpenImmersion Jbar
  Ubar_affine : IsAffine Ubar
  dim_Ubar : topologicalKrullDim Ubar ≤ (2 * n + 1 : ℕ)
  /-- `𝒰 = 𝒳 ∩ 𝒰̄ = {τ ≠ 0}`. -/
  U : Scheme.{u}
  J : U ⟶ Spec (.of RX)
  K' : U ⟶ Ubar
  J_open : IsOpenImmersion J
  K'_open : IsOpenImmersion K'
  sq : IsPullback K' J Jbar K
  range_J : ∀ x, x ∈ Set.range J.base ↔
    τ.base x ∈ (Purity.punctured Ω : Set (Purity.affineLine Ω))
  /-- The fibre of `𝒳 → S` over the `Ω`-point `(a, c)`: a section of `pr_x`, on which `τ` is
  `P_{a,c}`. -/
  fib : (Fin n → Ω) → Ω → (Spec (.of (MvPolynomial (Fin n) Ω)) ⟶ Spec (.of RX))
  fib_sq : ∀ a c, IsPullback (fib a c) (affineSpaceMap Ω n) (K ≫ pbar)
    (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (Fin.snoc a c : Fin (n + 1) → Ω))))
  fib_prx : ∀ a c, fib a c ≫ prx = 𝟙 _
  fib_τ : ∀ a c, fib a c ≫ τ = polynomialMap Ω (sectionPoly a c)
  /-- Charts `D₊(zᵢ) ≅ Tᵢ ×_Ω 𝔸¹_t`, `t = h/zᵢ`, with `D₊(zᵢh) = Tᵢ × 𝔾_m`. -/
  D : Fin n → Scheme.{u}
  d : ∀ i, D i ⟶ Xbar
  d_open : ∀ i, IsOpenImmersion (d i)
  cover : Set.range K.base ∪ Set.range Jbar.base ∪ ⋃ i, Set.range (d i).base = Set.univ
  T : Fin n → Scheme.{u}
  πT : ∀ i, T i ⟶ Spec (.of Ω)
  πT_ft : ∀ i, LocallyOfFiniteType (πT i)
  πT_qc : ∀ i, QuasiCompact (πT i)
  pT : ∀ i, D i ⟶ T i
  t : ∀ i, D i ⟶ Purity.affineLine Ω
  D_prod : ∀ i, IsPullback (pT i) (t i) (πT i) (Purity.affineLine Ω ↘ Spec (.of Ω))
  range_Jbar : ∀ i (x : D i), (d i).base x ∈ Set.range Jbar.base ↔
    (t i).base x ∈ (Purity.punctured Ω : Set (Purity.affineLine Ω))
  /-- `Tᵢ° = {u₀ ≠ 0} ⊆ Tᵢ`: `D₊(zᵢz₀) = Tᵢ° × 𝔸¹`, and `pr_x` factors through `Tᵢ°`
  there. -/
  T₀ : Fin n → Scheme.{u}
  uT : ∀ i, T₀ i ⟶ T i
  uT_open : ∀ i, IsOpenImmersion (uT i)
  ρ : ∀ i, T₀ i ⟶ Spec (.of (MvPolynomial (Fin n) Ω))
  σ : ∀ i, pullback K (d i) ⟶ T₀ i
  σ_sq : ∀ i, IsPullback (σ i) (pullback.snd K (d i)) (uT i) (pT i)
  σ_ρ : ∀ i, σ i ≫ ρ i = pullback.fst K (d i) ≫ prx


attribute [instance] UniversalFamily.commRing UniversalFamily.algebra UniversalFamily.finiteType
  UniversalFamily.proper UniversalFamily.K_open UniversalFamily.Jbar_open UniversalFamily.J_open
  UniversalFamily.K'_open

attribute [local instance] HasDerivedCategory.standard

variable {Ω : Type u} [Field Ω] {n : ℕ} (𝔉 : UniversalFamily Ω n)

/-- The compactification `𝒳 ⊂ 𝒳̄ → S` of `p = K ≫ p̄`. -/
abbrev UniversalFamily.jc : CompactificationOf (Over.mk (𝔉.K ≫ 𝔉.pbar)) :=
  CompactificationOf.ofFactor (X₀ := Over.mk (𝔉.K ≫ 𝔉.pbar)) 𝔉.K 𝔉.pbar (𝔉.K ≫ 𝔉.pbar)
    rfl

/-- `𝒦 = R p_! (R J_* J⁻¹ pr_x⁻¹ 𝒢)` on `S`. -/
abbrev UniversalFamily.𝒦 (N : ℕ)
    (𝒢 : EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin n) Ω)))) :
    DerivedCategory.Plus
      (EtaleModules.{u, 0} (ZMod N) (Spec (.of (MvPolynomial (Fin (n + 1)) Ω)))) :=
  (derivedLowerShriek.{u, 0} (𝔉.K ≫ 𝔉.pbar) 𝔉.jc (ZMod N)).obj
    ((purityComplex (ZMod N) 𝔉.J).obj
      ((etaleModuleInverseImage.{u, 0} (ZMod N) 𝔉.prx).obj 𝒢))

end ZhangWeilII
