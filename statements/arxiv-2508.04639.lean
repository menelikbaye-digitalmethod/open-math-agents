import Mathlib

/-!
# The Wronski orthogonalization process in Hilbert function spaces

Conjecture 8 of Athanasios Christou Micheas, "Bases as solutions to HODEs".
Source: https://arxiv.org/abs/2508.04639
-/

namespace OMA.S_arxiv_2508_04639

/-- The coefficients of a homogeneous linear ODE over the real or complex field.
A finite order equation is normalized to have leading coefficient one as in
Remark 1. For infinite order the differential expression is a convergent series. -/
def Regular {K : Type} [RCLike K] (order : Option ℕ) (a : ℕ → K → K) : Prop :=
  match order with
  | some n => (∀ j, Continuous (a j)) ∧ (∀ x, a n x = 1) ∧
      (∀ j, n < j → a j = 0)
  | none => ∀ x, ∃ j, a j x ≠ 0

/-- The classical solutions of the normalized differential equation. -/
def Solves {K : Type} [RCLike K] (order : Option ℕ) (a : ℕ → K → K) (y : K → K) :
    Prop :=
  match order with
  | some n => ContDiff K n y ∧ ∀ x,
      ∑ j ∈ Finset.range (n + 1), a j x * iteratedDeriv j y x = 0
  | none => AnalyticOnNhd K y Set.univ ∧
      ∀ x, HasSum (fun j => a j x * iteratedDeriv j y x) 0

/-- A fundamental family consists of solutions and spans all solutions. In the
infinite case the span is the closed span in the given Hilbert function space. -/
def Fundamental {K H ι : Type} [RCLike K] [NormedAddCommGroup H] [InnerProductSpace K H]
    (embed : H →ₗ[K] (K → K)) (E : ι → H) (order : Option ℕ) (a : ℕ → K → K) : Prop :=
  (∀ i, Solves order a (embed (E i))) ∧
    ∀ y, Solves order a y →
      match order with
      | some _ => y ∈ Submodule.span K (Set.range (fun i => embed (E i)))
      | none => y ∈ Set.range embed

/-- Equations differing by a pointwise nonzero scalar factor are the same equation.
The normalization makes this equality of coefficient families in finite order. -/
def SameEquation {K : Type} [RCLike K] (a b : ℕ → K → K) : Prop :=
  ∀ x, ∃ c : K, c ≠ 0 ∧ ∀ j, b j x = c * a j x

noncomputable def basisOrder (ι : Type) : Option ℕ := by
  classical
  exact if Finite ι then some (Nat.card ι) else none

/-- The finite case has order equal to the number of basis functions, as in (36).
The conjecture also quantifies over infinite orthonormal bases. -/
theorem main :
    ∀ (K : Type) [RCLike K] (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace K H] [CompleteSpace H] (ι : Type)
      (embed : H →ₗ[K] (K → K)) (E : ι → H),
      Function.Injective embed →
      (∀ v, @Measurable K K (borel K) (borel K) (embed v)) →
      Orthonormal K E →
      (Submodule.span K (Set.range E)).topologicalClosure = ⊤ →
      let order := basisOrder ι
      ∃ a : ℕ → K → K, Regular order a ∧ Fundamental embed E order a ∧
        ∀ b : ℕ → K → K, Regular order b → Fundamental embed E order b → SameEquation a b := by
  sorry

end OMA.S_arxiv_2508_04639
