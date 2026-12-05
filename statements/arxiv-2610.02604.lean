import Mathlib

/-!
# Invariants and Euler gap of the adjacent-quadratic shift in dimension four

Source: https://arxiv.org/abs/2610.02604

Ahmed M. Adly, *Invariant Rings of Adjacent-Quadratic Triangular Derivations*,
Theorem 3.2 (v2). Here the (N=3) flow is written in coordinates, including its
one-parameter group law. The dependence of
the discrete invariant on the step size is given by its exact affine formula.
-/

namespace OMA.S_arxiv_2610_02604

structure State (K : Type) where
  a₀ : K
  a₁ : K
  a₂ : K
  a₃ : K

def euler {K : Type} [Field K] (t : K) (a : State K) : State K :=
  ⟨a.a₀ + t * a.a₁ * a.a₂, a.a₁ + t * a.a₂ * a.a₃, a.a₂, a.a₃⟩

def flow {K : Type} [Field K] (t : K) (a : State K) : State K :=
  ⟨(euler t a).a₀ + t ^ 2 / 2 * a.a₂ ^ 2 * a.a₃, (euler t a).a₁, a.a₂, a.a₃⟩

def invariant {K : Type} [Field K] (a : State K) : K :=
  a.a₀ - a.a₁ ^ 2 / (2 * a.a₃)

def discreteInvariant {K : Type} [Field K] (t : K) (a : State K) : K :=
  invariant a + t / 2 * a.a₁ * a.a₂

theorem main : ∀ (K : Type) [Field K] [CharZero K] (a : State K) (s t : K),
    flow 0 a = a ∧ flow s (flow t a) = flow (s + t) a ∧
    (a.a₃ ≠ 0 → invariant (flow t a) = invariant a ∧
      discreteInvariant t (euler t a) = discreteInvariant t a) ∧
    discreteInvariant 0 a = invariant a ∧
    (flow t a).a₀ - (euler t a).a₀ = t ^ 2 / 2 * a.a₂ ^ 2 * a.a₃ := by sorry

end OMA.S_arxiv_2610_02604
