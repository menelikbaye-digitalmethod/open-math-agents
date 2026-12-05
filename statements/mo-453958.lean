import Mathlib

namespace OMA.S_mo_453958

def step {K : Type} [Field K] (f : Polynomial K) (x : K) : K :=
  x - f.eval x / (f.eval (x+1) - f.eval x)

def succeeds {K : Type} [Field K] (f : Polynomial K) (x : K) : Prop :=
  ∃ t : ℕ, f.eval ((step f)^[t] x) = 0

theorem main : ∀ (K : Type) [Field K] [Fintype K],
    (∀ (f : Polynomial K) (x : K), succeeds f x ↔
      ∃ t < Fintype.card K, f.eval ((step f)^[t] x) = 0) ∧
    (∀ (f : Polynomial K) (a : K), f.eval a = 0 →
      succeeds f a ∧ succeeds f (a-1)) ∧
    (∀ (N : ℕ) (a : K), ∃ f : Polynomial K, N < f.natDegree ∧
      f.eval a = 0 ∧ ∀ x, succeeds f x ↔ x = a ∨ x = a-1) := by sorry

end OMA.S_mo_453958
