import Mathlib

/-!
# Function of two sets
Source: https://mathoverflow.net/questions/386375
Credit: @max-otc

Let U be the set of nonempty subsets of [0,1] that are finite unions of closed non-degenerate intervals.
The asker conjectures (guesses) that there is NO f : U × U → U with (a) symmetry, (b) f(A,B) has
measure < 0.0001, (c) f(A,B) ∩ A has positive measure, (d) X ↦ measure(f(X,B) ∩ A) is maximized at X = A.
Conventions: f is modelled as a function Set ℝ → Set ℝ → Set ℝ that is only constrained on arguments in U;
each interval [a,b] has a < b; (d) is read as: for all X in U, the measure for X is at most that for X = A.
-/

namespace OMA.S_mo_386375

/-- S is a nonempty subset of [0,1] that is a finite union of closed intervals [a,b] with a < b. -/
def IsU (S : Set ℝ) : Prop :=
  ∃ s : Finset (ℝ × ℝ), s.Nonempty ∧ (∀ p ∈ s, p.1 < p.2) ∧
    (∀ p ∈ s, 0 ≤ p.1 ∧ p.2 ≤ 1) ∧ S = ⋃ p ∈ s, Set.Icc p.1 p.2

theorem main : ¬ ∃ f : Set ℝ → Set ℝ → Set ℝ,
    (∀ A B, IsU A → IsU B → IsU (f A B)) ∧
    (∀ A B, IsU A → IsU B → f A B = f B A) ∧
    (∀ A B, IsU A → IsU B →
      MeasureTheory.volume (f A B) < ENNReal.ofReal (1 / 10000)) ∧
    (∀ A B, IsU A → IsU B → 0 < MeasureTheory.volume (f A B ∩ A)) ∧
    (∀ A B, IsU A → IsU B → ∀ X, IsU X →
      MeasureTheory.volume (f X B ∩ A) ≤ MeasureTheory.volume (f A B ∩ A)) := by
  sorry

end OMA.S_mo_386375
