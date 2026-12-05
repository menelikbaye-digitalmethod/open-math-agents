import Mathlib

/-!
# Powers of Krasner analytic elements

Source: https://mathoverflow.net/questions/448902

Use the supremum-norm definition of a Krasner analytic element: a uniform
limit of bounded rational functions with no pole on the domain.
-/

namespace OMA.S_mo_448902

universe u

def boundedOn {K : Type u} [NormedField K] (D : Set K) (f : K → K) : Prop :=
  ∃ C : ℝ, ∀ x ∈ D, ‖f x‖ ≤ C

def krasnerAnalytic {K : Type u} [NormedField K] (D : Set K) (f : K → K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p q : Polynomial K,
    (∀ x ∈ D, q.eval x ≠ 0) ∧
    boundedOn D (fun x => p.eval x / q.eval x) ∧
    ∀ x ∈ D, ‖f x - p.eval x / q.eval x‖ < ε

theorem main : ∀ (K : Type u) [NormedField K] [IsUltrametricDist K]
    (D : Set K) (f : K → K) (n : ℕ), 0 < n →
    krasnerAnalytic D f → krasnerAnalytic D (fun x => f x ^ n) := by
  sorry

end OMA.S_mo_448902
