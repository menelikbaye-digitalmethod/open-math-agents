import Mathlib

/-!
# Limits of the continued-fraction digit-sum recurrence
Roland Bacher, MathOverflow 429432 (30 August 2022),
https://mathoverflow.net/q/429432, CC BY-SA 4.0. Formalization: @AndrewG179.
The question asks for properties of the image of its limit map. We show
that infinity does not occur and that every integer at least two occurs;
this is not a classification of the entire image.
-/
namespace OMA.S_mo_429432
open Filter

/-- Sum of the partial quotients of a/b by the Euclidean algorithm. -/
def digitSum (a b : ℕ) : ℕ :=
  if h : b = 0 then 0 else a / b + digitSum b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- Orbit with positive rational entries, represented in ℝ for taking limits.
Numerators and denominators need not be coprime: dividing both by the same
positive factor preserves the Euclidean quotients. -/
def IsOrbit (x : ℕ → ℝ) : Prop :=
  ∀ n, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x n = (a : ℝ) / b ∧
    x (n + 1) = x n + 1 / (digitSum a b : ℝ)

theorem main : (∀ x : ℕ → ℝ, IsOrbit x → ∃ l : ℝ, Tendsto x atTop (nhds l)) ∧
    ∀ k : ℕ, 2 ≤ k → ∃ x : ℕ → ℝ, IsOrbit x ∧ Tendsto x atTop (nhds (k : ℝ)) := by
  sorry

end OMA.S_mo_429432
