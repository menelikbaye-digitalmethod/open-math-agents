import Mathlib

/-!
# Completion time for a queue of n people at n ordered exams

Source: https://mathoverflow.net/questions/453855
Credit: @hristovassilev

At the start of a slot, the unfinished pairs form a subset of the person-by-exam
square. Their minimal elements in the product order are exactly the people with
an available next exam. They attempt it simultaneously, independently passing
with probability 1/2. Every subset of the available pairs is equally likely.
A success frees that exam for the next slot. The initial state is the full square.
-/

namespace OMA.S_mo_453855

abbrev Tasks (n : ℕ) := Finset (Fin n × Fin n)

/-- Pairs whose earlier people and earlier exams have all cleared. -/
def ready {n : ℕ} (s : Tasks n) : Tasks n :=
  s.filter (fun b => ∀ a ∈ s, a ≤ b → b ≤ a)

/-- Nonempty sets of successes possible in one slot; the empty outcome is a self-loop. -/
def moves {n : ℕ} (s : Tasks n) : Finset (Tasks n) :=
  (ready s).powerset.erase ∅

/-- Probability the queue is still unfinished after t slots, by conditioning on the
independent fair attempts in the first slot. -/
noncomputable def survival {n : ℕ} : ℕ → Tasks n → ℝ
  | 0, s => if s = ∅ then 0 else 1
  | t + 1, s => if s = ∅ then 0 else
      (survival t s + ∑ u ∈ moves s, survival t (s \ u)) / (2 : ℝ) ^ (ready s).card

/-- Finite elimination of the waiting loop. Each recursive call removes at least
one task, so the square needs only n² levels. All arithmetic is rational. -/
def meanSteps {n : ℕ} : ℕ → Tasks n → ℚ
  | 0, _ => 0
  | k + 1, s => if s = ∅ then 0 else
      (((moves s).card : ℚ) + 1 + ∑ u ∈ moves s, meanSteps k (s \ u)) / (moves s).card

/-- The sum of the completion-time tail probabilities is given by the finite
recurrence, for every queue size (including an empty queue). -/
theorem main : ∀ n : ℕ, HasSum (fun t => survival t (Finset.univ : Tasks n))
    (meanSteps (n * n) (Finset.univ : Tasks n)) := by
  sorry

end OMA.S_mo_453855
