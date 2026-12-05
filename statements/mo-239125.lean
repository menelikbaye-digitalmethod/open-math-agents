import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Expected wasted slots in a multiple-queue single-server system

Source: https://mathoverflow.net/questions/239125

In each slot, independently, a single packet arrives with probability `arrival`
and goes into a uniformly chosen queue. The server then picks a uniform queue and
attempts to serve it with probability `service`. Service at an empty queue leaves
it empty. The question calls a slot wasted when the selected queue is empty
after the arrival. We also give the fraction of unsuccessful service attempts per
slot. This second convention appears in the MathOverflow answer.

The finite-horizon fraction uses exactly `n` slots. The right side is a scalar
dynamic program on the length of a fixed queue. It computes the requested
expectation without tracking the joint state of all queues.
-/

namespace OMA.S_mo_239125

abbrev State (L : ℕ) := Fin L → ℕ

noncomputable def average {L : ℕ} (f : Fin L → ℝ) : ℝ :=
  (∑ i, f i) / (L : ℝ)

noncomputable def updateExpectation {L : ℕ} (p : ℝ) (u : ℕ → ℕ)
    (f : State L → ℝ) (q : State L) : ℝ :=
  (1 - p) * f q + p * average (fun i => f (Function.update q i (u (q i))))

noncomputable def jointCount {L : ℕ} (arrival service : ℝ) : ℕ → State L → ℝ
  | 0, _ => 0
  | n + 1, q => updateExpectation arrival (· + 1)
      (fun afterArrival =>
        average (fun i => if afterArrival i = 0 then 1 else 0) +
        updateExpectation service (· - 1) (jointCount arrival service n) afterArrival) q

noncomputable def attemptedCount {L : ℕ} (arrival service : ℝ) : ℕ → State L → ℝ
  | 0, _ => 0
  | n + 1, q => updateExpectation arrival (· + 1)
      (fun afterArrival =>
        service * average (fun i => if afterArrival i = 0 then 1 else 0) +
        updateExpectation service (· - 1) (attemptedCount arrival service n) afterArrival) q

/-- Birth and death weights are `a * (1-b)` and `(1-a) * b`.
The death transition at zero stays at zero. -/
noncomputable def singleCount (a b : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, x =>
      (if x = 0 then 1 - a else 0) +
      (1 - a) * b * singleCount a b n (x - 1) +
      ((1 - a) * (1 - b) + a * b) * singleCount a b n x +
      a * (1 - b) * singleCount a b n (x + 1)

theorem main : ∀ (L n : ℕ) (arrival service : ℝ),
    0 < L → 0 < n → 0 ≤ arrival → arrival ≤ 1 → 0 ≤ service → service ≤ 1 →
    let e := singleCount (arrival / (L : ℝ)) (service / (L : ℝ)) n 0 / (n : ℝ)
    jointCount (L := L) arrival service n (fun _ => 0) / (n : ℝ) = e ∧
    attemptedCount (L := L) arrival service n (fun _ => 0) / (n : ℝ) = service * e := by
  sorry

end OMA.S_mo_239125
