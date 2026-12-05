import Mathlib

/-!
# Pathwise dominance of a leave-one-out queue

Yige Hong, *An interpretable universal bound for multiserver queues via a
leave-one-out technique*, Section 6.1, Lemma 1.
https://arxiv.org/abs/2510.11015

The main and leave-one-out queues start with the same length and share
arrivals and service completions, except that the latter omits one server.
The queues change only at events, so their lengths at time t are those
after the prefix ending at t. Truncated subtraction models a completion
when no job is waiting.
-/

namespace OMA.S_arxiv_2510_11015

open Filter

inductive Event (n : ℕ)
  | arrival
  | completion (server : Fin n)

def queueLength {n : ℕ} (event : ℕ → Event n) (omitted : Option (Fin n))
    (initial : ℕ) : ℕ → ℕ
  | 0 => initial
  | k + 1 =>
    match event k with
    | .arrival => queueLength event omitted initial k + 1
    | .completion i =>
      queueLength event omitted initial k - (if omitted = some i then 0 else 1)

noncomputable def eventCount (time : ℕ → NNReal) (hTime : Tendsto time atTop atTop)
    (t : NNReal) : ℕ := by
  classical
  exact Nat.find ((hTime.eventually (eventually_gt_atTop t)).exists)

theorem main :
    ∀ (n : ℕ) (event : ℕ → Event n) (time : ℕ → NNReal),
      Monotone time → 0 < time 0 → ∀ (hTime : Tendsto time atTop atTop)
        (initial : ℕ) (j : Fin n) (t : NNReal),
        queueLength event none initial (eventCount time hTime t) ≤
          queueLength event (some j) initial (eventCount time hTime t) := by
  sorry

end OMA.S_arxiv_2510_11015
