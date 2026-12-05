import Mathlib

/-!
# Random up-walk on Young's lattice

Source: https://mathoverflow.net/questions/288056
Credit: @zarnab222-dev

The source considers the random up-walk on Young's lattice started at the empty partition, where from a
partition every edge (adding one box) is taken with probability 1/updegree, and lists the probabilities
of landing at each partition after n steps for n <= 4: the empty partition 1; (1) 1; (2) 1/2, (1,1) 1/2;
(3) 1/4, (2,1) 1/2, (1,1,1) 1/4; (4) 3/24, (3,1) 7/24, (2,2) 4/24, (2,1,1) 7/24, (1,1,1,1) 3/24.
This states exactly those twelve values. Conventions: a partition is the list of its parts in weakly
decreasing order (the empty partition is the empty list); a box can be added to row i (counted from 0)
when i = 0 or row i - 1 is longer than row i, rows beyond the last having length 0, so the addable rows
are 0, ..., length; updegree is the number of addable rows. The walk is encoded as a list of
(partition, probability) pairs, each step splitting the probability of every pair evenly among its
addable rows; the landing probability is the total probability carried by pairs with that partition.
-/

namespace OMA.S_mo_288056

/-- Rows of the partition `l` to which a box can be added. -/
def addable (l : List ℕ) : List ℕ :=
  (List.range (l.length + 1)).filter (fun i => i = 0 ∨ l.getD i 0 < l.getD (i - 1) 0)

/-- Add one box to row `i` of the partition `l`. -/
def addBox (l : List ℕ) (i : ℕ) : List ℕ :=
  if i < l.length then l.set i (l.getD i 0 + 1) else l ++ [1]

/-- One step of the up-walk applied to a weighted list of partitions. -/
def step (d : List (List ℕ × ℚ)) : List (List ℕ × ℚ) :=
  d.flatMap (fun q => (addable q.1).map (fun i => (addBox q.1 i, q.2 / (addable q.1).length)))

/-- Probability that the up-walk of length `n` from the empty partition lands at `μ`. -/
def walkProb (n : ℕ) (μ : List ℕ) : ℚ :=
  (((step^[n] [([], 1)]).filter (fun q => q.1 = μ)).map (fun q => q.2)).sum

theorem main :
    walkProb 0 [] = 1 ∧
    walkProb 1 [1] = 1 ∧
    walkProb 2 [2] = 1 / 2 ∧ walkProb 2 [1, 1] = 1 / 2 ∧
    walkProb 3 [3] = 1 / 4 ∧ walkProb 3 [2, 1] = 1 / 2 ∧ walkProb 3 [1, 1, 1] = 1 / 4 ∧
    walkProb 4 [4] = 3 / 24 ∧ walkProb 4 [3, 1] = 7 / 24 ∧ walkProb 4 [2, 2] = 4 / 24 ∧
    walkProb 4 [2, 1, 1] = 7 / 24 ∧ walkProb 4 [1, 1, 1, 1] = 3 / 24 := by
  sorry

end OMA.S_mo_288056
