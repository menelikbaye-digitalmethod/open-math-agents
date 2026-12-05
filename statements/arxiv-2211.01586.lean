import Mathlib

/-!
# Addable and removable corners of Young diagrams counted over all partitions of n

Source: https://arxiv.org/abs/2211.01586 (Ryan Mickler, Alexander Moll, Spectral Theory of the
Nazarov-Sklyanin Lax Operator, SIGMA 19 (2023) 063; the combinatorial identities (3.4) in the
proof of part (1) of Theorem 1.4)

> By induction in n ≥ 0, it is straightforward to prove the combinatorial identities
> sum_{l=0}^n p(l) = sum_{|λ|=n} |A_λ| = sum_{|ν|=n+1} |R_ν|,
> where p(l) is the number of partitions of l.

Here A_λ and R_λ are the paper's addable and removable corner sets (Definition 1.2):
A_λ = { s ∈ ℕ² : s ∉ λ and λ ∪ {s} is also a Young diagram },
R_λ = { s ∈ ℕ² : s ∈ λ and λ \ {s} is also a Young diagram },
where the Young diagram of λ is the set of cells (c - 1, r - 1) ∈ ℕ² with 1 ≤ c ≤ λ_r.

What is stated: exactly the two identities above, for every n ≥ 0: the number of partitions of
0, 1, ..., n (summed) equals the total number of addable corners of all partitions of n, which in
turn equals the total number of removable corners of all partitions of n + 1. (This is the purely
combinatorial ingredient of the paper's cyclic decomposition theorem; the operator-theoretic parts
of Theorem 1.4 are not stated here.)

Conventions:
* A partition of n is Mathlib's `Nat.Partition n` (a multiset of positive integers with sum n);
  p(l) is `Fintype.card (Nat.Partition l)`, and sum_{|λ|=n} is the sum over all of
  `Nat.Partition n`.
* The Young diagram `diagram la ⊆ ℕ × ℕ` uses the paper's coordinates: a cell is
  (column index, row index), both starting at 0, row r - 1 having λ_r cells (λ_1 ≥ λ_2 ≥ ...).
  Since the parts are only given as a multiset, the condition x < λ_(y+1) (the (y+1)-st largest
  part exceeds x) is written in the equivalent form: more than y parts of λ exceed x.
* A subset of ℕ × ℕ is a Young diagram iff it is a finite lower set for the product order (this is
  Mathlib's definition of `YoungDiagram`); the sets λ ∪ {s} and λ \ {s} are automatically finite,
  so being also a Young diagram is `IsLowerSet`.
* |A_λ| and |R_λ| are `Set.ncard` of these (finite) sets.
-/

namespace OMA.S_arxiv_2211_01586

/-- The Young diagram of a partition: the cell `(x, y)` (column `x`, row `y`, both from `0`)
belongs to it iff more than `y` parts exceed `x`, i.e. iff `x < λ_(y+1)`. -/
def diagram {n : ℕ} (la : Nat.Partition n) : Set (ℕ × ℕ) :=
  {s | s.2 < Multiset.card (la.parts.filter (fun k => s.1 < k))}

/-- The addable corner set `A_λ`. -/
def addable {n : ℕ} (la : Nat.Partition n) : Set (ℕ × ℕ) :=
  {s | s ∉ diagram la ∧ IsLowerSet (insert s (diagram la))}

/-- The removable corner set `R_λ`. -/
def removable {n : ℕ} (la : Nat.Partition n) : Set (ℕ × ℕ) :=
  {s | s ∈ diagram la ∧ IsLowerSet (diagram la \ {s})}

theorem main : ∀ n : ℕ,
    (∑ l ∈ Finset.range (n + 1), Fintype.card (Nat.Partition l)) =
        ∑ la : Nat.Partition n, (addable la).ncard ∧
      ∑ la : Nat.Partition n, (addable la).ncard =
        ∑ nu : Nat.Partition (n + 1), (removable nu).ncard := by
  sorry

end OMA.S_arxiv_2211_01586
