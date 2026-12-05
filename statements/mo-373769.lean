import Mathlib

/-!
# Finding k elements with count queries

Source: https://mathoverflow.net/questions/373769
Credit: @harryxo

The question asks whether a deterministic algorithm can locate all $K$ missing positions
among $N$ entries with fewer range-count queries in the worst case than doing a separate
binary search for every missing position.

Formalization notes

* The missing positions form a finset of natural numbers strictly below $N$ with cardinality $K$.
* A query on the half-open interval $[a,b)$ represents the source's inclusive query
  $[a,b-1]$. It is nonempty and lies within the array.
* A strategy is a deterministic decision tree whose next step depends on the exact count
  returned by its current interval query. Its execution returns the reconstructed set and
  the number of queries made. The same tree must work for every input with the given $N,K$.
* The bound sums $\min(2^i,K)$ over the $\lceil \log_2 N\rceil$ possible splitting levels.
  For $2 \le K \le N$ the first summand is strictly less than $K$, so this bound improves
  on $K\lceil \log_2 N\rceil$.
-/

namespace OMA.S_mo_373769

abbrev Interval (n : ℕ) := {p : ℕ × ℕ // p.1 < p.2 ∧ p.2 ≤ n}

inductive Strategy (n : ℕ) (α : Type) where
  | answer (value : α)
  | query (interval : Interval n) (next : ℕ → Strategy n α)

def Strategy.run {n : ℕ} {α : Type}
    (tree : Strategy n α) (oracle : Interval n → ℕ) : α × ℕ :=
  match tree with
  | .answer value => (value, 0)
  | .query interval next =>
    let result := (next (oracle interval)).run oracle
    (result.1, result.2 + 1)

def count {n : ℕ} (missing : Finset ℕ) (query : Interval n) : ℕ :=
  (missing.filter fun i => query.val.1 ≤ i ∧ i < query.val.2).card

theorem main : ∀ n k : ℕ, ∃ tree : Strategy n (Finset ℕ),
    ∀ missing : Finset ℕ, (∀ i ∈ missing, i < n) → missing.card = k →
      (tree.run (count missing)).1 = missing ∧
        (tree.run (count missing)).2 ≤ ∑ i ∈ Finset.range (Nat.clog 2 n), min (2 ^ i) k := by
  sorry

end OMA.S_mo_373769
