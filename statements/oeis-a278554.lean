import Mathlib

/-!
# A278554: Number of distinct blocks of length n (a.k.a. subword complexity) of the characteristic
sequence of the squarefree numbers A008966.

Source: https://oeis.org/A278554
Credit: @Squee451

Data (offset 0): 1, 2, 4, 8, 15, 29, 55, 101, 175, 323, 583

Conjecture 1 (in the entry's comments; the entry is by Jeffrey Shallit, Jan 02 2017): this is the
number of binary sequences S of length n such that, for all primes p such that p^2 <= n, at least
one of the p^2 linearly indexed subsequences of S with gap p^2 starting at the 1st, 2nd, ...,
p^2-th position of S, is the all-zeros sequence. In other words, every block that is not
explicitly ruled out by congruence conditions for the primes p with p^2 <= n should occur.

Conventions.
* The characteristic sequence is indexed by the positive integers; its value at `k` is 1 exactly
  when `k` is squarefree. A block of length `n` is a word `w : Fin n → Bool` (positions
  `0, ..., n-1` instead of `1, ..., n`); it occurs when for some `m ≥ 1` the entries
  `m, m+1, ..., m+n-1` of the sequence are `w`.
* A word is admissible when for every prime `p` with `p^2 ≤ n` there is a residue `r` modulo `p^2`
  such that `w` is 0 at every position congruent to `r`.
* Both sentences of the conjecture are stated: a word occurs exactly when it is admissible, and
  the number of occurring words of length `n` (the sequence) equals the number of admissible ones.
* Conjecture 2 of the entry (on the last new block) is not part of this statement.
-/

namespace OMA.S_oeis_a278554

/-- The word `w` occurs in the characteristic sequence of the squarefree numbers. -/
def Occurs {n : ℕ} (w : Fin n → Bool) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∀ i : Fin n, (w i = true ↔ Squarefree (m + i.val))

/-- For every prime `p` with `p^2 ≤ n`, some residue class modulo `p^2` of positions is all zero. -/
def Admissible {n : ℕ} (w : Fin n → Bool) : Prop :=
  ∀ p : ℕ, p.Prime → p ^ 2 ≤ n →
    ∃ r : ℕ, r < p ^ 2 ∧ ∀ i : Fin n, i.val % p ^ 2 = r → w i = false

theorem main :
    (∀ (n : ℕ) (w : Fin n → Bool), Occurs w ↔ Admissible w) ∧
    (∀ n : ℕ, Nat.card {w : Fin n → Bool // Occurs w} =
      Nat.card {w : Fin n → Bool // Admissible w}) := by
  sorry

end OMA.S_oeis_a278554
