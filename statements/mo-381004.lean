import Mathlib

/-!
# Counting the number of weakly separated pairs

Source: https://mathoverflow.net/questions/381004
Credit: @zarnab222-dev

The source defines k-subsets I, J of {1, ..., n} to be weakly separated if J - I = J' (disjoint union) J''
with J' < I - J < J'', or I - J = I' (disjoint union) I'' with I' < J - I < I'' (A < B meaning max A < min B),
and counts the unordered pairs {I, J} with I /= J, neither I nor J of the form {a, a+1, ..., a+k-1} mod n,
reporting: for k = 3, N = 54 (n = 6), 224 (n = 7), 652 (n = 8), 1557 (n = 9).
This states only the first of these values, the case k = 3, n = 6: N = 54.
Encoding: a subset of {1, ..., n} is its indicator vector I : Fin n -> Bool, position x standing for x + 1.
The partition J - I = J' + J'' with J' < I - J < J'' exists exactly when every element of J - I lies below
all of I - J or above all of I - J (take J' to be the elements below), which is the form used in `wsep`.
A cyclic interval is {a+1, ..., a+k} mod n, that is, positions x with (x - a) mod n < k, for some a < n.
The count is over ordered pairs (I, J) with I /= J; weak separation is symmetric in I and J, so it is twice
the number N of unordered pairs.
-/

namespace OMA.S_mo_381004

/-- The k-subsets of {1, ..., n}, as indicator vectors. -/
def ksubsets (n k : ℕ) : Finset (Fin n → Bool) :=
  (Fintype.piFinset fun _ => (Finset.univ : Finset Bool)).filter
    fun I => (Finset.univ.filter fun x => I x = true).card = k

/-- The set difference I - J, as a set of positions. -/
def diff {n : ℕ} (I J : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun x => I x = true ∧ J x = false

/-- Weak separation: J - I splits as J' < I - J < J'', or I - J splits as I' < J - I < I''. -/
def wsep {n : ℕ} (I J : Fin n → Bool) : Prop :=
  (∀ x ∈ diff J I, (∀ y ∈ diff I J, x < y) ∨ (∀ y ∈ diff I J, y < x)) ∨
    (∀ x ∈ diff I J, (∀ y ∈ diff J I, x < y) ∨ (∀ y ∈ diff J I, y < x))

instance {n : ℕ} (I J : Fin n → Bool) : Decidable (wsep I J) := by
  unfold wsep
  infer_instance

/-- `I` is a cyclic interval {a+1, ..., a+k} mod n. -/
def cyclicInterval (n k : ℕ) (I : Fin n → Bool) : Prop :=
  ∃ a : Fin n, ∀ x : Fin n, I x = decide ((x.val + n - a.val) % n < k)

instance (n k : ℕ) (I : Fin n → Bool) : Decidable (cyclicInterval n k I) := by
  unfold cyclicInterval
  infer_instance

/-- The k-subsets of {1, ..., n} that are not cyclic intervals. -/
def admissible (n k : ℕ) : Finset (Fin n → Bool) :=
  (ksubsets n k).filter fun I => ¬ cyclicInterval n k I

/-- The number of ordered pairs (I, J), I /= J, of admissible sets that are weakly separated. -/
def orderedCount (n k : ℕ) : ℕ :=
  ((admissible n k ×ˢ admissible n k).filter fun p => p.1 ≠ p.2 ∧ wsep p.1 p.2).card

theorem main : orderedCount 6 3 = 2 * 54 := by
  sorry

end OMA.S_mo_381004
