import Mathlib

/-!
# A138159: counting 321-patterns through the inversion vectors

Source: https://oeis.org/A138159 (OEIS Foundation, CC BY-SA 4.0).

A138159 is the triangle T(n,k) = number of permutations of [n] having k occurrences of the
pattern 321. The problem text is the following passage of the entry: the number of 321-patterns
of a given permutation p of [n] is given by Sum(L[i]R[i], i=1..n), where L (R) is the left
(right) inversion vector of p, and L and R are related by R[i] + i = p[i] + L[i]; the
references contain formulas and generating functions for the first few columns, some of them
only conjectured.

Formalization notes:
* The formulas for the first columns that the passage calls conjectured are not stated in the
  entry, so they cannot be formalized; this statement formalizes the two explicit claims of
  the passage, for every n and every permutation p of [n].
* [n] is modelled by `Fin n`, a permutation by `Equiv.Perm (Fin n)`; position i and value p(i)
  of the entry are `i.val + 1` and `(p i).val + 1`.
* An occurrence of 321 in p is a triple of positions i < j < k with p(i) > p(j) > p(k).
* The left inversion vector: L[i] = number of positions j < i with p(j) > p(i).
  The right inversion vector: R[i] = number of positions j > i with p(j) < p(i).
-/

namespace OMA.S_oeis_a138159

/-- The number of occurrences of the pattern 321 in `p`. -/
def occ321 {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun t : Fin n × Fin n × Fin n =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ p t.2.2 < p t.2.1 ∧ p t.2.1 < p t.1)).card

/-- The left inversion vector: the number of positions to the left of `i` with a larger value. -/
def L {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => j < i ∧ p i < p j)).card

/-- The right inversion vector: the number of positions to the right of `i` with a smaller
value. -/
def R {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => i < j ∧ p j < p i)).card

/-- The number of 321-patterns of p is Sum(L[i]R[i]), and R[i] + i = p[i] + L[i] (positions and
values counted from 1). -/
theorem main : ∀ (n : ℕ) (p : Equiv.Perm (Fin n)),
    occ321 p = ∑ i, L p i * R p i ∧
      ∀ i : Fin n, R p i + (i.val + 1) = ((p i).val + 1) + L p i := by
  sorry

end OMA.S_oeis_a138159
