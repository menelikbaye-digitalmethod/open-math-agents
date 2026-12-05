import Mathlib

/-!
# Weighted Hamming distance

Source: https://mathoverflow.net/questions/38221
Credit: @zarnab222-dev

For binary strings of length n with Hamming distance d, d(x,A) = min over y in A of d(x,y), the
r-fold boundary of A is the set of x with 0 < d(x,A) <= r, and B(p) is the set of strings at
distance at most p from the zero string. The source asserts: the r-fold boundary of B(p) is just
the set B(p+r) minus B(p), which then has cardinality C(n,p+1) + ... + C(n,p+r). Stated here for
all n, p, r. Convention: a binary string is identified with the set of positions where it is 1
(a finset of Fin n), so the Hamming distance is the size of the symmetric difference and the
distance to the zero string is the size of the set; since B(p) is nonempty, 0 < d(x,A) <= r is
written as: d(x,y) > 0 for all y in A, and d(x,y) <= r for some y in A.
-/

namespace OMA.S_mo_38221

/-- Hamming distance between strings, given by their sets of 1-positions. -/
def dist {n : ℕ} (x y : Finset (Fin n)) : ℕ := (symmDiff x y).card

/-- The Hamming ball B(p) around the zero string. -/
def ball (n p : ℕ) : Finset (Finset (Fin n)) := Finset.univ.filter (fun x => x.card ≤ p)

/-- The r-fold boundary of a nonempty set A of strings. -/
def boundary (n : ℕ) (A : Finset (Finset (Fin n))) (r : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun x => (∀ y ∈ A, 0 < dist x y) ∧ ∃ y ∈ A, dist x y ≤ r)

theorem main : ∀ n p r : ℕ,
    boundary n (ball n p) r = ball n (p + r) \ ball n p ∧
    (boundary n (ball n p) r).card = ∑ i ∈ Finset.Ioc p (p + r), n.choose i := by
  sorry

end OMA.S_mo_38221
