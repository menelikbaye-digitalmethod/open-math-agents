import Mathlib

/-!
# A066400: Smallest values of t arising in R. L. Graham's sequence (A006255).

Source: https://oeis.org/A066400
Credit: @jsnider3

Formalizes the conjecture of Peter Kagey (Oct 25 2016) recorded in A066400:
It is conjectured that 2 never appears in this sequence. a(n) = 2 if and only if
A006255(n) = A072905(n).

Conventions:
* A006255(n) (R. L. Graham's sequence) is the smallest m for which there is a sequence
  n = b_1 < b_2 < ... < b_t = m such that b_1*b_2*...*b_t is a perfect square. A strictly increasing
  sequence is the same as a finite set S of integers with least element n and greatest element m:
  `IsGrahamSet n m S`. For a square n the set {n} works (t = 1, m = n); otherwise {n, 4n} works, so
  `G n` (A006255) is attained.
* A066400(n) is the smallest t that occurs for m = A006255(n): `t n` is the least card of a set S
  with `IsGrahamSet n (G n) S`.
* Both sequences have offset 1, and the conjecture is stated for all n >= 1. (A GF(2) linear-algebra
  computation of A006255 reproduced its listed terms 1, 6, 8, 4, 10, 12, ... and found no n <= 3000
  with t(n) = 2, i.e. with n non-square and n * A006255(n) a square.) The second sentence of the
  comment is the reformulation by A072905 and is not stated separately.
-/

namespace OMA.S_oeis_a066400

/-- S is the set of terms of a sequence n = b_1 < ... < b_t = m whose product is a square. -/
def IsGrahamSet (n m : ℕ) (S : Finset ℕ) : Prop :=
  n ∈ S ∧ m ∈ S ∧ S ⊆ Finset.Icc n m ∧ IsSquare (∏ i ∈ S, i)

/-- A006255: R. L. Graham's sequence. -/
noncomputable def G (n : ℕ) : ℕ := sInf {m : ℕ | ∃ S : Finset ℕ, IsGrahamSet n m S}

/-- A066400: the smallest t arising for A006255(n). -/
noncomputable def t (n : ℕ) : ℕ := sInf {k : ℕ | ∃ S : Finset ℕ, IsGrahamSet n (G n) S ∧ S.card = k}

/-- Kagey's conjecture recorded in A066400: 2 never appears. -/
theorem main : ∀ n : ℕ, 1 ≤ n → t n ≠ 2 := by
  sorry

end OMA.S_oeis_a066400
