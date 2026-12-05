import Mathlib

/-!
# A082184: The a(n)-th triangular number is the sum of the n-th triangular number and the smallest triangular number possible

Source: https://oeis.org/A082184

Conjecture (from the entry): "a(n) is triangular if n+1 is triangular. Conjectures: partial
maxima of sequence are at index i with value from A068195 and also a(i) - A082183(i) = 1,
where i is in A068194."

Formalization notes.
* `T n = n(n+1)/2` is the n-th triangular number (the division is exact).
* A082183(n) (offset 2): the smallest k > 0 such that T(n) + T(k) = T(m) for some m; here
  `c n`, the infimum of that set. A082184(n) (offset 2): the index m of the triangular number
  T(n) + T(A082183(n)); here `b n`, the infimum of {m | T m = T n + T (c n)}.
  These match the PARI program of the entry, which searches k = 1, 2, ... and prints m.
* A068194: numbers k (k >= 1) for which the only representation of k(k+1)/2 as a sum of 2 or
  more consecutive positive integers is 1+2+...+k. A sum of r >= 2 consecutive positive
  integers starting at j >= 1 is `∑ i ∈ Finset.range r, (j + i)`; `InA068194 k` says every such
  representation of T(k) has j = 1 and r = k.
  A068195: the numbers T(k) with k in A068194.
* A partial maximum of A082184 is an index i >= 2 (the offset) with a(j) < a(i) for all
  2 <= j < i.
* The conjecture is stated as the conjunction of its two claims: every partial maximum of the
  sequence is at an index i in A068194 with value a(i) in A068195; and for i >= 2 in A068194,
  a(i) - A082183(i) = 1 (in the integers).
-/

namespace OMA.S_oeis_a082184

/-- The n-th triangular number. -/
def T (n : ℕ) : ℕ := n * (n + 1) / 2

/-- A082183(n): smallest k > 0 with T(n) + T(k) triangular. -/
noncomputable def c (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ ∃ m, T n + T k = T m}

/-- A082184(n): the index of the triangular number T(n) + T(A082183(n)). -/
noncomputable def b (n : ℕ) : ℕ := sInf {m : ℕ | T n + T (c n) = T m}

/-- A068194: the only representation of T(k) as a sum of at least two consecutive positive
integers is 1 + 2 + ... + k. -/
def InA068194 (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ j r : ℕ, 1 ≤ j → 2 ≤ r → ∑ i ∈ Finset.range r, (j + i) = T k → j = 1 ∧ r = k

/-- A068195: triangular numbers T(k) with k in A068194. -/
def InA068195 (t : ℕ) : Prop := ∃ k, InA068194 k ∧ t = T k

/-- i is the index of a partial maximum of A082184 (offset 2). -/
def IsPartialMax (i : ℕ) : Prop := 2 ≤ i ∧ ∀ j, 2 ≤ j → j < i → b j < b i

theorem main :
    (∀ i, IsPartialMax i → InA068194 i ∧ InA068195 (b i)) ∧
      (∀ i, 2 ≤ i → InA068194 i → (b i : ℤ) - c i = 1) := by
  sorry

end OMA.S_oeis_a082184
