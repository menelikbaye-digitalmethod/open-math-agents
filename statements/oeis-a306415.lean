import Mathlib

/-!
# A306415: Numbers k such that A179682(k) <> A033996(k)

Source: https://oeis.org/A306415

Conjecture (from the entry, %C line):
"Conjecture: every member of the sequence is a member of A033996 or is A179682(k) for some k
in the sequence."

Formalization notes.
* `T i = i*(i+1)/2` is the i-th triangular number A000217 (the division is exact).
* A179682(n) (offset 0): least integer k greater than n such that t(k)*t(n) is a perfect
  square. Written as `sInf` of that set; the set is nonempty since k = 4n(n+1) works.
  The definition reproduces A179682(0..8) = 1, 8, 24, 48, 80, 120, 168, 224, 49.
* A033996(n) = 8 * t(n) = 4n(n+1) (8 times triangular numbers).
* A306415 is the set of k >= 0 with A179682(k) <> A033996(k); the data start with 0, as here.
* The conjecture: for every member m there is i with m = A033996(i), or there is a member k
  with m = A179682(k).
-/

namespace OMA.S_oeis_a306415

/-- Triangular numbers A000217. -/
def T (i : ℕ) : ℕ := i * (i + 1) / 2

/-- A179682(n): least k > n such that T(k) * T(n) is a perfect square. -/
noncomputable def A179682 (n : ℕ) : ℕ := sInf {k : ℕ | n < k ∧ IsSquare (T k * T n)}

/-- A033996(n) = 8 * T(n). -/
def A033996 (n : ℕ) : ℕ := 8 * T n

/-- Membership in A306415. -/
def InSeq (k : ℕ) : Prop := A179682 k ≠ A033996 k

theorem main : ∀ m : ℕ, InSeq m →
    (∃ i : ℕ, m = A033996 i) ∨ (∃ k : ℕ, InSeq k ∧ m = A179682 k) := by
  sorry

end OMA.S_oeis_a306415
