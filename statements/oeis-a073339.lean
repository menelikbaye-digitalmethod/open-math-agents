import Mathlib

/-!
# A073339: Define b(k) by the recursion b(1)=n, b(k+1)=b(k)-trunc(k/b(k)), where trunc(x) is floor(x) for x>=0, ceiling(x) for x<0. Sequence gives the value a(n) such that b(a(n))=0; if k>a(n) then b(k) is undefined.

Source: https://oeis.org/A073339
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A073339 (Benoit Cloitre, Aug 25 2002), second sentence
of the comment: By definition a(n)>n. Conjecture: a(n) is always defined.

Conventions:
* The sequence has offset 1 (data 2, 5, 5, 69, 69, 12, 69, 69, 69, 29, 69, 19, ...).
* b n k is b(k) for the starting value n (k >= 1), computed in `ℤ`; the junk value b n 0 = 0 is
  never used. trunc(k/b(k)) is the truncated integer quotient `Int.tdiv` (rounding toward zero),
  which is floor for nonnegative and ceiling for negative quotients.
* `a(n) is always defined` says that for every n >= 1 some k >= 1 has b(k) = 0 (the first such k
  is a(n); the recursion is only used up to that point, so later values, where Lean divides by
  zero, are irrelevant).
-/

namespace OMA.S_oeis_a073339

/-- b n k = b(k) of A073339 for the start b(1) = n (b n 0 = 0 is a junk value). -/
def b (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => n
  | (k + 2) => b n (k + 1) - Int.tdiv ((k + 1 : ℕ) : ℤ) (b n (k + 1))

/-- The conjecture recorded in A073339. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ b n k = 0 := by
  sorry

end OMA.S_oeis_a073339
