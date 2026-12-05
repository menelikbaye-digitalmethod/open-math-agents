import Mathlib

/-!
# Prime-sum orderings of 1, ..., n

Source: https://mathoverflow.net/questions/241602
Credit: @MBMMurad

Question: are there infinitely many n such that the numbers 1, ..., n (each exactly once) can be
arranged in a row so that every two adjacent numbers have a prime sum? The asker stresses that,
unlike the related circular question, the first and last entries are not adjacent. We state the
positive answer.

An arrangement is a list `xs` that is a permutation of `List.range' 1 n = [1, ..., n]`; the sums of
adjacent entries are the entries of `List.zipWith (· + ·) xs xs.tail`. The case n = 1 (no adjacent
pairs) is allowed; it does not affect infinitude. The asker's example: 1, 4, 3, 2, 5, 6 for n = 6.
-/

namespace OMA.S_mo_241602

/-- `xs` lists 1, ..., n in some order, and every two adjacent entries have a prime sum. -/
def Good (n : ℕ) (xs : List ℕ) : Prop :=
  xs.Perm (List.range' 1 n) ∧
    ∀ s ∈ List.zipWith (fun x y : ℕ => x + y) xs xs.tail, Nat.Prime s

/-- Infinitely many n admit such an arrangement of 1, ..., n. -/
theorem main : Set.Infinite {n : ℕ | 0 < n ∧ ∃ xs : List ℕ, Good n xs} := by
  sorry

end OMA.S_mo_241602
