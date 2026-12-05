import Mathlib

/-!
# OEIS A023634: Dekking's conjecture that s(3n) - s(3n-1), s = A023633, is the fixed point of the morphism 2 -> 5, 4 -> 422, 5 -> 5222

Source: https://oeis.org/A023634 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A023634: s(3n)-s(3n-1), where s( ) is sequence A023633.
(Clark Kimberling; offset 1; data 4, 2, 2, 5, 5, 5, 2, 2, 2, 5, 2, 2, 2, 5, 2, 2, 2, 5, 5, 5, 5, ...)
Entry A023633 (offset 1; data 1, 2, 6, 7, 8, 10, 11, 12, 14, 15, 16, 21, ...):
  a(n) = c([ n/3 ]) + n, with a(1) = 1, a(2) = 2, c = complement to a.
The conjecture, as the entry gives it:
  From Michel Dekking, Sep 15 2022: Let (c(n): n>=0) = 0,3,4,5,9,13,17,... be the complement of A023633, and let (b(n)) be the sequence of first differences of (c(n)). Then one sees directly from the definition of A023633 that a(n) = b(n) + 1 for all n. Conjecture: (a(n)) is fixed point of the morphism 2->5, 4->422, 5->5222, and so (b(n)) is fixed point of the morphism 1->4, 3->311, 4->4111.

Formalization notes:
* A023633 is defined in its entry by a property, not by a formula: s(1) = 1, s(2) = 2,
  s(n) = c(floor(n/3)) + n for n >= 3, where c(1) < c(2) < ... lists the positive integers that
  are not terms of s. `IsA023633 s c` says exactly this about a pair of sequences (offset 1; the
  values `s 0` and `c 0` are not used by it). The theorem is stated for every such pair; it does
  not assert that such a pair exists (the entry's data is the beginning of one: 3, 4, 5, 9 are
  the first numbers missing from 1, 2, 6, 7, 8, 10, 11, 12, ..., and 6 = 3 + 3, 10 = 4 + 6).
* a(n) = s(3n) - s(3n-1) for n >= 1, computed in the integers.
* b(n) = c(n) - c(n-1) for n >= 1 with Dekking's convention c(0) = 0, computed in the integers.
* "Fixed point of the morphism": the infinite word that the morphism generates from the first
  letter of the sequence (4 for a, 3 for b; 4 -> 422 and 3 -> 311 start with their own letter).
  `fixA k` is its letter number k, counted from 0: the k-th letter of the (k+1)-th iterate of
  the morphism on the one-letter word, which is a prefix of the infinite word and longer than k.
  The claim is a(n) = letter number n - 1 for every n >= 1, and the same for b.
* Both halves of Dekking's sentence are stated: the one for a and the one for b.
* The proof file proves the entry's first listed terms a(1) = 4, a(2) = 2, a(3) = 2, a(4) = 5
  for every such pair as controls.
-/

namespace OMA.S_oeis_a023634

/-- `s` is A023633 and `c` is its complement, both with offset 1: s(1) = 1, s(2) = 2,
s(n) = c(floor(n/3)) + n for n >= 3, and c lists in increasing order the positive integers that
are not terms of s. -/
def IsA023633 (s c : ℕ → ℕ) : Prop :=
  s 1 = 1 ∧ s 2 = 2 ∧ (∀ n, 3 ≤ n → s n = c (n / 3) + n) ∧
    (∀ m n, 1 ≤ m → m < n → c m < c n) ∧
    (∀ x, (∃ m, 1 ≤ m ∧ c m = x) ↔ (1 ≤ x ∧ ∀ n, 1 ≤ n → s n ≠ x))

/-- The morphism 2 -> 5, 4 -> 422, 5 -> 5222, applied to a finite word. -/
def morA (w : List ℕ) : List ℕ :=
  w.flatMap fun x => if x = 2 then [5] else if x = 4 then [4, 2, 2] else if x = 5 then [5, 2, 2, 2] else []

/-- Letter number `k` (from 0) of the fixed point of `morA` that starts with 4. -/
def fixA (k : ℕ) : ℕ := (morA^[k + 1] [4]).getD k 0

/-- The morphism 1 -> 4, 3 -> 311, 4 -> 4111, applied to a finite word. -/
def morB (w : List ℕ) : List ℕ :=
  w.flatMap fun x => if x = 1 then [4] else if x = 3 then [3, 1, 1] else if x = 4 then [4, 1, 1, 1] else []

/-- Letter number `k` (from 0) of the fixed point of `morB` that starts with 3. -/
def fixB (k : ℕ) : ℕ := (morB^[k + 1] [3]).getD k 0

/-- Dekking's conjecture: a(n) = s(3n) - s(3n-1) is the fixed point of 2 -> 5, 4 -> 422,
5 -> 5222, and b(n) = c(n) - c(n-1) (with c(0) = 0) is the fixed point of 1 -> 4, 3 -> 311,
4 -> 4111. -/
theorem main : ∀ s c : ℕ → ℕ, IsA023633 s c →
    (∀ n : ℕ, 1 ≤ n → (s (3 * n) : ℤ) - (s (3 * n - 1) : ℤ) = (fixA (n - 1) : ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (c n : ℤ) - (if n = 1 then (0 : ℤ) else (c (n - 1) : ℤ)) = (fixB (n - 1) : ℤ)) := by
  sorry

end OMA.S_oeis_a023634
