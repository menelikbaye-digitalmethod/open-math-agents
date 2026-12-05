import Mathlib

/-!
# OEIS A332784: equally spaced multiset permutations with nonincreasing gaps

Source: https://oeis.org/A332784
Credit: Sudharsan Rajendiran

A332784(n) (offset 2) is the number of permutations of the multiset {n 1's, n 2's, ..., n n's}
such that, for each k, the n copies of k are equally spaced with exactly b(k) entries skipped
between consecutive copies, and b(1) >= b(2) >= ... >= b(n). The entry (Seiichi Manyama, Feb 2020)
conjectures a(n) = A332783(n) + (n-1)!, where A332783(n) (offset 1) is the same count for the
multiset with n+1 copies of each of 1..n.

Reading chosen (the entry's worked examples for n = 2, 3 and its Ruby program confirm it): the
positions of the copies of k form an arithmetic progression with common difference b(k) + 1.

Conventions: `cnt c n` counts words `w : Fin (c * n) → Fin n` (letter `v` stands for the number
`v + 1`) for which there is a gap function `b : Fin n → ℕ`, antitone (so b(1) >= b(2) >= ...), such
that for every letter `v` there is a start `s` with the positions of `v` being exactly
`s, s + (b v + 1), ..., s + (c - 1) * (b v + 1)`, all inside the word. Then
A332784(n) = `cnt n n` and A332783(n) = `cnt (n + 1) n`.
-/

namespace OMA.S_oeis_a332784

/-- The word `w` has, for every letter, `c` equally spaced occurrences with gap `b v` skipped
entries, and the gaps are nonincreasing in the letter. -/
def Good (c n : ℕ) (w : Fin (c * n) → Fin n) : Prop :=
  ∃ b : Fin n → ℕ, Antitone b ∧ ∀ v : Fin n, ∃ s : ℕ,
    (∀ j < c, s + j * (b v + 1) < c * n) ∧
      ∀ i : Fin (c * n), w i = v ↔ ∃ j < c, i.val = s + j * (b v + 1)

/-- Number of permutations of {c 1's, ..., c n's} with equally spaced copies of each letter and
nonincreasing gaps b(1) >= ... >= b(n). -/
noncomputable def cnt (c n : ℕ) : ℕ :=
  Set.ncard {w : Fin (c * n) → Fin n | Good c n w}

/-- A332784(n) = cnt n n (offset 2). -/
noncomputable def a (n : ℕ) : ℕ := cnt n n

/-- A332783(n) = cnt (n + 1) n (offset 1). -/
noncomputable def a332783 (n : ℕ) : ℕ := cnt (n + 1) n

/-- Conjecture: a(n) = A332783(n) + (n-1)! for n >= 2. -/
theorem main : ∀ n : ℕ, 2 ≤ n → a n = a332783 n + Nat.factorial (n - 1) := by
  sorry

end OMA.S_oeis_a332784
