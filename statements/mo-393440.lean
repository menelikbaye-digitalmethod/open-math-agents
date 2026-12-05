import Mathlib

/-!
# Symbol sets of contiguous substrings of a string using every symbol

For a string s of length n over an alphabet of m symbols in which every symbol occurs, f sends a
contiguous substring (including the empty one) to the set of symbols it contains, and the question
asks for the maximum cardinality of the image of f for fixed m and n; for m = n it recalls the
value 1 + n(n+1)/2. We formalize only small cases (1 <= m <= n <= 4): the maximum, over all
surjective strings s : Fin n -> Fin m, of the number of distinct symbol sets of substrings
`s[i..j)` with 0 <= i <= j <= n, is 2 (m = 1), 4 (m = 2), 7, 8 (m = 3, n = 3, 4) and 11
(m = n = 4); in particular 1 + n(n+1)/2 for m = n.

Source: https://mathoverflow.net/questions/393440
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_393440

/-- The set of symbol sets of contiguous substrings `s[i..j)` (`0 ≤ i ≤ j ≤ n`, empty one included). -/
def subsets {m n : ℕ} (s : Fin n → Fin m) : Finset (Finset (Fin m)) :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p => p.1 ≤ p.2).image fun p =>
    Finset.univ.filter fun a : Fin m => ∃ k : Fin n, p.1 ≤ k.val ∧ k.val < p.2 ∧ s k = a

/-- The maximum image size over strings using each of the `m` symbols at least once. -/
def best (m n : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin n → Fin m => ∀ a : Fin m, ∃ k, s k = a).sup
    fun s => (subsets s).card

theorem main :
    (best 1 1 = 2 ∧ best 1 2 = 2 ∧ best 1 3 = 2 ∧ best 1 4 = 2) ∧
    (best 2 2 = 4 ∧ best 2 3 = 4 ∧ best 2 4 = 4) ∧
    (best 3 3 = 7 ∧ best 3 4 = 8) ∧ best 4 4 = 11 := by
  sorry

end OMA.S_mo_393440
