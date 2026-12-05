import Mathlib

/-!
# Initial 2^(n+1) bits of the concatenated de Bruijn sequence contain all n-bit words

Question: does there exist an infinite binary sequence B, efficiently computable and not built by
concatenating de Bruijn sequences, such that for every n the initial 2^(n+1) bits contain every
n-bit word as a contiguous subword? The asker gives as an example of a sequence with the first two
properties the concatenation 01 0011 00010111 0000100110101111 ... of lexicographically first
binary de Bruijn sequences of orders 1, 2, 3, 4, ...

Formalized here: only the explicit prefix of the example displayed in the question (the first 30
bits written there, `exampleBits`), and the property for n = 1, 2, 3: every word w of length n
occurs as a contiguous subword of the first 2^(n+1) bits. The existence question, the general n
(n = 4 needs bits beyond the 30 displayed) and the infinite sequence are NOT formalized.

Source: https://mathoverflow.net/questions/455218
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_455218

/-- The first 30 bits of the example in the question: 01 0011 00010111 0000100110101111. -/
def exampleBits : List ℕ :=
  [0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1]

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∀ w : Fin n → Fin 2,
    ∃ i ∈ Finset.range (2 ^ (n + 1) - n + 1),
      ∀ j : Fin n, exampleBits.getD (i + j) 0 = (w j : ℕ) := by sorry

end OMA.S_mo_455218
