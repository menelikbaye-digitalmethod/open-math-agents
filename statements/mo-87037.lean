import Mathlib

/-!
# Expanding sets in cyclic group of prime order
A sequence of sets `S_1, ..., S_k` is called expanding if each `S_i` contains an element not
covered by `S_1, ..., S_{i-1}`. The question states as an easy fact that for every
(nonempty) `A ⊆ C_p`, `C_p = ZMod p`, there are at least `p / |A|` translates `A + a_1, ..., A + a_k`
forming an expanding sequence. This file formalizes exactly that stated easy fact, in the form:
there are `k` with `p ≤ k * |A|` and elements `a_0, ..., a_{k-1}` of `ZMod p` such that for every
`i < k` the translate `A + a_i` contains an element lying in none of the earlier translates
`A + a_j`, `j < i`. The improvement to `p log |A| / |A|` asked in the question is not
formalized.

Source: https://mathoverflow.net/questions/87037

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_87037

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), A.Nonempty →
      ∃ (k : ℕ) (a : ℕ → ZMod p), p ≤ k * A.card ∧
        ∀ i < k, ∃ x ∈ A, ∀ j < i, x + a i ∉ A.image (fun y => y + a j) := by sorry

end OMA.S_mo_87037
