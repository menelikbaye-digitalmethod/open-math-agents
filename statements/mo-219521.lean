import Mathlib

/-!
# De Bruijn sequence inside De Bruijn sequence

The question asks for the slowest growing sequence `n₁ < n₂ < ⋯` such that a single binary sequence
`b₁b₂⋯` has, for every `i`, its prefix `b₁⋯b_{2^{nᵢ}}` equal to a binary De Bruijn sequence of index `nᵢ`.
Formalized here: consecutive indices are impossible from the start, since no binary sequence has its
prefixes of lengths 2, 4 and 8 De Bruijn of indices 1, 2 and 3; while indices 1, 2 and 4 can be nested.

Source: https://mathoverflow.net/questions/219521
-/

namespace OMA.S_mo_219521

/-- The prefix of length `2 ^ n` of `b`, read as a circular word, is a binary De Bruijn sequence of index `n`:
its `2 ^ n` cyclic windows of length `n` are pairwise different, so each binary `n`-tuple occurs exactly once. -/
def IsDeBruijn (n : ℕ) (b : ℕ → Bool) : Prop :=
  Function.Injective fun i : Fin (2 ^ n) => fun j : Fin n => b ((i.val + j.val) % 2 ^ n)

theorem main :
    (¬ ∃ b : ℕ → Bool, IsDeBruijn 1 b ∧ IsDeBruijn 2 b ∧ IsDeBruijn 3 b) ∧
    (∃ b : ℕ → Bool, IsDeBruijn 1 b ∧ IsDeBruijn 2 b ∧ IsDeBruijn 4 b) := by
  sorry

end OMA.S_mo_219521
