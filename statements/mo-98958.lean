import Mathlib

/-!
# Cayley digraphs of Z/nZ with a subgroup as connection set are not invertible

Source: https://mathoverflow.net/questions/98958
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For `G = Z/nZ` and a nonempty `S ⊆ G` the question considers the Cayley digraph with edges
`g → g + s` (`s ∈ S`) and its adjacency matrix `A_S`; `S` is called good if `A_S` is invertible.
The question remarks: "if `S` is a proper subgroup of `G`, then it is easy to see that `S` is not
good".

What is formalized: for every `n ≥ 1` and every NONTRIVIAL additive subgroup `H` of `ZMod n`
(proper or not), the complex adjacency matrix of the Cayley digraph of `ZMod n` with respect to
`S = H` (entry `(g, h)` is `1` iff `h - g ∈ H`) has determinant `0`, i.e. is not invertible.
The trivial subgroup is excluded because `S = {0}` gives the identity matrix, which is invertible
(so the remark needs `S ≠ {0}`, a case the question tacitly ignores).
What is NOT formalized: the Fourier-analytic criterion, the prime-`n` claim, and the main
question about unambiguous sums.
-/

namespace OMA.S_mo_98958

theorem main : ∀ (n : ℕ) [NeZero n] (H : AddSubgroup (ZMod n)), H ≠ ⊥ →
    letI := Classical.decPred (· ∈ H)
    (Matrix.of fun g h : ZMod n => if h - g ∈ H then (1 : ℂ) else 0).det = 0 := by
  sorry

end OMA.S_mo_98958
