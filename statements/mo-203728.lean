import Mathlib

/-!
# Expected number of left-to-right minima of a random permutation is the harmonic number

The question recalls that for a uniformly random permutation of {1, ..., n}, the expected
number l_1 of left-to-right minima is the harmonic number H_n (and then asks about
E[max(l_1, ..., l_n)], which is NOT formalized here). This file formalizes only the recalled fact
for the cases n = 1, ..., 5: the sum over all permutations of Fin n of the number of left-to-right
minima (positions i with sigma i < sigma j for every j < i) equals n! * H_n, i.e. the average
over the n! permutations is H_n.

Source: https://mathoverflow.net/questions/203728
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_203728

/-- Number of left-to-right minima of `σ`: positions `i` with `σ i < σ j` for all `j < i`. -/
def lrm {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => ∀ j : Fin n, j < i → σ i < σ j)).card

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 5 →
    (∑ σ : Equiv.Perm (Fin n), (lrm σ : ℚ)) =
      (n.factorial : ℚ) * ∑ k ∈ Finset.range n, (1 : ℚ) / (k + 1) := by sorry

end OMA.S_mo_203728
