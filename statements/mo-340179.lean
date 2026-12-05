import Mathlib

/-!
# Holeyness of permutations: small cases of the count of permutations with D(pi) <= k

For S a subset of [n], delta(S) is the number of m in S with m+1 not in S, and the holeyness of a
permutation pi is D(pi) = max over S of (delta(pi(S)) - delta(S)).  The question asks for the number
of permutations of [n] with D(pi) <= k.  We formalize only the small cases n = 1..5, k = 0 and k = 1:
the number of permutations of Fin n (as [n]) with delta(pi(S)) <= delta(S) + k for every subset S
(equivalently D(pi) <= k) is 1, 2, 2, 2, 2 for k = 0 and 1, 2, 6, 24, 84 for k = 1.

Source: https://mathoverflow.net/questions/340179
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_340179

/-- `delta S` = number of `m ∈ S` with `m + 1 ∉ S` (elements of `Fin n` read as `0..n-1`). -/
def delta {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  (S.filter fun m => ∀ m' ∈ S, m'.val ≠ m.val + 1).card

/-- Number of permutations `π` with `D(π) ≤ k`, i.e. `δ(π S) ≤ δ(S) + k` for every subset `S`. -/
def countD (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
    ∀ S : Finset (Fin n), delta (S.map π.toEmbedding) ≤ delta S + k).card

theorem main :
    (countD 1 0 = 1 ∧ countD 2 0 = 2 ∧ countD 3 0 = 2 ∧ countD 4 0 = 2 ∧ countD 5 0 = 2) ∧
    (countD 1 1 = 1 ∧ countD 2 1 = 2 ∧ countD 3 1 = 6 ∧ countD 4 1 = 24 ∧ countD 5 1 = 84) := by
  sorry

end OMA.S_mo_340179
