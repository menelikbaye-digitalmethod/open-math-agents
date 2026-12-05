import Mathlib

/-!
# Subset sums modulo n in the coprime case

Source: https://arxiv.org/abs/2603.15830 (Necklaces, subset sums, and cyclic permutations)

The paper counts the k-element subsets of {1, 2, ..., n} whose element sum is congruent to r
modulo n and compares this number with the number of binary necklaces of length n with k ones
(subject to periodicity conditions depending on r), describing exactly when the two agree.
This file states the case in which n and k are coprime. There every necklace of length n with
k ones has trivial rotation stabilizer, so the number of such necklaces is C(n, k) / n, and the
periodicity conditions are vacuous. The statement says that, for every residue r, the number of
k-element subsets of {1, ..., n} whose sum is congruent to r modulo n equals C(n, k) / n,
written without division as n times the count equals C(n, k).
-/

namespace OMA.S_arxiv_2603_15830

theorem main : ∀ n k r : ℕ, 0 < n → Nat.Coprime n k →
    n * (((Finset.Icc 1 n).powersetCard k).filter
        (fun S => S.sum id ≡ r [MOD n])).card = n.choose k := by
  sorry

end OMA.S_arxiv_2603_15830
