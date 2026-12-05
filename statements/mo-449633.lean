import Mathlib

/-!
# Residue of a positive integer for each prime $p\ge 5$

Source: https://mathoverflow.net/questions/449633
Credit: @marcusbuffett

The question (Pablo Spiga) states, from computational evidence: let `n` be a positive integer and
let `k ∈ {1, …, n - 1}` satisfy
* every prime `p ≤ n` has `p ≤ k`, and
* for every prime `p ≥ 5`, the remainder of `k` modulo `p` is at most the remainder of `n`
  modulo `p`.
Then, except for `n = 9`, either there is no such `k`, or `k = n - 1`.

`Admissible n k` collects the hypotheses on the pair `(n, k)`. The statement says that every
admissible pair with `n ≠ 9` has `k = n - 1`, and records that `n = 9` is a genuine exception:
`k = 7` is admissible for `n = 9` and differs from `n - 1 = 8`.
-/

namespace OMA.S_mo_449633

/-- The hypotheses of the question on `n` and `k`: `n` is positive, `1 ≤ k ≤ n - 1`, every prime
at most `n` is at most `k`, and `k % p ≤ n % p` for every prime `p ≥ 5`. -/
def Admissible (n k : ℕ) : Prop :=
  0 < n ∧ 1 ≤ k ∧ k ≤ n - 1 ∧
    (∀ p : ℕ, p.Prime → p ≤ n → p ≤ k) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → k % p ≤ n % p)

theorem main :
    (∀ n k : ℕ, Admissible n k → n ≠ 9 → k = n - 1) ∧ Admissible 9 7 ∧ 7 ≠ 9 - 1 := by
  sorry

end OMA.S_mo_449633
