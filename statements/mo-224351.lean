import Mathlib

/-!
# Simsun (Andre) permutation numbers: the stated factorial identity

Source: https://mathoverflow.net/questions/224351
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The numbers c_{n,k} are defined by c_{n,0} = 1 (n >= 1),
c_{n,k} = (k+1) c_{n-1,k} + (n-2k+1) c_{n-1,k-1} for 1 <= k <= floor(n/2), and
c_{n,k} = 0 for k > floor(n/2). The question states as known the identity
sum_{k=0}^{p} c_{2p,k} 2^(2p-k) = (2p+1)!. We formalize this identity only for
the finite range p = 1, ..., 12 (the general identity and the question's actual
problem, bounding the weighted sum A_p, are not formalized). In the Lean
definition `c 0 k = 0` is a harmless placeholder since n = 0 is never used
(c_{1,0} = 1 is covered by the case k = 0).
-/

namespace OMA.S_mo_224351

/-- The recurrence from the question; `c n k` is c_{n,k}. -/
def c : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 =>
      if (n + 1) / 2 < k + 1 then 0
      else (k + 2) * c n (k + 1) + (n + 1 - 2 * (k + 1) + 1) * c n k

theorem main : ∀ p : ℕ, 1 ≤ p → p ≤ 12 →
    ∑ k ∈ Finset.range (p + 1), c (2 * p) k * 2 ^ (2 * p - k) = (2 * p + 1).factorial := by
  sorry

end OMA.S_mo_224351
