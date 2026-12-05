import Mathlib

/-!
# One-dimensional simultaneous rank-zero differences
The question counts matrices B for which A₁-B and A₂-B have rank at most
n-1. In dimension one over ℤ/pℤ, rank zero means the entry vanishes: the
count is one when the entries agree and zero otherwise. The theorem covers
all nonzero moduli, including primes.

Source: https://mathoverflow.net/questions/116687
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_116687

theorem main : ∀ (p : ℕ) [NeZero p] (a b : ZMod p),
    (Finset.univ.filter fun x : ZMod p => a-x=0 ∧ b-x=0).card =
      if a=b then 1 else 0 := by sorry

end OMA.S_mo_116687