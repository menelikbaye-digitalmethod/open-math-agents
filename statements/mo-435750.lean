import Mathlib

/-!
Multisets drawn from a subset of a prime field have equidistributed sums
when the multiset size is larger than the complement size and smaller than the prime.
Source: https://mathoverflow.net/questions/435750
-/

namespace OMA.S_mo_435750

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (k : ℕ),
      p - A.card < k → k < p → ∀ s : ZMod p,
        p * ((A.sym k).filter (fun m => m.val.sum = s)).card =
          Nat.choose (k + A.card - 1) k := by sorry

end OMA.S_mo_435750
