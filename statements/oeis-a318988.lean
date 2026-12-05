import Mathlib

/-!
# A318988: at most three consecutive tetrahedral numbers share a totient value

Source: https://oeis.org/A318988
Credit: @max-otc

Conjecture: no totient value has four consecutive tetrahedral numbers among its inverses.
Equivalently, there is no k with φ(T k) = φ(T (k+1)) = φ(T (k+2)) = φ(T (k+3)),
where T k = C(k+2, 3) is the k-th tetrahedral number (A000292).
Convention: k ≥ 1, so the tetrahedral number 0 is excluded.
-/

namespace OMA.S_oeis_a318988

/-- The k-th tetrahedral number k(k+1)(k+2)/6 = C(k+2,3). -/
def tet (k : ℕ) : ℕ := Nat.choose (k + 2) 3

theorem main : ¬ ∃ k : ℕ, 1 ≤ k ∧
    Nat.totient (tet k) = Nat.totient (tet (k + 1)) ∧
    Nat.totient (tet (k + 1)) = Nat.totient (tet (k + 2)) ∧
    Nat.totient (tet (k + 2)) = Nat.totient (tet (k + 3)) := by
  sorry

end OMA.S_oeis_a318988
