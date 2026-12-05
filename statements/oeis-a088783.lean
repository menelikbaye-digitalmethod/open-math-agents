import Mathlib

/-!
# A088783: `n` such that `10 * n^k + 1` is composite for all `k > 0`

Source: https://oeis.org/A088783
Credit: @gaudinfrederic

Definition (OEIS): "Numbers n such that 10*n^k + 1 is composite for
all k > 0" — the generalized Sierpiński numbers base `10` of the
second kind.

Comments (verbatim in the entry): "A prime 10*173^k+1 is now known
(for k=264234, see link). The next blocker is 10*185^k+1 (is 10 a
base-185 Sierpiński number?)" (J. Stig Nielsen) and "10*185^k+1 is
composite for all k <= 10^6" (E. Chen).

`main` states the open question verbatim: `185` is a term, i.e.
`10 * 185^k + 1` is composite for every `k ≥ 1`.

## Encoding

* Composite means not prime (`Nat.Prime` is false for `0` and `1`,
  and `10 * 185^k + 1 ≥ 2` anyway).
-/

namespace OMA.S_oeis_a088783

/-- The open question recorded in A088783: `10` is a generalized
Sierpiński number base `185` — `10 * 185^k + 1` is composite for
every `k ≥ 1`. -/
theorem main :
    ∀ k : ℕ, 1 ≤ k → ¬ Nat.Prime (10 * 185 ^ k + 1) := by
  sorry

end OMA.S_oeis_a088783
