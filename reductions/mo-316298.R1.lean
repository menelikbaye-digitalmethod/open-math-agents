import OMAStatements.S_mo_316298
import Mathlib

/-!
# Reduction mo-316298.R1: `n = x^2 + y^2 + φ(z^2)`, `n ≤ 1000` and the open tail

Z.-W. Sun asks whether every positive integer is `x^2 + y^2 + φ(z^2)` with `x, y ≥ 0` and `z ≥ 1`;
he verified a stronger form for `n ≤ 10^6`, without a proof. The cut separates a verified range, as
the reduction `CollatzConjecture.collatz_conjecture.R2` of this repository (credit @Twalways) does
for the `3x + 1` problem.

* `H1`: `1 ≤ n ≤ 1000`, a finite computation (`z ≤ 13` suffices).
* `H2`: `n > 1000`, the open tail.
-/

-- Reduction mo-316298.R1 of mo-316298
-- Credit: @gitprivclaude

namespace OMA.R_mo_316298_R1

/-- Sun's representation for `1 ≤ n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 1000 →
  ∃ x y z : ℕ, 0 < z ∧ n = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2)

/-- Sun's representation for `n > 1000`: the open tail. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
  ∃ x y z : ℕ, 0 < z ∧ n = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_316298.main := by
  intro h1 h2 n hn
  by_cases c : n ≤ 1000
  · exact h1 n hn c
  · exact h2 n (by omega)

end OMA.R_mo_316298_R1
