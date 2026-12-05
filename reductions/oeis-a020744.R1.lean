import OMAStatements.S_oeis_a020744

-- Credit: @arssshi

/-!
# OEIS A020744: the Pisot sequence T(8, 10)

The initial terms are 8 and 10. If two successive terms are `x = 8 + 2*n` and
`x + 2`, then `(x + 2)^2 = x*(x + 4) + 4`. Since `4 < x`, the floor quotient
is `x + 4`. Two-step induction therefore gives `tSeq n = 8 + 2*n` for all `n`.
Every term is even. The first is `8 = 2 + 2 + 2 + 2`. At index `n ≥ 1`,
`tSeq n - 3 = 5 + 2*n` is odd and at least 7. By Helfgott's theorem it is a
sum of three primes; adding the prime 3 gives exactly four.

[OEIS A020744](https://oeis.org/A020744) lists the closed form and describes
the four-prime property as conjectural in a 2012 comment. The external input
`H2` is H. A. Helfgott, [The ternary Goldbach problem, Theorem 1.1.1](https://arxiv.org/abs/1501.05438).
His [earlier paper, Corollary 1.1](https://arxiv.org/abs/1312.7748), already
uses the subtraction of 3 for even integers greater than 8. `closedForm`
discharges `H1`; `of_ternaryGoldbach` consequently requires only `H2`.
-/

namespace OMA.R_oeis_a020744_R1

open OMA.S_oeis_a020744 (tSeq)

def H1 : Prop := ∀ n : ℕ, tSeq n = 8 + 2 * n

/-- Helfgott's ternary Goldbach theorem, with repetitions allowed. -/
def H2 : Prop := ∀ m : ℕ, 5 < m → Odd m →
  ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ m = p + q + r

theorem floor_step (x : ℕ) (hx : 4 < x) : (x + 2) ^ 2 / x = x + 4 := by
  rw [show (x + 2) ^ 2 = 4 + x * (x + 4) by ring,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem closedForm : H1 := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n hn hn₁ =>
    rw [tSeq, hn₁, hn, show 8 + 2 * (n + 1) = (8 + 2 * n) + 2 by omega,
      floor_step _ (by omega)]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a020744.main := by
  intro hClosed weakGoldbach n
  rw [hClosed n]
  refine ⟨⟨4 + n, by omega⟩, ?_⟩
  cases n with
  | zero => exact ⟨2, 2, 2, 2, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, rfl⟩
  | succ k =>
    obtain ⟨p, q, r, hp, hq, hr, hsum⟩ :=
      weakGoldbach (7 + 2 * k) (by omega) ⟨k + 3, by omega⟩
    exact ⟨p, q, r, 3, hp, hq, hr, Nat.prime_three, by omega⟩

theorem of_ternaryGoldbach (weakGoldbach : H2) : type_of% @OMA.S_oeis_a020744.main :=
  main closedForm weakGoldbach

end OMA.R_oeis_a020744_R1
