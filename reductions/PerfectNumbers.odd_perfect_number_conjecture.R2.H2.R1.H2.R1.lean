import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Odd Perfect Numbers: Euler's Factorization Theorem (1747)

`PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R1.H2` asks that every perfect number `n`
not divisible by `105` and not a square is even.

This reduction separates out **Euler's Odd Perfect Number Theorem (1747)**:
every odd perfect number `n` has the canonical Euler factorization
`n = p ^ e * m ^ 2`,
where `p` is a prime with `p ≡ 1 (mod 4)` (the Euler prime), `e ≡ 1 (mod 4)`, `m` is odd,
`1 < m`, and `p ∤ m`.

* `H1` (Euler 1747): Every odd perfect number `n` factors as `p ^ e * m ^ 2` with `p.Prime`,
  `p % 4 = 1`, `e % 4 = 1`, `Odd m`, `1 < m`, and `¬ p ∣ m`.
* `H2`: No integer of Euler form `p ^ e * m ^ 2` (`p.Prime`, `p % 4 = 1`, `e % 4 = 1`, `Odd m`,
  `1 < m`, `¬ p ∣ m`, `¬ 105 ∣ p ^ e * m ^ 2`) is perfect.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1

/-- Euler's Odd Perfect Number Theorem (1747): every odd perfect number has the form
`p ^ e * m ^ 2` with `p` prime, `p ≡ 1 (mod 4)`, `e ≡ 1 (mod 4)`, `m > 1` odd, and `p ∤ m`. -/
def H1 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n →
    ∃ p e m : ℕ, p.Prime ∧ p % 4 = 1 ∧ e % 4 = 1 ∧ Odd m ∧ 1 < m ∧ ¬ p ∣ m ∧
      n = p ^ e * m ^ 2

/-- Open residual: no number of Euler form `p ^ e * m ^ 2` not divisible by `105` is perfect. -/
def H2 : Prop :=
  ∀ p e m : ℕ, p.Prime → p % 4 = 1 → e % 4 = 1 → Odd m → 1 < m → ¬ p ∣ m →
    ¬ 105 ∣ p ^ e * m ^ 2 → ¬ Nat.Perfect (p ^ e * m ^ 2)

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 n hn h105 _
  by_contra hne
  have hodd : Odd n := Nat.not_even_iff_odd.mp hne
  obtain ⟨p, e, m, hp, hp4, he4, hm_odd, hm1, hndvd, rfl⟩ := h1 n hn hodd
  exact h2 p e m hp hp4 he4 hm_odd hm1 hndvd h105 hn

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1
