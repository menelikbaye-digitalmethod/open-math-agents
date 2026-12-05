import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H1.R1.H2
-- Credit: @theopavlove

/-!
# Parity-of-v2 split for the 3-divisible large-support branch

S. W. Graham (Fibonacci Quarterly 27, 1989) proved that the only unitary perfect numbers
`2 ^ m * s` with `s` odd and squarefree are `6`, `60` and `87360`, where `m = 1, 2, 6`.
For `n = 2 ^ m * s` unitary perfect with `s` squarefree, the unitary divisor identity
`(2 ^ m + 1) * prod over odd p in s, (p + 1) = 2 ^ (m + 1) * s` holds, and every odd prime
`q` satisfies `v q (2 ^ m + 1) + sum over p in s, v q (p + 1) = if q in s then 1 else 0`;
each prime of `s / (2 ^ m + 1)` is covered by a unique larger prime `p` of `s` with
`q in p + 1`, chains from Mersenne primes of `s` end in primes of `2 ^ m + 1`, and each
chain from `q` contributes at most `(q + 1) / (q - 1)`. This reduction splits the target
by the residue of the 2-adic valuation `m` modulo 4, mirroring Graham's three cases:

* `H1` (m odd, or m = 0): `m <= 1`. For odd `m >= 5` the chain bounds give
  `(2 ^ m + 1) / 2 ^ m * (4 / 3) * (4 / 3) * (16 / 15) * (64 / 63) * (768 / 767) < 2`,
  contradicting the identity; `m = 3` is impossible because `9 = 2 ^ 3 + 1` is not
  squarefree at `3`; `m = 1` gives `s = 3`; `m = 0` means `n` odd, which is bounded by `1`
  trivially.
* `H2` (4 divides m, 3 divides n): no such `n`. With `m` even, `3` in `s` is covered by the
  unique prime `r = 5 mod 12` of `s`, which the chain bounds confine to `r <= 27`, and the
  only candidate dividing `2 ^ m + 1` is `r = 17`; but then `9 = v 3 (18) > 1` covers `3`
  twice, a contradiction. The cases `m = 4` and `m = 8` are excluded directly.
* `H3` (m = 2 mod 4, 3 divides n): `m <= 6`. Graham's four subcases on `7 in s`,
  `13 in s`, `103 in s`, with chain bounds `(q + 1) * (p + 1) / (q * (p - 1))` from the
  least admissible successor `p` of `q`, rule out `m >= 14` (`m = 10` is impossible because
  `1025 = 5 ^ 2 * 41`), leaving `m = 2` (n = 60) and `m = 6` (n = 87360).
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H1_R1_H2_R1

/-- Odd (or zero) 2-adic valuation: at most 1, the case of `n = 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Squarefree (n / 2 ^ n.factorization 2) →
    ¬ 2 ∣ n.factorization 2 → n.factorization 2 ≤ 1

/-- Valuation divisible by 4 with 3 dividing n: no unitary perfect number of this shape. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Squarefree (n / 2 ^ n.factorization 2) →
    4 ∣ n.factorization 2 → 3 ∣ n → False

/-- Valuation 2 mod 4 with 3 dividing n: at most 6, the cases of `n = 60` and `n = 87360`. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Squarefree (n / 2 ^ n.factorization 2) →
    n.factorization 2 % 4 = 2 → 3 ∣ n →
    n.factorization 2 ≤ 6

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H1_R1.H2 := by
  intro h1 h2 h3
  refine ⟨6, fun n hn hsq _hcard h3n _hsqt _hdvds => ?_⟩
  have hmod : n.factorization 2 % 4 = 0 ∨ n.factorization 2 % 4 = 1 ∨
      n.factorization 2 % 4 = 2 ∨ n.factorization 2 % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · exact (h2 n hn hsq (by omega) h3n).elim
  · exact (h1 n hn hsq (by omega)).trans (by norm_num)
  · exact h3 n hn hsq hm h3n
  · exact (h1 n hn hsq (by omega)).trans (by norm_num)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H1_R1_H2_R1
