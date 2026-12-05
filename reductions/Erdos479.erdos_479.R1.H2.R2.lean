import OMAReductions.R_Erdos479_erdos_479_R1
import Mathlib

-- Reduction Erdos479.erdos_479.R1.H2.R2 of step Erdos479.erdos_479.R1.H2
-- Credit: @palvimaki
-- The construction in H1 is in the note 92651 and the Lean file of Gh0stBlock, for D = 17 ^ a and D = 241 ^ a.
-- This file states it for each odd D.

/-!
A new family of residues for the congruence `2 ^ n ≡ k [ZMOD n]` (Erdős 479)

For an integer `k`, let `A(k)` be the set of the natural numbers `n` with `2 ^ n ≡ k [ZMOD n]`.
The step `Erdos479.erdos_479.R1.H2` says that `A(k)` is infinite for each integer `k` that is not
`1`, `0`, `-1`, `-2` or a power `2 ^ i` with `i ≥ 1`. For the last four types the set is infinite.
The merged step `Erdos479.erdos_479.R1.H1` proves it.

Call `L` a seed when `L % 4 = 2`, `L ∣ 2 ^ L + 2` and `L - 1 ∣ 2 ^ L + 1`. The numbers `2`, `6`, `66` and
`2 ^ 66 + 2` are seeds: if `L` is a seed, then `2 ^ L + 2` is a seed.

* `H1` (a new family): `A(-2 ^ (5 * D))` is infinite for each odd `D` with `D ∣ 2 ^ (2 * L) + 1` for a
  seed `L`. `D = 1` gives `k = -32`. The divisors `17`, `241`, `353` and `7393` of `2 ^ 132 + 1` give
  `k = -2 ^ 85`, `k = -2 ^ 1205`, `k = -2 ^ 1765` and `k = -2 ^ 36965`. No value of the family has one of
  the four known types.
* `H2` (open): `A(k)` is infinite for each other `k`.

The proof of `H1` has three parts. Let `n = 2 * L`.

1. `L ∣ 2 ^ L + 2` with an odd quotient gives `2 ^ n = 4 + n * q` with an odd `q`.
2. Let `m = D * (2 ^ n + 1)`. Then `m = 5 * D + n * (D * q)`, so
   `2 ^ m + 2 ^ (5 * D) = 2 ^ (5 * D) * ((2 ^ n) ^ (D * q) + 1)`. As `D` is odd and `D ∣ 2 ^ n + 1`,
   `(2 ^ n + 1) * D ∣ (2 ^ n) ^ D + 1`. As `D * q` is odd, `(2 ^ n) ^ D + 1 ∣ ((2 ^ n) ^ D) ^ (D * q) + 1`.
   Thus `m ∣ 2 ^ m + 2 ^ (5 * D)`, which is `2 ^ m ≡ -2 ^ (5 * D) [ZMOD m]`.
3. For the seeds `L`, `2 ^ L + 2`, `2 ^ (2 ^ L + 2) + 2`, and so on, the numbers `2 ^ (2 * L) + 1` divide
   each other from left to right. So the same `D` gives a larger `m` at each position.

The family does not contain `k = -2 ^ (3 * 5 ^ a)` with `a ≥ 1`. The transfer gives that value for `c = 2`
and `D = 5 ^ a`. Then it needs `2 ^ n = 2 + n * q` with an odd `q`, that is an even `n` with `n ∣ 2 ^ n - 2`.
It is an open problem whether infinitely many such `n` exist.
-/

namespace OMA.R_Erdos479_erdos_479_R1_H2_R2

/-- For a seed `L` and each odd divisor `D` of `2 ^ (2 * L) + 1`, the set for `-2 ^ (5 * D)` is infinite. -/
def H1 : Prop := ∀ L D : ℕ, L % 4 = 2 → L ∣ 2 ^ L + 2 → L - 1 ∣ 2 ^ L + 1 →
    D % 2 = 1 → D ∣ 2 ^ (2 * L) + 1 →
    { n : ℕ | (2 : ℤ) ^ n ≡ -(2 ^ (5 * D)) [ZMOD (n : ℤ)] }.Infinite

def H2 : Prop := ∀ k : ℤ, k ≠ 1 →
    ¬ (k = 0 ∨ k = -1 ∨ k = -2 ∨ (∃ i : ℕ, 1 ≤ i ∧ k = 2 ^ i) ∨
      (∃ L D : ℕ, L % 4 = 2 ∧ L ∣ 2 ^ L + 2 ∧ L - 1 ∣ 2 ^ L + 1 ∧ D % 2 = 1 ∧ D ∣ 2 ^ (2 * L) + 1 ∧
        k = -(2 ^ (5 * D)))) →
    { n : ℕ | (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }.Infinite

theorem main : H1 → H2 → OMA.R_Erdos479_erdos_479_R1.H2 := by
  intro h1 h2 k hk1 hk
  by_cases hD : ∃ L D : ℕ, L % 4 = 2 ∧ L ∣ 2 ^ L + 2 ∧ L - 1 ∣ 2 ^ L + 1 ∧ D % 2 = 1 ∧
      D ∣ 2 ^ (2 * L) + 1 ∧ k = -(2 ^ (5 * D))
  · obtain ⟨L, D, hL1, hL2, hL3, hD1, hD2, rfl⟩ := hD
    exact h1 L D hL1 hL2 hL3 hD1 hD2
  · apply h2 k hk1
    intro h
    rcases h with rfl | rfl | rfl | ⟨i, hi, rfl⟩ | ⟨L, D, hL1, hL2, hL3, hD1, hD2, rfl⟩
    · exact hk (Or.inl rfl)
    · exact hk (Or.inr (Or.inl rfl))
    · exact hk (Or.inr (Or.inr (Or.inl rfl)))
    · exact hk (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
    · exact hD ⟨L, D, hL1, hL2, hL3, hD1, hD2, rfl⟩

end OMA.R_Erdos479_erdos_479_R1_H2_R2
