import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R1 of Erdos396.erdos_396.R1.H2.R3.H2
-- Credit: @Salofe

/-!
# Erdős 396, refined carry form: the published range and the open range

The step asks that for every `k ≥ 5` some `n > k` satisfies two comparisons: for each prime
`p ≤ k`, the total `p`-adic valuation of `n, n - 1, …, n - k` is at most the number of carries
when `n` is added to itself in base `p`; for each prime `p > k`, the valuation of each single
factor `n - i` divisible by `p` is at most that number of carries.

The values of `k` are split at `16`.

* `H1`: the range covered by the published record. The least `n` for `k = 16` in OEIS A375077 is
  `20021368432952099`, found by J. Dehorty in 2026, and the same `n` serves every smaller `k`
  (a shorter block of factors has smaller valuations). Here it is stated as a carry certificate
  in the refined form.
* `H2`: the open range `k ≥ 17`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1

/-- The refined carry comparisons for `5 ≤ k ≤ 16`, the range of the published record. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 16 → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i → padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

/-- The refined carry comparisons for `k ≥ 17`, the open range. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i → padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3.H2 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge k 17 with h | h
  · exact h1 k hk (by omega)
  · exact h2 k h

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1
