import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3
import Mathlib

/-!
# Arbitrarily large `k` suffice (`Erdos396.R3.H2.R1.H2.R3.H3.R1`)

The step is an implication: from two carry-counting facts it concludes that for every `k` there
are a bound `B`, an `n > k` and exponents `L p` such that the total valuation of
`n, n - 1, …, n - k` at each prime `p ≤ B` is at most `L p` with `p ^ L p ∣ n + 1`, and at each
prime `p > B` is at most the number of carries.

The same data `(B, n, L)` serve every shorter length: for `k' ≤ k` each total over `i ≤ k'` is a
sub-sum of the total over `i ≤ k`, and the divisibility `p ^ L p ∣ n + 1` does not involve `k`.
This is `H1`.

`H2` is the conclusion for a cofinal set of `k` only: the open core, free to skip any finite or
sparse set of lengths. It gives the step without using the two premises.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1

open Finset

/-- Downward closure in `k` of the smooth-prefix carry criterion at fixed `(B, n, L)`. -/
def H1 : Prop :=
  ∀ (k k' B n : ℕ) (L : ℕ → ℕ), k' ≤ k →
    ((∀ p : ℕ, p.Prime → p ≤ B →
        p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p) ∧
      (∀ p : ℕ, p.Prime → B < p →
        ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
          ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)) →
    ((∀ p : ℕ, p.Prime → p ≤ B →
        p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k' + 1), padicValNat p (n - i) ≤ L p) ∧
      (∀ p : ℕ, p.Prime → B < p →
        ∑ i ∈ range (k' + 1), padicValNat p (n - i) ≤
          ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card))

/-- The smooth-prefix carry criterion is solvable for arbitrarily large `k`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ B n : ℕ, k < n ∧ ∃ L : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → p ≤ B →
      p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p) ∧
    (∀ p : ℕ, p.Prime → B < p →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3.H3 := by
  intro h1 h2 _ _ k'
  obtain ⟨k, hk, B, n, hkn, L, hsmall, hlarge⟩ := h2 k'
  obtain ⟨hs, hl⟩ := h1 k k' B n L hk ⟨hsmall, hlarge⟩
  exact ⟨B, n, lt_of_le_of_lt hk hkn, L, hs, hl⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1
