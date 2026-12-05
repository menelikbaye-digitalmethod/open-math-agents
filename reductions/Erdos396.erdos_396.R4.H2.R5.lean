import OMAReductions.R_Erdos396_erdos_396_R4

-- Reduction Erdos396.erdos_396.R4.H2.R5 of step Erdos396.erdos_396.R4.H2
-- Credit: @Oceanswave

/-!
# Kummer Carry-Count Formula and Factorial-Power Progression Reduction (`R4.H2.R5`)

Reduces `OMA.R_Erdos396_erdos_396_R4.H2` via Kummer's exact base-`p` carry-count identity on the
explicit factorial-power progression `n = m * (k + 2)! ^ (k + 1) - 1` (`1 ≤ m`):
1. `H1`: Exact Kummer carry-count formula for `Nat.centralBinom`: for every prime `p` and `1 ≤ n`,
   `(Nat.centralBinom n).factorization p` equals the number of `j ∈ [1, log_p(2 * n)]` with
   `p ^ j ≤ 2 * (n % p ^ j)`.
2. `H2`: Factorial-power alignment and non-divisible shift vanishing: for every `k` and `1 ≤ m`,
   `n = m * (k + 2)! ^ (k + 1) - 1` satisfies `k < n`, `p ^ (k + 1) ∣ n + 1` for all primes
   `p ≤ k + 1`, and `(n - i).factorization p = 0` whenever `¬ p ∣ n - i`.
3. `H3`: The sharpened Kummer carry-count core on `n = m * (k + 2)! ^ (k + 1) - 1`.
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R5

/-- Exact Kummer base-`p` carry-count formula for `(Nat.centralBinom n).factorization p`. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → 1 ≤ n →
    (Nat.centralBinom n).factorization p =
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Factorial-power progression alignment and non-divisible shift vanishing. -/
def H2 : Prop :=
  ∀ k m : ℕ, 1 ≤ m →
    let n := m * (k + 2).factorial ^ (k + 1) - 1
    k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p i : ℕ, p.Prime → k + 1 < p → i ≤ k → ¬ p ∣ n - i → (n - i).factorization p = 0)

/-- Kummer carry-count domination core on the explicit factorial-power progression
`n = m * (k + 2)! ^ (k + 1) - 1`. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, 1 ≤ m ∧
    let n := m * (k + 2).factorial ^ (k + 1) - 1
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R4.H2 := by
  intro h1 h2 h3 k
  obtain ⟨m, hm1, hcarry⟩ := h3 k
  set n := m * (k + 2).factorial ^ (k + 1) - 1
  obtain ⟨hkn, hsmall, hndvd⟩ := h2 k m hm1
  refine ⟨n, hkn, hsmall, fun p hp hpk i hik => ?_⟩
  by_cases hd : p ∣ n - i
  · rw [h1 p n hp (by omega)]
    exact hcarry p hp hpk i hik hd
  · rw [hndvd p i hp hpk hik hd]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R4_H2_R5
