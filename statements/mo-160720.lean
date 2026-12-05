import Mathlib

/-!
# Asymptotic estimate of random walk involved hitting time and return time

Source: https://mathoverflow.net/questions/160720

For the simple symmetric random walk on ℤ starting at 0, let τ_n be the first
hitting time of site n and τ_0⁺ be the first positive return time to 0.
For n ≥ 2 and m ≥ 2, the event {τ_n = m < τ_0⁺} consists of all m-step
nearest-neighbor walks starting at 0, ending at n, and remaining strictly
between 0 and n at all intermediate times 0 < k < m.

We state:
1. The exact spectral closed form for P(τ_n = m < τ_0⁺) for all n ≥ 2, m ≥ 2.
2. The sharp uniform exponential upper bound P(τ_n = m < τ_0⁺) ≤ (1 / 4) * cos(π / n)^(m - 2).
3. The exact asymptotic along m = n + 2k (m ≡ n mod 2) as k → ∞ for every fixed n ≥ 3.
-/

namespace OMA.S_mo_160720

/-- The set of m-step simple random walk paths on ℤ starting at 0, ending at n,
and staying strictly inside (0, n) at all intermediate times. -/
def hitBeforeReturnWalks (m n : ℕ) : Set (Fin (m + 1) → ℤ) :=
  {s | s 0 = 0 ∧ s ⟨m, Nat.lt_succ_self m⟩ = (n : ℤ) ∧
    (∀ k : Fin m, |s k.succ - s k.castSucc| = 1) ∧
    (∀ k : Fin (m + 1), 0 < k.1 → k.1 < m → 0 < s k ∧ s k < (n : ℤ))}

/-- The number of m-step paths realizing the event {τ_n = m < τ_0⁺}. -/
noncomputable def hitBeforeReturnCount (m n : ℕ) : ℕ :=
  (hitBeforeReturnWalks m n).ncard

/-- The probability P(τ_n = m < τ_0⁺) for the simple symmetric random walk on ℤ. -/
noncomputable def hitBeforeReturnProb (m n : ℕ) : ℝ :=
  (hitBeforeReturnCount m n : ℝ) / (2 : ℝ) ^ m

theorem main :
    (∀ (n m : ℕ), 2 ≤ n → 2 ≤ m →
      hitBeforeReturnProb m n =
        (1 / (2 * (n : ℝ))) *
          ∑ k : Fin (n - 1),
            (-1 : ℝ) ^ k.1 *
              (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 *
              (Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ (m - 2)) ∧
    (∀ (n m : ℕ), 2 ≤ n → 2 ≤ m →
      hitBeforeReturnProb m n ≤ (1 / 4 : ℝ) * (Real.cos (Real.pi / (n : ℝ))) ^ (m - 2)) ∧
    (∀ (n : ℕ), 3 ≤ n →
      Filter.Tendsto
        (fun k : ℕ =>
          hitBeforeReturnProb (n + 2 * k) n /
            ((1 / (n : ℝ)) * (Real.sin (Real.pi / (n : ℝ))) ^ 2 *
              (Real.cos (Real.pi / (n : ℝ))) ^ (n + 2 * k - 2)))
        Filter.atTop (nhds 1)) := by
  sorry

end OMA.S_mo_160720
