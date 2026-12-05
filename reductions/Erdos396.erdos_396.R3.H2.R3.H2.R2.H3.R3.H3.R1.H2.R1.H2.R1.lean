import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R1_H2_R1
import Mathlib

-- Reduction Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3.H3.R1.H2.R1.H2.R1 of step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3.H3.R1.H2.R1.H2
-- Credit: @idyllize

-- Split by the size of p: primes p <= k + 1 are handled by choosing n = -1 mod (k+1)!^2 (H1) and
-- the Kummer premise of the step; primes p > k + 1 are the remaining content (H2).

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators

/-- Small primes: if `(k+1)!^2 ∣ n + 1`, then for `p ≤ k + 1` the whole `p`-part of
`n (n-1) ⋯ (n-k)` divides `n + 1` (each `v_p(n-i)` equals `v_p(i+1)`). -/
def H1 : Prop :=
  ∀ p k n : ℕ, p.Prime → p ≤ k + 1 → k < n → (k + 1).factorial ^ 2 ∣ n + 1 →
  p ^ (∑ i ∈ range (k + 1), (n - i).factorization p) ∣ n + 1

/-- Large primes: some `n > k` with `(k+1)!^2 ∣ n + 1` has, for every prime `p > k + 1`,
at most as many factors `p` in `n (n-1) ⋯ (n-k)` as carries of `n + n` in base `p`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ (k + 1).factorial ^ 2 ∣ n + 1 ∧ ∀ p : ℕ, p.Prime → k + 1 < p →
  ∑ i ∈ range (k + 1), (n - i).factorization p ≤
  ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R1_H2_R1.H2 := by
  intro h1 h2 _ _ q3 _ k
  obtain ⟨n, hkn, hdiv, hbig⟩ := h2 k
  refine ⟨n, hkn, fun p hp => ?_⟩
  have key : ∑ i ∈ range (k + 1), (n - i).factorization p ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    by_cases hpk : p ≤ k + 1
    · exact q3 p n _ hp (by omega) (h1 p k n hp hpk hkn hdiv)
    · exact hbig p hp (by omega)
  refine key.trans (card_le_card ?_)
  intro j hj
  simp only [mem_filter, mem_Icc, mem_Ico] at hj ⊢
  refine ⟨⟨hj.1.1, ?_⟩, hj.2⟩
  have := Nat.log_le_self p (2 * n)
  omega

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R1_H2_R1_H2_R1
