import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1
import Mathlib

/-!
# Carry positions are at most `log_p (2 n)` (`R3.H2.R3.H2.R3.H3.R1.H2.R2.H2.R1.H2.R1`)

The step asks, for `k ≥ 8`, for parameters and a large set `G` of `u` such that, with
`n = A (u + 1) - 1`, every prime `p > B` with `p ≤ n` and every `e ∈ [1, s + 1]` with
`n % p ^ e ≤ k` satisfy: `e` is at most the number of carry places `j ∈ [1, log_p (2 n)]`
of `n + n`, that is places with `p ^ j ≤ 2 (n % p ^ j)`.

`H1` bounds carry places: if `j ≥ 1` and `p ^ j ≤ 2 (n % p ^ j)` then `j ≤ log_p (2 n)`,
since `p ^ j ≤ 2 (n % p ^ j) ≤ 2 n`.

`H2` is the step with the carry places counted over `[1, 2 n]` instead of `[1, log_p (2 n)]`.
By `H1` every carry place in that range lies in `[1, log_p (2 n)]`, so the counts agree and
`H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R1

open Finset

/-- A base-`p` carry place `j ≥ 1` of `n + n` satisfies `j ≤ log_p (2 n)`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)

/-- The step with the carry places counted over `[1, 2 n]`. -/
def H2 : Prop :=
  ∀ k : ℕ, 8 ≤ k → ∃ B A s T U : ℕ, k + 1 ≤ B ∧ k + 2 ≤ A ∧
    (∀ p : ℕ, p.Prime → (p ∣ A ↔ p ≤ B)) ∧
    (∀ p : ℕ, p.Prime → p ≤ k+1 → p^(k+1) ∣ A) ∧
    A * T < (U + 1) ^ (s + 2) ∧
    ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B ^ s / B + (U - B)) < G.card ∧
      ∀ u ∈ G, let n := A * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → p ≤ n →
          ∀ e ∈ Icc 1 (s + 1), n % p ^ e ≤ k →
            e ≤ ((Ico 1 (2 * n + 1)).filter
              fun j => p ^ j ≤ 2 * (n % p ^ j)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨B, A, s, T, U, h1B, h2A, hpA, hpk, hAT, G, hG, hcard, hu⟩ := h2 k hk
  refine ⟨B, A, s, T, U, h1B, h2A, hpA, hpk, hAT, G, hG, hcard, fun u hu' => ?_⟩
  intro n p hp hBp hpn e he hres
  refine (hu u hu' p hp hBp hpn e he hres).trans (card_le_card ?_)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
  exact ⟨⟨hj.1.1, Nat.lt_succ_of_le (h1 p n j hp hj.1.1 hj.2)⟩, hj.2⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R1
