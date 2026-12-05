import OMAReductions.R_Erdos396_erdos_396_R3
import Mathlib

/-!
# Large-Prime Single-Hit Collapse & Logarithmic Carry Window for Erdős 396 (`R3.H2.R2`)

For primes `p > k + 1`, at most one shifted factor `n - i` (`i ≤ k`) is divisible by `p`,
collapsing `∑_{i ≤ k} v_p(n - i)` to a pointwise bound `∀ i ≤ k, v_p(n - i) ≤ carries`
within the logarithmic window `Finset.Icc 1 (Nat.log p (2 * n))`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2

open Finset

/-- Large-prime single-hit collapse of shifted `p`-adic valuations over `Finset.range (k + 1)`. -/
def H1 : Prop :=
  ∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m

/-- Logarithmic-window carry bound split into small primes (`p ≤ k + 1`) and single shifts (`k + 1 < p`). -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

lemma card_filter_icc_log_le_ico (p n : ℕ) :
    ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  apply Finset.card_le_card
  intro j hj
  rw [mem_filter, mem_Icc] at hj
  rw [mem_filter, mem_Ico]
  have hlog : Nat.log p (2 * n) ≤ 2 * n := Nat.log_le_self p (2 * n)
  exact ⟨⟨hj.1.1, by omega⟩, hj.2⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3.H2 := by
  intro h1 h2 k
  obtain ⟨n, hkn, hsmall, hlarge⟩ := h2 k
  refine ⟨n, hkn, fun p hp => ?_⟩
  by_cases hpk : p ≤ k + 1
  · exact (hsmall p hp hpk).trans (card_filter_icc_log_le_ico p n)
  · have hcol := h1 k n p
      (((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)
      hp hkn (by omega) (hlarge p hp (by omega))
    exact hcol.trans (card_filter_icc_log_le_ico p n)

end OMA.R_Erdos396_erdos_396_R3_H2_R2
