import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3
import Mathlib

/-!
# Logarithmic-Window Prefix & Legendre Reduction (`Erdos396.R1.H2.R3.H2.R3`)

Truncates the carry window from `Ico 1 (2 * n + 1)` to the tight base-`p` logarithmic horizon
`Icc 1 (Nat.log p (2 * n))`, combining smooth-prefix carries at `p ≤ k` and Legendre quotient
differences at `p > k`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3

open Finset

/-- Prefix all-`(p - 1)` carry theorem within `Icc 1 (Nat.log p (2 * n))`. -/
def H1 : Prop :=
  ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Legendre floor-quotient difference sum on `Icc 1 (Nat.log p (2 * n))` bounds carries. -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Logarithmic-horizon smooth-prefix and Legendre quotient-difference solvability for `k ≥ 5`. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    (∃ L : ℕ → ℕ, ∀ p : ℕ, p.Prime → p ≤ k →
      p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p) ∧
    (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)))

lemma icc_log_le_ico (p n : ℕ) :
    ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  apply Finset.card_le_card
  intro j hj
  rw [mem_filter, mem_Icc] at hj
  rw [mem_filter, mem_Ico]
  have hlog : Nat.log p (2 * n) ≤ 2 * n := Nat.log_le_self p (2 * n)
  exact ⟨⟨hj.1.1, by omega⟩, hj.2⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R3.H2 := by
  intro h1 h2 h3 k hk5
  obtain ⟨n, hkn, ⟨L, hs⟩, hl⟩ := h3 k hk5
  refine ⟨n, hkn, fun p hp hpk => ?_, fun p hp hpk i hi hdvd => ?_⟩
  · obtain ⟨hd, hv⟩ := hs p hp hpk
    exact (hv.trans (h1 p n (L p) hp (by omega) hd)).trans (icc_log_le_ico p n)
  · exact ((hl p hp hpk i hi hdvd).trans (h2 p n hp)).trans (icc_log_le_ico p n)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3
