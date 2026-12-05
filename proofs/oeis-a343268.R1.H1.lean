import OMAReductions.R_oeis_a343268_R1
import Mathlib

namespace OMA.P_a343268

/-- The terms of A020330 that are at most `1772` (see `mem_L`). -/
def L : List ℕ := [3, 10, 15, 36, 45, 54, 63, 136, 153, 170, 187, 204, 221, 238, 255, 528, 561,
  594, 627, 660, 693, 726, 759, 792, 825, 858, 891, 924, 957, 990, 1023]

theorem mem_L {a : ℕ} (h : OMA.S_oeis_a343268.IsBinSquare a) (ha : a ≤ 1772) : a ∈ L := by
  obtain ⟨k, m, hk, hm1, hm2, rfl⟩ := h
  have hk5 : k ≤ 5 := by
    by_contra hk6
    push Not at hk6
    have h1 : 2 ^ 5 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk6
    have : 32 * 65 ≤ m * (2 ^ k + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have key : ∀ k < 6, ∀ m < 32, (1 ≤ k ∧ (2 : ℕ) ^ (k - 1) ≤ m ∧ m < (2 : ℕ) ^ k) →
      m * ((2 : ℕ) ^ k + 1) ∈ L := by
    decide +kernel
  have h5 : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) hk5
  have hm32 : m < 32 := by
    have : (2 : ℕ) ^ 5 = 32 := by norm_num
    omega
  exact key k (by omega) m hm32 ⟨hk, hm1, hm2⟩

/-- Bitmask of all sums of two elements of `L`. -/
def B2 : ℕ := (L.flatMap fun a => L.map fun b => a + b).foldl (fun acc s => acc ||| (1 <<< s)) 0

theorem pair_mem : ∀ a ∈ L, ∀ b ∈ L, Nat.testBit B2 (a + b) = true := by
  decide +kernel

theorem no_split : ∀ x < 1773, Nat.testBit B2 x = true → Nat.testBit B2 (1772 - x) = false := by
  decide +kernel

end OMA.P_a343268

open OMA.P_a343268 in
theorem OMA.solution : OMA.R_oeis_a343268_R1.H1 := by
  rintro ⟨a, b, c, d, ha, hb, hc, hd, hsum⟩
  have h1 := pair_mem a (mem_L ha (by omega)) b (mem_L hb (by omega))
  have h2 := pair_mem c (mem_L hc (by omega)) d (mem_L hd (by omega))
  have h3 := no_split (a + b) (by omega) h1
  rw [show 1772 - (a + b) = c + d by omega, h2] at h3
  exact Bool.noConfusion h3
