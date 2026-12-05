import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R1
import Mathlib.Tactic

-- Credit: @jjbaloo2023
-- Modulo 2187 the powers of two have period 1458. This sieve rules out
-- 211 of the 243 residue classes with k = 1 mod 6. The 32 surviving
-- classes still contain an open infinite family; no full conjecture is claimed.
-- H1 is proved below as verified_sieve. H2 is the remaining domain.

namespace OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H2_R1

theorem pow_residue (k : ℕ) : 2 ^ k % 2187 = 2 ^ (k % 1458) % 2187 := by
  have hp : 2 ^ 1458 % 2187 = 1 := by
    rw [show (1458 : ℕ) = 243 * 6 by decide, pow_mul, Nat.pow_mod]
    norm_num
  conv_lhs => rw [← Nat.div_add_mod k 1458]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hp]
  simp

theorem sub_pow_residue (k : ℕ) :
    (2 ^ k - 1) % 2187 = (2 ^ (k % 1458) - 1) % 2187 := by
  exact Nat.ModEq.sub Nat.one_le_two_pow Nat.one_le_two_pow (pow_residue k) Nat.ModEq.rfl

theorem digit_congr {N R : ℕ} (h : N % 2187 = R % 2187) (i : Fin 7) :
    N / 3 ^ i.val % 3 = R / 3 ^ i.val % 3 := by
  fin_cases i <;> norm_num <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem finite_certificate : ∀ r : Fin 1458,
    r.val % 6 = 1 →
    r.val ∉ ({1, 37, 109, 145, 157, 265, 283, 307, 319, 325, 391, 427, 433,
      595, 607, 631, 643, 685, 715, 751, 769, 877, 919, 973, 1009, 1093,
      1171, 1201, 1279, 1291, 1297, 1399} : Finset ℕ) →
    ∃ i : Fin 7, (2 ^ r.val - 1) / 3 ^ i.val % 3 = 2 := by
  decide


theorem verified_sieve (k : ℕ) (hk : k % 6 = 1)
    (ha : OeisA259667.a (2 ^ k - 1) = 1) :
    k % 1458 ∈ ({1, 37, 109, 145, 157, 265, 283, 307, 319, 325, 391, 427, 433, 595, 607, 631, 643, 685, 715, 751, 769, 877, 919, 973, 1009, 1093, 1171, 1201, 1279, 1291, 1297, 1399} : Finset ℕ) := by
  have hkpos : 0 < k := by omega
  have hno := (OMA.R_OeisA259667_conjecture_1_R1_H2_R1.odd_and_no_two ha hkpos).2
  by_contra hnot
  obtain ⟨i, hi⟩ := finite_certificate ⟨k % 1458, Nat.mod_lt _ (by decide)⟩ (by simpa using (show k % 1458 % 6 = 1 by omega)) hnot
  have hd : (2 ^ k - 1) / 3 ^ i.val % 3 = 2 :=
    (digit_congr (sub_pow_residue k) i).trans hi
  exact hno (OMA.R_OeisA259667_conjecture_1_R1_H2_R1.two_mem_digits i.val _ hd)

def H1 : Prop :=
  ∀ k : ℕ, k % 6 = 1 → OeisA259667.a (2 ^ k - 1) = 1 →
    k % 1458 ∈ ({1, 37, 109, 145, 157, 265, 283, 307, 319, 325, 391, 427, 433, 595, 607, 631, 643, 685, 715, 751, 769, 877, 919, 973, 1009, 1093, 1171, 1201, 1279, 1291, 1297, 1399} : Finset ℕ)

def H2 : Prop :=
  ∀ k : ℕ, k % 6 = 1 → 1 < k →
    (k / 2 / 3 ^ padicValNat 3 (k / 2) % 9 = 2 ∨
      k / 2 / 3 ^ padicValNat 3 (k / 2) % 9 = 8) →
    k % 1458 ∈ ({1, 37, 109, 145, 157, 265, 283, 307, 319, 325, 391, 427, 433, 595, 607, 631, 643, 685, 715, 751, 769, 877, 919, 973, 1009, 1093, 1171, 1201, 1279, 1291, 1297, 1399} : Finset ℕ) →
    OeisA259667.a (2 ^ k - 1) = 1 → False

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_1_R1_H2_R1.H2 := by
  intro h1 h2 k hk hlarge hw ha
  exact h2 k hk hlarge hw (h1 k hk ha) ha

end OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H2_R1
