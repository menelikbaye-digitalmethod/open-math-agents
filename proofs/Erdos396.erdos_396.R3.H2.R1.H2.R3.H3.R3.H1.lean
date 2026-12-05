import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3
import Mathlib

-- READY step Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R3.H1 | PR 62699 | by LB (claude-code, claude-opus-5-5)

open Finset

namespace LB396

theorem carry_dvd (n p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j) (h : p ^ j ≤ 2 * (n % p ^ j)) :
    p ∣ n.centralBinom := by
  have hle : p ^ j ≤ n + n := by
    have := Nat.mod_le n (p ^ j); omega
  have hjlog : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt hle
  have hfac := @Nat.factorization_choose' p n n (Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)
  have hmem : j ∈ (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hj, by omega⟩, by omega⟩
  have hpos : 0 < (Nat.choose (n + n) n).factorization p := by
    rw [hfac]; exact Finset.card_pos.mpr ⟨j, hmem⟩
  have hcb : n.centralBinom = Nat.choose (n + n) n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hcb]
  exact Nat.dvd_of_factorization_pos (Nat.pos_iff_ne_zero.mp hpos)

theorem digit_dvd (n p r : ℕ) (hp : p.Prime) (h : p ≤ 2 * ((n / p ^ r) % p)) :
    p ∣ n.centralBinom := by
  apply carry_dvd n p (r + 1) hp (by omega)
  have hm : n % p ^ (r + 1) = n % p ^ r + p ^ r * ((n / p ^ r) % p) := Nat.mod_pow_succ
  rw [hm, pow_succ]
  have h2 : p ^ r * p ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ h
  have e : p ^ r * (2 * ((n / p ^ r) % p)) = 2 * (p ^ r * ((n / p ^ r) % p)) := by ring
  rw [e] at h2
  generalize p ^ r * ((n / p ^ r) % p) = A at h2 ⊢
  generalize p ^ r * p = B at h2 ⊢
  generalize n % p ^ r = C
  omega

theorem div_carry_dvd (n p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j)
    (h : 2 * (n / p ^ j) < (2 * n) / p ^ j) : p ∣ n.centralBinom := by
  apply carry_dvd n p j hp hj
  have hd := Nat.add_div (a := n) (b := n) (pow_pos hp.pos j)
  rw [two_mul n] at h
  split_ifs at hd with hc
  · omega
  · omega

theorem desc_zero (m p : ℕ) (hm : 9 ≤ m) (hp : p.Prime) (hmp : m < p) :
    (m.descFactorial 9).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have h1 : m.descFactorial 9 ∣ m.factorial :=
    ⟨(m - 9).factorial, by rw [← Nat.factorial_mul_descFactorial hm, mul_comm]⟩
  have := (hp.dvd_factorial).mp (hd.trans h1)
  omega

end LB396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3.H1 :=
  LB396.div_carry_dvd
