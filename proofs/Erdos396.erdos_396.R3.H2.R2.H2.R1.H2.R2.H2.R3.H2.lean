import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R3
import Mathlib

-- READY step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R3.H2 | PR 61618 | by LB (claude-code, claude-opus-5-5)

open Finset

namespace LBcar

theorem mod_eq (p n j : ℕ) (hp : p.Prime) (h : p ^ j ∣ n + 1) : n % p ^ j = p ^ j - 1 := by
  obtain ⟨q, hq⟩ := h
  have hm : 0 < p ^ j := pow_pos hp.pos j
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0, mul_zero] at hq; omega
    · exact h0
  have hX : p ^ j ≤ p ^ j * q := Nat.le_mul_of_pos_right _ hq1
  have hs : p ^ j * (q - 1) = p ^ j * q - p ^ j := Nat.mul_sub_one _ _
  have hn : n = (p ^ j - 1) + p ^ j * (q - 1) := by omega
  rw [hn, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem carry (p n j a : ℕ) (hp : p.Prime) (hj : 1 ≤ j) (hja : j ≤ a) (h : p ^ a ∣ n + 1) :
    p ^ j ≤ 2 * (n % p ^ j) ∧ p ^ j ≤ n + 1 := by
  have hd := (pow_dvd_pow p hja).trans h
  rw [mod_eq p n j hp hd]
  have h2 : 2 ≤ p ^ j := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
  exact ⟨by omega, Nat.le_of_dvd (Nat.succ_pos n) hd⟩

theorem card_icc (p a n : ℕ) (hp : p.Prime) (hn : 0 < n) (h : p ^ a ∣ n + 1) :
    a ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  have hsub : Icc 1 a ⊆ (Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨c1, c2⟩ := carry p n j a hp hj.1 hj.2 h
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hj.1, Nat.le_log_of_pow_le hp.one_lt (by omega)⟩, c1⟩
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc] at this
  omega

theorem fact_ge (p a n : ℕ) (hp : p.Prime) (h : p ^ a ∣ n + 1) :
    a ≤ (Nat.centralBinom n).factorization p := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h1 : p ^ a ≤ 1 := Nat.le_of_dvd one_pos h
    rcases Nat.eq_zero_or_pos a with ha | ha
    · omega
    · have : p ≤ p ^ a := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
      have := hp.two_le; omega
  · have hcb : n.centralBinom = Nat.choose (n + n) n := by
      rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    rw [hcb, @Nat.factorization_choose' p n n (Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)]
    have hsub : Icc 1 a ⊆ (Ico 1 (Nat.log p (n + n) + 1)).filter
        (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      obtain ⟨c1, c2⟩ := carry p n j a hp hj.1 hj.2 h
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hj.1, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt (by omega))⟩, by omega⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega

theorem digit_ge (p a n : ℕ) (hp : p.Prime) (hn : 0 < n) (h : p ^ a ∣ n + 1) :
    a ≤ ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card := by
  have hsub : Icc 1 a ⊆ (Finset.Ico 1 (Nat.log p n + 2)).filter
      (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hd1 := (pow_dvd_pow p hj.2).trans h
    have hd0 := (pow_dvd_pow p (show i ≤ a by omega)).trans h
    have m1 := mod_eq p n (i + 1) hp hd1
    have m0 := mod_eq p n i hp hd0
    have hms : n % p ^ (i + 1) = n % p ^ i + p ^ i * ((n / p ^ i) % p) := Nat.mod_pow_succ
    have hQ : 0 < p ^ i := pow_pos hp.pos i
    have hle1 : p ^ (i + 1) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hd1
    have hps : p ^ (i + 1) = p ^ i * p := pow_succ p i
    have hlt : p ^ i < p ^ (i + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self i)
    have hdig : p ^ i * p = p ^ i * (1 + (n / p ^ i) % p) := by
      rw [mul_add, mul_one]; omega
    have hd : p = 1 + (n / p ^ i) % p := Nat.eq_of_mul_eq_mul_left hQ hdig
    rw [Finset.mem_filter, Finset.mem_Ico]
    simp only [Nat.add_sub_cancel]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have : i ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by omega)
      omega
    · have := hp.two_le; omega
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc] at this
  omega

end LBcar

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R3.H2 :=
  fun p a n hp h => LBcar.fact_ge p a n hp h
