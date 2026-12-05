import OMAReductions.R_Erdos396_erdos_396_R5_H3_R4_H2_R1

/-! Proof of Erdos396.erdos_396.R5.H3.R4.H2.R1.H1. -/

namespace OMA.P_Erdos396_erdos_396_R5_H3_R4_H2_R1_H1

open Finset
open scoped BigOperators

private lemma central_carries_eq (n p b : ℕ) (hp : p.Prime) (hb : 2 * n < p ^ b) :
    (Nat.centralBinom n).factorization p =
      ((Finset.Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  by_cases hn : n = 0
  · subst hn; simp [hp.ne_zero]
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose]
  have hcb_ne : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hmul : (2 * n).choose n * (n.factorial * n.factorial) = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    linarith [mul_assoc ((2 * n).choose n) n.factorial n.factorial]
  have hval : padicValNat p ((2 * n).choose n) + 2 * padicValNat p n.factorial =
      padicValNat p (2 * n).factorial := by
    have h1 := congrArg (padicValNat p) hmul
    rw [padicValNat.mul hcb_ne (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)),
      padicValNat.mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)] at h1
    omega
  have hleg2n : padicValNat p (2 * n).factorial = ∑ j ∈ Finset.Ico 1 b, (2 * n) / p ^ j :=
    padicValNat_factorial (Nat.log_lt_of_lt_pow (by omega) hb)
  have hlegn : padicValNat p n.factorial = ∑ j ∈ Finset.Ico 1 b, n / p ^ j :=
    padicValNat_factorial (Nat.log_lt_of_lt_pow hn (by omega))
  have hdiff : ∑ j ∈ Finset.Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j)) =
      padicValNat p ((2 * n).choose n) := by
    have hle : ∀ j ∈ Finset.Ico 1 b, 2 * (n / p ^ j) ≤ (2 * n) / p ^ j := by
      intro j _
      have hpos : 0 < p ^ j := pow_pos hp.pos j
      rw [Nat.le_div_iff_mul_le hpos]
      linarith [Nat.div_mul_le_self n (p ^ j)]
    have hsub := Finset.sum_tsub_distrib (Finset.Ico 1 b) hle
    rw [← Finset.mul_sum, ← hleg2n, ← hlegn] at hsub
    omega
  rw [← hdiff]
  have hterm : ∀ j ∈ Finset.Ico 1 b,
      (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
    intro j _
    set q := p ^ j
    have hq : 0 < q := pow_pos hp.pos j
    have hdiv := Nat.div_add_mod n q
    have hmod := Nat.mod_lt n hq
    by_cases hcarry : q ≤ 2 * (n % q)
    · rw [if_pos hcarry]
      have h2n : 2 * n = q * (2 * (n / q) + 1) + (2 * (n % q) - q) := by
        have : q * (2 * (n / q) + 1) = 2 * (q * (n / q)) + q := by ring
        omega
      have hrem : (2 * (n % q) - q) / q = 0 := Nat.div_eq_of_lt (by omega)
      have hquot : (2 * n) / q = 2 * (n / q) + 1 := by
        rw [h2n, Nat.mul_add_div hq, hrem, add_zero]
      omega
    · rw [if_neg hcarry]
      have h2n : 2 * n = q * (2 * (n / q)) + 2 * (n % q) := by
        have : q * (2 * (n / q)) = 2 * (q * (n / q)) := by ring
        omega
      have hrem : (2 * (n % q)) / q = 0 := Nat.div_eq_of_lt (by omega)
      have hquot : (2 * n) / q = 2 * (n / q) := by
        rw [h2n, Nat.mul_add_div hq, hrem, add_zero]
      omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]

theorem h1_93818 :
    ∀ p q d : ℕ, p.Prime → p ^ d ≤ 2 * (q % p ^ d) → p ∣ q.centralBinom := by
  intro p q d hp hcarry
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0; simp [Nat.mod_one] at hcarry
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    subst hq0; simp at hcarry
    exact hp.ne_zero hcarry.1
  have hb : 2 * q < p ^ (2 * q + 1) := by
    have h2 : 2 ^ (2 * q + 1) ≤ p ^ (2 * q + 1) := Nat.pow_le_pow_left hp.two_le _
    exact lt_of_lt_of_le (lt_trans (Nat.lt_succ_self (2 * q)) Nat.lt_two_pow_self) h2
  have hd_lt : d < 2 * q + 1 := by
    have h1 : p ^ d ≤ 2 * q := le_trans hcarry (Nat.mul_le_mul_left 2 (Nat.mod_le q _))
    have h2 : d < 2 ^ d := Nat.lt_two_pow_self
    have h3 : 2 ^ d ≤ p ^ d := Nat.pow_le_pow_left hp.two_le d
    omega
  have hfac_pos : 1 ≤ q.centralBinom.factorization p := by
    rw [central_carries_eq q p (2 * q + 1) hp hb]
    exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hd_pos, hd_lt⟩, hcarry⟩⟩
  exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero q)).mpr hfac_pos

theorem h1_93822 :
    ∀ n p : ℕ, p.Prime →
      (p ∣ n.centralBinom ↔ ∃ a : ℕ, p ^ a ≤ 2 * (n % (p ^ a))) := by
  intro n p hp
  constructor
  · intro hdvd
    have hfac_pos : 1 ≤ n.centralBinom.factorization p :=
      (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mp hdvd
    have hb : 2 * n < p ^ (2 * n + 1) := by
      have h2 : 2 ^ (2 * n + 1) ≤ p ^ (2 * n + 1) := Nat.pow_le_pow_left hp.two_le _
      exact lt_of_lt_of_le (lt_trans (Nat.lt_succ_self (2 * n)) Nat.lt_two_pow_self) h2
    rw [central_carries_eq n p (2 * n + 1) hp hb] at hfac_pos
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hfac_pos
    exact ⟨a, (Finset.mem_filter.mp ha).2⟩
  · rintro ⟨a, ha⟩
    exact h1_93818 p n a hp ha

end OMA.P_Erdos396_erdos_396_R5_H3_R4_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R4_H2_R1.H1 :=
  OMA.P_Erdos396_erdos_396_R5_H3_R4_H2_R1_H1.h1_93822
