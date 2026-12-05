import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5_H3_R2

/-! Proof of Erdos396.erdos_396.R4.H2.R5.H3.R2.H1. -/

namespace OMA.P_Erdos396_erdos_396_R4_H2_R5_H3_R2_H1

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

theorem h1_93811 :
    ∀ p n : ℕ, p.Prime →
      let q := n / p
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter
        (fun j => p ^ j ≤ 2 * (n % p ^ j))).card =
        q.centralBinom.factorization p +
          (if p ≤ 2 * (n % p) then 1 + (2 * q + 1).factorization p else 0) := by
  intro p n hp
  dsimp only
  set q := n / p
  have hL : ((Finset.Icc 1 (Nat.log p (2 * n))).filter
      (fun j => p ^ j ≤ 2 * (n % p ^ j))).card = n.centralBinom.factorization p := by
    rw [central_carries_eq n p (Nat.log p (2 * n) + 1) hp (Nat.lt_pow_succ_log_self hp.one_lt (2 * n))]
    rfl
  rw [hL]
  by_cases hn : n = 0
  · subst hn; simp [q, hp.ne_zero]
  have : Fact p.Prime := ⟨hp⟩
  set B := Nat.log p (2 * n) + 2
  have hB2n : Nat.log p (2 * n) < B := by omega
  have hB2q1 : Nat.log p (2 * q + 1) < B - 1 := by
    have hlt : 2 * q + 1 < p ^ (B - 1) := by
      have hpow : 2 * n < p ^ (Nat.log p (2 * n) + 1) := Nat.lt_pow_succ_log_self hp.one_lt (2 * n)
      have hB1 : B - 1 = Nat.log p (2 * n) + 1 := by omega
      rw [hB1]
      have hqle : q ≤ n / 2 := Nat.div_le_div_left hp.two_le (by decide)
      omega
    exact Nat.log_lt_of_lt_pow (by omega) hlt
  have hB2q : Nat.log p (2 * q) < B - 1 := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hB2q1
  have hBq : Nat.log p q < B - 1 := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hB2q
  have hval_cb (m b : ℕ) (hb : Nat.log p (2 * m) < b) :
      m.centralBinom.factorization p + 2 * ∑ j ∈ Finset.Ico 1 b, m / p ^ j =
        ∑ j ∈ Finset.Ico 1 b, (2 * m) / p ^ j := by
    rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose]
    have hcb_ne : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hmul : (2 * m).choose m * (m.factorial * m.factorial) = (2 * m).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      have hsub : 2 * m - m = m := by omega
      rw [hsub] at h
      linarith [mul_assoc ((2 * m).choose m) m.factorial m.factorial]
    have hval := congrArg (padicValNat p) hmul
    rw [padicValNat.mul hcb_ne (mul_ne_zero (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero m)),
      padicValNat.mul (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero m),
      padicValNat_factorial hb,
      padicValNat_factorial (lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb)] at hval
    omega
  have hshift (x : ℕ) : ∑ j ∈ Finset.Ico 1 B, x / p ^ j =
      x / p + ∑ i ∈ Finset.Ico 1 (B - 1), (x / p) / p ^ i := by
    have hsplit : Finset.Ico 1 B = insert 1 (Finset.Ico 2 B) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), pow_one]
    congr 1
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
    · intro i hi; simp only [Finset.mem_Ico] at hi
      exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; simp only [Finset.mem_Ico] at hj
      have hj1 : j = 1 + (j - 1) := by omega
      conv_lhs => rw [hj1, pow_add, pow_one, ← Nat.div_div_eq_div_mul]
  have h2n_div : (2 * n) / p = 2 * q + if p ≤ 2 * (n % p) then 1 else 0 := by
    have hdiv : p * q + n % p = n := Nat.div_add_mod n p
    have hmod := Nat.mod_lt n hp.pos
    split_ifs with hc
    · have h2n : 2 * n = p * (2 * q + 1) + (2 * (n % p) - p) := by
        have : p * (2 * q + 1) = 2 * (p * q) + p := by ring
        omega
      have hrem : (2 * (n % p) - p) / p = 0 := Nat.div_eq_of_lt (by omega)
      rw [h2n, Nat.mul_add_div hp.pos, hrem, add_zero]
    · have h2n : 2 * n = p * (2 * q) + 2 * (n % p) := by
        have : p * (2 * q) = 2 * (p * q) := by ring
        omega
      have hrem : (2 * (n % p)) / p = 0 := Nat.div_eq_of_lt (by omega)
      rw [h2n, Nat.mul_add_div hp.pos, hrem, add_zero]
  have hcb_n := hval_cb n B hB2n
  have hcb_q := hval_cb q (B - 1) hB2q
  rw [hshift (2 * n), hshift n, h2n_div] at hcb_n
  change n.centralBinom.factorization p + 2 * (q + ∑ i ∈ Finset.Ico 1 (B - 1), q / p ^ i) =
    (2 * q + if p ≤ 2 * (n % p) then 1 else 0) +
      ∑ i ∈ Finset.Ico 1 (B - 1), (2 * q + if p ≤ 2 * (n % p) then 1 else 0) / p ^ i at hcb_n
  split_ifs with hc
  · rw [if_pos hc] at hcb_n
    have hfac2q1 : (2 * q + 1).factorization p + ∑ i ∈ Finset.Ico 1 (B - 1), (2 * q) / p ^ i =
        ∑ i ∈ Finset.Ico 1 (B - 1), (2 * q + 1) / p ^ i := by
      rw [Nat.factorization_def _ hp]
      have hmul : (2 * q + 1) * (2 * q).factorial = (2 * q + 1).factorial :=
        (Nat.factorial_succ (2 * q)).symm
      have h := congrArg (padicValNat p) hmul
      rw [padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
        padicValNat_factorial hB2q, padicValNat_factorial hB2q1] at h
      exact h
    omega
  · rw [if_neg hc, add_zero] at hcb_n
    omega

end OMA.P_Erdos396_erdos_396_R4_H2_R5_H3_R2_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R2.H1 :=
  OMA.P_Erdos396_erdos_396_R4_H2_R5_H3_R2_H1.h1_93811
