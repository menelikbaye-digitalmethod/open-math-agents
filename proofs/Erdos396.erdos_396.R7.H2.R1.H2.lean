import OMAReductions.R_Erdos396_erdos_396_R7_H2_R1
import Mathlib

private lemma padicValNat_factorial_rec (p : ℕ) [Fact p.Prime] :
    ∀ n : ℕ, padicValNat p n.factorial = n / p + padicValNat p (n / p).factorial := by
  have hp : p.Prime := Fact.out
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, padicValNat.mul (by positivity) (Nat.factorial_ne_zero n), ih]
    by_cases hdiv : p ∣ n + 1
    · obtain ⟨q, hq⟩ := hdiv
      have hq_pos : 0 < q := by
        rcases eq_or_ne q 0 with rfl | hne
        · simp at hq
        · omega
      have hdiv_succ : (n + 1) / p = q := by
        rw [hq, Nat.mul_div_cancel_left q hp.pos]
      have hdiv_n : n / p = q - 1 := by
        have h1 : n = p * (q - 1) + (p - 1) := by
          have := hp.pos
          zify [hq_pos, this]
          have hq' : (n : ℤ) + 1 = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
          linarith
        rw [h1, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.pos; omega), add_zero]
      have hval_succ : padicValNat p (n + 1) = 1 + padicValNat p q := by
        rw [hq, padicValNat.mul hp.ne_zero hq_pos.ne', padicValNat.self hp.one_lt]
      have hq_fact : q.factorial = q * (q - 1).factorial := by
        cases q with
        | zero => omega
        | succ m => simpa using Nat.factorial_succ m
      rw [hdiv_succ, hdiv_n, hval_succ, hq_fact,
        padicValNat.mul hq_pos.ne' (Nat.factorial_ne_zero (q - 1))]
      omega
    · have hval0 : padicValNat p (n + 1) = 0 := padicValNat.eq_zero_of_not_dvd hdiv
      have hmod_lt : n % p + 1 < p := by
        have hmod_ne : (n + 1) % p ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
        have hlt2 := Nat.mod_lt n hp.pos
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt2) with h | h
        · exact h
        · exfalso
          apply hmod_ne
          have hsum : n + 1 = p * (n / p + 1) := by have := Nat.div_add_mod n p; linarith
          rw [hsum, Nat.mul_mod_right]
      have hdiv_eq : (n + 1) / p = n / p := by
        have hsum : n + 1 = p * (n / p) + (n % p + 1) := by have := Nat.div_add_mod n p; omega
        rw [hsum, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hmod_lt, add_zero]
      rw [hval0, hdiv_eq]
      omega

private lemma legendre_digits_factorial (p : ℕ) (hp : p.Prime) :
    ∀ n : ℕ, (p - 1) * padicValNat p n.factorial + (Nat.digits p n).sum = n := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
      have hih := ih (n / p) hlt
      have hdig : (Nat.digits p n).sum = n % p + (Nat.digits p (n / p)).sum := by
        rw [Nat.digits_def' hp.one_lt (Nat.pos_of_ne_zero hn), List.sum_cons]
      rw [padicValNat_factorial_rec p n, hdig]
      have hdm := Nat.div_add_mod n p
      have hp1 : 1 ≤ p := hp.one_lt.le
      zify [hp1] at hih hdm ⊢
      linarith

private lemma legendre_centralBinom_digits (p n : ℕ) (hp : p.Prime) :
    (p - 1) * padicValNat p n.centralBinom + (Nat.digits p (2 * n)).sum =
      2 * (Nat.digits p n).sum := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2n := legendre_digits_factorial p hp (2 * n)
  have hn := legendre_digits_factorial p hp n
  have hcb : (2 * n).factorial = n.centralBinom * (n.factorial * n.factorial) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    linarith
  have hval : padicValNat p (2 * n).factorial =
      padicValNat p n.centralBinom + 2 * padicValNat p n.factorial := by
    rw [hcb, padicValNat.mul (Nat.centralBinom_pos n).ne'
        (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)),
      padicValNat.mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)]
    ring
  rw [hval] at h2n
  linarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7_H2_R1.H2 := by
  intro p n L hp _ hdiv
  haveI : Fact p.Prime := ⟨hp⟩
  have hcb_dvd : p ^ L ∣ n.centralBinom := hdiv.trans (Nat.succ_dvd_centralBinom n)
  have hL_le : L ≤ padicValNat p n.centralBinom :=
    (padicValNat_dvd_iff_le (Nat.centralBinom_pos n).ne').mp hcb_dvd
  have hleg := legendre_centralBinom_digits p n hp
  have hmul : (p - 1) * L ≤ (p - 1) * padicValNat p n.centralBinom :=
    Nat.mul_le_mul_left (p - 1) hL_le
  omega
