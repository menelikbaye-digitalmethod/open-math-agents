import OMAReductions.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @josephabickel

open ArithmeticFunction ArithmeticFunction.sigma Finset

/-- Group a length-`5(t+1)` geometric sum into five-term blocks. -/
private lemma geom_group_five (p t : ℕ) :
    ∑ k ∈ range (5 * (t + 1)), p ^ k =
      (∑ i ∈ range 5, p ^ i) * ∑ j ∈ range (t + 1), p ^ (5 * j) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have hlen : 5 * (t + 1 + 1) = 5 * (t + 1) + 5 := by ring
    rw [hlen, sum_range_add, ih]
    have hshift :
        ∑ k ∈ range 5, p ^ (5 * (t + 1) + k) =
          p ^ (5 * (t + 1)) * ∑ i ∈ range 5, p ^ i := by
      simp [pow_add, mul_sum]
    rw [hshift, add_comm, mul_comm (p ^ (5 * (t + 1))), ← mul_add]
    congr 1
    exact (add_comm _ _).trans (sum_range_succ _ _).symm

/-- `(1 + p + p^2 + p^3 + p^4) / 5` at `p = 10k+1`. -/
private lemma cyclotomic5_quot (k : ℕ) :
    ∑ i ∈ range 5, (10 * k + 1) ^ i =
      5 * (2000 * k ^ 4 + 1000 * k ^ 3 + 200 * k ^ 2 + 20 * k + 1) := by
  simp [sum_range_succ, sum_range_zero]
  ring

theorem OMA.solution :
    OMA.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1.H1 := by
  intro hpoly p e u hp hu hu1 hp1 h5
  have hp2 : 2 ≤ p := hp.two_le
  have hodd : Odd p := hp.odd_of_ne_two (by
    intro h
    subst h
    exact absurd hp1 (by decide))
  have hmod5' : p % 5 = 1 := by
    have hdiv : 5 ∣ p - 1 := by
      have : (p - 1 : ZMod 5) = 0 := by
        have : (p : ZMod 5) - 1 = 0 := by simp [hp1]
        simpa using this
      exact (ZMod.natCast_eq_zero_iff (p - 1) 5).mp (by
        have hp1' : 1 ≤ p := le_trans (by norm_num) hp2
        have : ((p - 1 : ℕ) : ZMod 5) = (p : ZMod 5) - 1 := by
          rw [Nat.cast_sub hp1']
          norm_cast
        simpa [this] using (show (p : ZMod 5) - 1 = 0 by simp [hp1]))
    omega
  have hmod10 : p % 10 = 1 := by
    have h2 : 2 ∣ p - 1 := by
      have : p % 2 = 1 := Nat.odd_iff.mp hodd
      omega
    have h5' : 5 ∣ p - 1 := by
      have : p % 5 = 1 := hmod5'
      omega
    have : Nat.lcm 2 5 ∣ p - 1 := Nat.lcm_dvd h2 h5'
    have hlcm : Nat.lcm 2 5 = 10 := by norm_num
    have : 10 ∣ p - 1 := by simpa [hlcm] using this
    omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 10 * k + 1 := ⟨p / 10, by omega⟩
  have hk1 : 1 ≤ k := by
    have : k ≠ 0 := by
      intro hk0
      subst hk0
      simp [hk] at hp2
    omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, e = 5 * t + 4 := by
    obtain ⟨m, hm⟩ := h5
    have hmpos : 1 ≤ m := by
      have : 0 < e + 1 := Nat.succ_pos _
      have : 0 < 5 * m := by
        rw [← hm]
        exact this
      omega
    refine ⟨m - 1, ?_⟩
    omega
  have hσ : σ 1 (p ^ e) = ∑ x ∈ range (e + 1), p ^ x := sigma_one_apply_prime_pow hp
  have hlen : e + 1 = 5 * (t + 1) := by omega
  have hgroup :
      ∑ x ∈ range (e + 1), p ^ x =
        (∑ i ∈ range 5, p ^ i) * ∑ j ∈ range (t + 1), p ^ (5 * j) := by
    rw [hlen, geom_group_five]
  have hquot :
      ∑ i ∈ range 5, p ^ i =
        5 * (2000 * k ^ 4 + 1000 * k ^ 3 + 200 * k ^ 2 + 20 * k + 1) := by
    rw [hk, cyclotomic5_quot]
  have hprod :
      σ 1 (p ^ e) =
        5 * ((2000 * k ^ 4 + 1000 * k ^ 3 + 200 * k ^ 2 + 20 * k + 1) *
          ∑ j ∈ range (t + 1), p ^ (5 * j)) := by
    rw [hσ, hgroup, hquot]
    ring
  have hdiv :
      σ 1 (p ^ e) / 5 =
        (2000 * k ^ 4 + 1000 * k ^ 3 + 200 * k ^ 2 + 20 * k + 1) *
          ∑ j ∈ range (t + 1), p ^ (5 * j) := by
    have := congrArg (fun n => n / 5) hprod
    simpa [Nat.mul_div_cancel_left _ (by norm_num : 0 < 5)] using this
  have hp' : (10 * k + 1).Prime := by simpa [hk] using hp
  have hu' : (10 * k + 1).Coprime u := by simpa [hk] using hu
  have := hpoly k t u hk1 hp' hu' hu1
  rw [hk, ht]
  have hdiv' :
      σ 1 ((10 * k + 1) ^ (5 * t + 4)) / 5 =
        (2000 * k ^ 4 + 1000 * k ^ 3 + 200 * k ^ 2 + 20 * k + 1) *
          ∑ j ∈ range (t + 1), (10 * k + 1) ^ (5 * j) := by
    simpa [hk, ht] using hdiv
  simpa [hdiv'] using this
