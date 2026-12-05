import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H1: the order of r modulo a prime P dividing 1 + r ^ e. Here
-- P > r >= 3, so r is a unit mod P with r ^ e = -1 /= 1. Its order o divides 2e but not e, so o is
-- even (an odd o dividing 2e would divide e); with o = 2d we get d | e and e / d odd, since an even
-- quotient would make o divide e. Finally d >= 2: o = 2 would give r = -1 mod P, so P | r + 1 and
-- P = r + 1 would be an even prime, which r >= 3 rules out.

namespace OMAStepE1052HalfOrder

theorem main (P r e : ℕ) (hP : P.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hrP : r ≤ P) (he : 2 ≤ e)
    (hdvd : P ∣ 1 + r ^ e) :
    ∃ d k : ℕ, 2 ≤ d ∧ orderOf (r : ZMod P) = 2 * d ∧ e = d * (2 * k + 1) := by
  have := Fact.mk hP
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    omega
  have hP2 : P ≠ 2 := by
    intro h
    omega
  have hPr : P ≠ r := by
    intro h
    rw [h] at hdvd
    have h1 : r ∣ r ^ e := dvd_pow_self r (by omega)
    have h2 : r ∣ 1 := (Nat.dvd_add_right h1).mp (by rwa [add_comm] at hdvd)
    exact hr.one_lt.ne' (Nat.dvd_one.mp h2)
  have hrlt : r < P := lt_of_le_of_ne hrP (fun h => hPr h.symm)
  set x : ZMod P := (r : ZMod P) with hx
  have hxe : x ^ e = -1 := by
    have h : ((1 + r ^ e : ℕ) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h
    rw [hx]
    linear_combination h
  have h2e : x ^ (2 * e) = 1 := by
    rw [pow_mul', hxe]
    norm_num
  have hne1 : (-1 : ZMod P) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod P) = 0 := by
      push_cast
      linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hP2 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp h2)
  set o := orderOf x with ho
  have hodvd : o ∣ 2 * e := orderOf_dvd_of_pow_eq_one h2e
  have hnot : ¬ o ∣ e := by
    intro h
    have h' := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hxe] at h'
    exact hne1 h'
  have hopos : 0 < o := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h] at hodvd
    have := Nat.eq_zero_of_zero_dvd hodvd
    omega
  have hoeven : Even o := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hcop : Nat.Coprime o 2 := Nat.coprime_two_right.mpr hodd
    exact hnot (Nat.Coprime.dvd_of_dvd_mul_left hcop hodvd)
  obtain ⟨d, hd⟩ : ∃ d, o = 2 * d := ⟨o / 2, (Nat.two_mul_div_two_of_even hoeven).symm⟩
  have hde : d ∣ e := Nat.dvd_of_mul_dvd_mul_left (by norm_num) (hd ▸ hodvd)
  obtain ⟨m, hm⟩ := hde
  have hmodd : Odd m := by
    by_contra hme
    rw [Nat.not_odd_iff_even] at hme
    obtain ⟨j, hj⟩ := hme
    apply hnot
    exact ⟨j, by rw [hm, hd, hj]; ring⟩
  obtain ⟨k, hk⟩ := hmodd
  refine ⟨d, k, ?_, hd, by rw [hm, hk]⟩
  by_contra hd2
  push_neg at hd2
  have hd1 : d = 1 := by
    rcases Nat.lt_or_ge d 1 with h | h
    · have h0 : d = 0 := by omega
      rw [h0] at hd
      omega
    · omega
  rw [hd1] at hd
  have hx2 : x ^ 2 = 1 := by
    have h := pow_orderOf_eq_one x
    rw [← ho, hd, mul_one] at h
    exact h
  have hfac : (x - 1) * (x + 1) = 0 := by linear_combination hx2
  rcases mul_eq_zero.mp hfac with h | h
  · have hx1 : x = 1 := by linear_combination h
    rw [ho, hx1, orderOf_one] at hd
    omega
  · have h' : ((r + 1 : ℕ) : ZMod P) = 0 := by
      push_cast
      rw [← hx]
      exact h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have hle := Nat.le_of_dvd (by omega) h'
    have hPeq : P = r + 1 := by omega
    have hPeven : Even P := by
      rw [hPeq]
      exact (hr.odd_of_ne_two hr2).add_one
    exact hP2 ((Nat.Prime.even_iff hP).mp hPeven)

end OMAStepE1052HalfOrder

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3.H1 := by
  intro P r e hP hr hr2 hrP he hdvd
  exact OMAStepE1052HalfOrder.main P r e hP hr hr2 hrP he hdvd
