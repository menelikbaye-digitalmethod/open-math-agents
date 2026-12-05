import OMAReductions.R_mse_3534503_R2
import Mathlib

namespace MSE3534503

lemma L0 (p r q : ℕ) (hdvd : q ∣ ∑ i ∈ Finset.range r, p ^ i) :
    (∑ i ∈ Finset.range r, (p : ZMod q) ^ i) = 0 ∧ (p : ZMod q) ^ r = 1 := by
  have hS : ∑ i ∈ Finset.range r, (p : ZMod q) ^ i = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at this
    exact this
  refine ⟨hS, ?_⟩
  have := geom_sum_mul (p : ZMod q) r
  rw [hS, zero_mul] at this
  exact (sub_eq_zero.mp this.symm)

lemma L1 (p r q : ℕ) (hr : r.Prime) (hq : q.Prime)
    (hdvd : q ∣ ∑ i ∈ Finset.range r, p ^ i) : q = r ∨ r < q := by
  haveI := Fact.mk hq
  obtain ⟨hS, hpow⟩ := L0 p r q hdvd
  rcases hr.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · left
    rw [orderOf_eq_one_iff] at h
    rw [h] at hS
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hS
    have : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp hS
    exact (Nat.prime_dvd_prime_iff_eq hq hr).mp this
  · right
    have ha0 : (p : ZMod q) ≠ 0 := by
      intro h0; rw [h0, zero_pow hr.ne_zero] at hpow; exact zero_ne_one hpow
    have h1 := ZMod.orderOf_dvd_card_sub_one ha0
    rw [h] at h1
    have h2 := hq.two_le
    have := Nat.le_of_dvd (by omega) h1
    omega

end MSE3534503

open MSE3534503 in
theorem OMA.solution : OMA.R_mse_3534503_R2.H1 := by
  intro p r hp hp2 hr hr2
  set S := ∑ i ∈ Finset.range r, p ^ i with hSdef
  have hSr : r < S := by
    obtain ⟨s, hs⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
    rw [hSdef, hs, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : s + 1 < p ^ (s + 1) := Nat.lt_pow_self (by omega)
    have h2 : 0 < p ^ s := by positivity
    omega
  have hS1 : S ≠ 1 := by omega
  by_cases hrS : r ∣ S
  · haveI := Fact.mk hr
    have hp1 : r ∣ p - 1 := by
      obtain ⟨_, hpow⟩ := L0 p r r hrS
      rw [ZMod.pow_card] at hpow
      have : ((p - 1 : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_sub (by omega), hpow]; simp
      exact (ZMod.natCast_eq_zero_iff _ r).mp this
    have hnd : ¬ r ∣ p := by
      intro h
      have : r ∣ p - (p - 1) := Nat.dvd_sub h hp1
      rw [show p - (p - 1) = 1 by omega] at this
      exact hr.one_lt.ne' (Nat.dvd_one.mp this)
    have hgeom : p ^ r - 1 = S * (p - 1) := by
      have h := geom_sum_mul (p : ℤ) r
      have hp1' : 1 ≤ p ^ r := Nat.one_le_pow _ _ (by omega)
      zify [hp1', (by omega : 1 ≤ p)]
      rw [hSdef]
      push_cast
      exact h.symm
    have hv : padicValNat r S = 1 := by
      have hlte := padicValNat.pow_sub_pow (p := r) (hr.odd_of_ne_two (by omega))
        (x := p) (y := 1) (by omega) hp1 hnd (n := r) hr.ne_zero
      rw [one_pow, hgeom, padicValNat.mul (by omega) (by omega), padicValNat_self] at hlte
      omega
    set T := S / r with hTdef
    have hST : S = r * T := (Nat.mul_div_cancel' hrS).symm
    have hT1 : T ≠ 1 := by intro h; rw [h] at hST; omega
    have hrT : ¬ r ∣ T := by
      intro h
      have h2 : r ^ 2 ∣ S := by rw [hST, pow_two]; exact Nat.mul_dvd_mul_left r h
      have := (padicValNat_dvd_iff_le (by omega)).mp h2
      omega
    have hqS : T.minFac ∣ S := by rw [hST]; exact Dvd.dvd.mul_left (Nat.minFac_dvd T) r
    refine ⟨T.minFac, Nat.minFac_prime hT1, hqS, ?_⟩
    rcases L1 p r _ hr (Nat.minFac_prime hT1) hqS with h | h
    · exfalso; apply hrT; rw [← h]; exact Nat.minFac_dvd T
    · exact h
  · refine ⟨S.minFac, Nat.minFac_prime hS1, Nat.minFac_dvd S, ?_⟩
    rcases L1 p r _ hr (Nat.minFac_prime hS1) (Nat.minFac_dvd S) with h | h
    · exfalso; apply hrS; rw [← h]; exact Nat.minFac_dvd S
    · exact h
