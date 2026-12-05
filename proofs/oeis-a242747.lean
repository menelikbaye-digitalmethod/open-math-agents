import OMAStatements.S_oeis_a242747
import Mathlib

/-!
Disproof of Orr's conjecture in A242747 (the claim is FALSE).

For n = 8 we show that no k > 8! - 8 = 40312 is valid. Put m = k + 8 > 8! = 40320.
* If m is composite, m = a * b with 2 ≤ a = minFac m ≤ b, and both factors (or a and 2a when
  a = b) are distinct numbers ≤ k, so m divides k!; then m divides 8!, impossible as m > 8!.
* If m = p is prime, Wilson gives (p-1)! = k! * (k+1) * ... * (k+7) = -1 in ZMod p, and since
  k + i = i - 8 there, k! * 5040 = 1. With k! = -40320 this gives 40320 * 5040 + 1 = 0 in ZMod p,
  so p divides 203212801 = 11 * 73 * 83 * 3049, hence p ≤ 3049, impossible.
So there is no valid k above 8! - 8, and the unique-existence part of the claim fails at n = 8.
-/

namespace OMA.P_oeis_a242747

open Nat

lemma mul_dvd_fact {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hbk : b ≤ k) : a * b ∣ k ! := by
  have h1 : a ∣ (b - 1)! := Nat.dvd_factorial ha (by omega)
  have h2 : b ! = b * (b - 1)! := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega]
    rw [Nat.factorial_succ, show b - 1 + 1 = b by omega]
  have h3 : a * b ∣ b ! := by
    rw [h2, mul_comm a b]; exact Nat.mul_dvd_mul_left b h1
  exact h3.trans (Nat.factorial_dvd_factorial hbk)

lemma composite_dvd {k : ℕ} (hk : 40312 < k) (hp : ¬ (k + 8).Prime) : (k + 8) ∣ k ! := by
  set m := k + 8 with hm
  have hm0 : 0 < m := by omega
  have hsq := Nat.minFac_sq_le_self hm0 hp
  set a := m.minFac with ha
  have ha1 : m ≠ 1 := by omega
  have hapr : a.Prime := Nat.minFac_prime ha1
  have ha2 := hapr.two_le
  have hdvd : a ∣ m := Nat.minFac_dvd m
  obtain ⟨b, hb⟩ := hdvd
  have hab : a ≤ b := by nlinarith
  have ha200 : 200 < b := by nlinarith
  rcases lt_or_eq_of_le hab with h | h
  · rw [hb]
    apply mul_dvd_fact (by omega) h
    nlinarith
  · subst h
    have h2 : a * (2 * a) ∣ k ! := mul_dvd_fact (by omega) (by omega) (by nlinarith)
    rw [hb]
    exact (Dvd.intro 2 (by ring)).trans h2

lemma prime_case {k : ℕ} (hk : 40312 < k) (hp : (k + 8).Prime) (hv : (k + 8) ∣ k ! + 8 !) :
    False := by
  have := Fact.mk hp
  have hw := @ZMod.wilsons_lemma (k + 8) _
  have he : (k + 8 - 1)! = (k + 7) * ((k + 6) * ((k + 5) * ((k + 4) * ((k + 3) * ((k + 2) *
      ((k + 1) * k !)))))) := by
    rw [show k + 8 - 1 = k + 7 by omega]
    simp only [Nat.factorial_succ]
  rw [he] at hw
  push_cast at hw
  have hz : ((k + 8 : ℕ) : ZMod (k + 8)) = 0 := ZMod.natCast_self _
  rw [show (8 ! : ℕ) = 40320 by decide] at hv
  have hv' : ((k ! + 40320 : ℕ) : ZMod (k + 8)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hv
  push_cast at hz hv'
  have hk8 : (k : ZMod (k + 8)) = -8 := by linear_combination hz
  rw [hk8] at hw
  have hN : ((203212801 : ℕ) : ZMod (k + 8)) = 0 := by
    push_cast
    linear_combination (5040 : ZMod (k + 8)) * hv' + hw
  rw [ZMod.natCast_eq_zero_iff, show (203212801 : ℕ) = 11 * 73 * 83 * 3049 by norm_num] at hN
  have hle : k + 8 ≤ 3049 := by
    rcases (Nat.Prime.dvd_mul hp).mp hN with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
        · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
        · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
      · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
    · exact Nat.le_of_dvd (by norm_num) h
  omega

lemma no_large (k : ℕ) (hk : 40312 < k) : ¬ OMA.S_oeis_a242747.Valid 8 k := by
  intro hv
  unfold OMA.S_oeis_a242747.Valid at hv
  by_cases hp : (k + 8).Prime
  · exact prime_case hk hp hv
  · have h1 := composite_dvd hk hp
    have h2 : (k + 8) ∣ 8 ! := (Nat.dvd_add_right h1).mp hv
    have h3 := Nat.le_of_dvd (Nat.factorial_pos 8) h2
    rw [show (8 ! : ℕ) = 40320 by decide] at h3
    omega

end OMA.P_oeis_a242747

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a242747.main) := by
  intro h
  obtain ⟨-, k, ⟨hk, hv⟩, -⟩ := h 8 (by norm_num)
  rw [show Nat.factorial 8 - 8 = 40312 by decide] at hk
  exact OMA.P_oeis_a242747.no_large k hk hv
