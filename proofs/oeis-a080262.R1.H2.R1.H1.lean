import OMAReductions.R_oeis_a080262_R1_H2_R1
import Mathlib

open OMA.S_oeis_a080262

lemma OMA.four_dvd {m : ℕ} (hm : Even m) (h : IsPerfectPower m) : 4 ∣ m := by
  obtain ⟨a, b, _, hb, rfl⟩ := h
  have ha : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (even_iff_two_dvd.mp hm)
  simpa using (pow_dvd_pow 2 hb).trans (pow_dvd_pow_of_dvd ha b)

theorem OMA.solution : OMA.R_oeis_a080262_R1_H2_R1.H1 := by
  intro x _ he hp hp2
  have h1 := OMA.four_dvd he hp
  have h2 := OMA.four_dvd (he.add (by norm_num : Even 2)) hp2
  omega
