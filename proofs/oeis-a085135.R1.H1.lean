import OMAReductions.R_oeis_a085135_R1
import Mathlib

-- Step oeis-a085135.R1.H1: hypothesis H1 of reduction oeis-a085135.R1
-- Credit: @ehsanmok

open OMA.S_oeis_a085135

theorem OMA.solution : OMA.R_oeis_a085135_R1.H1 := by
  intro n hn hrot hnt
  set d := Nat.digits 10 n with hd
  have hne : d ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  set a := d.getLast hne with ha
  set L := d.dropLast with hL
  have hdL : d = L ++ [a] := (List.dropLast_append_getLast hne).symm
  have ha0 : a ≠ 0 := Nat.getLast_digit_ne_zero 10 hn.ne'
  have ha10 : a < 10 := Nat.digits_lt_base (by norm_num) (List.getLast_mem hne)
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.ofDigits 10 L := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = L.length := ⟨_, rfl⟩
  have hnm : n = m + 10 ^ k * a := by
    have h1 : Nat.ofDigits 10 d = n := Nat.ofDigits_digits 10 n
    rw [hdL, Nat.ofDigits_append] at h1
    simp [Nat.ofDigits] at h1
    rw [hm, hk]; linarith
  have hrotk : d.rotate k = a :: L := by
    rw [hdL, hk]; exact List.rotate_append_length_eq L [a]
  have hy : Is7Smooth (a + 10 * m) := by
    have := hrot k
    rw [hrotk, Nat.ofDigits_cons, ← hm] at this
    exact this
  have hn7 : Is7Smooth n := by
    have := hrot 0
    rw [List.rotate_zero, Nat.ofDigits_digits] at this
    exact this
  have hz : Is7Smooth (10 ^ (k+1)) := by
    refine ⟨by positivity, fun p hp hdvd => ?_⟩
    have h10 : p ∣ 10 := hp.dvd_of_dvd_pow hdvd
    have : p ≤ 10 := Nat.le_of_dvd (by norm_num) h10
    interval_cases p <;> first | omega | (exfalso; norm_num at hp)
  have hm0 : m ≠ 0 := by
    intro h0
    apply hnt
    exact ⟨a, k, by omega, by omega, by rw [hnm, h0]; ring⟩
  refine ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hn7, a + 10 * m, 10 ^ (k+1), hy, hz,
    by omega, ?_, ?_⟩
  · exact Nat.one_lt_pow (by omega) (by norm_num)
  · rw [hnm]; ring
