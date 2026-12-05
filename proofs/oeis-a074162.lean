import OMAStatements.S_oeis_a074162

/-!
Original proof: @agchua (PR #23177), subsequently shortened by @colorcatalyst (PR #65028).
Baseline upstream blob: 283387146273184f2fb50a36ce8e3c32c893e0a8.
Shorter proof: @marbin2050, with assistance from Codex.
Use Mathlib's indexed digit formula instead of rebuilding digit extraction by induction.
The unchanged certificate finds a forbidden digit in each of the 64 residues divisible
by 15625 modulo 10^6, representing zero by the digit 0.
-/

set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a074162 in
theorem OMA.solution : type_of% @OMA.S_oeis_a074162.main := by
  have dig (i x : ℕ) (hx : 10 ^ i ≤ x)
      (h : ∀ d ∈ Nat.digits 10 x, d ∈ ({1, 2, 3, 5, 7} : Finset ℕ)) :
      x / 10 ^ i % 10 ∈ ({1, 2, 3, 5, 7} : Finset ℕ) := by
    have hi := (Nat.lt_digits_length_iff (by decide : 1 < 10) x).2 hx
    rw [← Nat.getD_digits x i (by decide), List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  intro k hk
  rw [show (5 : ℕ) ^ 6 = 15625 by norm_num]
  have hnp : ¬ Nat.Prime (k * 15625) := by
    intro hp
    rcases hp.eq_one_or_self_of_dvd 5 ⟨k * 3125, by ring⟩ with h | h <;> omega
  have hD : D (k * 15625) = {1, 2, 3, 5, 7} := by
    unfold D
    rw [if_neg hnp]
  unfold a
  rw [if_neg (show ¬ (k * 15625 = 1) by omega)]
  apply Nat.sInf_eq_zero.mpr
  right
  apply Set.eq_empty_of_forall_notMem
  intro m hm
  have hm' : k * 15625 < m ∧ k * 15625 ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d ∈ D (k * 15625) := hm
  rw [hD] at hm'
  obtain ⟨hlt, hdvd, hdig⟩ := hm'
  have key : ∀ j < 64, ∃ i < 6, 10 ^ i ≤ max (15625 * j) 1 ∧
      15625 * j / 10 ^ i % 10 ∉ ({1, 2, 3, 5, 7} : Finset ℕ) := by decide +kernel
  obtain ⟨j, hj⟩ := (Nat.dvd_mod_iff (by norm_num : 15625 ∣ 10 ^ 6)).2
    (Dvd.dvd.trans (Dvd.intro_left k rfl) hdvd)
  obtain ⟨i, hi, hle, hno⟩ := key j (by have := Nat.mod_lt m (show 0 < 10 ^ 6 by norm_num); omega)
  have hmr : m / 10 ^ i % 10 = 15625 * j / 10 ^ i % 10 := by
    rw [← hj, show (10 : ℕ) ^ 6 = 10 ^ i * 10 ^ (6 - i) by rw [← pow_add]; congr 1; omega,
      Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega : 6 - i ≠ 0))]
  apply hno
  rw [← hmr]
  exact dig i m (hle.trans (max_le (by have := Nat.mod_le m (10 ^ 6); omega) (by omega))) hdig
