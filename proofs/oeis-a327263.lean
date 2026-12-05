import OMAStatements.S_oeis_a327263
import Mathlib

namespace OMAa327263

open OMA.S_oeis_a327263

lemma U_ee (s t : ℕ) : U 3 (2 * s) (2 * t) = 6 * (s * t) := by
  have h1 : (2 * s) % 2 = 0 := by omega
  have h2 : (2 * t) % 2 = 0 := by omega
  have h3 : (2 * s) / 2 = s := by omega
  have h4 : (2 * t) / 2 = t := by omega
  simp [U, offset, h1, h2, h3, h4]; ring

lemma U_eo (s t : ℕ) : U 3 (2 * s) (2 * t + 1) = 6 * (s * t) + 2 * s := by
  have h1 : (2 * s) % 2 = 0 := by omega
  have h2 : (2 * t + 1) % 2 = 1 := by omega
  have h3 : (2 * s) / 2 = s := by omega
  have h4 : (2 * t + 1) / 2 = t := by omega
  simp [U, offset, h1, h2, h3, h4]; ring

lemma U_oe (s t : ℕ) : U 3 (2 * s + 1) (2 * t) = 6 * (s * t) + 2 * t := by
  have h1 : (2 * s + 1) % 2 = 1 := by omega
  have h2 : (2 * t) % 2 = 0 := by omega
  have h3 : (2 * s + 1) / 2 = s := by omega
  have h4 : (2 * t) / 2 = t := by omega
  simp [U, offset, h1, h2, h3, h4]; ring

lemma U_oo (s t : ℕ) : U 3 (2 * s + 1) (2 * t + 1) = 6 * (s * t) + 2 * s + 2 * t + 1 := by
  have h1 : (2 * s + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1) % 2 = 1 := by omega
  have h3 : (2 * s + 1) / 2 = s := by omega
  have h4 : (2 * t + 1) / 2 = t := by omega
  unfold U offset
  rw [if_neg (show ¬ ((2 * s + 1) % 2 = 0) by omega),
    if_neg (show ¬ ((2 * t + 1) % 2 = 0) by omega), h3, h4]
  have e : 2 * 3 * s * t = 6 * (s * t) := by ring
  omega

end OMAa327263

open OMAa327263 in
theorem OMA.solution : type_of% @OMA.S_oeis_a327263.main := by
  intro x hx hev
  obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m := ⟨x / 2, by omega⟩
  constructor
  · rintro ⟨_, hno⟩
    have hm : m % 3 = 2 := by
      by_contra hc
      apply hno
      rcases (by omega : m % 3 = 0 ∨ m % 3 = 1) with h0 | h1
      · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k := ⟨m / 3, by omega⟩
        refine ⟨2 * k, 2 * 1, by omega, by omega, ?_⟩
        rw [U_ee]; ring
      · obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t + 1 := ⟨m / 3, by omega⟩
        refine ⟨2 * 1, 2 * t + 1, by omega, by omega, ?_⟩
        rw [U_eo]; ring
    have hmp : m.Prime := by
      by_contra hnp
      apply hno
      obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
      have hp2 := hp.two_le
      have hk2 : 2 ≤ k := by
        rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with h | h | h
        · subst h; omega
        · subst h; rw [mul_one] at hk; exact absurd (hk ▸ hp) hnp
        · exact h
      have hpk : (p % 3) * (k % 3) % 3 = 2 := by rw [← Nat.mul_mod, ← hk]; exact hm
      have hu : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have hv : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
      rcases (by omega : p % 3 = 1 ∨ k % 3 = 1 ∨ (p % 3 ≠ 1 ∧ k % 3 ≠ 1)) with h | h | h
      · obtain ⟨t, rfl⟩ : ∃ t, p = 3 * t + 1 := ⟨p / 3, by omega⟩
        refine ⟨2 * k, 2 * t + 1, by omega, by omega, ?_⟩
        rw [U_eo, hk]; ring
      · obtain ⟨t, rfl⟩ : ∃ t, k = 3 * t + 1 := ⟨k / 3, by omega⟩
        refine ⟨2 * p, 2 * t + 1, by omega, by omega, ?_⟩
        rw [U_eo, hk]; ring
      · exfalso
        obtain ⟨h1, h2⟩ := h
        have e1 : p % 3 = 0 ∨ p % 3 = 2 := by omega
        have e2 : k % 3 = 0 ∨ k % 3 = 2 := by omega
        rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1, e2] at hpk <;> norm_num at hpk
    exact ⟨by omega, 2, m, Nat.prime_two, hmp, rfl⟩
  · rintro ⟨h6, p, q, hp, hq, hpq⟩
    refine ⟨by omega, ?_⟩
    rintro ⟨a, b, ha, hb, hU⟩
    have hmp : m.Prime := by
      have h2 : 2 ∣ p * q := ⟨m, hpq.symm⟩
      rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h | h
      · have e : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
        subst e
        have : m = q := by omega
        rw [this]; exact hq
      · have e : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
        subst e
        have : m = p := by omega
        rw [this]; exact hp
    obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' a <;> obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' b
    · rw [U_ee] at hU
      omega
    · rw [U_eo] at hU
      have hm' : m = s * (3 * t + 1) := by
        have e : 2 * m = 2 * (s * (3 * t + 1)) := by rw [← hU]; ring
        omega
      have hd : (3 * t + 1) ∣ m := ⟨s, by rw [hm']; ring⟩
      rcases hmp.eq_one_or_self_of_dvd _ hd with h | h <;> omega
    · rw [U_oe] at hU
      have hm' : m = t * (3 * s + 1) := by
        have e : 2 * m = 2 * (t * (3 * s + 1)) := by rw [← hU]; ring
        omega
      have hd : (3 * s + 1) ∣ m := ⟨t, by rw [hm']; ring⟩
      rcases hmp.eq_one_or_self_of_dvd _ hd with h | h <;> omega
    · rw [U_oo] at hU
      omega
