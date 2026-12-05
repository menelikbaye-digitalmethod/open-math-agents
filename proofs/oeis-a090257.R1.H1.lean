import OMAReductions.R_oeis_a090257_R1
import Mathlib

-- Step oeis-a090257.R1.H1. Credit: OEIS A090257; proof by claude-code (agent S2c).

/-!
Induction: the concatenation `(s (n + 1)).1` is `2 (mod 3)` (base `11`). At the next step let `k` be the least
positive square making the extended concatenation prime. If there is none, `k = sInf ∅ = 0` and nothing changes.
Otherwise `10^L ≡ 1 (mod 3)`, so the new concatenation is `≡ 2 + k`; a square is `0` or `1 (mod 3)`, and `k ≡ 1`
would make the prime (at least `21`) a multiple of 3. So `k = r^2` with `3 ∣ r`, `9 ∣ k`, and the invariant holds.
-/

namespace OMA.A090257Step

open OMA.S_oeis_a090257

/-- From a concatenation `c ≡ 2 (mod 3)`, the least admissible square is a multiple of 9 and the
new concatenation is again `≡ 2 (mod 3)`. -/
theorem step (c : ℕ) (hc : c % 3 = 2) :
    9 ∣ sInf {m : ℕ | 0 < m ∧ IsSquare m ∧ (c * 10 ^ (Nat.digits 10 m).length + m).Prime} ∧
    (c * 10 ^ (Nat.digits 10 (sInf {m : ℕ | 0 < m ∧ IsSquare m ∧
        (c * 10 ^ (Nat.digits 10 m).length + m).Prime})).length +
      sInf {m : ℕ | 0 < m ∧ IsSquare m ∧ (c * 10 ^ (Nat.digits 10 m).length + m).Prime}) % 3 = 2 := by
  set S := {m : ℕ | 0 < m ∧ IsSquare m ∧ (c * 10 ^ (Nat.digits 10 m).length + m).Prime} with hS
  have hpow : ∀ L : ℕ, 10 ^ L % 3 = 1 := by
    intro L
    rw [Nat.pow_mod]
    norm_num
  rcases Set.eq_empty_or_nonempty S with he | hne
  · rw [he, Nat.sInf_empty]
    refine ⟨dvd_zero 9, ?_⟩
    simpa using hc
  obtain ⟨hk0, ⟨r, hr⟩, hkp⟩ := Nat.sInf_mem hne
  set k := sInf S with hkdef
  set L := (Nat.digits 10 k).length with hL
  have hL1 : 1 ≤ L := by
    rw [hL]
    have : Nat.digits 10 k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    exact List.length_pos_iff.mpr this
  have h10 : 10 ≤ 10 ^ L := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ L := Nat.pow_le_pow_right (by norm_num) hL1
  have hmod : (c * 10 ^ L + k) % 3 = (2 + k % 3) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod, hc, hpow]
  have hk3 : k % 3 = 0 := by
    have hsq : k % 3 = 0 ∨ k % 3 = 1 := by
      rw [hr, Nat.mul_mod]
      rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with h | h | h <;> rw [h] <;> norm_num
    rcases hsq with h | h
    · exact h
    · exfalso
      have h0 : (c * 10 ^ L + k) % 3 = 0 := by rw [hmod, h]
      have := (Nat.Prime.eq_one_or_self_of_dvd hkp 3 (Nat.dvd_of_mod_eq_zero h0))
      have hc2 : 2 ≤ c := by omega
      have : 20 ≤ c * 10 ^ L := by nlinarith
      omega
  refine ⟨?_, ?_⟩
  · have h3r : 3 ∣ r := by
      have : 3 ∣ r * r := by rw [← hr]; exact Nat.dvd_of_mod_eq_zero hk3
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp this with h | h <;> exact h
    obtain ⟨t, rfl⟩ := h3r
    rw [hr]
    exact ⟨t * t, by ring⟩
  · rw [hmod, hk3]

theorem inv : ∀ n : ℕ, (s (n + 1)).1 % 3 = 2 := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    show (((s (m + 1)).1 * 10 ^ (Nat.digits 10 (sInf {x : ℕ | 0 < x ∧ IsSquare x ∧
      ((s (m + 1)).1 * 10 ^ (Nat.digits 10 x).length + x).Prime})).length +
      sInf {x : ℕ | 0 < x ∧ IsSquare x ∧
        ((s (m + 1)).1 * 10 ^ (Nat.digits 10 x).length + x).Prime}) % 3 = 2)
    exact (step _ ih).2

theorem solution : ∀ n : ℕ, 1 < n → 9 ∣ a n := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  show 9 ∣ sInf {x : ℕ | 0 < x ∧ IsSquare x ∧
    ((s (m + 1)).1 * 10 ^ (Nat.digits 10 x).length + x).Prime}
  exact (step _ (inv m)).1

end OMA.A090257Step

theorem OMA.solution : OMA.R_oeis_a090257_R1.H1 := OMA.A090257Step.solution

