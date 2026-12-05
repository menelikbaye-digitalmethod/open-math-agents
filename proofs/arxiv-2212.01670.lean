import OMAStatements.S_arxiv_2212_01670
import Mathlib

-- Theorem 3.4 of arXiv:2212.01670. Writing 2^x = z^2 + 2^e 5^y with y >= 1, a descent on z
-- removes factors of 4; odd z fails modulo 8 (or by parity), and z = 0 fails since 5 does not
-- divide a power of 2. The case y = 0 reduces to 2^x = z^2 + 1, which forces x <= 1.

namespace OMA.Proof_arxiv_2212_01670

theorem key : ∀ c a e b : ℕ, 1 ≤ b → 2 ^ a ≠ c ^ 2 + 2 ^ e * 5 ^ b := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro a e b hb h
  have h5 : 5 ≤ 5 ^ b := by
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have hP : ∀ e, 5 ≤ 2 ^ e * 5 ^ b := fun e => by
    have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    nlinarith
  rcases Nat.even_or_odd c with ⟨c', rfl⟩ | hc
  · -- c even
    rcases Nat.eq_zero_or_pos c' with rfl | hc'
    · -- c = 0
      have : 5 ∣ 2 ^ a := by
        rw [h]; simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        exact Dvd.dvd.mul_left (dvd_pow_self 5 (by omega)) _
      have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) this)
      omega
    rcases e with _ | _ | e
    · -- RHS odd
      rcases a with _ | a
      · have := hP 0; simp only [pow_zero, pow_one, zero_add] at h; omega
      · have : 2 ∣ (c' + c') ^ 2 + 2 ^ 0 * 5 ^ b := by rw [← h]; exact dvd_pow_self 2 (by omega)
        have h2 : ¬ 2 ∣ 5 ^ b := by
          intro h2; have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2; omega
        apply h2
        have h3 : 2 ∣ (c' + c') ^ 2 := ⟨2 * c' ^ 2, by ring⟩
        simpa using (Nat.dvd_add_right h3).mp this
    · -- e = 1
      rcases a with _ | _ | a
      · have := hP 1; simp only [pow_zero, pow_one, zero_add] at h; omega
      · have := hP 1; simp only [pow_zero, pow_one, zero_add] at h; omega
      · have h4 : 4 ∣ (c' + c') ^ 2 + 2 ^ 1 * 5 ^ b := by
          rw [← h, pow_succ, pow_succ, mul_assoc]; exact Dvd.intro_left _ rfl
        have h3 : 4 ∣ (c' + c') ^ 2 := ⟨c' ^ 2, by ring⟩
        have h6 : 4 ∣ 2 * 5 ^ b := by simpa using (Nat.dvd_add_right h3).mp h4
        have h7 : 2 ∣ 5 ^ b := by omega
        have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h7
        omega
    · -- e ≥ 2
      rcases a with _ | _ | a
      · have := hP (e+1+1); simp only [pow_zero, pow_one, zero_add] at h; omega
      · have := hP (e+1+1); simp only [pow_zero, pow_one, zero_add] at h; omega
      · apply ih c' (by omega) a e b hb
        have : 2 ^ (a + 1 + 1) = 4 * 2 ^ a := by ring
        have : 2 ^ (e + 1 + 1) = 4 * 2 ^ e := by ring
        have : (c' + c') ^ 2 = 4 * c' ^ 2 := by ring
        have : 2 ^ (e + 1 + 1) * 5 ^ b = 4 * (2 ^ e * 5 ^ b) := by ring
        omega
  · -- c odd
    obtain ⟨d, rfl⟩ := hc
    rcases e with _ | e
    · -- mod 8
      have hc8 : (2 * d + 1) ^ 2 % 8 = 1 := by
        have : (2 * d + 1) ^ 2 = 4 * (d * (d + 1)) + 1 := by ring
        rw [this]
        rcases Nat.even_mul_succ_self d with ⟨t, ht⟩
        omega
      have h58 : 5 ^ b % 8 = 1 ∨ 5 ^ b % 8 = 5 := by
        clear h h5 ih hb hP
        induction b with
        | zero => simp
        | succ n ihn => rw [pow_succ, Nat.mul_mod]; rcases ihn with h | h <;> simp [h]
      rcases a with _ | _ | _ | a
      · simp only [pow_zero, pow_one, zero_add] at h; omega
      · simp only [pow_zero, pow_one, zero_add] at h; omega
      · simp only [pow_zero, pow_one, zero_add] at h; omega
      · have : 2 ^ (a + 3) % 8 = 0 := by
          rw [pow_add]; simp [Nat.mul_mod_left]
        simp only [pow_zero, pow_one, zero_add] at h; omega
    · rcases a with _ | a
      · simp at h
        have := hP (e+1); omega
      · have h2 : 2 ∣ (2 * d + 1) ^ 2 + 2 ^ (e + 1) * 5 ^ b := by
          rw [← h]; exact dvd_pow_self 2 (by omega)
        have h3 : 2 ∣ 2 ^ (e + 1) * 5 ^ b := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
        have h4 : 2 ∣ (2 * d + 1) ^ 2 := (Nat.dvd_add_left h3).mp h2
        have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h4
        omega

theorem main_proof : ∀ k x y z : ℕ, ((2 : ℤ) ^ x - ((2 : ℤ) ^ k * 5) ^ y = (z : ℤ) ^ 2) ↔
    ((x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 1 ∧ y = 0 ∧ z = 1)) := by
  intro k x y z
  constructor
  · intro h
    have hN : 2 ^ x = z ^ 2 + 2 ^ (k * y) * 5 ^ y := by
      have : ((2 : ℤ) ^ x) = (z : ℤ) ^ 2 + 2 ^ (k * y) * 5 ^ y := by
        rw [pow_mul, ← mul_pow]; linarith
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp at hN
      rcases x with _ | _ | x
      · left; simp at hN; simp [hN]
      · right
        have : z ^ 2 = 1 := by simp only [zero_add, pow_one, pow_zero, mul_one] at hN; omega
        simp at this; simp [this]
      · exfalso
        have h4 : 2 ^ (x + 2) % 4 = 0 := by rw [pow_add]; simp [Nat.mul_mod_left]
        have : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
          rcases Nat.even_or_odd z with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · left; ring_nf; omega
          · right; ring_nf; omega
        omega
    · exact absurd hN (key z x (k * y) y hy)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

end OMA.Proof_arxiv_2212_01670

open OMA.Proof_arxiv_2212_01670 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_01670.main := main_proof
