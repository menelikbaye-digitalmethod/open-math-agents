import OMAReductions.R_oeis_a074270_R1
import Mathlib

-- Step oeis-a074270.R1.H1. Credit: OEIS A074270; proof by claude-code (agent S2b).

/-!
Write `P = a x + b`. If `a = 0` take `X = |b|`. Otherwise put `B = |b|`, `v = a (B + 1) + b`, so `v` has the
sign of `a` and `|v| ≥ |a|`, and take `X = B + 1 + |v|`. Then `a X + b = v + a |v| = v (1 + |a|)`, and every
prime factor of it divides `v` or `1 + |a|`, so it is at most `|v| ≤ X` or `1 + |a| ≤ X`.
-/

namespace OMA.A074270Step

theorem linear (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ X : ℕ, 0 < X ∧ a * (X : ℤ) + b ≠ 0 ∧
      ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ a * (X : ℤ) + b → p ≤ X := by
  have hB0 : (0 : ℤ) ≤ (b.natAbs : ℤ) := Int.natCast_nonneg _
  have hB1 : b ≤ (b.natAbs : ℤ) := by rcases Int.natAbs_eq b with h | h <;> omega
  have hB2 : -b ≤ (b.natAbs : ℤ) := by rcases Int.natAbs_eq b with h | h <;> omega
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = a * ((b.natAbs : ℤ) + 1) + b := ⟨_, rfl⟩
  rcases lt_trichotomy a 0 with ha | ha | ha
  · -- a < 0: v ≤ a < 0
    have hva : v ≤ a := by
      rw [hv]
      nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ -a - 1) hB0]
    have hX : ((b.natAbs + 1 + (-v).toNat : ℕ) : ℤ) = (b.natAbs : ℤ) + 1 - v := by
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hval : a * ((b.natAbs : ℤ) + 1 - v) + b = v * (1 - a) := by
      rw [hv]; ring
    refine ⟨b.natAbs + 1 + (-v).toNat, by omega, ?_, ?_⟩
    · rw [hX, hval]
      have : v * (1 - a) < 0 := by nlinarith
      exact this.ne
    · intro p hp hd
      rw [hX, hval] at hd
      have hpZ := Nat.prime_iff_prime_int.mp hp
      have hle : (p : ℤ) ≤ ((b.natAbs + 1 + (-v).toNat : ℕ) : ℤ) := by
        rw [hX]
        rcases hpZ.dvd_or_dvd hd with h | h
        · have := Int.le_of_dvd (by omega : 0 < -v) (dvd_neg.mpr h)
          omega
        · have := Int.le_of_dvd (by omega : 0 < 1 - a) h
          omega
      exact_mod_cast hle
  · -- a = 0
    subst ha
    have hb : b ≠ 0 := by
      rcases hab with h | h
      · exact absurd rfl h
      · exact h
    refine ⟨b.natAbs, Int.natAbs_pos.mpr hb, by simpa using hb, ?_⟩
    intro p hp hd
    have hd' : (p : ℤ) ∣ b := by simpa using hd
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natCast_dvd.mp hd')
  · -- a > 0: v ≥ a > 0
    have hva : a ≤ v := by
      rw [hv]
      nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ a - 1) hB0]
    have hX : ((b.natAbs + 1 + v.toNat : ℕ) : ℤ) = (b.natAbs : ℤ) + 1 + v := by
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
    have hval : a * ((b.natAbs : ℤ) + 1 + v) + b = v * (1 + a) := by
      rw [hv]; ring
    refine ⟨b.natAbs + 1 + v.toNat, by omega, ?_, ?_⟩
    · rw [hX, hval]
      have : 0 < v * (1 + a) := by nlinarith
      exact this.ne'
    · intro p hp hd
      rw [hX, hval] at hd
      have hpZ := Nat.prime_iff_prime_int.mp hp
      have hle : (p : ℤ) ≤ ((b.natAbs + 1 + v.toNat : ℕ) : ℤ) := by
        rw [hX]
        rcases hpZ.dvd_or_dvd hd with h | h
        · have := Int.le_of_dvd (by omega : 0 < v) h
          omega
        · have := Int.le_of_dvd (by omega : 0 < 1 + a) h
          omega
      exact_mod_cast hle

end OMA.A074270Step

theorem OMA.solution : OMA.R_oeis_a074270_R1.H1 := by
  intro P hP hdeg
  have hPeq := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
  have heval : ∀ x : ℤ, P.eval x = P.coeff 1 * x + P.coeff 0 := by
    intro x
    conv_lhs => rw [hPeq]
    simp
  have hab : P.coeff 1 ≠ 0 ∨ P.coeff 0 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hP
    rw [hPeq, hcon.1, hcon.2]
    simp
  obtain ⟨n, hn0, hne, hpr⟩ := OMA.A074270Step.linear _ _ hab
  refine ⟨n, hn0, ?_, ?_⟩
  · rw [heval]
    exact hne
  · intro p hp hd
    rw [heval] at hd
    exact hpr p hp hd

