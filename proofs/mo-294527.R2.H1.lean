import OMAReductions.R_mo_294527_R2

/-!
Self-contained proof of the finite initial range `H1` for MathOverflow 294527:
every concatenation of consecutive Mersenne numbers that is congruent to six
modulo seven and at most `10^28` is composite.  Only the indices `1 ≤ n < 47`
have value at most `10^28`; among them exactly `n = 10, 11, 14, 28, 32` are six
modulo seven, with proper divisors `19, 479, 11, 233, 131`.
-/

namespace MO294527H1

open OMA.S_mo_294527

/-- From index 47 on the value exceeds `10^28`: the left block is above `10^14`
and the right block has at least fourteen digits. -/
theorem big_of_ge {n : ℕ} (h47 : 47 ≤ n) : 10 ^ 28 < concatenation n := by
  have hp : (2 : ℕ) ^ 47 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h47
  have hq : (2 : ℕ) ^ 46 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlog : 13 ≤ Nat.log 10 (2 ^ (n - 1) - 1) := by
    apply Nat.le_log_of_pow_le (by decide)
    have h : (10 : ℕ) ^ 13 + 1 ≤ 2 ^ 46 := by norm_num
    omega
  have hten : (10 : ℕ) ^ 14 ≤ 10 ^ (Nat.log 10 (2 ^ (n - 1) - 1) + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hleft : (10 : ℕ) ^ 14 + 1 ≤ 2 ^ n - 1 := by
    have h : (10 : ℕ) ^ 14 + 2 ≤ 2 ^ 47 := by norm_num
    omega
  have hmul : (10 ^ 14 + 1) * 10 ^ 14 ≤
      (2 ^ n - 1) * 10 ^ (Nat.log 10 (2 ^ (n - 1) - 1) + 1) :=
    Nat.mul_le_mul hleft hten
  have hc : concatenation n =
      (2 ^ n - 1) * 10 ^ (Nat.log 10 (2 ^ (n - 1) - 1) + 1) + (2 ^ (n - 1) - 1) := rfl
  rw [hc]
  have h28 : (10 : ℕ) ^ 28 < (10 ^ 14 + 1) * 10 ^ 14 := by norm_num
  exact h28.trans_le (hmul.trans (Nat.le_add_right _ _))

/-- Proper divisors of the five residue-six terms below index 47. -/
def wit : ℕ → ℕ
  | 10 => 19
  | 11 => 479
  | 14 => 11
  | 28 => 233
  | 32 => 131
  | _ => 1

theorem certificates : ∀ k : Fin 47, concatenation k.val % 7 = 6 →
    2 ≤ wit k.val ∧ wit k.val < concatenation k.val ∧
      wit k.val ∣ concatenation k.val := by
  decide +kernel

end MO294527H1

theorem OMA.solution : OMA.R_mo_294527_R2.H1 := by
  intro n hn h6 hval
  have hindex : n < 47 := by
    by_contra! h47
    exact absurd hval (not_le.mpr (MO294527H1.big_of_ge h47))
  obtain ⟨hlo, hhi, hdvd⟩ := MO294527H1.certificates ⟨n, hindex⟩ h6
  exact Nat.not_prime_of_dvd_of_lt hdvd hlo hhi

