import OMAReductions.R_mse_5097283_R1

-- Reduction mse-5097283.R1.H2.R1 of step mse-5097283.R1.H2
-- Credit: @Alewawa

namespace OMA.R_mse_5097283_R1_H2_R1

/-- The scaled residue stays far enough below the first multiple of the modulus. -/
def H1 : Prop :=
  ∀ n : ℕ, 5001 ≤ n →
    let b : ℕ := 2 ^ (n + 1)
    let r := 3 ^ (n + 1) % b
    3 * r < b → 3 ^ (n + 1) ≤ (b - 3 * r) * b

/-- The scaled residue stays far enough below the second multiple of the modulus. -/
def H2 : Prop :=
  ∀ n : ℕ, 5001 ≤ n →
    let b : ℕ := 2 ^ (n + 1)
    let r := 3 ^ (n + 1) % b
    b ≤ 3 * r → 3 * r < 2 * b → 3 ^ (n + 1) ≤ (2 * b - 3 * r) * b

theorem main : H1 → H2 → OMA.R_mse_5097283_R1.H2 := by
  intro h1 h2
  suffices gap : ∀ n : ℕ, 5001 ≤ n →
      3 ^ n ≤ (2 ^ n - 3 ^ (n + 1) % 2 ^ n) * 2 ^ n by
    intro n hn
    have hr : 3 ^ (n + 1) % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
    calc
      3 ^ (n + 1) % 2 ^ n * 2 ^ n + 3 ^ n ≤
          3 ^ (n + 1) % 2 ^ n * 2 ^ n + (2 ^ n - 3 ^ (n + 1) % 2 ^ n) * 2 ^ n :=
        Nat.add_le_add_left (gap n hn) _
      _ = 4 ^ n := by
        rw [← Nat.add_mul, Nat.add_comm (3 ^ (n + 1) % 2 ^ n),
          Nat.sub_add_cancel hr.le, ← mul_pow]
        rfl
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    let a : ℕ := 2 ^ n
    let b : ℕ := 2 ^ (n + 1)
    let r : ℕ := 3 ^ (n + 1) % b
    have hb : b = 2 * a := pow_succ' 2 n
    have hr : r < b := Nat.mod_lt _ (by dsimp [b]; positivity)
    have hmod : 3 ^ (n + 1 + 1) % b = (3 * r) % b := by
      rw [pow_succ']
      exact (Nat.mul_mod_mod 3 (3 ^ (n + 1)) b).symm
    change 3 ^ (n + 1) ≤ (b - 3 ^ (n + 1 + 1) % b) * b
    rw [hmod]
    by_cases hlow : 3 * r < b
    · rw [Nat.mod_eq_of_lt hlow]
      exact h1 n hn hlow
    by_cases hmiddle : 3 * r < 2 * b
    · have hb_le : b ≤ 3 * r := Nat.le_of_not_gt hlow
      rw [Nat.mod_eq_sub_mod hb_le, Nat.mod_eq_of_lt (by omega : 3 * r - b < b)]
      have hgap : b - (3 * r - b) = 2 * b - 3 * r := by omega
      rw [hgap]
      exact h2 n hn hb_le hmiddle
    · -- In the upper third, the gap before scaling is the previous gap.
      have ha_le : a ≤ r := by omega
      have hprev : 3 ^ (n + 1) % a = r - a := by
        have hdvd : a ∣ b := hb ▸ dvd_mul_left a 2
        rw [← Nat.mod_mod_of_dvd _ hdvd]
        change r % a = r - a
        rw [Nat.mod_eq_sub_mod ha_le, Nat.mod_eq_of_lt (by omega : r - a < a)]
      change 3 ^ n ≤ (a - 3 ^ (n + 1) % a) * a at ih
      rw [hprev] at ih
      have hprevGap : a - (r - a) = b - r := by omega
      rw [hprevGap] at ih
      rw [Nat.mod_eq_sub_mod (by omega : b ≤ 3 * r),
        Nat.mod_eq_sub_mod (by omega : b ≤ 3 * r - b),
        Nat.mod_eq_of_lt (by omega : 3 * r - b - b < b)]
      have hnextGap : b - (3 * r - b - b) = 3 * (b - r) := by omega
      rw [hnextGap, pow_succ']
      calc
        3 * 3 ^ n ≤ 3 * ((b - r) * a) := Nat.mul_le_mul_left 3 ih
        _ = (3 * (b - r)) * a := (Nat.mul_assoc _ _ _).symm
        _ ≤ (3 * (b - r)) * b := Nat.mul_le_mul_left _ (by omega)

end OMA.R_mse_5097283_R1_H2_R1
