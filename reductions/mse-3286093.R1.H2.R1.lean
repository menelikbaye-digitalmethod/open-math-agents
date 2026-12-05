import OMAReductions.R_mse_3286093_R1

-- Reduction mse-3286093.R1.H2.R1 of step mse-3286093.R1.H2
-- Credit: @Alewawa

namespace OMA.R_mse_3286093_R1_H2_R1

open OMA.S_mse_3286093

/-- For coprime bases, impose the residues modulo the two base powers. -/
def H1 : Prop :=
  ∀ a m n : ℕ, 2 ≤ a → a < m → m < n →
    (∀ k l : ℕ, k ≠ 0 ∨ l ≠ 0 → a ^ k ≠ m ^ l) →
    Nat.Coprime a m →
    let b := Nat.log a (m ^ n) + 1
    b ^ a < n ^ m →
    Nat.ModEq (a ^ a) (b ^ a) (m ^ n + n ^ m) →
    Nat.ModEq (m ^ m) (n ^ m) (a ^ b + b ^ a) →
    a ^ b - m ^ n ≠ n ^ m - b ^ a

/-- For bases with a common divisor, impose the shared modulus and its size bound. -/
def H2 : Prop :=
  ∀ a m n : ℕ, 2 ≤ a → a < m → m < n →
    (∀ k l : ℕ, k ≠ 0 ∨ l ≠ 0 → a ^ k ≠ m ^ l) →
    let g := Nat.gcd a m
    let b := Nat.log a (m ^ n) + 1
    1 < g →
    g ^ n < n ^ m →
    Nat.ModEq (g ^ n) (b ^ a) (n ^ m) →
    a ^ b - m ^ n ≠ n ^ m - b ^ a

private theorem modEq_add_of_dvd {d x y : ℕ} (hx : d ∣ x) :
    Nat.ModEq d y (x + y) := by
  unfold Nat.ModEq
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hx, zero_add, Nat.mod_mod]

theorem main : H1 → H2 → OMA.R_mse_3286093_R1.H2 := by
  intro h₁ h₂ a m n ha ham hmn hind heq
  let b := Nat.log a (m ^ n) + 1
  change L a b = L m n at heq
  unfold L at heq
  have hlead : m ^ n < a ^ b :=
    Nat.lt_pow_succ_log_self (by omega) (m ^ n)
  have hnb : n < b := by
    by_contra! hbn
    have hp : a ^ b ≤ a ^ n := Nat.pow_le_pow_right (by omega) hbn
    have hq : a ^ n ≤ m ^ n := Nat.pow_le_pow_left ham.le n
    exact (not_le_of_gt hlead) (hp.trans hq)
  have htail : b ^ a < n ^ m := by omega
  have hgap : a ^ b - m ^ n = n ^ m - b ^ a := by omega
  by_cases hc : Nat.Coprime a m
  · have haMod : Nat.ModEq (a ^ a) (b ^ a) (m ^ n + n ^ m) := by
      rw [← heq]
      exact modEq_add_of_dvd (Nat.pow_dvd_pow a (by omega))
    have hmMod : Nat.ModEq (m ^ m) (n ^ m) (a ^ b + b ^ a) := by
      rw [heq]
      exact modEq_add_of_dvd (Nat.pow_dvd_pow m hmn.le)
    exact h₁ a m n ha ham hmn hind hc htail haMod hmMod hgap
  · let g := Nat.gcd a m
    have hgPos : 0 < g := Nat.gcd_pos_of_pos_left m (by omega)
    have hg : 1 < g := by
      change g ≠ 1 at hc
      omega
    have haDvd : g ^ n ∣ a ^ b :=
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left a m) n).trans
        (Nat.pow_dvd_pow a hnb.le)
    have hmDvd : g ^ n ∣ m ^ n :=
      pow_dvd_pow_of_dvd (Nat.gcd_dvd_right a m) n
    have hmod : Nat.ModEq (g ^ n) (b ^ a) (n ^ m) := by
      calc
        b ^ a ≡ a ^ b + b ^ a [MOD g ^ n] := modEq_add_of_dvd haDvd
        _ ≡ m ^ n + n ^ m [MOD g ^ n] := by rw [heq]
        _ ≡ n ^ m [MOD g ^ n] := (modEq_add_of_dvd hmDvd).symm
    have hdvd : g ^ n ∣ a ^ b - m ^ n := Nat.dvd_sub haDvd hmDvd
    have hsize : g ^ n < n ^ m := by
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlead) hdvd
      have hpos : 0 < b ^ a := Nat.pow_pos (by omega)
      omega
    exact h₂ a m n ha ham hmn hind hg hsize hmod hgap

end OMA.R_mse_3286093_R1_H2_R1
