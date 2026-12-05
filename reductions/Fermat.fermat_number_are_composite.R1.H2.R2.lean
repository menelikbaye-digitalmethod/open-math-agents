import OMAReductions.R_Fermat_fermat_number_are_composite_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Reduction Fermat.fermat_number_are_composite.R1.H2.R2 of step Fermat.fermat_number_are_composite.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Fermat_fermat_number_are_composite_R1_H2_R2

/-- Bounded divisibility certificates for the eleven factored indices up to 32. -/
def H1 : Prop :=
  ∀ n : ℕ, 21 ≤ n → n ≤ 32 → n ≠ 24 →
    ∃ d : ℕ, 2 ≤ d ∧ d < 2 ^ 128 ∧ 2 ^ (2 ^ n) % d = d - 1

/-- Pépin certificates for the two other indices below 33. -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 20 ∨ n = 24) →
    (3 : ZMod n.fermatNumber) ^ ((n.fermatNumber - 1) / 2) ≠ -1

/-- Beyond 32, apply Pépin's test after excluding small Lucas-form divisors. -/
def H3 : Prop :=
  ∀ n : ℕ, 33 ≤ n →
    (∀ k : ℕ, 0 < k → k ≤ 2 ^ 32 → ¬ (k * 2 ^ (n + 2) + 1) ∣ n.fermatNumber) →
    (3 : ZMod n.fermatNumber) ^ ((n.fermatNumber - 1) / 2) ≠ -1

private theorem pepin_of_prime {n : ℕ} (hn : 0 < n) (hp : n.fermatNumber.Prime) :
    (3 : ZMod n.fermatNumber) ^ ((n.fermatNumber - 1) / 2) = -1 := by
  let p := n.fermatNumber
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h4 : p % 4 = 1 := by
    have hExp : 2 ≤ 2 ^ (j + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := j)
      omega
    have hd : 4 ∣ 2 ^ (2 ^ (j + 1)) := pow_dvd_pow 2 hExp
    change (2 ^ (2 ^ (j + 1)) + 1) % 4 = 1
    omega
  have h3 : p % 3 = 2 := by
    change (2 ^ (2 ^ (j + 1)) + 1) % 3 = 2
    rw [pow_succ, Nat.mul_comm (2 ^ j) 2, pow_mul]
    rw [Nat.add_mod, Nat.pow_mod]
    norm_num
  have hs : legendreSym p 3 = -1 := by
    rw [show (3 : ℤ) = (3 : ℕ) by rfl,
      ← legendreSym.quadratic_reciprocity_one_mod_four h4 (by decide : 3 ≠ 2),
      legendreSym.mod]
    rw_mod_cast [h3]
    decide
  have he := legendreSym.eq_pow p 3
  rw [hs] at he
  change (3 : ZMod p) ^ ((p - 1) / 2) = -1
  rw [show (p - 1) / 2 = p / 2 by omega]
  simpa using he.symm

private theorem no_proper_factor {n d : ℕ} (hp : n.fermatNumber.Prime)
    (hLower : 1 < d) (hUpper : d < n.fermatNumber) : ¬ d ∣ n.fermatNumber := by
  intro hd
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

theorem main : H1 → H2 → H3 → OMA.R_Fermat_fermat_number_are_composite_R1.H2 := by
  intro h1 h2 h3 n hn hp
  rw [← Nat.prime_iff] at hp
  by_cases hSpecial : n = 20 ∨ n = 24
  · exact h2 n hSpecial (pepin_of_prime (by omega) hp)
  by_cases hSmall : n ≤ 32
  · obtain ⟨d, hdLower, hdBound, hmod⟩ := h1 n (by omega) hSmall (by omega)
    have hExp : 128 ≤ 2 ^ n :=
      calc
        128 = 2 ^ 7 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    have hSize := Nat.pow_le_pow_right (n := 2) (by decide) hExp
    have hdUpper : d < n.fermatNumber := by
      change d < 2 ^ (2 ^ n) + 1
      omega
    apply no_proper_factor hp (by omega) hdUpper
    apply Nat.dvd_of_mod_eq_zero
    change (2 ^ (2 ^ n) + 1) % d = 0
    have hOne : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
    rw [Nat.add_mod, hmod, hOne, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · apply h3 n (by omega) _ (pepin_of_prime (by omega) hp)
    intro k hk hkBound
    have hSplit : n - 2 + 2 = n := by omega
    have hPower : 2 ^ n = 2 ^ (n - 2) * 4 := by
      conv_lhs => rw [← hSplit]
      exact pow_add 2 (n - 2) 2
    have hExp : n + 2 + 32 < 2 ^ n := by
      have hLower := (n - 2).lt_two_pow_self
      omega
    have hSize : k * 2 ^ (n + 2) < 2 ^ (2 ^ n) :=
      calc
        k * 2 ^ (n + 2) ≤ 2 ^ 32 * 2 ^ (n + 2) := Nat.mul_le_mul_right _ hkBound
        _ = 2 ^ (n + 2 + 32) := by rw [Nat.mul_comm (2 ^ 32), ← pow_add]
        _ < 2 ^ (2 ^ n) := Nat.pow_lt_pow_right (by decide) hExp
    apply no_proper_factor hp
    · have hPos : 0 < 2 ^ (n + 2) := by positivity
      have := Nat.mul_pos hk hPos
      omega
    · change k * 2 ^ (n + 2) + 1 < 2 ^ (2 ^ n) + 1
      omega

end OMA.R_Fermat_fermat_number_are_composite_R1_H2_R2
