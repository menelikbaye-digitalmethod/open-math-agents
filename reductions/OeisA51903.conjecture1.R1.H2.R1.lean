import OMAReductions.R_OeisA51903_conjecture1_R1

-- Reduction OeisA51903.conjecture1.R1.H2.R1 of step OeisA51903.conjecture1.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA51903_conjecture1_R1_H2_R1

/-- A partial product whose next totient multiple determines a new prime factor. -/
def H1 : Prop :=
  ∃ m : ℕ, 1 < m ∧
    let d := m.totient - m % m.totient
    let p := (m - 1) / d + 1
    d ∣ m - 1 ∧ p.Prime ∧ ¬ p ∣ m

/-- Divisibility by a product, resolved by first dividing out its positive factor. -/
def H2 : Prop :=
  ∀ m t r : ℕ, 1 < m → 0 < r →
    ((t * r ∣ m * (r + 1) - 1) ↔ (r ∣ m - 1 ∧ t ∣ m + (m - 1) / r))

theorem extension_criterion : H2 := by
  intro m t r hm hr
  have hsplit : m * (r + 1) - 1 = m * r + (m - 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfactor (hd : r ∣ m - 1) :
      m * (r + 1) - 1 = (m + (m - 1) / r) * r := by
    rw [hsplit, Nat.add_mul, Nat.div_mul_cancel hd]
  constructor
  · intro h
    have hrdiv : r ∣ m * (r + 1) - 1 := (dvd_mul_left r t).trans h
    rw [hsplit] at hrdiv
    have hd : r ∣ m - 1 := (Nat.dvd_add_right (dvd_mul_left r m)).mp hrdiv
    rw [hfactor hd] at h
    exact ⟨hd, (Nat.mul_dvd_mul_iff_right hr).mp h⟩
  · rintro ⟨hd, ht⟩
    rw [hfactor hd]
    exact (Nat.mul_dvd_mul_iff_right hr).mpr ht

theorem main : H1 → H2 → OMA.R_OeisA51903_conjecture1_R1.H2 := by
  intro h₁ h₂
  rcases h₁ with ⟨m, hm, hd, hp, hpm⟩
  let d := m.totient - m % m.totient
  let r := (m - 1) / d
  change d ∣ m - 1 at hd
  change (r + 1).Prime at hp
  change ¬ (r + 1) ∣ m at hpm
  have hr : 0 < r := by
    have := hp.two_le
    omega
  have hmul : r * d = m - 1 := Nat.div_mul_cancel hd
  have hrdiv : r ∣ m - 1 := ⟨d, hmul.symm⟩
  have hquot : (m - 1) / r = d := by
    rw [← hmul, Nat.mul_div_cancel_left _ hr]
  have hpos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  have hsum : m + d = m.totient * (m / m.totient + 1) := by
    have h := Nat.div_add_mod m m.totient
    have hmod := Nat.mod_lt m hpos
    rw [Nat.mul_add, Nat.mul_one]
    dsimp [d]
    omega
  have ht : m.totient ∣ m + (m - 1) / r := by
    rw [hquot]
    exact ⟨_, hsum⟩
  have htotient : (m * (r + 1)).totient = m.totient * r := by
    rw [Nat.mul_comm m (r + 1), Nat.totient_mul_of_prime_of_not_dvd hp hpm]
    simp [Nat.mul_comm]
  refine ⟨m * (r + 1), hm.trans_le (Nat.le_mul_of_pos_right m (by omega)), ?_, ?_⟩
  · exact fun h => Nat.not_prime_mul (by omega) (by omega) (Nat.prime_iff.mpr h)
  · rw [htotient]
    exact (h₂ m m.totient r hm hr).mpr ⟨hrdiv, ht⟩

end OMA.R_OeisA51903_conjecture1_R1_H2_R1
