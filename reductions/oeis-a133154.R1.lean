import OMAStatements.S_oeis_a133154

-- Credit: @gblacher2

namespace OMA.R_oeis_a133154_R1

/-- The original uniqueness condition for the finite range. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 2000 → p.Prime → 7 ≤ p →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ p - 1 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 2 * p → j ≠ p - 1 → ¬ p ∣ m ^ j + j

/-- The tail checks two residue exclusions over one period and takes a nontrivial base. -/
def H2 : Prop :=
  ∀ p : ℕ, 2000 < p → p.Prime →
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ p - 1 ∧
      ∀ i : ℕ, 1 ≤ i → i < p - 1 → (¬ p ∣ m ^ i + i) ∧ (¬ p ∣ m ^ i + (i - 1))

/-- Fermat periodicity reduces all exponents in the original window to one period. -/
theorem from_period {p m : ℕ} (hp : p.Prime) (hseven : 7 ≤ p)
    (hmlo : 2 ≤ m) (hmhi : m ≤ p - 1)
    (hperiod : ∀ i : ℕ, 1 ≤ i → i < p - 1 → (¬ p ∣ m ^ i + i) ∧ (¬ p ∣ m ^ i + (i - 1))) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 2 * p → j ≠ p - 1 → ¬ p ∣ m ^ j + j := by
  have hmnd : ¬ p ∣ m := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr hmnd).symm
  have period (i : ℕ) : m ^ (i + (p - 1)) ≡ m ^ i [MOD p] := by
    rw [pow_add]
    simpa only [mul_one] using (Nat.ModEq.refl (m ^ i)).mul hf
  have twice (i : ℕ) : m ^ (i + 2 * (p - 1)) ≡ m ^ i [MOD p] := by
    rw [show i + 2 * (p - 1) = (i + (p - 1)) + (p - 1) by omega]
    exact (period _).trans (period _)
  intro j hjlo hjhi hjne hd
  have reject {i a : ℕ} (he : m ^ j ≡ m ^ i [MOD p]) (ha : j ≡ a [MOD p])
      (hb : ¬ p ∣ m ^ i + a) : False :=
    hb (Nat.modEq_zero_iff_dvd.mp ((he.add ha).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  by_cases hj : j < p - 1
  · exact (hperiod j hjlo hj).1 hd
  by_cases hj' : j < 2 * (p - 1)
  · let i := j - (p - 1)
    have hi : 1 ≤ i := by omega
    have hi' : i < p - 1 := by omega
    refine reject (i := i) (a := i - 1) ?_ ?_ (hperiod i hi hi').2
    · rw [show j = i + (p - 1) by omega]
      exact period i
    · rw [show j = (i - 1) + p by omega]
      simp [Nat.ModEq]
  have hcases : j = 2 * (p - 1) ∨ j = 1 + 2 * (p - 1) ∨ j = 2 + 2 * (p - 1) := by
    omega
  rcases hcases with h | h | h
  · refine reject (i := 0) (a := p - 2) ?_ ?_ ?_
    · simpa only [zero_add, ← h] using twice 0
    · rw [show j = (p - 2) + p by omega]
      simp [Nat.ModEq]
    · rw [pow_zero]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · refine reject (i := 1) (a := p - 1) ?_ ?_ ?_
    · rw [h]
      exact twice 1
    · rw [show j = (p - 1) + p by omega]
      simp [Nat.ModEq]
    · rw [pow_one, show m + (p - 1) = (m - 1) + p by omega, Nat.dvd_add_left (dvd_refl p)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · refine reject (i := 2) (a := 0) ?_ ?_ ?_
    · rw [h]
      exact twice 2
    · rw [show j = 2 * p by omega, Nat.modEq_zero_iff_dvd]
      exact dvd_mul_left p 2
    · rw [add_zero]
      exact fun hdvd => hmnd (hp.dvd_of_dvd_pow hdvd)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a133154.main := by
  intro h1 h2 p hp hseven
  by_cases h : p ≤ 2000
  · exact h1 p h hp hseven
  · obtain ⟨m, hmlo, hmhi, hperiod⟩ := h2 p (by omega) hp
    exact ⟨m, by omega, hmhi, from_period hp hseven hmlo hmhi hperiod⟩

end OMA.R_oeis_a133154_R1
