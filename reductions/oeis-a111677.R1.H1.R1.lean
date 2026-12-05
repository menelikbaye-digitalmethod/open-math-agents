import OMAReductions.R_oeis_a111677_R1

-- Reduction oeis-a111677.R1.H1.R1 of step oeis-a111677.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a111677_R1_H1_R1

/-- For a composite suffix, bound the least prime in its residue class. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → (m % 10 = 1 ∨ m % 10 = 9) → ¬ m.Prime →
    let q := 10 ^ (Nat.digits 10 m).length
    ∃ p : ℕ, p.Prime ∧ p % q = m ∧ p < m * q

/-- For a prime suffix, bound the second prime in its residue class. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → (m % 10 = 1 ∨ m % 10 = 9) → m.Prime →
    let q := 10 ^ (Nat.digits 10 m).length
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ % q = m ∧ p₂ % q = m ∧
      p₁ < p₂ ∧ p₂ < m * q

theorem main : H1 → H2 → OMA.R_oeis_a111677_R1.H1 := by
  intro h1 h2 n hn hnmod
  let m := 2 * n - 1
  let q := 10 ^ (Nat.digits 10 m).length
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hlast : m % 10 = 1 ∨ m % 10 = 9 := by dsimp [m]; omega
  have hq : 0 < q := by dsimp [q]; positivity
  have hprime : ∃ p : ℕ, p.Prime ∧ p % q = m ∧ p < m * q ∧ p ≠ m := by
    by_cases hmprime : m.Prime
    · obtain ⟨p₁, p₂, _, hp₂, hmod₁, hmod₂, hlt, hcut⟩ := h2 m hm hlast hmprime
      have hmp₁ : m ≤ p₁ := by
        rw [← hmod₁]
        exact Nat.mod_le p₁ q
      exact ⟨p₂, hp₂, hmod₂, hcut, ne_of_gt (lt_of_le_of_lt hmp₁ hlt)⟩
    · obtain ⟨p, hp, hmod, hcut⟩ := h1 m hm hlast hmprime
      exact ⟨p, hp, hmod, hcut, fun hpm => hmprime (hpm ▸ hp)⟩
  obtain ⟨p, hp, hmod, hcut, hne⟩ := hprime
  have hdecomp : p / q * q + m = p := by
    simpa only [hmod, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div p q
  have hprefix : 1 ≤ p / q := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    exact hne (by simpa [hz] using hdecomp.symm)
  refine ⟨p / q, hprefix, (Nat.div_lt_iff_lt_mul hq).2 hcut, ?_⟩
  change (p / q * q + m).Prime
  rwa [hdecomp]

end OMA.R_oeis_a111677_R1_H1_R1
