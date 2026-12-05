import OMAReductions.R_mo_366273_R1_H2_R1

-- Reduction mo-366273.R1.H2.R1.H2.R1 of step mo-366273.R1.H2.R1.H2
-- Credit: @John-A-McMahon

namespace OMA.R_mo_366273_R1_H2_R1_H2_R1

open OMA.S_mo_366273

/-- Case 1: the residual value P(a,d) itself has a parity-good divisor certificate
(so a representation keeping the same z exists). -/
def H1 : Prop :=
  ∀ a z d : ℤ, Odd d →
    (∃ t e : ℤ, t % 3 = 1 ∧ Even ((t + 2) / 3 - e) ∧
      108 * ((6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2) + 16 =
        t * (t ^ 2 - 12 + 27 * e ^ 2)) →
    ∃ x y w : ℤ,
      g z + (6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2 = g x + g y + g w

/-- Case 2: P(a,d) has no parity-good certificate; then z must genuinely be changed. -/
def H2 : Prop :=
  ∀ a z d : ℤ, Odd d →
    (¬ ∃ t e : ℤ, t % 3 = 1 ∧ Even ((t + 2) / 3 - e) ∧
      108 * ((6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2) + 16 =
        t * (t ^ 2 - 12 + 27 * e ^ 2)) →
    ∃ x y w : ℤ,
      g z + (6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2 = g x + g y + g w

theorem main : H1 → H2 → OMA.R_mo_366273_R1_H2_R1.H2 := by
  intro h1 h2 a z d hd
  by_cases h : ∃ t e : ℤ, t % 3 = 1 ∧ Even ((t + 2) / 3 - e) ∧
      108 * ((6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2) + 16 =
        t * (t ^ 2 - 12 + 27 * e ^ 2)
  · exact h1 a z d hd h
  · exact h2 a z d hd h

end OMA.R_mo_366273_R1_H2_R1_H2_R1
