import OMAReductions.R_mo_366273_R1_H2_R1_H2_R1

-- Reduction mo-366273.R1.H2.R1.H2.R1.H2.R1 of step mo-366273.R1.H2.R1.H2.R1.H2
-- Credit: @John-A-McMahon

namespace OMA.R_mo_366273_R1_H2_R1_H2_R1_H2_R1

open OMA.S_mo_366273

/-- z-free case (g z = 0): the two-parameter value P(a,d), which is not a sum of two values
of g, is a sum of three values of g. -/
def H1 : Prop :=
  ∀ a d : ℤ, Odd d →
    (¬ ∃ u v : ℤ, (6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2 = g u + g v) →
    ∃ x y w : ℤ, (6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2 = g x + g y + g w

/-- Remaining case: z different from 0 and 1. -/
def H2 : Prop :=
  ∀ a z d : ℤ, Odd d → z ≠ 0 → z ≠ 1 →
    (¬ ∃ u v : ℤ, (6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2 = g u + g v) →
    ∃ x y w : ℤ,
      g z + (6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2 = g x + g y + g w

/-- No parity-good certificate for m means m is not a sum of two values of g. -/
lemma not_two_of_not_cert {m : ℤ}
    (h : ¬ ∃ t e : ℤ, t % 3 = 1 ∧ Even ((t + 2) / 3 - e) ∧
      108 * m + 16 = t * (t ^ 2 - 12 + 27 * e ^ 2)) :
    ¬ ∃ u v : ℤ, m = g u + g v := by
  rintro ⟨u, v, huv⟩
  apply h
  have h0 : m = g u + g v + g 0 := by rw [huv]; simp [g]
  obtain ⟨t, e, ht, he, heq⟩ := OMA.R_mo_366273_R1.necessary_certificate h0
  refine ⟨t, e, ht, he, ?_⟩
  have g0 : g 0 = 0 := by simp [g]
  rw [g0, sub_zero] at heq
  exact heq

theorem main : H1 → H2 → OMA.R_mo_366273_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a z d hd hc
  have hn := not_two_of_not_cert hc
  by_cases hz : z = 0 ∨ z = 1
  · have gz : g z = 0 := by rcases hz with rfl | rfl <;> simp [g]
    obtain ⟨x, y, w, hw⟩ := h1 a d hd hn
    refine ⟨x, y, w, ?_⟩
    rw [gz, zero_add, ← hw]
  · rw [not_or] at hz
    exact h2 a z d hd hz.1 hz.2 hn

end OMA.R_mo_366273_R1_H2_R1_H2_R1_H2_R1
