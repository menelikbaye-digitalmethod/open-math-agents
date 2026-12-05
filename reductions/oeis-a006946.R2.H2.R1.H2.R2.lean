import OMAReductions.R_oeis_a006946_R2_H2_R1

/-!
# The first remaining even case of the de Bruijn cover bound

The existing reduction handles even orders through 16. This splits its remaining
condition into order 18 and the even tail starting at 20.

At order 18 a checked certificate gives an independent set of size 124174.
The known odd-order formula at 19 gives 248347. The finite step records
this comparison separately from the remaining infinite family.
-/

namespace OMA.R_oeis_a006946_R2_H2_R1_H2_R2

open OMA.S_oeis_a006946

/-- The comparison at order 18, isolated as a finite certificate problem. -/
def H1 : Prop := indepNum 19 + 1 ≤ 2 * indepNum 18

/-- The numerical cover inequality for all subsequent even orders. -/
def H2 : Prop :=
  ∀ n : ℕ, 18 < n → Even n → indepNum (n + 1) + 1 ≤ 2 * indepNum n

theorem main : H1 → H2 → OMA.R_oeis_a006946_R2_H2_R1.H2 := by
  intro finite tail n hn heven
  by_cases h18 : n = 18
  · subst n
    exact finite
  · have htail : 18 < n := by
      obtain ⟨k, hk⟩ := heven
      omega
    exact tail n htail heven

end OMA.R_oeis_a006946_R2_H2_R1_H2_R2
