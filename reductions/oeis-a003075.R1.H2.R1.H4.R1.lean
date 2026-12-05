import OMAReductions.R_oeis_a003075_R1_H2_R1

-- Reduction oeis-a003075.R1.H2.R1.H4.R1 of step oeis-a003075.R1.H2.R1.H4
-- Credit: @John-A-McMahon

namespace OMA.R_oeis_a003075_R1_H2_R1_H4_R1

open OMA.S_oeis_a003075

/-- Van Voorhis bound (1972), instance n = 15: S(n+1) is at least S(n) + ceil(log2 (n+1)),
and ceil(log2 16) = 4. A known published theorem. -/
def H1 : Prop :=
  minSize 15 + 4 ≤ minSize 16

/-- Lower bound for 15 wires, a smaller instance of the same question. -/
def H2 : Prop :=
  56 ≤ minSize 15

theorem main : H1 → H2 → OMA.R_oeis_a003075_R1_H2_R1.H4 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  show 60 ≤ minSize 16
  omega

end OMA.R_oeis_a003075_R1_H2_R1_H4_R1
