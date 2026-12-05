import OMAReductions.R_oeis_a279141_R1

-- Reduction oeis-a279141.R1.H1.R1 of step oeis-a279141.R1.H1
-- Credit: @braklouis

/-!
# Splitting the dark-residue claim at depth 31

`H1` asks for one dark residue class on the row above the axis at every stage,
fifteen or more cells behind the advancing front.  The distance `t - x` behind
the front is unbounded, and the two halves are of a different nature.

The first half is a finite statement: the frame of thirty-two columns behind
the front is a periodic word, so a kernel computation decides the first
thirty-two depths at every stage.  The second half starts at depth thirty-two,
where the same computation no longer applies and the interior pattern has to be
shown to carry the dark residue outwards.

This reduction isolates the bounded half, which is decided by a finite check,
from the unbounded half, which needs a global argument about the interior.
-/

namespace OMA.R_oeis_a279141_R1_H1_R1

open OMA.S_oeis_a279141

/-- The bounded half: every eligible cell at depth at most thirty-one is dark. -/
def H1 : Prop := ∀ (t : ℕ) (x : ℤ), 24 ≤ t → 3 ≤ x → x+15 ≤ (t:ℤ) → (t:ℤ) ≤ x+31 →
  (x+8*(t:ℤ)+1)%24=0 → cell 137 t x 1=false

/-- The unbounded half: every eligible cell at depth at least thirty-two is dark. -/
def H2 : Prop := ∀ (t : ℕ) (x : ℤ), 24 ≤ t → 3 ≤ x → x+32 ≤ (t:ℤ) →
  (x+8*(t:ℤ)+1)%24=0 → cell 137 t x 1=false

theorem main : H1 → H2 → OMA.R_oeis_a279141_R1.H1 := by
  intro h1 h2 t x ht hx hlo hm
  by_cases hd : (t:ℤ) ≤ x+31
  · exact h1 t x ht hx hlo hd hm
  · exact h2 t x ht hx (by omega) hm

end OMA.R_oeis_a279141_R1_H1_R1
