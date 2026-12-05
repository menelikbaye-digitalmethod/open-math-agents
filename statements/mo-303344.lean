import Mathlib
/-! # Are spin Hurwitz numbers r-spin Hurwitz numbers?
https://mathoverflow.net/questions/303344

Degree three over the sphere, with a full cycle at infinity and two marked
triple cycles (completed on the SSZ side). The monodromy at infinity
ensures connectedness. In SSZ normalization twice the completed triple is
(3)+(1,1)+(1)/12, with the identity terms acting in degree three with
multiplicities three and three. Divide labelled counts by 3!.
-/
namespace OMA.S_mo_303344
abbrev G := Equiv.Perm (Fin 3)
def triple (p : G) : Prop := ∀ i, p i ≠ i
instance (p : G) : Decidable (triple p) := inferInstanceAs (Decidable (∀ i, p i ≠ i))
def completed (p : G) : ℚ := (if triple p then 1 else if p = 1 then 3 + 3/12 else 0) / 2
def completesToFull (a b : G) : Prop := triple ((a*b)⁻¹)
instance (a b : G) : Decidable (completesToFull a b) := inferInstanceAs (Decidable (triple _))
def spinCount (odd : G → G → Bool) : ℚ := (∑ a : G, ∑ b : G, if triple a ∧ triple b ∧ completesToFull a b then (if odd a b then -1 else 1) else 0) / 6
def completedCount : ℚ := (∑ a : G, ∑ b : G, if completesToFull a b then completed a * completed b else 0) / 6
/-- Separation even allowing arbitrary parity assignments, hence also for the induced spin parity. -/
theorem main : ∀ odd : G → G → Bool, spinCount odd ≠ completedCount := by sorry
end OMA.S_mo_303344
