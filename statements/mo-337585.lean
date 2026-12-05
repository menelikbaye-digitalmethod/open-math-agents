import Mathlib

/-!
# A noncentral involution in S₃

The transposition (0 1) in S₃ has order two and does not commute with
(1 2). This verifies the group-theoretic obstruction cited in the question;
the theorem about free actions on odd-dimensional spheres is not proved.

Source: https://mathoverflow.net/questions/337585
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_337585

theorem main : ∃ t s : Equiv.Perm (Fin 3), t^2=1 ∧ t≠1 ∧ t*s≠s*t := by sorry

end OMA.S_mo_337585