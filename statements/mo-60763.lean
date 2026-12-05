import Mathlib
/-! # When a quasifibration is a Hurewicz fibration?
https://mathoverflow.net/questions/60763

A counterexample on the closed unit interval, a finite CW complex. Its ordinary fibers are nonempty closed intervals (possibly points), so are finite CW complexes and contractible. The homotopy fibers, modeled with compact-open continuous path spaces, are also contractible. Thus the canonical fiber inclusions are homotopy equivalences, stronger than the weak equivalences required of a quasifibration. The identity path at p(0)=0 has no lift starting at 0, contradicting even the one-point instance of the Hurewicz homotopy lifting property.
-/
namespace OMA.S_mo_60763
abbrev I := unitInterval
abbrev HF (p : C(I,I)) (b : I) := {z : I × C(I,I) // z.2 0 = p z.1 ∧ z.2 1 = b}
theorem main : ∃ p : C(I,I), p 0 = 0 ∧ (∀ b : I, ∃ l r : I, l ≤ r ∧ ∀ x, p x = b ↔ l ≤ x ∧ x ≤ r) ∧ (∀ b, ContractibleSpace (HF p b)) ∧ ¬ ∃ g : C(I,I), g 0 = 0 ∧ ∀ t, p (g t) = t := by sorry
end OMA.S_mo_60763
