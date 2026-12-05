import Mathlib
/-! # Existence of an operation to generalize the Ore ring for connected, unipotent, linear algebraic groups
https://mathoverflow.net/questions/513057 -/
namespace OMA.S_mo_513057
open Polynomial
/-- For the additive group a coordinate pullback is substitution by its image of X.
Over an algebraically closed field additivity and preservation of the origin are tested on points. -/
def Pull (k : Type*) [Field k] := {c : k[X] // Function.Injective (fun f : k[X] => f.comp c) ∧ (∀ x y : k, c.eval (x+y) = c.eval x + c.eval y) ∧ c.eval 0 = 0}
/-- Already on the required additive-group specialization no ring on the specified injective pullbacks can have composition as multiplication. -/
theorem main : ∀ (k : Type*) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p], ¬ ∃ R : Ring (Pull k), ∀ a b : Pull k, (R.mul a b).val = b.val.comp a.val := by sorry
end OMA.S_mo_513057
