import Mathlib
/-! # Algebraic groups and formal group laws in characteristic p
https://mathoverflow.net/questions/479364

For the additive algebraic group the proposed ordinary-tensor comultiplication
cannot pull back the regular germ 1/(1-X). A fraction in the tensor of the
two local rings has a separated denominator a(X)b(Y), with both factors
nonvanishing at the origin. We express the required cleared polynomial identity
in the iterated polynomial ring (inner variable X, outer variable Y).
-/
namespace OMA.S_mo_479364
open Polynomial
theorem main : ∀ (p : ℕ) [Fact p.Prime], ¬ ∃ (a b : (ZMod p)[X])
    (n : Polynomial ((ZMod p)[X])), a.eval 0 ≠ 0 ∧ b.eval 0 ≠ 0 ∧
    (1 - C X - X) * n = C a * b.map C := by sorry
end OMA.S_mo_479364
