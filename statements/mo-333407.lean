import Mathlib
/-! # Over what fields does the Mordell conjecture hold?
https://mathoverflow.net/questions/333407

A concrete finite-type counterexample in characteristic three: the genus-two
hyperelliptic curve y² = x⁵ - x has infinitely many points over its function
field, by iterating Frobenius.
-/
namespace OMA.S_mo_333407
theorem main : ∀ (K : Type) [Field K] [Algebra (ZMod 3) K] [Fact (Nat.Prime 3)],
    (⊤ : IntermediateField (ZMod 3) K).FG →
    Finite {q : K × K // q.2 ^ 2 = q.1 ^ 5 - q.1} := by sorry
end OMA.S_mo_333407
