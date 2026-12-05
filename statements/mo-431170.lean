import Mathlib

/-!
# The gcd criterion for the linear Diophantine equation

The two computational problems in the question are connected by Bézout's
criterion: the equation ax+by=c has integer solutions exactly when
 gcd(a,b) divides c. This formalizes the mathematical decision criterion;
it does not claim an NC complexity bound.

Source: https://mathoverflow.net/questions/431170
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_431170

theorem main : ∀ a b c : ℕ,
    (∃ x y : ℤ, (a : ℤ)*x + (b : ℤ)*y = c) ↔ Nat.gcd a b ∣ c := by sorry

end OMA.S_mo_431170