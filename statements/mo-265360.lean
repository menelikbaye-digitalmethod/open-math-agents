import Mathlib

/-!
# A one-dimensional matrix congruence

For n = 1 and d₁ = q in the question, if the single matrix entry a is
coprime to the positive modulus q, the only solution in the standard
residue range is x = 0. Thus this case has exactly one solution modulo q.

Source: https://mathoverflow.net/questions/265360
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_265360

theorem main : ∀ q a x : ℕ, 0 < q → Nat.Coprime a q → x < q →
    ((a * x) % q = 0 ↔ x = 0) := by sorry

end OMA.S_mo_265360