import Mathlib
/-! # Collapsing a complete-period double sum
If the two exponent bases coincide and have common period N, the summand
for the N-by-N complete-period portion depends only on k+l modulo N. Each
residue occurs exactly N times, so this part reduces to one sum. The extra
endpoints in the question's inclusive ranges are not included in this claim.
Source: https://mathoverflow.net/questions/456891
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_456891
theorem main : ∀ (G : Type) [AddGroup G] [Fintype G] (f : G → ℂ),
  (∑ x : G, ∑ y : G, f (x+y)) = (Fintype.card G : ℂ) * (∑ z : G, f z) := by sorry
end OMA.S_mo_456891