import Mathlib
/-! # Locus of non-injective maps between vector bundles
https://mathoverflow.net/questions/353784

A concrete non-globally-generated split-bundle model on P¹ × P¹: the space
of maps from O to O ⊕ O(-1,-1)^r has a divisorial noninjectivity locus,
while an injective map exists. The homogeneous summands use the trivial
line and the Segre tautological line. Sections are expressed by Cox
polynomials; evaluation at nonzero lifts gives fiber maps in those frames. -/
namespace OMA.S_mo_353784
abbrev Mon := (ℕ × ℕ) × (ℕ × ℕ)
abbrev Poly := Mon →₀ ℂ
def piece (a b : ℤ) : Submodule ℂ Poly where
  carrier := {p | ∀ m, p m ≠ 0 → ((m.1.1 : ℤ) + m.1.2 = a) ∧ ((m.2.1 : ℤ) + m.2.2 = b)}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq m hm
    by_cases hpm : p m = 0
    · exact hq m (by simpa [Finsupp.add_apply, hpm] using hm)
    · exact hp m hpm
  smul_mem' := by
    intro c p hp m hm
    apply hp m
    intro hzero
    apply hm
    simp [Finsupp.smul_apply, hzero]
abbrev Maps (r : ℕ) := piece 0 0 × (Fin r → piece (-1) (-1))
abbrev Lift := {x : ℂ × ℂ // x ≠ 0}
noncomputable def value (p : Poly) (x y : Lift) := p.sum fun m c => c * x.val.1 ^ m.1.1 * x.val.2 ^ m.1.2 * y.val.1 ^ m.2.1 * y.val.2 ^ m.2.2
noncomputable def fiber {r} (s : Maps r) (x y : Lift) (z : ℂ) : ℂ × (Fin r → ℂ) := (z * value s.1.val x y, fun i => z * value (s.2 i).val x y)
theorem main : ∀ r : ℕ, 3 ≤ r → ∃ coord : Maps r ≃ₗ[ℂ] ℂ,
 (∀ s, (∃ x y, ¬ Function.Injective (fiber s x y)) ↔ coord s = 0) ∧
 (∃ s : Maps r, ∀ x y, Function.Injective (fiber s x y)) ∧
 (∀ x y, ¬ Function.Surjective (fun s : Maps r => fiber s x y 1)) := by sorry
end OMA.S_mo_353784
