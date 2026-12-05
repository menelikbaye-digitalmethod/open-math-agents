import Mathlib
/-! # Toric varieties with smooth toric divisors
https://mathoverflow.net/questions/486033

Construction: cones over arbitrary positive integral boxes. The lattice points
are given by homogeneous inequalities; rational points follow by clearing
denominators. `extremal` tests the face condition on sums on a ray. The theorem
identifies all rays as vertex rays, and for each gives a surjection of lattices
with kernel the primitive vertex vector, mapping the cone onto the nonnegative
orthant. Thus all the quotient cones are regular. -/
namespace OMA.S_mo_486033
abbrev L (d : ℕ) := ℤ × (Fin d → ℤ)
def box {d} (a : Fin d → ℤ) (p : L d) : Prop := 0 ≤ p.1 ∧ ∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ a i * p.1
def ray {d} (u p : L d) : Prop := 0 ≤ p.1 ∧ ∀ i, p.2 i * u.1 = u.2 i * p.1
def extremal {d} (a : Fin d → ℤ) (u : L d) : Prop := box a u ∧ 0 < u.1 ∧ ∀ p q, box a p → box a q → ray u (p+q) → ray u p
def vertex {d} (a : Fin d → ℤ) (s : Fin d → Bool) : L d := (1, fun i => if s i then a i else 0)
theorem main : ∀ (d : ℕ) (a : Fin d → ℤ), (∀ i, 0 < a i) →
 (∀ u, extremal a u ↔ 0 < u.1 ∧ ∃ s, ray (vertex a s) u) ∧
 (∀ s, ∃ f : L d →+ (Fin d → ℤ), (∀ p, f p = 0 ↔ p = p.1 • vertex a s) ∧ Function.Surjective f ∧ ∀ y, (∃ p, box a p ∧ f p = y) ↔ ∀ i, 0 ≤ y i) := by sorry
end OMA.S_mo_486033
