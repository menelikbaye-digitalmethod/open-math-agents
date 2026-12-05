import Mathlib
/-! # Surjectivity of modules and Castelnuovo-Mumford regularity
https://mathoverflow.net/questions/149908

Explicit counterexample, in monomial bases. Take the Segre quadric X=P¹×P¹ in P³,
C the graph of [s:t] ↦ [s³:t³] (cubing in the second factor), and L=O_X.
The graph is isomorphic to P¹. In degree d, bihomogeneous sections have basis
indexed by the exponents (a,b) of t in the two factors, both ≤ d. Restriction
takes this basis to the binary monomial of exponent a+3b, in degree 4d.
All pairs at level d occur as products of d Segre coordinates (independently
choose the a and b slots). Thus ambient multipliers have precisely these
monomial indices. A linear map taking basis vectors to basis vectors is onto
exactly when all target indices occur; this applies also to multiplication
from the tensor products. -/
namespace OMA.S_mo_149908
abbrev XMon (d : ℕ) := Fin (d+1) × Fin (d+1)
abbrev CMon (d : ℕ) := Fin (4*d+1)
def res (d : ℕ) (p : XMon d) : CMon d := ⟨p.1.val + 3*p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
/-- Both multiplication maps out of degree one are onto in every degree 1+d,
whereas restriction fails at degree one. -/
theorem main : (∀ d (z : XMon (1+d)), ∃ u : XMon 1, ∃ v : XMon d,
    z.1.val = u.1.val + v.1.val ∧ z.2.val = u.2.val + v.2.val) ∧
  (∀ d (z : CMon (1+d)), ∃ u : CMon 1, ∃ v : XMon d,
    z.val = u.val + (res d v).val) ∧ ¬ Function.Surjective (res 1) := by sorry
end OMA.S_mo_149908
