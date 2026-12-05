import Mathlib

/-! # Ellipticity of the Bott-Chern Laplacian
https://mathoverflow.net/questions/243035

Pointwise unitary coframe formulation. In complex dimension n+1 take the first
holomorphic coframe vector along the (1,0) part of the nonzero real symbol
covector. Order the first vector and its conjugate before the remaining wedge
factors. The two Bool indices record their presence, the subsets index the
remaining holomorphic and antiholomorphic factors. Both distinguished parts
have the same length r. Common unit phase factors in the first-order symbols
cancel in each product with its adjoint.
-/
namespace OMA.S_mo_243035
abbrev Forms (n : ℕ) := Bool → Bool → Finset (Fin n) → Finset (Fin n) → ℂ

def hol {n} (r : ℝ) (u : Forms n) : Forms n := fun a b I J => if a then r * u false b I J else 0
def holAdj {n} (r : ℝ) (u : Forms n) : Forms n := fun a b I J => if a then 0 else r * u true b I J
def anti {n} (r : ℝ) (u : Forms n) : Forms n := fun a b I J => if b then (if a then -(r : ℂ) else r) * u a false I J else 0
def antiAdj {n} (r : ℝ) (u : Forms n) : Forms n := fun a b I J => if b then 0 else (if a then -(r : ℂ) else r) * u a true I J

/-- Quartic symbol: the two second-order summands of the operator do not contribute. -/
def symbol {n} (r : ℝ) (u : Forms n) : Forms n :=
  hol r (anti r (antiAdj r (holAdj r u))) + antiAdj r (holAdj r (hol r (anti r u))) +
  antiAdj r (hol r (holAdj r (anti r u))) + holAdj r (anti r (antiAdj r (hol r u)))

def Pure {n} (p q : ℕ) (u : Forms n) : Prop := ∀ a b I J, (I.card + a.toNat ≠ p ∨ J.card + b.toNat ≠ q) → u a b I J = 0

/-- On each bidegree the symbol preserves the space and gives unique solvability. -/
theorem main : ∀ (n p q : ℕ) (r : ℝ), 0 < r →
  (∀ u : Forms n, Pure p q u → Pure p q (symbol r u)) ∧
  (∀ v : Forms n, Pure p q v → ∃! u : Forms n, Pure p q u ∧ symbol r u = v) := by sorry
end OMA.S_mo_243035
