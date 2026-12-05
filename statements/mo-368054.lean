import Mathlib

/-! # Absolute Galois group of Q and stratification of moduli space of curves
Source: https://mathoverflow.net/questions/368054

Counterexample on the fixed three-pointed projective line with poles at
1,-1,infinity. Encode a clean dessin by its rational Belyi map N/D in the
affine coordinate. All zeros have order at least three (graph vertices),
and all points over one have order two (edge midpoints). The last condition
on the derivative numerator excludes other finite branching. Degrees of
maps of isomorphic dessins must agree (they count half-edges). Thus the
proposed recovery of the graph from the curve would imply the statement below.
-/
namespace OMA.S_mo_368054
open Polynomial
abbrev K := AlgebraicClosure ℚ
abbrev P := Polynomial K

def CellMap (N D : P) : Prop :=
  D ≠ 0 ∧ D.natDegree < N.natDegree ∧
  (∀ x : K, D.eval x = 0 ↔ x = 1 ∨ x = -1) ∧
  (∀ x : K, D.eval x = 0 → N.eval x ≠ 0) ∧
  (∃ A R : P, R ≠ 0 ∧ N = A ^ 3 * R ∧ ∀ x : K, R.eval x = 0 → A.eval x = 0) ∧
  (∃ B : P, N - D = B ^ 2 ∧ ∀ x : K, B.eval x = 0 → B.derivative.eval x ≠ 0) ∧
  ∀ x : K, (N.derivative * D - N * D.derivative).eval x = 0 →
    N.eval x = 0 ∨ N.eval x = D.eval x ∨ D.eval x = 0

theorem main : ∀ N D M E : P, CellMap N D → CellMap M E → N.natDegree = M.natDegree := by sorry
end OMA.S_mo_368054
