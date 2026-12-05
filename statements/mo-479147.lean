import Mathlib
/-! # A combinatorial Dyson-Schwinger equation, tree diagrams, and compositional inversion of a Laurent series
https://mathoverflow.net/questions/479147
-/
namespace OMA.S_mo_479147
/-- Ordered forests: cons stores the children of its first root and the remaining roots. Forgetting order collects precisely the multiplicities from geometric expansion. -/
inductive Forest where
| nil
| cons (children rest : Forest)
/-- Forests with n vertices, by the ordered product decomposition. -/
def forests : ℕ → List Forest
| 0 => [.nil]
| n+1 => (List.range (n+1)).attach.flatMap fun i =>
  (forests i.val).flatMap fun c => (forests (n-i.val)).map fun r => .cons c r
termination_by n => n
decreasing_by all_goals have := i.property; simp at this; omega
/-- Follow first children along a chain; siblings start fresh chains. At the chain end output its Laurent coefficient. k is the number of pending vertices. -/
def wt {R : Type*} [CommRing R] (a : ℕ → R) : ℕ → Forest → R
| k, .nil => if k = 0 then 1 else a k
| k, .cons c r => wt a (k+1) c * wt a 0 r
/-- Normalized inverse X=t f⁻¹(1/t) for leading coefficient one: its nonconstant terms are negatives of weighted single trees. General leading coefficient reduces to one by scaling the input. -/
noncomputable def treeX {R : Type*} [CommRing R] (a : ℕ → R) : PowerSeries R := PowerSeries.mk fun n => match n with
| 0 => 1
| m+1 => -((forests m).map (wt a 1)).sum
noncomputable def forestH {R : Type*} [CommRing R] (a : ℕ → R) (k : ℕ) : PowerSeries R := PowerSeries.mk fun n => ((forests n).map (wt a k)).sum
/-- Coefficientwise f(X/t)=1/t, after multiplying by t; H is the reciprocal of X. -/
theorem main : ∀ {R : Type*} [CommRing R] (a : ℕ → R), let X := treeX a; let H := forestH a 0; X * H = 1 ∧ ∀ n, PowerSeries.coeff n X + ∑ j ∈ Finset.range n, a (j+1) * PowerSeries.coeff (n-1-j) (H^j) = PowerSeries.coeff n (1 : PowerSeries R) := by sorry
end OMA.S_mo_479147
