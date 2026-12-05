import Mathlib
/-!
# Second moment of the first return on a finite tree

A rooted finite tree is specified by the forest of subtrees below its root.
At an ordinary vertex, each neighbor is chosen with equal probability. If its
child forest is K, its parent-hitting probability generating function H obeys
(deg - z * sum of child hitting functions) H = z by first-step decomposition.
At the root the first-return generating function is z times the average of the
child hitting functions. Consequently the second raw moment is G''(1) + G'(1).

Source: https://mathoverflow.net/questions/435603
Nicolas Rivera points to Aldous and Fill's return-time identity in the source
discussion. The bound here uses the number of edges and the degree of the
specified root, with equality for a path started at an endpoint.
-/
namespace OMA.S_mo_435603
inductive Forest where
  | nil
  | cons (children siblings : Forest)

def count : Forest → ℕ
  | .nil => 0
  | .cons k s => count k+1+count s

def width : Forest → ℕ
  | .nil => 0
  | .cons _ s => 1+width s

/-- Sum of the parent-hitting generating functions of the forest's roots. -/
noncomputable def branchSum : Forest → ℝ → ℝ
  | .nil => fun _=>0
  | .cons k s => fun z=>z*((width k:ℝ)+1+(-1)*(z*branchSum k z))⁻¹+branchSum s z

noncomputable def returnGen (f : Forest) (z : ℝ) : ℝ := (1/(width f:ℝ))*(z*branchSum f z)
noncomputable def secondMoment (f : Forest) : ℝ :=
  deriv (deriv (returnGen f)) 1 + deriv (returnGen f) 1

def path : ℕ → Forest
  | 0 => .nil
  | n+1 => .cons (path n) .nil

theorem main :
    (∀ f : Forest, 0 < width f →
      (width f:ℝ)*secondMoment f ≤ (8*(count f:ℝ)^3+4*(count f:ℝ))/3) ∧
    (∀ m : ℕ, 0 < m → secondMoment (path m) = (8*(m:ℝ)^3+4*(m:ℝ))/3) := by
  sorry
end OMA.S_mo_435603
