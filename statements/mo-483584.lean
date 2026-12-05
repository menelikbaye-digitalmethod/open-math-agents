import Mathlib

/-!
# Pólya's orchard with Gaussian prime trees

Source: Joseph O'Rourke, https://mathoverflow.net/questions/483584.
For which radii do the closed tree disks at Gaussian primes within distance `R`
of the origin block all lines of sight? Both `R` and the tree radius `r` are real
and nonnegative. There is no tree when `R² < 2`.

By reflections and coordinate interchange it suffices to consider rays of slope
`0 ≤ t ≤ 1`. For any center its representative `0 ≤ b ≤ a` under those same
symmetries is at least as close to this ray (it maximizes the dot product with
`(1,t)` among the signed permutations). Its orthogonal projection is forward;
the squared distance to the ray is `(a*t-b)^2 / (1+t^2)`. A Gaussian integer
in this octant is prime exactly when its norm is a rational prime or it is an
axis prime congruent to three modulo four. Trees centered exactly at `R` count;
a tangent ray is blocked. The formula gives the sharp radius in every range,
not just its limiting value.
-/
namespace OMA.S_mo_483584

def tree (a b : ℕ) : Prop := b ≤ a ∧ (Nat.Prime (a^2+b^2) ∨ (b=0 ∧ Nat.Prime a ∧ a%4=3))

def blocked (R r : ℝ) : Prop := ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ a b : ℕ,
  tree a b ∧ (a:ℝ)^2+(b:ℝ)^2 ≤ R^2 ∧ ((a:ℝ)*t-b)^2 ≤ r^2*(1+t^2)

noncomputable def criticalSq (s : ℝ) : ℝ :=
  if s < 9 then 1 else if s < 17 then 9/26 else if s < 37 then 9/50 else
    if s < 101 then 9/82 else 1/10

theorem main : ∀ R r : ℝ, 0 ≤ R → 0 ≤ r →
    (blocked R r ↔ 2 ≤ R^2 ∧ criticalSq (R^2) ≤ r^2) := by
  sorry

end OMA.S_mo_483584
