import Mathlib

/-! # Can Z/2 x Z/2 act freely on an infinite dimensional sphere?
https://mathoverflow.net/questions/208110

We use the bar (simplicial) model of the weak infinite sphere, E(C₂).
Its points are binary step functions on [0,1), with barycentric weights
being the lengths of successive constant intervals. A simplex is specified
by an initial bit and ordered cut times; at a repeated cut the two switches
cancel. Equivalently one may use unordered cut times (sorting subdivides
the cube into simplices). The final topology below is the weak topology.
The n-skeleton (at most n switches) is the usual two-hemisphere model of
S^n: in moment coordinates it is the boundary of the convex body of the
first n+1 moments of densities between 0 and 1 on the interval. Supporting
functionals are polynomials of degree at most n; their maximizing densities
are precisely indicators of polynomial positivity sets.
-/
namespace OMA.S_mo_208110

abbrev Bit := ZMod 2
abbrev Time := Set.Ico (0 : ℝ) 1
abbrev Cut := Set.Icc (0 : ℝ) 1

noncomputable def pulse (u : Cut) (t : Time) : Bit := if u.val ≤ t.val then 1 else 0

noncomputable def trace (n : ℕ) (b : Bit) (u : Fin n → Cut) (t : Time) : Bit :=
  b + ∑ i, pulse (u i) t

def Sphere := {f : Time → Bit // ∃ n b u, f = trace n b u}

noncomputable def chart (n : ℕ) (b : Bit) (u : Fin n → Cut) : Sphere :=
  ⟨trace n b u, n, b, u, rfl⟩

noncomputable instance : TopologicalSpace Sphere :=
  ⨆ n, ⨆ b, TopologicalSpace.coinduced (chart n b) inferInstance

theorem main : ∃ A : (Bit × Bit) → Sphere → Sphere,
    (∀ g, Continuous (A g)) ∧ (∀ x, A 0 x = x) ∧
    (∀ g h x, A (g + h) x = A g (A h x)) ∧
    (∀ g x, A g x = x → g = 0) := by sorry

end OMA.S_mo_208110
