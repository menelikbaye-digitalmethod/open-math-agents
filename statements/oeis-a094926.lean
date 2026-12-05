import Mathlib

/-!
# The hexagonal spiral Fibonacci sequence, OEIS A094926

Use axial coordinates (u,v), where Scheucher's drawing uses (2u+v,v).
Ring r follows the boundary of -r ≤ u,v,u+v ≤ r+1, starting at (-r,r)
and ending at (-r,r+1). The r=0 ring is the initial triangle. The term at
index n+2 adds to its predecessor all previously written neighbors of that
predecessor, including index n. The multiplicative constant A258639 is
defined by Scheucher and Kotesovec as the first limit below. The companion
A094925 uses the same spiral with initial values 1,1 and a one-based offset.

Source: Yasutoshi Kohmoto, Manfred Scheucher, https://oeis.org/A094926 and https://oeis.org/A094925.
Scheucher's 2015 neighbor-order program: https://oeis.org/A094926/a094926.sage.txt.
-/
namespace OMA.S_oeis_a094926

def layer (n : ℕ) := (n/3).sqrt

def corner (r s : ℤ) : ℤ × ℤ :=
  if s ≤ r then (-r,r-s)
  else if s ≤ 2*r then (s-2*r,r-s)
  else if s ≤ 3*r+1 then (s-2*r,-r)
  else if s ≤ 4*r+1 then (r+1,s-4*r-1)
  else if s ≤ 5*r+2 then (5*r+2-s,s-4*r-1)
  else (5*r+2-s,r+1)

def pos (n : ℕ) : ℤ × ℤ :=
  corner (layer n) ((n:ℤ)-3*(layer n:ℤ)^2)

def neighbors (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1-1,p.2),(p.1,p.2-1),(p.1+1,p.2-1),(p.1+1,p.2),(p.1,p.2+1),(p.1-1,p.2+1)}

def a (seed : Bool) : ℕ → ℕ
  | 0 => if seed then 1 else 0
  | 1 => 1
  | n+2 => a seed (n+1) + ∑ i : Fin (n+1),
      if pos i ∈ neighbors (pos (n+1)) then a seed i else 0
termination_by n => n
decreasing_by all_goals omega

noncomputable def phi : ℝ := (1+Real.sqrt 5)/2

/-- At grid index n, the zero seed is term n of A094926 and the one seed
is term n+1 of A094925. Their proposed powers follow their respective offsets. -/
theorem main :
    (∃ c : ℝ, 0<c ∧ Filter.Tendsto (fun n : ℕ => (a false n:ℝ)/phi^n)
        Filter.atTop (nhds c)) ∧
    (∃ d : ℝ, 0<d ∧ Filter.Tendsto (fun n : ℕ => (a true n:ℝ)/phi^(n+1))
        Filter.atTop (nhds d)) := by sorry

end OMA.S_oeis_a094926
