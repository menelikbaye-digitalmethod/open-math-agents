import Mathlib
/-! # Negative curvature in the middle of R³
https://mathoverflow.net/questions/133805

The example is a twisting metric dr²+r²(dθ+b dz)²+dz². `twist` is its globally smooth Cartesian squared norm. The bounded negative-curvature region is the unit ball minus the z-axis. For the scalar curvature we use the standard orthonormal frame formula: E₀=∂r, E₁=r⁻¹∂θ, E₂=∂z-b∂θ. All coefficients are independent of θ. `C` gives the bracket coefficients, `G` the Koszul connection coefficients, `K` the sectional curvatures, and `scal` twice their sum. -/
namespace OMA.S_mo_133805
noncomputable section
open scoped ContDiff
abbrev P := Fin 3 → ℝ
def twist (a : P → ℝ) (p v : P) := (v 0-p 1*a p*v 2)^2+(v 1+p 0*a p*v 2)^2+(v 2)^2
abbrev F := ℝ → ℝ → ℝ
def E (i : Fin 3) (f : F) (r z : ℝ) : ℝ := if i=0 then deriv (fun t => f t z) r else if i=1 then 0 else deriv (f r) z
def C (b : F) (i j k : Fin 3) (r z : ℝ) : ℝ := if k≠1 then 0 else if i=0 ∧ j=1 then -r⁻¹ else if i=1 ∧ j=0 then r⁻¹ else if i=0 ∧ j=2 then -r*deriv (fun t => b t z) r else if i=2 ∧ j=0 then r*deriv (fun t => b t z) r else 0
def G (b : F) (i j k : Fin 3) (r z : ℝ) := (C b i j k r z-C b j k i r z+C b k i j r z)/2
def K (b : F) (i j : Fin 3) (r z : ℝ) := E i (G b j j i) r z - E j (G b i j i) r z + ∑ m, (G b j j m r z*G b i m i r z-G b i j m r z*G b j m i r z-C b i j m r z*G b m j i r z)
def scal (b : F) (r z : ℝ) := 2*(K b 0 1 r z+K b 0 2 r z+K b 1 2 r z)
theorem main : ∃ (a : P → ℝ) (b : F), ContDiff ℝ ∞ a ∧ (∀ p v, v ≠ 0 → 0 < twist a p v) ∧ (∀ p, a p = b (Real.sqrt ((p 0)^2+(p 1)^2)) (p 2)) ∧ (∀ r z : ℝ, 0 < r → r^2+z^2 < 1 → scal b r z < 0) ∧ (∀ p : P, (1 ≤ (p 0)^2+(p 1)^2+(p 2)^2 ∨ (p 0)^2+(p 1)^2=0) → ∀ v, twist a p v = (v 0)^2+(v 1)^2+(v 2)^2) := by sorry
end
end OMA.S_mo_133805
