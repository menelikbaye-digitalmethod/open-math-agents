import Mathlib

/-! # Parametrix of external product of elliptic operators
https://mathoverflow.net/questions/303182

Fourier matrix formulation on the circle and two-torus (normalized Haar measure).
The periodic Dirac operator `-i ∂θ` multiplies mode `k` by `k`; the
ordinary external sum multiplies mode `(k,l)` by `k+l`. A smooth kernel on
a torus has a rapidly decreasing double Fourier matrix (and conversely).
-/
namespace OMA.S_mo_303182

def delta {ι : Type} [DecidableEq ι] (i j : ι) : ℂ := if i = j then 1 else 0

def SmoothMatrix {ι : Type} (size : ι → ℝ) (K : ι → ι → ℂ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ i j, (1 + size i + size j)^n * ‖K i j‖ ≤ C

def leftRem {ι : Type} [DecidableEq ι] (d : ι → ℂ) (Q : ι → ι → ℂ) (i j : ι) :=
  delta i j - Q i j * d j

def rightRem {ι : Type} [DecidableEq ι] (d : ι → ℂ) (Q : ι → ι → ℂ) (i j : ι) :=
  delta i j - d i * Q i j

def circ (k : ℤ) : ℂ := k

def tor (p : ℤ × ℤ) : ℂ := circ p.1 + circ p.2

def wt (k : ℤ) : ℝ := |(k : ℝ)|

def wt₂ (p : ℤ × ℤ) : ℝ := wt p.1 + wt p.2

/-- Two identical circle factors have parametrices, yet their ordinary sum
has a nonelliptic symbol and not even a left inverse modulo smooth kernels. -/
theorem main : (∃ Q, SmoothMatrix wt (leftRem circ Q) ∧ SmoothMatrix wt (rightRem circ Q)) ∧
    (∃ p : ℝ × ℝ, p ≠ (0,0) ∧ p.1 + p.2 = 0) ∧
    ¬ ∃ Q, SmoothMatrix wt₂ (leftRem tor Q) := by sorry

end OMA.S_mo_303182
