import Mathlib

/-!
# A344388: A recurrence growth constant and a Lyapunov constant

Source: https://oeis.org/A344388
Credit: @saphitv

Wright and Trefethen's Table 1 gives a calculated column on angular meshes of
size `N = 32, 64, 128, ...`. Sections 2.1 and 2.2 specify the transition
probabilities and the two endpoint estimates used for each entry.
See https://people.maths.ox.ac.uk/trefethen/publication/PDF/2001_92.pdf .
-/

namespace OMA.S_oeis_a344388

open Filter
open scoped Topology

/-- A048634, with its original zero-based indexing. -/
def b : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => b (n + 2) * b n + b (n + 1)

/-- Angle at the left edge of bin `j`, with edge `N` closing the last bin. -/
noncomputable def edge (N j : ℕ) : ℝ := ((j : ℝ) / N - 1 / 2) * Real.pi

/-- The representative slope is the tangent of the midpoint angle. -/
noncomputable def slope (N : ℕ) (j : Fin N) : ℝ :=
  Real.tan ((edge N j + edge N (j.val + 1)) / 2)

/-- For a standard normal coefficient `c`, the probability that `f c` lies in slope bin `j`.
Testing the angle handles both unbounded outer slope bins. -/
noncomputable def binMass (N : ℕ) (j : Fin N) (f : ℝ → ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1)
    {c : ℝ | Real.arctan (f c) ∈ Set.Ico (edge N j) (edge N (j.val + 1))}).toReal

/-- The matrix for the recurrence sends slope `m` to `1 + c/m`. -/
noncomputable def transition (N : ℕ) (i j : Fin N) : ℝ :=
  binMass N j (fun c => 1 + c / slope N i)

/-- Expected log amplification at angle `θ`, using the paper's midpoint quadrature for
the Gaussian coefficient. The input vector `(cos θ, sin θ)` already has norm one. -/
noncomputable def amplification (N : ℕ) (θ : ℝ) : ℝ :=
  ∑ j : Fin N, binMass N j id *
    Real.log (Real.sqrt (Real.sin θ ^ 2 + (slope N j * Real.cos θ + Real.sin θ) ^ 2))

/-- The raw entry in the column headed `h²`. The weights form a stationary probability
row of the finite transition matrix. For each bin, take the lower and upper endpoint
amplifications, then average the two resulting estimates of the growth constant. -/
def IsColumnEntry (N : ℕ) (value : ℝ) : Prop :=
  ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ j, (∑ i, w i * transition N i j) = w j) ∧
    let a := fun j => amplification N (edge N j)
    value = (Real.exp (∑ i : Fin N, w i * min (a i.val) (a (i.val + 1))) +
      Real.exp (∑ i : Fin N, w i * max (a i.val) (a (i.val + 1)))) / 2

/-- The OEIS conjecture equates the recurrence constant with the limit of the raw
column. A092526 is the root greater than one of `ρ³ = ρ² + 1`. -/
theorem main : ∃ ρ L : ℝ, 1 < ρ ∧ ρ ^ 3 = ρ ^ 2 + 1 ∧
    Tendsto (fun n : ℕ => Real.log (b n : ℝ) / ρ ^ n) atTop (𝓝 L) ∧
    ∃ column : ℕ → ℝ, (∀ k, IsColumnEntry (2 ^ (k + 5)) (column k)) ∧
      Tendsto column atTop (𝓝 (Real.exp L)) := by
  sorry

end OMA.S_oeis_a344388
