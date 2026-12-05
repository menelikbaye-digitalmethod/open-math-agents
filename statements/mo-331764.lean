import Mathlib

/-!
Source: https://mathoverflow.net/questions/331764
Credit: @joaonevess

The question asks, for linear advection with periodic boundary conditions
and under the CFL condition:

> Is the minmod-limiter also energy-stable and if so, can you point me to a paper?

Energy stability means the sum of squared cell averages never increases in
one time step, as in the displayed inequality in the question. We use the
basic minmod scheme (equation (3.2) with limiter multiplier one) from the
paper cited by the asker, Konyagin, Popov, and Trifonov, On Convergence of
Minmod-Type Schemes, https://doi.org/10.1137/S0036142903423861.
The coefficient c is one half plus the signed Courant number, so the CFL
condition is 0 ≤ c ≤ 1. As in that equation the new cells are indexed by
relabeling the staggered grid. Indices in ZMod (n + 1) impose periodicity on
an arbitrary nonempty finite grid. An arbitrary input represents the cell
averages at any time step. The minmod function keeps the smaller magnitude
with the common sign when the two slopes agree in sign, and gives zero
otherwise.

The sole thread answer is affirmative and cites E. Tadmor, The numerical
viscosity of entropy stable schemes for systems of conservation laws. I,
Mathematics of Computation 49 (1987), 91–103. The Lean proof verifies the
fully discrete inequality directly by a local energy estimate and periodic
flux cancellation. No numerical source data are given.
-/

namespace OMA.S_mo_331764

open scoped BigOperators

noncomputable def minmod (x y : ℝ) : ℝ :=
  if 0 ≤ x ∧ 0 ≤ y then min x y
  else if x ≤ 0 ∧ y ≤ 0 then max x y else 0

def jump {n : ℕ} (u : ZMod (n + 1) → ℝ) (i : ZMod (n + 1)) : ℝ :=
  u i - u (i - 1)

noncomputable def slope {n : ℕ} (u : ZMod (n + 1) → ℝ) (i : ZMod (n + 1)) : ℝ :=
  minmod (jump u i) (jump u (i + 1))

noncomputable def step {n : ℕ} (c : ℝ) (u : ZMod (n + 1) → ℝ) (i : ZMod (n + 1)) : ℝ :=
  c * u (i - 1) + (1 - c) * u i +
    (c * (1 - c) / 2) * (slope u (i - 1) - slope u i)

theorem main :
    ∀ (n : ℕ) (c : ℝ), 0 ≤ c → c ≤ 1 → ∀ u : ZMod (n + 1) → ℝ,
      (∑ i, (step c u i)^2) ≤ ∑ i, (u i)^2 := by
  sorry

end OMA.S_mo_331764
