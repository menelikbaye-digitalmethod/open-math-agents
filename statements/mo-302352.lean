import Mathlib

/-!
# Growth of the lattice-point error constant for the DiPippo–Howe region

Source: https://mathoverflow.net/questions/302352
Credit: @saphitv

Holden, Proposition 2.1, states a discrepancy estimate for all shifted
rectilinear lattices of mesh at most D. An admissible constant can always be
increased, so its growth exponent is only intrinsic for the least admissible
constant. We compute that exponent and give an explicit admissible bound from
any unit-mesh constant A. The hypothesis on A is the D = 1 case of the estimate
given in the question.

The dimension is g = m + 1. A grid has shift a and positive side lengths hᵢ.
Multiplying the counting error by the covolume and dividing by the largest
spacing gives the quantity whose supremum is the least constant.

References: https://doi.org/10.5802/jtnb.439 (Proposition 2.1) and
https://arxiv.org/abs/math/9803097 (§§2.1 and 2.3).
-/

namespace OMA.S_mo_302352

open Polynomial

/-- Upper half of the coefficient vector, in descending degree order. -/
noncomputable def coeffVector (n : ℕ) (u : Fin n → ℝ) (j : Fin n) : ℝ :=
  (∏ i, (X^2 - C (u i) * X + 1 : ℝ[X])).coeff (2 * n - (j.val + 1))

/-- The coefficient region Vₙ of DiPippo and Howe, §2.1. Pairing each unit root
with its conjugate gives a factor X² − u X + 1 with −2 ≤ u ≤ 2. -/
def body (n : ℕ) : Set (Fin n → ℝ) :=
  coeffVector n '' {u | ∀ i, u i ∈ Set.Icc (-2 : ℝ) 2}

def gridPoints {n : ℕ} (S : Set (Fin n → ℝ)) (a h : Fin n → ℝ) : Set (Fin n → ℤ) :=
  {z | (fun i => a i + (z i : ℝ) * h i) ∈ S}

/-- The largest coordinate spacing of an axis-parallel rectangular grid. -/
noncomputable def mesh {m : ℕ} (h : Fin (m + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty h

/-- Error in the volume-normalized count, divided by the actual mesh. -/
noncomputable def discrepancy {m : ℕ} (S : Set (Fin (m + 1) → ℝ))
    (a h : Fin (m + 1) → ℝ) : ℝ :=
  |((gridPoints S a h).ncard : ℝ) * (∏ i, h i) - (MeasureTheory.volume S).toReal| / mesh h

def errors {m : ℕ} (S : Set (Fin (m + 1) → ℝ)) (D : ℝ) : Set ℝ :=
  insert 0 {e | ∃ a h, (∀ i, 0 < h i) ∧ mesh h ≤ D ∧ e = discrepancy S a h}

/-- The least nonnegative constant in the quoted lattice estimate with mesh at most D. -/
noncomputable def best {m : ℕ} (S : Set (Fin (m + 1) → ℝ)) (D : ℝ) : ℝ :=
  sSup (errors S D)

/-- Increase a unit-mesh constant A to one valid for grids of mesh at most D.
The quantity v is the volume of the coefficient body, and b is a bound on
the side length of a containing box. -/
noncomputable def explicitBound (m : ℕ) (A D : ℝ) : ℝ :=
  let b := 2 * (4 : ℝ)^(m+1)
  let t := max 1 D
  max A ((t+b)^(m+1)/t + b^(m+1) + (MeasureTheory.volume (body (m+1))).toReal)

/-- Given the unit-mesh estimate in the question, the displayed bound works
at every positive mesh cutoff, and the least admissible constant is asymptotic
to D^(g−1), with leading coefficient one in every dimension g=m+1. -/
theorem main : ∀ (m : ℕ) (A : ℝ), A ∈ upperBounds (errors (body (m+1)) 1) →
    (∀ D : ℝ, 0 < D →
      explicitBound m A D ∈ upperBounds (errors (body (m+1)) D) ∧
      IsLUB (errors (body (m+1)) D) (best (body (m+1)) D)) ∧
    Filter.Tendsto (fun D => best (body (m+1)) D / D^m) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_302352
