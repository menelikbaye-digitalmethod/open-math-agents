import Mathlib

namespace OMA.S_arxiv_2610_28956

open Finset

abbrev Pair (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

/-- Derivative of the monic root polynomial at its i-th simple root. -/
noncomputable def rootDerivative {m : ℕ} (y : Fin m → ℝ) (i : Fin m) :=
  ∏ s ∈ univ.erase i, (y i - y s)

/-- The affine coefficient in Pirio's conjectured formula, written using (57)–(58). -/
noncomputable def proposed (n : ℕ) (y : Fin (n+1) → ℝ) : ℝ :=
  ∑ p : Pair (n+1),
    (y p.val.1 - y p.val.2)^n /
      (rootDerivative y p.val.1 * rootDerivative y p.val.2) *
      Real.log |y p.val.1 - y p.val.2|

/-- Signed logarithmic wedge divided by the horizontal volume form,
evaluated on the ordered complementary coordinate tangent vectors. -/
noncomputable def wedgeTerm {m : ℕ} (y : Fin m → ℝ) (i j : Fin m) : ℝ :=
  -(Real.log |y i - y j| / (y i - y j)) *
    ∏ s ∈ (univ.erase i).erase j, ((y s - y i)⁻¹ - (y s - y j)⁻¹)

/-- In the cyclic chart of a component, the first minus sign belongs to the
forgetful pullback. Antisymmetrization ranges over finite-label orderings. -/
noncomputable def euler (n : ℕ) (y : Fin (n+1) → ℝ) : ℝ :=
  -(n : ℝ) / (n+2).factorial *
    ∑ p : Pair (n+1), ∑ b : Bool, ∑ _σ : Equiv.Perm (Fin (n-1)),
      if b then wedgeTerm y p.val.2 p.val.1 else wedgeTerm y p.val.1 p.val.2

/-- Coefficient in the cyclic chart of each component of the real Euler relation. -/
theorem main : ∀ (k : ℕ) (y : Fin (2*k+2+1) → ℝ), Function.Injective y →
    y ⟨2*k+1, by omega⟩ = 0 → y ⟨2*k+2, by omega⟩ = 1 →
    proposed (2*k+2) y =
      -(((2*k+2 : ℕ) : ℝ)+1) * (((2*k+2 : ℕ) : ℝ)+2) / 2 * euler (2*k+2) y := by
  sorry

end OMA.S_arxiv_2610_28956
