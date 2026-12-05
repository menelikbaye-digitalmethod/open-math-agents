import Mathlib

namespace OMA.S_mo_455050

abbrev Series := PowerSeries ℂ

def convergesNearZero (f : Series) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Summable (fun k : ℕ => PowerSeries.coeff k f * (r : ℂ) ^ k)

noncomputable def linearCombination {n p : ℕ} (v : Fin n → Series)
    (c : Fin n → Fin (p + 1) → ℂ) : Series :=
  ∑ i, ∑ j, c i j • ((PowerSeries.X : Series) ^ (j : ℕ) * v i)

-- Source https://mathoverflow.net/questions/455050.
-- The Weierstrass degree is the order of the restriction to the distinguished
-- variable axis. The series v are the restricted Taylor series and c lists the
-- restricted polynomial coefficients up to degree p. Every such restriction
-- also occurs for functions and polynomials constant in the other variables.
theorem main :
    ∀ (n : ℕ) (v : Fin n → Series), (∀ i, convergesNearZero (v i)) →
      ∀ p : ℕ, ∃ B : ℕ, ∀ c : Fin n → Fin (p + 1) → ℂ,
        linearCombination v c ≠ 0 →
        ∃ j ≤ B, PowerSeries.coeff j (linearCombination v c) ≠ 0 := by sorry

end OMA.S_mo_455050
