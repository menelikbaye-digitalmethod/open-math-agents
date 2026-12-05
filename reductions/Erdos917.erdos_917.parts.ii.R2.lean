import FormalConjectures.ErdosProblems.«917»

/-! A two-sided quantitative reduction of Erdős Problem 917(ii), complementary to the
critical-edge coloring reduction R1.  H1 is the upper edge-count core, H2 the matching lower
construction core, and H3 the real-analytic squeeze converting those one-sided bounds into the
claimed asymptotic `f_6(n) ~ n^2 / 4`. -/

namespace OMA.R_Erdos917_erdos_917_parts_ii_R2

open Filter Asymptotics

/-- Upper-bound core: the maximal edge count of a 6-critical graph is eventually at most
`1/4 + ε` times `n^2` for every positive error. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (Erdos917.f 6 n : ℝ) ≤ ((1 / 4 : ℝ) + ε) * (n : ℝ) ^ 2

/-- Lower-bound core: constructions of 6-critical graphs force the maximal edge count to be
eventually at least `1/4 - ε` times `n^2` for every positive error. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ((1 / 4 : ℝ) - ε) * (n : ℝ) ^ 2 ≤ (Erdos917.f 6 n : ℝ)

/-- Real-analytic squeeze: matching one-sided quadratic bounds imply asymptotic equivalence to
`n^2 / 4`. -/
def H3 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (Erdos917.f 6 n : ℝ) ≤ ((1 / 4 : ℝ) + ε) * (n : ℝ) ^ 2) →
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ((1 / 4 : ℝ) - ε) * (n : ℝ) ^ 2 ≤ (Erdos917.f 6 n : ℝ)) →
  (fun n : ℕ ↦ (Erdos917.f 6 n : ℝ)) ~[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2 / 4)

theorem main : H1 → H2 → H3 → type_of% @Erdos917.erdos_917.parts.ii := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos917_erdos_917_parts_ii_R2
