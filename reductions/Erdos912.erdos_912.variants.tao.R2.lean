import FormalConjectures.ErdosProblems.«912»

/-! A two-sided quantitative reduction of Tao's variant of Erdős Problem 912, complementary to
the Legendre-sum reduction R1.  H1 is the upper distribution core, H2 the matching lower
distribution core, and H3 the real-analytic squeeze on the `(n / log n)^(1/2)` scale. -/

namespace OMA.R_Erdos912_erdos_912_variants_tao_R2

open Filter Asymptotics

/-- Upper-bound core: the number of distinct factorial valuations is eventually at most
`sqrt(2π) + ε` times the predicted scale. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (Erdos912.h n : ℝ) ≤
      (Real.sqrt (2 * Real.pi) + ε) * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)

/-- Lower-bound core: the number of distinct factorial valuations is eventually at least
`sqrt(2π) - ε` times the predicted scale. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (Real.sqrt (2 * Real.pi) - ε) * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ) ≤
      (Erdos912.h n : ℝ)

/-- Real-analytic squeeze: matching upper and lower bounds on the predicted scale imply Tao's
asymptotic. -/
def H3 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (Erdos912.h n : ℝ) ≤
      (Real.sqrt (2 * Real.pi) + ε) * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) →
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (Real.sqrt (2 * Real.pi) - ε) * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ) ≤
      (Erdos912.h n : ℝ)) →
  (fun n : ℕ => (Erdos912.h n : ℝ)) ~[atTop]
    (fun n : ℕ => Real.sqrt (2 * Real.pi) * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ))

theorem main : H1 → H2 → H3 → type_of% @Erdos912.erdos_912.variants.tao := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos912_erdos_912_variants_tao_R2
