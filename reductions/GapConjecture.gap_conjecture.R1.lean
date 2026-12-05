import FormalConjectures.Wikipedia.GapConjecture

/-!
Credit: @LordMike

Grigorchuk's gap conjecture: a finitely generated group of superpolynomial growth has growth at
least exp(sqrt n) in the rescaled growth preorder. Split on whether the growth function of S is
eventually at least c ^ n for some c > 1 (exponential growth). In that case the bound holds with
C = 1, since exp(sqrt n) ≤ c ^ n once sqrt n * log c ≥ 1. The remaining case, superpolynomial
but not exponential growth (intermediate growth), is the open conjecture.
-/

namespace OMA.R_GapConjecture_gap_conjecture_R1

open Filter GromovPolynomialGrowth

/-- The exponential-growth case. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), S.Finite → Subgroup.closure S = ⊤ →
    HasSuperPolynomialGrowth G →
    (∃ c : ℝ, 1 < c ∧ ∀ᶠ n : ℕ in atTop, c ^ n ≤ (GrowthFunction S n : ℝ)) →
    ∃ C : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, Real.exp (Real.sqrt (n : ℝ)) ≤ (GrowthFunction S (C * n) : ℝ)

/-- The open case: superpolynomial growth that is not exponential (intermediate growth). -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), S.Finite → Subgroup.closure S = ⊤ →
    HasSuperPolynomialGrowth G →
    ¬ (∃ c : ℝ, 1 < c ∧ ∀ᶠ n : ℕ in atTop, c ^ n ≤ (GrowthFunction S n : ℝ)) →
    ∃ C : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, Real.exp (Real.sqrt (n : ℝ)) ≤ (GrowthFunction S (C * n) : ℝ)

theorem main : H1 → H2 → type_of% @GapConjecture.gap_conjecture := by
  intro h1 h2 G _ S hS hgen hsp
  by_cases he : ∃ c : ℝ, 1 < c ∧ ∀ᶠ n : ℕ in atTop, c ^ n ≤ (GrowthFunction S n : ℝ)
  · exact h1 G S hS hgen hsp he
  · exact h2 G S hS hgen hsp he

end OMA.R_GapConjecture_gap_conjecture_R1
