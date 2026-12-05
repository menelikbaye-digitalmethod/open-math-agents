import OMAStatements.S_mo_396509

namespace OMA.R_mo_396509_R1

open OMA.S_mo_396509

/-- The constant `1/9` satisfies the universal contraction inequality. -/
def H1 : Prop :=
  (1 / 9 : ℝ) ∈ {c : ℝ | ∀ f : ℝ → ℝ, IsLogConcavePDF f → c * spread f ≤ gain f}

/-- No constant larger than `1/9` satisfies the universal contraction inequality. -/
def H2 : Prop :=
  ∀ c ∈ {c : ℝ | ∀ f : ℝ → ℝ, IsLogConcavePDF f → c * spread f ≤ gain f}, c ≤ (1 / 9 : ℝ)

/-- Every positive-rate exponential attains the constant `1/9`. -/
def H3 : Prop :=
  ∀ r : ℝ, 0 < r → gain (ProbabilityTheory.exponentialPDFReal r) = (1 / 9 : ℝ) * spread (ProbabilityTheory.exponentialPDFReal r)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_396509.main := by
  intro h1 h2 h3
  exact ⟨⟨h1, h2⟩, h3⟩

end OMA.R_mo_396509_R1
