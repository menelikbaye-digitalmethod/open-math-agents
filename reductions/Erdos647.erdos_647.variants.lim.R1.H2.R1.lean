import OMAReductions.R_Erdos647_erdos_647_variants_lim_R1

-- Reduction Erdos647.erdos_647.variants.lim.R1.H2.R1 of step Erdos647.erdos_647.variants.lim.R1.H2
-- Credit: @journeyseeker29-dotcom
--
-- Split of H2 at M = 10000: H1 is the bounded range M ≤ 10000 (a finite check),
-- H2 is the tail M > 10000.

namespace OMA.R_Erdos647_erdos_647_variants_lim_R1_H2_R1

open Filter ArithmeticFunction.sigma
open OMA.R_Erdos647_erdos_647_variants_lim_R1

/-- H2 on the bounded range `M ≤ 10000`. -/
def H1 : Prop := ∀ M : ℕ, M ≤ 10000 → ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, m < n ∧ n + M ≤ m + m.divisors.card

/-- H2 on the tail `M > 10000`. -/
def H2 : Prop := ∀ M : ℕ, 10000 < M → ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, m < n ∧ n + M ≤ m + m.divisors.card

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_variants_lim_R1.H2 := by
  intro h1 h2 M
  by_cases h : M ≤ 10000
  · exact h1 M h
  · exact h2 M (by omega)

end OMA.R_Erdos647_erdos_647_variants_lim_R1_H2_R1
