import FormalConjectures.ErdosProblems.«723»

-- Reduction Erdos723.erdos_723.variants.leq_11.R2 of Erdős Problem 723: The prime power conjecture. — leq 11
-- Credit: @charlesbreeze
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R2

open Configuration

-- The elementary case split for possible plane orders up to 11.
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 11 → IsPrimePow n ∨ n = 6 ∨ n = 10

-- The two exceptional orders are ruled out by the corresponding incidence arguments.
def H2 : Prop :=
  ∀ {P L : Type} [Membership P L] [Fintype P] [Fintype L],
    ∀ pp : ProjectivePlane P L, pp.order = 6 → False

def H3 : Prop :=
  ∀ {P L : Type} [Membership P L] [Fintype P] [Fintype L],
    ∀ pp : ProjectivePlane P L, pp.order = 10 → False

theorem main : H1 → H2 → H3 → type_of% @Erdos723.erdos_723.variants.leq_11 := by
  intro order_cases no_order_six no_order_ten P L membership points lines pp upper
  letI : ProjectivePlane P L := pp
  rcases order_cases pp.order (ProjectivePlane.one_lt_order P L) upper with
    prime_power | order_six | order_ten
  · exact prime_power
  · exact (no_order_six pp order_six).elim
  · exact (no_order_ten pp order_ten).elim

end OMA.R_Erdos723_erdos_723_variants_leq_11_R2
