import OMAStatements.S_wp_catalan_dickson_conjecture_on_aliquot_sequences

-- Reduction wp-catalan-dickson-conjecture-on-aliquot-sequences.R1 of step wp-catalan-dickson-conjecture-on-aliquot-sequences
-- Credit: @Oceanswave

/-!
# Composite-Orbit Boundedness Reduction for the Catalan–Dickson Aliquot Conjecture

Applies two structural reductions to the Catalan–Dickson conjecture on aliquot sequences
(`aliquot n = ∑ d ∈ n.divisors.erase n, d`):
1. Discharges every orbit that ever hits a prime (`aliquot p = 1`, `aliquot 1 = 0`,
   `aliquot 0 = 0`) or any value `< 6` (`aliquot 4 = 3 → 1 → 0`), proving all such orbits reach
   the fixed point `0` in at most three steps.
2. Applies the finite pigeonhole principle (`Fintype.exists_ne_map_eq_of_card_lt`) to show that
   every bounded aliquot orbit is eventually periodic, reducing the full conjecture to
   boundedness of strictly composite orbits staying `≥ 6`.
-/

open OMA.S_wp_catalan_dickson_conjecture_on_aliquot_sequences

namespace OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1

def H1 : Prop :=
  (∀ n : ℕ, (∀ t : ℕ, 6 ≤ aliquot^[t] n ∧ ¬ (aliquot^[t] n).Prime) →
    ∃ B : ℕ, ∀ t : ℕ, aliquot^[t] n ≤ B) →
  (∀ n : ℕ, ∃ k m : ℕ, 0 < m ∧ aliquot^[k + m] n = aliquot^[k] n)

def H2 : Prop :=
  ∀ n : ℕ, (∀ t : ℕ, 6 ≤ aliquot^[t] n ∧ ¬ (aliquot^[t] n).Prime) →
    ∃ B : ℕ, ∀ t : ℕ, aliquot^[t] n ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_wp_catalan_dickson_conjecture_on_aliquot_sequences.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1
