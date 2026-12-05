import OMAStatements.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

/-!
# Split into lower bound, even dimensions, and odd residue classes mod 6
Credit: @mattk7

We split Conjecture 7.1 of Noel (arXiv:2604.15534) into four clean,
independently attackable components:
- H1: the exact Morrison-Noel polynomial lower bound for all d >= 4.
- H2: the matching upper bound for all even d >= 4 (proved via Noel's
  4-meta lifting with ell_0^4, ell_0^8, ell_0^12).
- H3: the matching upper bound for odd d congruent to 1 or 3 mod 6 (d >= 7).
- H4: the matching upper bound for odd d congruent to 5 mod 6 (d >= 11),
  which lifts from d - 8 = 3 mod 6 via Hybrid Q_8 box Q_1 meta-lifting.
-/

namespace OMA.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R1

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d →
    (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 ≤ m (hypercube d) 4

def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Even d →
    m (hypercube d) 4 ≤ (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1

def H3 : Prop :=
  ∀ d : ℕ, 7 ≤ d → (d % 6 = 1 ∨ d % 6 = 3) →
    m (hypercube d) 4 ≤ (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1

def H4 : Prop :=
  ∀ d : ℕ, 11 ≤ d → d % 6 = 5 →
    m (hypercube d) 4 ≤ (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.main := by
  intro h_lb h_even h_13 h_5 d hd hne5
  apply le_antisymm _ (h_lb d hd)
  by_cases he : Even d
  · exact h_even d hd he
  · have hodd : d % 2 = 1 := by
      rcases Nat.even_or_odd d with h | ⟨k, rfl⟩
      · exact absurd h he
      · omega
    have hge7 : 7 ≤ d := by omega
    have hmod6 : (d % 6 = 1 ∨ d % 6 = 3) ∨ d % 6 = 5 := by omega
    rcases hmod6 with h13 | h5
    · exact h_13 d hge7 h13
    · have hge11 : 11 ≤ d := by omega
      exact h_5 d hge11 h5

end OMA.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R1
