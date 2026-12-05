import FormalConjectures.ErdosProblems.«699»

/-!
Reduction of Erdos699.erdos_699 by the size of the lower index:

* H1: the cases `i = 1` and `i = 2` (kernel-checked in the matching step);
* H2: the case `i = 3`;
* H3: the remaining range `i >= 4`.

The cases `i = 1, 2` are already proved in the local scratch library and in
desk note 163527. No claim is made about H2 or H3 here.
-/

namespace OMA.R_Erdos699_erdos_699_R2

open Erdos699

/-- The cases of lower index one or two. -/
def H1 : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → i ≤ 2 → i < j → j ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

/-- The case of lower index three. -/
def H2 : Prop :=
  ∀ n j : ℕ, 4 ≤ j → j ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)

/-- The remaining range of lower index at least four. -/
def H3 : Prop :=
  ∀ n i j : ℕ, 4 ≤ i → i < j → j ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

theorem main : H1 → H2 → H3 → type_of% @Erdos699.erdos_699 := by
  intro h1 h2 h3 n i j hi hij hjn
  by_cases hi2 : i ≤ 2
  · exact h1 n i j hi hi2 hij hjn
  · have hcases : i = 3 ∨ 4 ≤ i := by omega
    rcases hcases with h3i | hi4
    · subst i
      exact h2 n j (by omega) hjn
    · exact h3 n i j hi4 hij hjn

end OMA.R_Erdos699_erdos_699_R2
