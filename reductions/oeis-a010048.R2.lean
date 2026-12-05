import OMAStatements.S_oeis_a010048

/-!
# A010048 R2: even degrees split into a finite range and a residual

The odd-degree branch is isolated in `H1`.  For even degrees the irreducibility claim is
split at degree 20: `H2` covers the nine concrete remaining small cases `4, 6, ..., 20`
and `H3` is the uniform residual for all even degrees above 20.
-/

namespace OMA.R_oeis_a010048_R2

open OMA.S_oeis_a010048 Polynomial Finset

private theorem irreducible_one : Irreducible (fibPoly 1) := by
  have heq : fibPoly 1 = (X : ℚ[X]) - C (-1) := by
    norm_num [fibPoly, fibonomial, Finset.sum_range_succ, Finset.prod_range_succ]
    ring
  rw [heq]
  exact irreducible_X_sub_C _

private theorem irreducible_two : Irreducible (fibPoly 2) := by
  have heq : fibPoly 2 = cyclotomic 3 ℚ := by
    rw [cyclotomic_three]
    norm_num [fibPoly, fibonomial, Finset.sum_range_succ, Finset.prod_range_succ]
    ring
  rw [heq]
  exact cyclotomic.irreducible_rat (by decide)

/-- Reducibility at odd degrees greater than one. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ¬ Irreducible (fibPoly n)

/-- Irreducibility at the finite set of even degrees from 4 through 20. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → n ≤ 20 → Irreducible (fibPoly n)

/-- Irreducibility at even degrees above 20. -/
def H3 : Prop :=
  ∀ n : ℕ, Even n → 20 < n → Irreducible (fibPoly n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a010048.main := by
  intro odd_branch small_branch big_branch
  intro n hn
  constructor
  · intro hbad
    have h1 : n ≠ 1 := fun heq => hbad (heq ▸ irreducible_one)
    have h2 : n ≠ 2 := fun heq => hbad (heq ▸ irreducible_two)
    have hneven : ¬ Even n := by
      intro he
      obtain ⟨k, hk⟩ := he
      by_cases hle : k + k ≤ 20
      · exact hbad (small_branch n ⟨k, hk⟩ (by omega) (by omega))
      · exact hbad (big_branch n ⟨k, hk⟩ (by omega))
    exact ⟨Nat.not_even_iff_odd.mp hneven, by omega⟩
  · rintro ⟨ho, hlt⟩
    exact odd_branch n ho hlt

end OMA.R_oeis_a010048_R2
