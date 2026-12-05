import OMAStatements.S_oeis_a010048

/-!
# A010048 split by degree parity

For odd degree greater than one, the Fibonomial coefficients are symmetric and
the polynomial vanishes at −1. The negative direction therefore reduces to
irreducibility at even degrees. Degree one is linear and degree two is the
third cyclotomic polynomial.
-/

namespace OMA.R_oeis_a010048_R1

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

/-- Irreducibility at even degrees at least four. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → Irreducible (fibPoly n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a010048.main := by
  intro odd_branch even_branch
  intro n hn
  constructor
  · intro hbad
    have h1 : n ≠ 1 := fun heq => hbad (heq ▸ irreducible_one)
    have h2 : n ≠ 2 := fun heq => hbad (heq ▸ irreducible_two)
    have hneven : ¬ Even n := by
      intro he
      obtain ⟨k, hk⟩ := he
      exact hbad (even_branch n ⟨k, hk⟩ (by omega))
    exact ⟨Nat.not_even_iff_odd.mp hneven, by omega⟩
  · rintro ⟨ho, hlt⟩
    exact odd_branch n ho hlt

end OMA.R_oeis_a010048_R1
