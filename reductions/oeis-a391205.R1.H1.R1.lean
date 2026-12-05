import OMAReductions.R_oeis_a391205_R1

/-! A391205, odd bases. For a base ending in at least two zeros followed
by the addition of one, write the base as 1 + t * 10^j with 10 ∤ t.
The first three nonconstant binomial coefficients of its powers constrain
both the last two digits of t and the width of the gap. -/
namespace OMA.R_oeis_a391205_R1_H1_R1

/-- Obstruction from the first three blocks of the binomial expansion. -/
def H1 : Prop := ∀ t j : ℕ, 2 ≤ j → t % 10 ≠ 0 →
    (∀ k : ℕ, k ≤ 14 → 7 ∉ Nat.digits 10 ((1 + 10 ^ j * t) ^ k)) →
    (t % 100 ∈ ({2, 4, 28, 32, 65, 66} : Finset ℕ)) ∧
      10 ^ j ≤ 78 * t ^ 2

/-- The surviving odd bases, with the residue and gap restrictions at every
admissible cut. -/
def H2 : Prop := ∀ m : ℕ, 3 ≤ m → m % 10 ≠ 0 → m % 2 = 1 →
    (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m ^ k / 10 ^ i % 10 ≠ 7) →
    (∀ t j : ℕ, 2 ≤ j → t % 10 ≠ 0 → m = 1 + 10 ^ j * t →
      (t % 100 ∈ ({2, 4, 28, 32, 65, 66} : Finset ℕ)) ∧
        10 ^ j ≤ 78 * t ^ 2) →
    ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a391205_R1.H1 := by
  intro obstruction residual m hm hten hodd hlow
  by_contra miss
  apply miss
  apply residual m hm hten hodd hlow
  rintro t j hj ht rfl
  exact obstruction t j hj ht (fun k hk h => miss ⟨k, hk, h⟩)

end OMA.R_oeis_a391205_R1_H1_R1
