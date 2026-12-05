import OMAReductions.R_oeis_a391205_R1_H1_R1

/-! If an odd base ends in a block of nines, two places of the next two
binomial blocks give a residue restriction and a linear bound on the gap. -/
namespace OMA.R_oeis_a391205_R1_H1_R1_H2_R1

/-- Obstructions above a terminal block of nines. -/
def H1 : Prop := ∀ t j : ℕ, 2 ≤ j → t % 10 ≠ 0 →
    (∀ k : ℕ, k ≤ 14 → 7 ∉ Nat.digits 10 ((10 ^ j * t - 1) ^ k)) →
    t % 100 ∈ ({1, 17, 47, 49, 51, 85, 99} : Finset ℕ) ∧ 10 ^ j < 12 * t

/-- The surviving odd bases satisfy the constraints at both signed unit suffixes. -/
def H2 : Prop := ∀ m : ℕ, 3 ≤ m → m % 10 ≠ 0 → m % 2 = 1 →
    (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m ^ k / 10 ^ i % 10 ≠ 7) →
    (∀ t j : ℕ, 2 ≤ j → t % 10 ≠ 0 → m = 1 + 10 ^ j * t →
      t % 100 ∈ ({2, 4, 28, 32, 65, 66} : Finset ℕ) ∧ 10 ^ j ≤ 78 * t ^ 2) →
    (∀ t j : ℕ, 2 ≤ j → t % 10 ≠ 0 → m = 10 ^ j * t - 1 →
      t % 100 ∈ ({1, 17, 47, 49, 51, 85, 99} : Finset ℕ) ∧ 10 ^ j < 12 * t) →
    ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a391205_R1_H1_R1.H2 := by
  intro negative residual m hm ht ho low positive
  by_contra miss
  apply miss
  apply residual m hm ht ho low positive
  rintro t j hj hunit rfl
  exact negative t j hj hunit fun k hk found => miss ⟨k,hk,found⟩

end OMA.R_oeis_a391205_R1_H1_R1_H2_R1
