import OMAReductions.R_PartitionParity_zheng_odd_R2_H1_R1

/-!
# Reduction PartitionParity.zheng.odd.R2.H1.R1.H2.R1: D = 23 vs D ≥ 47

The parent is the finite-to-infinite parity test for the twisted Borcherds
coefficients, for every squarefree `D > 1` with `D % 24 = 23`. That family
splits into the seed discriminant `D = 23` (H1) and the remaining
squarefree discriminants `D ≥ 47` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_PartitionParity_zheng_odd_R2_H1_R1_H2_R1

open Polynomial NumberField

/-- The finite parity test at the seed discriminant `D = 23`. -/
def H1 : Prop :=
  ∀ (_ : Fact (Irreducible ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.C (23 : ℚ)))),
    let B := 12 * NumberField.classNumber
      (AdjoinRoot ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.C (23 : ℚ))) + 2
    let C (n : ℕ) : ℤ := ∑ m ∈ n.divisors,
      if m.Coprime 6 then
        (m : ℤ) * jacobiSym ((n / m : ℕ) : ℤ) 23 *
          (Nat.partitionNumber ((23 * m ^ 2 + 1) / 24) : ℤ)
      else 0
    (∀ n : ℕ, 1 ≤ n → n ≤ B → Even (C n)) →
    ∀ n : ℕ, 1 ≤ n → Even (C n)

/-- The finite parity test for every squarefree `D ≥ 47` with `D % 24 = 23`. -/
def H2 : Prop :=
  ∀ (D : ℕ), 47 ≤ D → Squarefree D → D % 24 = 23 →
    ∀ (_ : Fact (Irreducible ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.C (D : ℚ)))),
      let B := 12 * NumberField.classNumber
        (AdjoinRoot ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.C (D : ℚ))) + 2
      let C (n : ℕ) : ℤ := ∑ m ∈ n.divisors,
        if m.Coprime 6 then
          (m : ℤ) * jacobiSym ((n / m : ℕ) : ℤ) D *
            (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : ℤ)
        else 0
      (∀ n : ℕ, 1 ≤ n → n ≤ B → Even (C n)) →
      ∀ n : ℕ, 1 ≤ n → Even (C n)

theorem main : H1 → H2 → OMA.R_PartitionParity_zheng_odd_R2_H1_R1.H2 := by
  intro h23 hrest D hD1 hsq hmod
  have h23le : 23 ≤ D := by omega
  rcases eq_or_lt_of_le h23le with rfl | hlt
  · exact h23
  · have : 47 ≤ D := by
      have : D % 24 = 23 := hmod
      omega
    exact hrest D this hsq hmod

end OMA.R_PartitionParity_zheng_odd_R2_H1_R1_H2_R1
