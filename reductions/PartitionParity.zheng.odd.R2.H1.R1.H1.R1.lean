import OMAReductions.R_PartitionParity_zheng_odd_R2_H1_R1

/-!
# Reduction PartitionParity.zheng.odd.R2.H1.R1.H1.R1: D = 23 vs D ≥ 47

The parent asks that for every squarefree `D > 1` with `D % 24 = 23`,
some Fourier index has odd twisted Borcherds coefficient. That family
splits into the seed discriminant `D = 23` (H1) and the remaining
squarefree discriminants `D ≥ 47` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_PartitionParity_zheng_odd_R2_H1_R1_H1_R1

/-- There is a positive Fourier index `n` with `C_23(n)` odd. -/
def H1 : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧
    Odd (∑ m ∈ n.divisors,
      if m.Coprime 6 then
        (m : ℤ) * jacobiSym ((n / m : ℕ) : ℤ) 23 *
          (Nat.partitionNumber ((23 * m ^ 2 + 1) / 24) : ℤ)
      else 0)

/-- For every squarefree `D ≥ 47` with `D % 24 = 23`, some `C_D(n)` is odd. -/
def H2 : Prop :=
  ∀ (D : ℕ), 47 ≤ D → Squarefree D → D % 24 = 23 →
    ∃ n : ℕ, 1 ≤ n ∧
      Odd (∑ m ∈ n.divisors,
        if m.Coprime 6 then
          (m : ℤ) * jacobiSym ((n / m : ℕ) : ℤ) D *
            (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : ℤ)
        else 0)

theorem main : H1 → H2 → OMA.R_PartitionParity_zheng_odd_R2_H1_R1.H1 := by
  intro h23 hrest D hD1 hsq hmod
  have h23le : 23 ≤ D := by omega
  rcases eq_or_lt_of_le h23le with rfl | hlt
  · exact h23
  · have : 47 ≤ D := by
      have : D % 24 = 23 := hmod
      omega
    exact hrest D this hsq hmod

end OMA.R_PartitionParity_zheng_odd_R2_H1_R1_H1_R1
