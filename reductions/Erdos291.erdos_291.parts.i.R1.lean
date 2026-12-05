import FormalConjectures.ErdosProblems.«291»

-- Reduction Erdos291.erdos_291.parts.i.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos291_erdos_291_parts_i_R1

def H1 : Prop :=
  (
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
    ∀ p : ℕ, p.Prime → p ≤ n →
      let d := n / p ^ Nat.log p n
      ¬ (p ∣ ∑ j ∈ Finset.Icc 1 d, d.factorial / j)
  ) →
  { n : ℕ | Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1 }.Infinite

def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
    ∀ p : ℕ, p.Prime → p ≤ n →
      let d := n / p ^ Nat.log p n
      ¬ (p ∣ ∑ j ∈ Finset.Icc 1 d, d.factorial / j)

theorem main : H1 → H2 → type_of% @Erdos291.erdos_291.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos291_erdos_291_parts_i_R1
