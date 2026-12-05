import FormalConjectures.ErdosProblems.«829»

-- Reduction Erdos829.erdos_829.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos829_erdos_829_R1

open AdditiveCombinatorics Asymptotics Filter
open scoped Classical

def H1 : Prop :=
  (
  ∃ C K N : ℕ, ∀ n : ℕ, N ≤ n →
    ((Finset.range (n + 1)).filter fun a => ∃ b : ℕ, a ^ 3 + b ^ 3 = n).card ≤
      K * (Nat.log 2 n) ^ C
  ) →
  ∃ C : ℕ, (fun n : ℕ => (sumRep Erdos829.cubes n : ℝ)) =O[atTop]
    (fun n : ℕ => (Real.log n) ^ C)

def H2 : Prop :=
  ∃ C K N : ℕ, ∀ n : ℕ, N ≤ n →
    ((Finset.range (n + 1)).filter fun a => ∃ b : ℕ, a ^ 3 + b ^ 3 = n).card ≤
      K * (Nat.log 2 n) ^ C

theorem main : H1 → H2 → type_of% @Erdos829.erdos_829 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos829_erdos_829_R1
