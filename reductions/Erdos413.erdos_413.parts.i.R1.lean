import FormalConjectures.ErdosProblems.«413»

-- Reduction Erdos413.erdos_413.parts.i.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos413_erdos_413_parts_i_R1

open ArithmeticFunction
open scoped omega

def H1 : Prop :=
  (
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ d : ℕ, 1 ≤ d → d ≤ Nat.log 2 n → (n - d).primeFactors.card ≤ d
  ) →
  { n | Erdos413.IsBarrier (fun m => ω m) n }.Infinite

def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ d : ℕ, 1 ≤ d → d ≤ Nat.log 2 n → (n - d).primeFactors.card ≤ d

theorem main : H1 → H2 → type_of% @Erdos413.erdos_413.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos413_erdos_413_parts_i_R1
