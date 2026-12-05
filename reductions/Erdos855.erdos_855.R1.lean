import FormalConjectures.ErdosProblems.«855»

-- Reduction Erdos855.erdos_855.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos855_erdos_855_R1

open Filter
open scoped Nat.Prime

def H1 : Prop :=
  (
  ∃ N : ℕ, ∀ x y : ℕ, N ≤ x → N ≤ y →
    ((Finset.Ioc x (x + y)).filter Nat.Prime).card ≤
    ((Finset.Icc 1 y).filter Nat.Prime).card
  ) →
  ∀ᶠ (xy : ℕ × ℕ) in atTop ×ˢ atTop, π (xy.1 + xy.2) ≤ π xy.1 + π xy.2

def H2 : Prop :=
  ∃ N : ℕ, ∀ x y : ℕ, N ≤ x → N ≤ y →
    ((Finset.Ioc x (x + y)).filter Nat.Prime).card ≤
    ((Finset.Icc 1 y).filter Nat.Prime).card

theorem main : H1 → H2 → type_of% @Erdos855.erdos_855 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos855_erdos_855_R1
