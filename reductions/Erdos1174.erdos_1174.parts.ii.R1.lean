import FormalConjectures.ErdosProblems.«1174»

-- Reduction Erdos1174.erdos_1174.parts.ii.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos1174_erdos_1174_parts_ii_R1

open Cardinal
open scoped Cardinal

def H1 : Prop :=
  (
  ∃ (V : Type) (E : V → V → Prop),
    (∀ x, ¬ E x x) ∧
    (∀ x y, E x y → E y x) ∧
    (∀ S : Set V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → E x y) → S.Countable) ∧
    ∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
      ∃ f : ℕ → V, Function.Injective f ∧
        (∀ i j, i ≠ j → E (f i) (f j)) ∧
        ∃ k : ℕ, ∀ i j, i ≠ j → c (f i) (f j) = k
  ) →
  ∃ (V : Type) (G : SimpleGraph V),
    (∀ S : Set V, G.IsClique S → #S ≤ ℵ₀) ∧
    ∀ c : Sym2 V → ℕ, ∃ S : Set V, G.IsClique S ∧ S.Infinite ∧
      ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = k

def H2 : Prop :=
  ∃ (V : Type) (E : V → V → Prop),
    (∀ x, ¬ E x x) ∧
    (∀ x y, E x y → E y x) ∧
    (∀ S : Set V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → E x y) → S.Countable) ∧
    ∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
      ∃ f : ℕ → V, Function.Injective f ∧
        (∀ i j, i ≠ j → E (f i) (f j)) ∧
        ∃ k : ℕ, ∀ i j, i ≠ j → c (f i) (f j) = k

theorem main : H1 → H2 → type_of% @Erdos1174.erdos_1174.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1174_erdos_1174_parts_ii_R1
