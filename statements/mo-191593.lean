import Mathlib

/-!
# Two mutually orthogonal Latin squares of order 10

Source: https://mathoverflow.net/questions/191593
Credit: @zarnab222-dev

The question measures how closely a projective plane of order n can be approached, using the
largest number a(n) of mutually orthogonal Latin squares of order n, and asserts that
2 <= a(10) <= 6. This file states the lower bound half of that assertion: there are two
orthogonal Latin squares of order 10, that is, a(10) >= 2. A Latin square of order n is a map
L : Fin n -> Fin n -> Fin n that is injective in each row and in each column; two such squares
are orthogonal when the pair map (i, j) to (L i j, M i j) is injective.
-/

namespace OMA.S_mo_191593

/-- `L` is a Latin square: every row and every column is injective. -/
def IsLatin {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Injective (L i)) ∧ (∀ j, Function.Injective fun i => L i j)

/-- `L` and `M` are orthogonal: superimposing them gives every ordered pair once. -/
def Orthogonal {n : ℕ} (L M : Fin n → Fin n → Fin n) : Prop :=
  Function.Injective fun p : Fin n × Fin n => (L p.1 p.2, M p.1 p.2)

theorem main : ∃ L M : Fin 10 → Fin 10 → Fin 10, IsLatin L ∧ IsLatin M ∧ Orthogonal L M := by
  sorry

end OMA.S_mo_191593
