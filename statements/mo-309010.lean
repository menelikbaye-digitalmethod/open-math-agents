import Mathlib

/-!
# Three MOLS of order 10 containing a self-orthogonal Latin square and its transpose

Source: https://mathoverflow.net/questions/309010
Credit: @petepp2

Whether there are three mutually orthogonal Latin squares of order `10` (a `3`-MOLS(10)) is a
famous open problem; McKay, Meynert and Myrvold (2006) eliminated the case where one of the squares
has a non-trivial autoparatopism group. The question asks whether the case of a `3`-MOLS(10)
consisting of a self-orthogonal Latin square `L` (orthogonal to its transpose), its transpose `Lᵀ`,
and a third square `M` has been eliminated.

We state that this case does not occur. A Latin square of order `n` is a map
`L : Fin n → Fin n → Fin n` injective in each row and each column; `A` and `B` are orthogonal if
`(i, j) ↦ (A i j, B i j)` is injective.
-/

namespace OMA.S_mo_309010

/-- `L` is a Latin square of order `n`. -/
def IsLatin {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Injective (L i)) ∧ ∀ j, Function.Injective fun i => L i j

/-- The squares `A` and `B` are orthogonal. -/
def Orth {n : ℕ} (A B : Fin n → Fin n → Fin n) : Prop :=
  Function.Injective fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)

/-- MathOverflow 309010: there is no `3`-MOLS(10) of the form `{L, Lᵀ, M}` with `L` a
self-orthogonal Latin square. -/
theorem main : ¬ ∃ L M : Fin 10 → Fin 10 → Fin 10, IsLatin L ∧ IsLatin M ∧
    Orth L (fun i j => L j i) ∧ Orth L M ∧ Orth (fun i j => L j i) M := by
  sorry

end OMA.S_mo_309010
