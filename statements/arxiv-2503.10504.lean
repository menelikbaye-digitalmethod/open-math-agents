import Mathlib

/-!
# Three mutually orthogonal Latin squares of order 10

Source: https://arxiv.org/abs/2503.10504
Credit: @petepp2

Does there exist a triple of mutually orthogonal Latin squares of order 10? Despite extensive work
(including Myrvold's results and SAT investigations), the existence of such a triple remains open.

A Latin square of order 10 is a `10 × 10` array over `Fin 10` whose rows and columns are
permutations. Two squares are orthogonal if superimposing them gives every ordered pair exactly
once. We state the positive answer.
-/

namespace OMA.S_arxiv_2503_10504

/-- `L` is a Latin square of order 10. -/
def IsLatin (L : Fin 10 → Fin 10 → Fin 10) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ ∀ j, Function.Bijective fun i => L i j

/-- `L` and `M` are orthogonal. -/
def Orth (L M : Fin 10 → Fin 10 → Fin 10) : Prop :=
  Function.Injective fun p : Fin 10 × Fin 10 => (L p.1 p.2, M p.1 p.2)

/-- arXiv 2503.10504: three mutually orthogonal Latin squares of order 10 exist. -/
theorem main : ∃ L : Fin 3 → (Fin 10 → Fin 10 → Fin 10),
    (∀ i, IsLatin (L i)) ∧ Pairwise fun i j => Orth (L i) (L j) := by
  sorry

end OMA.S_arxiv_2503_10504
