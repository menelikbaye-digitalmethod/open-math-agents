import OMAStatements.S_arxiv_2005_07020

/-!
For each of the six abacus types, `2 * squares = 7 * twiceSize + 28` is a polynomial identity in
`a, b, r`; the equivalence follows by linear arithmetic.
-/

namespace Arxiv200507020

open OMA.S_arxiv_2005_07020

theorem key (a b r : ℤ) (k : Fin 6) :
    2 * squares a b r k = 7 * twiceSize (runners a b r k) + 28 := by
  fin_cases k <;> simp [squares, twiceSize, runners, Fin.sum_univ_succ] <;> ring

end Arxiv200507020

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07020.main := by
  intro n a b r k _
  have h := Arxiv200507020.key (a : ℤ) (b : ℤ) (r : ℤ) k
  constructor
  · intro h1
    linarith
  · intro h1
    linarith
