import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Ring.Int.Defs

namespace OMA.S_arxiv_2511_17811

/-- The invariant Morse differential weights each signed trajectory count
from p to q by the ratio of the two stabilizer orders. -/
def invariantDifferential {P : Type*} (stabilizerOrder : P → ℤ)
    (coinvariant : Matrix P P ℤ) : Matrix P P ℤ :=
  fun q p => (stabilizerOrder q / stabilizerOrder p) * coinvariant q p

/-- Bao and Liu, Lemma 4.5. The index-one trajectory counts are the entries
of the coinvariant differential. Lemma 3.4 supplies divisibility wherever
there is a trajectory, and Lemma 4.2 supplies the square-zero relation. -/
theorem main : ∀ {P : Type*} [Fintype P] [DecidableEq P]
    (stabilizerOrder : P → ℤ) (positive : ∀ p, 0 < stabilizerOrder p)
    (coinvariant : Matrix P P ℤ)
    (divides : ∀ q p, coinvariant q p ≠ 0 → stabilizerOrder p ∣ stabilizerOrder q)
    (squareZero : coinvariant * coinvariant = 0),
    invariantDifferential stabilizerOrder coinvariant *
      invariantDifferential stabilizerOrder coinvariant = 0 := by
  sorry

end OMA.S_arxiv_2511_17811
