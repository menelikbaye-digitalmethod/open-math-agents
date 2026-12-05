import Mathlib.Computability.Partrec
import Mathlib.Data.Matrix.Mul

/-!
# Efficient Algorithm for Matrix Version of Waring's Problem

Source: https://mathoverflow.net/questions/83766

For each matrix size `n` and prescribed exponent `1 ≤ k ≤ n`, the question asks for a
total algorithm that outputs seven `n × n` matrices over the input commutative ring
with identity, whose `k`-th powers sum to the input matrix.

We encode the algorithm by a computable generator for integer polynomial formulas
for the output entries. A uniform algorithm for the question can be run on the
generic `n × n` matrix over the integer polynomial ring in `n²` variables to
generate these formulas. Conversely, evaluating the generated formulas at the
entries of the input matrix gives the seven matrices over any commutative ring.
The correctness condition covers every input matrix, as in the question.
-/

namespace OMA.S_mo_83766

/-- An integer polynomial encoded as a list of monomials with integer coefficients.
Each factor is identified by its row and column in the input matrix. -/
abbrev EntryFormula := List (ℤ × List (ℕ × ℕ))

/-- Evaluate an entry formula on a matrix, extending its entries by zero outside its index range. -/
def evalEntry {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (formula : EntryFormula) : R :=
  let entry (ij : ℕ × ℕ) : R :=
    if hi : ij.1 < n then
      if hj : ij.2 < n then A ⟨ij.1, hi⟩ ⟨ij.2, hj⟩ else 0
    else 0
  (formula.map fun (c, factors) => (c : R) * (factors.map entry).prod).sum

/-- The generator takes the size, exponent, output matrix index, row and column. -/
theorem main :
    ∃ generate : ℕ × ℕ × ℕ × ℕ × ℕ → EntryFormula, Computable generate ∧
      ∀ (n k : ℕ), 1 ≤ k → k ≤ n → ∀ (R : Type*) [CommRing R]
        (A : Matrix (Fin n) (Fin n) R),
        A = ∑ b : Fin 7, (Matrix.of fun i j : Fin n =>
          evalEntry A (generate (n, k, b.val, i.val, j.val))) ^ k := by
  sorry

end OMA.S_mo_83766
