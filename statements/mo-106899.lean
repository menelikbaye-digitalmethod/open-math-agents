import Mathlib.Data.Matrix.Mul

/-!
# Computational complexity of multiplication in a nilpotent group?

Source: https://mathoverflow.net/questions/106899
Credit: @yhay81

The question asks for the computational complexity of multiplication in a Carnot group. In the
comments Henry Cohn says that `n × n` matrix multiplication reduces to multiplication of
`3n × 3n` upper triangular matrices, and the asker doubts this. Cohn then makes it precise:
let `A'` be the `3n × 3n` identity matrix except that its middle top `n × n` block is `A`, and
`B'` the identity matrix except that its middle right block is `B`. These matrices are upper
triangular (with ones on the diagonal), and `A'B'` has `AB` as its upper right block.

That claim is stated here for matrices over any commutative ring `R`. The `3n × 3n` matrices
are indexed by `Fin 3 × Fin n` (block row, row inside the block), ordered lexicographically,
so upper triangular means that the entry at `((i, a), (j, b))` vanishes when `j < i`, or when
`i = j` and `b < a`. The product `A'B'` is computed completely: it is the identity matrix with
`A` in the middle top block, `B` in the middle right block and `AB` in the upper right block.

Not stated here: the question itself (the complexity of multiplication in Carnot groups) and
the exponent `2.373` mentioned in the comment.
-/

namespace OMA.S_mo_106899

variable {R : Type} [CommRing R] {n : ℕ}

/-- The identity matrix with `A` in the block at block row `0`, block column `1`. -/
def liftA (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) R :=
  fun p q => if p.1 = q.1 then (if p.2 = q.2 then 1 else 0)
    else if p.1 = 0 ∧ q.1 = 1 then A p.2 q.2 else 0

/-- The identity matrix with `B` in the block at block row `1`, block column `2`. -/
def liftB (B : Matrix (Fin n) (Fin n) R) : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) R :=
  fun p q => if p.1 = q.1 then (if p.2 = q.2 then 1 else 0)
    else if p.1 = 1 ∧ q.1 = 2 then B p.2 q.2 else 0

/-- `M` is upper triangular with ones on the diagonal, for the lexicographic order on
`Fin 3 × Fin n`. -/
def UnitUpper (M : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) R) : Prop :=
  (∀ p q : Fin 3 × Fin n, (q.1 < p.1 ∨ (p.1 = q.1 ∧ q.2 < p.2)) → M p q = 0) ∧
    ∀ p : Fin 3 × Fin n, M p p = 1

/-- `A'` and `B'` are unitriangular, and `A'B'` is the identity matrix with `A`, `B` and `AB`
in the middle top, middle right and upper right blocks. -/
theorem main :
    ∀ (R : Type) [CommRing R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R),
      UnitUpper (liftA A) ∧ UnitUpper (liftB B) ∧
        liftA A * liftB B = fun p q =>
          if p.1 = q.1 then (if p.2 = q.2 then 1 else 0)
          else if p.1 = 0 ∧ q.1 = 1 then A p.2 q.2
          else if p.1 = 1 ∧ q.1 = 2 then B p.2 q.2
          else if p.1 = 0 ∧ q.1 = 2 then (A * B) p.2 q.2 else 0 := by
  sorry

end OMA.S_mo_106899
