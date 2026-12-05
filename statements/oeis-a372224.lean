import Mathlib

/-!
# A372224: The size of the smallest critical set of hints needed to uniquely solve a generalized n X n Sudoku board.

Source: https://oeis.org/A372224
Credit: @MBMMurad

Conjecture (stated in A372224): "When n is prime, a(n) is the size of smallest critical set of an
n X n Latin square, which is conjectured to equal A002620(n)", where A002620(n) = floor(n^2/4).

Formalization notes:
* The entry's generalized n X n Sudoku has rows, columns and n subgrids of size
  A033676(n) X A033677(n) (the two middle divisors of n). For prime n these are 1 X n, i.e. the
  rows again, so a solution is exactly a Latin square of order n, as the entry says.
* A Latin square of order `n` is `L : Fin n → Fin n → Fin n` with every row and every column
  injective. A hint is a triple (row, column, symbol); `L` solves a set of hints when it agrees
  with each of them.
* A critical set is a set of hints with exactly one solution such that removing any hint destroys
  uniqueness. A smallest set of hints with exactly one solution is critical (any proper subset
  is smaller), and every critical set has exactly one solution, so the smallest critical set has
  the size `scs n` of a smallest uniquely solvable set of hints. The full grid of any Latin square
  of order `n` is uniquely solvable, so the infimum is attained.
* `p ^ 2 / 4` is natural-number division, i.e. floor(p^2/4) = A002620(p). The data of A372224
  give a(2) = 1, a(3) = 2, a(5) = 6, a(7) = 12, matching floor(p^2/4).
-/

namespace OMA.S_oeis_a372224

/-- A Latin square of order `n`: each symbol occurs at most (hence exactly) once in every row and
every column. -/
def IsLatin {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Injective (L i)) ∧ ∀ j, Function.Injective fun i => L i j

/-- `L` agrees with every hint `(row, column, symbol)` in `H`. -/
def Solves {n : ℕ} (L : Fin n → Fin n → Fin n) (H : Finset (Fin n × Fin n × Fin n)) : Prop :=
  ∀ h ∈ H, L h.1 h.2.1 = h.2.2

/-- The hints `H` have exactly one solution. -/
def UniquelySolvable {n : ℕ} (H : Finset (Fin n × Fin n × Fin n)) : Prop :=
  ∃! L : Fin n → Fin n → Fin n, IsLatin L ∧ Solves L H

/-- The size of a smallest set of hints with exactly one solution (= the size of a smallest
critical set) for Latin squares of order `n`. -/
noncomputable def scs (n : ℕ) : ℕ :=
  sInf {k | ∃ H : Finset (Fin n × Fin n × Fin n), H.card = k ∧ UniquelySolvable H}

/-- For every prime `p`, the smallest critical set of a Latin square of order `p` has
`floor(p^2/4)` cells. -/
theorem main : ∀ p : ℕ, p.Prime → scs p = p ^ 2 / 4 := by
  sorry

end OMA.S_oeis_a372224
