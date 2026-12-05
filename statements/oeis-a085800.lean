import Mathlib

/-!
# A085800 — Rows with the most zeros in a symmetric-group character table

Vladeta Jovovic's conjecture is in https://oeis.org/A085800. We compute the entry at
row `shape` and column `cycleType` using the Frobenius character formula. See
Theorem 5.15.1 in https://math.mit.edu/~etingof/reprbook.pdf.
-/

open scoped BigOperators

namespace OMA.S_oeis_a085800

/-- A zero-indexed row length, padded by zero after the last part. -/
def rowLength {n : ℕ} (shape : Nat.Partition n) (i : ℕ) : ℕ :=
  ((shape.parts.sort (· ≥ ·))[i]?).getD 0

/-- The irreducible character labelled by `shape` evaluated on the given cycle type. -/
noncomputable def characterValue {n : ℕ} (shape cycleType : Nat.Partition n) : ℤ :=
  let exponent : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => rowLength shape i.val + (n - 1 - i.val))
  let vandermonde : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (MvPolynomial.X ij.1 - MvPolynomial.X ij.2)
  let powerSums : MvPolynomial (Fin n) ℤ :=
    (cycleType.parts.map (fun r => ∑ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) ^ r)).prod
  MvPolynomial.coeff exponent (vandermonde * powerSums)

/-- The number of conjugacy classes on which the character vanishes. -/
noncomputable def zeroCount {n : ℕ} (shape : Nat.Partition n) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter
    (fun cycleType => characterValue shape cycleType = 0)).card

/-- The row lengths of the staircase partition with its first row extended by two boxes. -/
def extendedStaircase (k i : ℕ) : ℕ :=
  if i = 0 then k + 2 else k - i

/-- The extended staircase and its conjugate are exactly the two rows with the most zeros. -/
theorem main :
    ∀ k : ℕ, 6 ≤ k →
      let n := k * (k + 1) / 2 + 2
      ∀ shape : Nat.Partition n,
        (∀ other : Nat.Partition n, zeroCount other ≤ zeroCount shape) ↔
          (∀ i : Fin n, rowLength shape i.val = extendedStaircase k i.val) ∨
          (∀ i : Fin n, rowLength shape i.val =
            ((Finset.range k).filter (fun j => i.val < extendedStaircase k j)).card) := by
  sorry

end OMA.S_oeis_a085800
