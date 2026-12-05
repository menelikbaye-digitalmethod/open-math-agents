import Mathlib

/-!
# A Schur substitution identity at infinity

See <https://mathoverflow.net/questions/414165>.
We state the first displayed identity coefficient by coefficient with variable 1/N.
The Schur specialization uses the hook-content formula, and the substitution
coefficients use the stable Schur alternant formula.
-/

namespace OMA.S_mo_414165

/-- A list presents a partition if its parts are positive and nonincreasing. -/
def IsPartition (shape : List ℕ) : Prop :=
  (∀ part ∈ shape, 0 < part) ∧ shape.Pairwise (· ≥ ·)

/-- Row length, with zero padding. -/
def row (shape : List ℕ) (i : ℕ) : ℕ := shape[i]?.getD 0

/-- A partition contains another if it contains it row by row. -/
def contains (large small : List ℕ) : Bool :=
  (List.range small.length).all fun i => decide (row small i ≤ row large i)

/-- Enumerate partitions, limiting the number of rows, total size, and next part. -/
def partitionsWithin : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | fuel + 1, budget, largest =>
    [] :: ((List.range (min budget largest)).flatMap fun offset =>
      let part := offset + 1
      (partitionsWithin fuel (budget - part) part).map (part :: ·))

/-- The boxes of a partition, in zero-based coordinates. -/
def boxes (shape : List ℕ) : List (ℕ × ℕ) :=
  (List.range shape.length).flatMap fun i => (List.range (row shape i)).map (i, ·)

/-- The contents of all boxes, including repeats and zeroes. -/
def contents (shape : List ℕ) : List ℤ :=
  (boxes shape).map fun (i, j) => (j : ℤ) - (i : ℤ)

/-- The product of all nonzero contents. -/
def contentProduct (shape : List ℕ) : ℤ :=
  ((contents shape).filter (· != 0)).prod

/-- The product of the hook lengths of the boxes. -/
def hookProduct (shape : List ℕ) : ℕ :=
  ((boxes shape).map fun (i, j) =>
    row shape i - j + ((shape.drop (i + 1)).filter fun part => decide (j < part)).length).prod

/-- Coefficient of X^degree in (1-X)^exponent for integral exponent. -/
def binomialSeries (exponent degree : ℤ) : ℤ :=
  if degree < 0 then 0
  else if exponent < 0 then
    ((exponent.natAbs + degree.toNat - 1).choose degree.toNat : ℤ)
  else (-1 : ℤ) ^ degree.toNat * (exponent.toNat.choose degree.toNat : ℤ)

/-- The determinant computed by expansion along its first row. -/
def determinant : ℕ → (ℕ → ℕ → ℤ) → ℤ
  | 0, _ => 1
  | n + 1, A =>
    ((List.range (n + 1)).map fun j =>
      (-1 : ℤ) ^ j * A 0 j *
        determinant n (fun i k => A (i + 1) (if k < j then k else k + 1))).sum

/-- Stable Schur coefficient after substituting x ↦ x/(1-x).
The coefficient is obtained by extracting one monomial from the alternant
after multiplying by the ordinary Vandermonde. Zero rows pad each shape
to the maximum of their lengths. -/
def schurCoefficient (lam mu : List ℕ) : ℤ :=
  determinant (max lam.length mu.length) fun i j =>
    binomialSeries ((j : ℤ) - (row lam j : ℤ))
      ((row mu i : ℤ) - (i : ℤ) - (row lam j : ℤ) + (j : ℤ))

/-- Coefficient of degree d in the product of the factors 1/(1+cX). -/
def inverseContentCoeff : List ℤ → ℕ → ℤ
  | [], d => if d = 0 then 1 else 0
  | c :: tail, d =>
    ((List.range (d + 1)).map fun j => (-c) ^ j * inverseContentCoeff tail (d - j)).sum

/-- Coefficient of N^(-d) in the reciprocal of the Schur specialization at 1^N.
For the conjugate shape the hook product is unchanged and every content is negated. -/
def inverseSchurCoeff (shape : List ℕ) (conjugate : Bool) (d : ℕ) : ℤ :=
  if shape.sum ≤ d then
    let cs := if conjugate then (contents shape).map Neg.neg else contents shape
    (hookProduct shape : ℤ) * inverseContentCoeff cs (d - shape.sum)
  else 0

/-- The left side of the displayed MathOverflow identity at degree d. -/
def leftCoeff (lam : List ℕ) (d : ℕ) : ℤ :=
  (((partitionsWithin d d d).filter fun mu => contains mu lam).map fun mu =>
    schurCoefficient lam mu * contentProduct mu ^ 2 * inverseSchurCoeff mu false d).sum

/-- The right side of the displayed MathOverflow identity at degree d. -/
def rightCoeff (lam : List ℕ) (d : ℕ) : ℤ :=
  contentProduct lam ^ 2 * inverseSchurCoeff lam true d

/-- The unweighted inverse-Schur identity in the original question. -/
theorem main :
    ∀ (lam : List ℕ), IsPartition lam → ∀ d : ℕ, leftCoeff lam d = rightCoeff lam d := by
  sorry

end OMA.S_mo_414165
