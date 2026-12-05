import Mathlib

/-!
# A113543: Numbers both squarefree and triangle-free.

Source: https://oeis.org/A113543
Credit: @Barry-Wuu

The source comment states a cardinality (inclusion-exclusion) identity:

  "The cardinality (count, enumeration) of these through n equals
   n - card{squarefree numbers <= n} - card{trianglefree numbers <= n}
   + card{numbers <= n which are both square and triangular}"

where "these" are the numbers in A113543 (both squarefree and triangle-free),
squarefree numbers are A005117, triangle-free numbers are A112886, and
square-triangular numbers are A001110.

The source also conjectures that there is no polynomial-time algorithm for
recognizing numbers which are both squarefree and triangle-free. That is a
complexity-theoretic statement, not a number-theoretic proposition; following
the convention used for other OEIS-derived statements on this platform, we
record the mathematical (cardinality) assertion, which is a self-contained
finite set identity.

State the problem EXACTLY as the source states it: same quantifiers, same
ranges, no simplification. Do not prove it here: the theorem body stays
`sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a113543

noncomputable section

-- A triangular number: n = a(a+1)/2 for some natural a.
def IsTriangular (n : ℕ) : Prop := ∃ a : ℕ, n = a * (a + 1) / 2

instance : DecidablePred IsTriangular := fun n => Classical.propDecidable (IsTriangular n)

-- A number is triangle-free if it has no triangular divisor greater than 1
-- (A112886: positive integers with no triangular divisors > 1).
def TriangleFree (n : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ n → 1 < d → ¬ IsTriangular d

instance : DecidablePred TriangleFree := fun n => Classical.propDecidable (TriangleFree n)

-- A perfect square: n = b^2 for some natural b.
def IsSquare (n : ℕ) : Prop := ∃ b : ℕ, n = b ^ 2

instance : DecidablePred IsSquare := fun n => Classical.propDecidable (IsSquare n)

-- A square-triangular number is both a square and a triangular number (A001110).
def SquareTriangular (n : ℕ) : Prop := IsSquare n ∧ IsTriangular n

instance : DecidablePred SquareTriangular := fun n => Classical.propDecidable (SquareTriangular n)

-- A113543: numbers that are both squarefree and triangle-free.
def IsA113543 (n : ℕ) : Prop := Squarefree n ∧ TriangleFree n

instance : DecidablePred IsA113543 := fun n => Classical.propDecidable (IsA113543 n)

-- Count of elements of a predicate among the positive naturals 1..n.
def countUpTo (p : ℕ → Prop) [DecidablePred p] (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).filter p |>.card

theorem main : ∀ n : ℕ,
    countUpTo IsA113543 n =
      n - countUpTo (fun m : ℕ => Squarefree m) n
        - countUpTo (fun m : ℕ => TriangleFree m) n
        + countUpTo SquareTriangular n := by
  sorry

end

end OMA.S_oeis_a113543
