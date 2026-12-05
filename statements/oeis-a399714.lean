import Mathlib

/-!
# OEIS A399714: the dimension of Ihara–Kaneko–Zagier derivation relations

[Source](https://oeis.org/A399714)
[Conjecture of Tamás Szűcs](https://doi.org/10.5281/zenodo.22542076)

In the rational noncommutative word algebra on `x` and `y`, the derivation
of degree `r` sends `x` to `x (x+y)^(r-1) y` and sends `y` to its
negative. At weight `n`, span the derivatives of admissible shorter words
whose lengths become `n`. The conjecture evaluates the dimension of that span.
-/

namespace OMA.S_oeis_a399714

abbrev Words := MonoidAlgebra ℚ (FreeMonoid Bool)

/-- False and true represent the letters x and y, respectively. -/
noncomputable def word (w : List Bool) : Words :=
  MonoidAlgebra.of ℚ (FreeMonoid Bool) (FreeMonoid.ofList w)

noncomputable def imageOfX (r : ℕ) : Words :=
  word [false] * (word [false] + word [true]) ^ (r - 1) * word [true]

/-- Apply the Leibniz rule by replacing each letter in turn. -/
noncomputable def derivation (r : ℕ) (w : List Bool) : Words :=
  ∑ i ∈ Finset.range w.length,
    word (w.take i) * (if w[i]! then -imageOfX r else imageOfX r) *
      word (w.drop (i + 1))

/-- Admissible words begin with x and end with y. -/
noncomputable def relations (n : ℕ) : Submodule ℚ Words :=
  Submodule.span ℚ {v | ∃ (r : ℕ) (mid : List Bool),
    0 < r ∧ r + mid.length + 2 = n ∧
      v = derivation r ([false] ++ mid ++ [true])}

/-- The kth coefficient of the Euler product, using its finite truncation. -/
def eulerCoeff (k : ℕ) : ℤ :=
  ∑ s ∈ (Finset.Icc 1 k).powerset.filter (fun s => s.sum id = k), (-1 : ℤ) ^ s.card

theorem main : ∀ n : ℕ, 3 ≤ n →
    (Module.finrank ℚ (relations n) : ℤ) =
      -1 - eulerCoeff (n - 1) -
        ∑ k ∈ Finset.Icc 1 (n - 2), eulerCoeff k * (2 : ℤ) ^ (n - 2 - k) := by
  sorry

end OMA.S_oeis_a399714
