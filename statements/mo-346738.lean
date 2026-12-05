import Mathlib

/-!
MathOverflow 346738, Embedding a binary subspace to ℓ₂ in a much lower dimension.
Source: https://mathoverflow.net/questions/346738

The question asks whether binary linear codes of dimension n always admit a
distance-preserving embedding up to relative error ε into Euclidean dimension
O(log n / ε²). The binary field is `ZMod 2` and the ambient binary vectors are
functions on a finite coordinate set. The distance on the code is its Hamming
distance, the ℓ₁ distance stated in the question. The two inequalities use the
usual factors 1 − ε and 1 + ε. The dimension bound uses an absolute constant
and a threshold on n. A different fixed base for the logarithm changes only
the constant. The question also discusses applying Johnson–Lindenstrauss to
the Euclidean distance on the original code, which is the square root of
Hamming distance. On the equilateral codes used to answer the question, these
two source distances differ by a common factor.

No answer was posted on MathOverflow when checked.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_346738

open scoped BigOperators

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
      ∀ (I : Type) [Fintype I] (S : Submodule (ZMod 2) (I → ZMod 2)) (ε : ℝ),
        N ≤ Module.finrank (ZMod 2) S → 0 < ε → ε < 1 →
          ∃ (d : ℕ) (f : S → EuclideanSpace ℝ (Fin d)),
            (d : ℝ) ≤ C * Real.log (Module.finrank (ZMod 2) S : ℝ) / ε ^ 2 ∧
            ∀ x y : S,
              (1 - ε) * (hammingDist (x : I → ZMod 2) (y : I → ZMod 2) : ℝ) ≤
                dist (f x) (f y) ∧
              dist (f x) (f y) ≤
                (1 + ε) * (hammingDist (x : I → ZMod 2) (y : I → ZMod 2) : ℝ) := by
  sorry

end OMA.S_mo_346738
