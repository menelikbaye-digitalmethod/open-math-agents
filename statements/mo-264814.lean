import Mathlib
/-! # Sumset of an arithmetic progression
For an infinite strictly increasing arithmetic progression, its first n+1
terms have exactly 2n+1 distinct pairwise sums. This gives a concrete family
satisfying the small-doubling hypothesis in the question.
Source: https://mathoverflow.net/questions/264814
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_264814
theorem main : ∀ (a d : ℤ) (n : ℕ), 0 < d →
  (((Finset.range (n+1)).product (Finset.range (n+1))).image
    (fun ij => (a+d*ij.1)+(a+d*ij.2))).card = 2*n+1 := by sorry
end OMA.S_mo_264814