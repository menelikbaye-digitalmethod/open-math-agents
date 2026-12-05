import Mathlib

/-!
# The support penalty for positive vectors and nonempty blocks

Source: https://mathoverflow.net/questions/335989

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The rows of the question's matrix A consist of nonempty blocks of ones. For
strictly positive x, each block sum is positive, so every row of Ax is nonzero
and the zero-norm penalty is exactly the number of rows. The remaining
least-squares optimization is not solved here.
-/
namespace OMA.S_mo_335989

theorem main : ∀ (L K : ℕ) (blocks : Fin L → Finset (Fin K)) (hb : ∀ i, (blocks i).Nonempty) (x : Fin K → ℝ) (hx : ∀ j, 0 < x j),
    (Finset.univ.filter (fun i : Fin L => ∑ j ∈ blocks i, x j ≠ 0)).card = L := by
  sorry
end OMA.S_mo_335989
