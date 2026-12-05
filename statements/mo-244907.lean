import Mathlib

/-!
# Spanning property of the lifted family (v_i, α_i v_i) in ℝ^{2n}

Source: https://mathoverflow.net/questions/244907
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question asks under which conditions on the vectors `v_i ∈ ℝ^n` and scalars `α_i` the family
`(v_i, α_i v_i) ∈ ℝ^{2n}` spans `ℝ^{2n}` ("partial solutions are also welcome"). Two partial
answers are formalized (not stated in the question itself): 
(1) if all `α_i` are equal (and `n ≥ 1`) the family never spans `ℝ^{2n}`;
(2) if the `v_i` with `α_i = a` span `ℝ^n` and the `v_i` with `α_i = b` span `ℝ^n` for some
`a ≠ b`, then the family spans `ℝ^{2n}`.
The general characterization asked for is NOT formalized.

Formalization notes:
* `ℝ^{2n}` is modelled as `(Fin n → ℝ) × (Fin n → ℝ)`; the index type `ι` of the family is
  arbitrary (the question uses a countable family).
-/

namespace OMA.S_mo_244907

theorem main :
    (∀ (n : ℕ) (ι : Type) (v : ι → (Fin n → ℝ)) (α : ι → ℝ), 0 < n →
      (∀ i j, α i = α j) →
      Submodule.span ℝ (Set.range fun i => (v i, α i • v i)) ≠ ⊤) ∧
    (∀ (n : ℕ) (ι : Type) (v : ι → (Fin n → ℝ)) (α : ι → ℝ) (a b : ℝ), a ≠ b →
      Submodule.span ℝ (v '' {i | α i = a}) = ⊤ →
      Submodule.span ℝ (v '' {i | α i = b}) = ⊤ →
      Submodule.span ℝ (Set.range fun i => (v i, α i • v i)) = ⊤) := by sorry

end OMA.S_mo_244907
