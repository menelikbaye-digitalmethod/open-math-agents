import OMAStatements.S_arxiv_2104_13804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_13804.main := by
  intro E _ _ ι κ _ _ B b u p
  have hL : ∀ j, (Matrix.of (fun j k : κ => inner ℝ (b k) (b j))).mulVec p j
      = inner ℝ (∑ k, p k • b k) (b j) := by
    intro j
    simp [Matrix.mulVec, dotProduct, sum_inner, real_inner_smul_left, mul_comm]
  have hR : ∀ j, (Matrix.of (fun (j : κ) (i : ι) => inner ℝ (B i) (b j))).mulVec u j
      = inner ℝ (∑ i, u i • B i) (b j) := by
    intro j
    simp [Matrix.mulVec, dotProduct, sum_inner, real_inner_smul_left, mul_comm]
  constructor
  · intro h
    funext j
    rw [hL, hR]
    exact h _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro h v hv
    have hj : ∀ j, inner ℝ (∑ k, p k • b k) (b j) = inner ℝ (∑ i, u i • B i) (b j) := by
      intro j
      rw [← hL, ← hR, h]
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hj j
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, inner_add_right, hx, hy]
    | smul a x _ hx => rw [real_inner_smul_right, real_inner_smul_right, hx]
