import OMAStatements.S_arxiv_1807_02388
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02388.main := by
  intro I L _ _ X _ f θ γ i j hi hfix m _
  have hb : OMA.S_arxiv_1807_02388.decoratedGenerator X f θ γ i = f i := by
    unfold OMA.S_arxiv_1807_02388.decoratedGenerator; rw [dif_pos hi]
  rw [hb]
  have hθ : ∀ (n : ℕ) (z : L), θ ((fun x : L => ⁅f i, x⁆)^[n] z) = (fun x : L => ⁅f i, x⁆)^[n] (θ z) := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', LieEquiv.map_lie, hfix, ih]
  have hadd : ∀ (n : ℕ) (u v : L) (c : ℂ), (fun x : L => ⁅f i, x⁆)^[n] (u + c • v) = (fun x : L => ⁅f i, x⁆)^[n] u + c • (fun x : L => ⁅f i, x⁆)^[n] v := by
    intro n
    induction n with
    | zero => intro u v c; rfl
    | succ n ih =>
      intro u v c
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih, lie_add, lie_smul]
  by_cases hj : j ∈ X
  · rw [dif_pos hj]; unfold OMA.S_arxiv_1807_02388.decoratedGenerator; rw [dif_pos hj]
  · rw [dif_neg hj]; unfold OMA.S_arxiv_1807_02388.decoratedGenerator; rw [dif_neg hj, hadd, hθ]
