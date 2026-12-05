import OMAStatements.S_mo_237784
import Mathlib
open OMA.S_mo_237784
theorem OMA.solution : type_of% @OMA.S_mo_237784.main := by
  intro n hn m hm U p x v T D hD
  dsimp only
  intro hc hp hx hv
  let s := fun t i j => D t i j ^ 2
  let z : I n → ℝ → E := fun a t => if a.1 then v a.2.1 t - v a.2.2 t else x a.2.1 t - x a.2.2 t
  let A := fun t i => ∑ k, coeff m p (s t) i k • (x i t - x k t)
  let w : I n → ℝ → E := fun a t => if a.1 then A t a.2.1 - A t a.2.2 else v a.2.1 t - v a.2.2 t
  have hz (t) (ht : t ∈ T) (a : I n) : HasDerivAt (z a) (w a t) t := by
    rcases a with ⟨b,i,j⟩
    cases b
    · exact (hx t ht i).sub (hx t ht j)
    · exact (hv t ht i).sub (hv t ht j)
  have left (t) (a : I n) (y : E) : inner ℝ (w a t) y = rhs m p (s t) (fun k => inner ℝ (z k t) y) a := by
    rcases a with ⟨b,i,j⟩
    cases b <;> simp [w,z,A,rhs,inner_sub_left,sum_inner,real_inner_smul_left]
  have right (t) (a : I n) (y : E) : inner ℝ y (w a t) = rhs m p (s t) (fun k => inner ℝ y (z k t)) a := by
    simpa only [real_inner_comm y] using left t a y
  refine ⟨fun t a b => inner ℝ (z a t) (z b t), ?_, ?_⟩
  · intro t i j
    simp [z,hD,real_inner_self_eq_norm_sq]
  · intro t ht a b
    have H := (hz t ht a).inner ℝ (hz t ht b)
    rw [left, right, add_comm] at H
    exact H
