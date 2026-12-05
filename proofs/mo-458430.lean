import OMAStatements.S_mo_458430
import Mathlib
open OMA.S_mo_458430 Matrix
private lemma shift {g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ) (h : T.IsSymm) (a b u v : V g) : theta T (a+u) (b+v) 0 = Complex.exp (Real.pi * Complex.I * (dot u (T.mulVec u) + 2 * dot u (b+v))) * theta T a b (T.mulVec u + v) := by
  unfold theta
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  let x : V g := fun i => n i + a i
  have he : (fun i => (n i : ℂ) + (a+u) i) = x+u := by ext i; simp [x, add_assoc]
  rw [he, ← Complex.exp_add]
  apply congrArg Complex.exp
  change _ = _ + ↑Real.pi * Complex.I * (dot x (T.mulVec x) + 2 * dot x (T.mulVec u + v + b))
  have hs : dot u (T.mulVec x) = dot x (T.mulVec u) := by
    change u ⬝ᵥ T.mulVec x = x ⬝ᵥ T.mulVec u
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.eq]
    exact dotProduct_comm _ _
  simp only [Matrix.mulVec_add, dot, Pi.add_apply, Pi.zero_apply, zero_add, add_mul, mul_add, Finset.sum_add_distrib] at hs ⊢
  linear_combination (↑Real.pi * Complex.I) * hs

theorem OMA.solution : type_of% @OMA.S_mo_458430.main := by
  intro g N hN p q e d
  dsimp only
  ext T
  simp only [Set.mem_setOf_eq]
  constructor <;> rintro ⟨h,k⟩ <;> refine ⟨h, ?_⟩
  · rw [shift _ h.1, k, mul_zero]
  · rw [shift _ h.1] at k
    exact (mul_eq_zero.mp k).resolve_left (Complex.exp_ne_zero _)
