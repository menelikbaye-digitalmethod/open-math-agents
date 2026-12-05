import OMAStatements.S_mo_251336
import Mathlib
open OMA.S_mo_251336
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_251336.main := by
  intro I E _ _ _ _ v f
  dsimp only
  let G : Matrix I I ℝ := fun i j => inner ℝ (v i) (v j)
  let b := fun i => inner ℝ (v i) f
  have h : ∀ c : I → ℝ, G.mulVec c = b → ∀ a : I → ℝ, ‖f - fit v c‖ ^ 2 ≤ ‖f - fit v a‖ ^ 2 := by
    intro c hc a
    have orth (i : I) : inner ℝ (v i) (f - fit v c) = 0 := by
      have hi := congrFun hc i
      simp only [Matrix.mulVec, dotProduct, G, b] at hi
      simp only [fit, inner_sub_right, inner_sum, real_inner_smul_right]
      simp only [mul_comm] at hi
      rw [hi, sub_self]
    have orth' (x : I → ℝ) : inner ℝ (f - fit v c) (fit v x) = 0 := by
      change inner ℝ (f - fit v c) (∑ i, x i • v i) = 0
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [real_inner_smul_right, real_inner_comm (v i) (f - fit v c), orth, mul_zero]
    let r := f - fit v c
    let z := fit v a - fit v c
    have hz : inner ℝ r z = 0 := by
      dsimp [r, z]
      rw [inner_sub_right, orth', orth']
      ring
    have hnorm : ‖r - z‖ ^ 2 = ‖r‖ ^ 2 + ‖z‖ ^ 2 := by
      rw [norm_sub_sq_real, hz]
      ring
    have eqn : f - fit v a = r - z := by
      dsimp [r, z]
      abel
    calc
      ‖f - fit v c‖ ^ 2 = ‖r‖ ^ 2 := by rfl
      _ ≤ ‖r‖ ^ 2 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
      _ = ‖r - z‖ ^ 2 := hnorm.symm
      _ = ‖f - fit v a‖ ^ 2 := by rw [← eqn]
  refine ⟨h, ?_, ?_⟩
  · intro hu
    apply h
    change G.mulVec (G⁻¹.mulVec b) = b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  · intro d hd hg
    apply h
    ext i
    change (∑ j, G i j * (d j * b j)) = b i
    have hg' (j : I) : G i j = if i = j then (d i)⁻¹ else 0 := hg i j
    simp [hg', ite_mul, hd, ← mul_assoc]
