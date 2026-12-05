import OMAStatements.S_mo_447965
import Mathlib

open OMA.S_mo_447965

private theorem dx_pow (c : ℝ) (n : ℕ) :
    dx (fun x _ => c * x ^ n) = fun x _ => (c * (n : ℝ)) * x ^ (n - 1) := by
  funext x y
  unfold dx
  rw [((hasDerivAt_pow n x).const_mul c).deriv]
  ring

private theorem dy_independent (f : ℝ → ℝ) : dy (fun x _ => f x) = fun _ _ => 0 := by
  funext x y
  simp [dy]

private theorem dx_zero : dx (fun _ _ => 0) = fun _ _ => 0 := by
  funext x y
  simp [dx]

theorem OMA.solution : type_of% @OMA.S_mo_447965.main := by
  rintro ⟨C, hC⟩
  let w : ℝ → ℝ → ℝ := fun x _ => 1 * x ^ 4
  have hw : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => w z.1 z.2) := by
    dsimp [w]
    fun_prop
  have hplate : ∀ x y, biharmonic w x y = (24 : ℝ) / 1 := by
    intro x y
    unfold biharmonic w
    simp only [dy_independent, dx_zero, dx_pow]
    norm_num
  have hK : gauss w 0 0 = 0 := by
    unfold gauss w
    simp only [dy_independent, dx_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, zero_div]
  have h := hC w (fun _ _ => 24) 1 1 hw (by norm_num) (by norm_num) hplate 0 0
  rw [hK] at h
  norm_num at h
