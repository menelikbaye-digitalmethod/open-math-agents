import OMAStatements.S_mo_212525
import Mathlib

noncomputable section
open OMA.S_mo_212525

private def rl (ι : Type) : (ι → ℂ) ≃ₗ[ℝ] (ι × Bool → ℝ) where
  toFun := realify
  invFun := unpack
  left_inv z := by ext i <;> rfl
  right_inv Y := by funext ⟨i,k⟩; cases k <;> rfl
  map_add' x y := by funext ⟨i,k⟩; cases k <;> rfl
  map_smul' a x := by funext ⟨i,k⟩; cases k <;> simp [realify, Complex.real_smul]

private theorem norm_split (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private theorem d_eq {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    rSq (rl ι x) (rl ι y) = cSq x y := by
  unfold rSq cSq
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  rw [norm_split, Fintype.sum_bool]
  simp [rl, realify, add_comm]

private theorem res_eq (N L : ℕ) (e : Fin L → Fin N → ℂ) (b : Fin L → ℂ)
    (X : Fin N × Fin L → ℂ) : realError e b (realify X) = dataError e b X := by
  unfold realError dataError
  apply Finset.sum_congr rfl
  intro l hl
  rw [norm_split]
  simp [realify, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Complex.im_sum, sub_eq_add_neg]

theorem OMA.solution : type_of% @OMA.S_mo_212525.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι _ f x z
    have nonneg (w : ι → ℂ) : 0 ≤ cSq x w := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have self : cSq x x = 0 := by simp [cSq]
    rw [isMinOn_iff]
    constructor
    · intro h
      have hh := h x (Set.mem_univ x)
      rw [self, zero_div, add_zero] at hh
      have hz : cSq x z = 0 := by linarith [nonneg z]
      funext i
      have hi : ‖x i - z i‖ ^ 2 ≤ cSq x z := by
        apply Finset.single_le_sum (f := fun j => ‖x j - z j‖ ^ 2)
        · intros; positivity
        · exact Finset.mem_univ i
      have hzero : ‖x i - z i‖ = 0 := by rw [hz] at hi; nlinarith
      exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
    · rintro rfl w -
      rw [self, zero_div, add_zero]; linarith [nonneg w]
  · intro h
    have hh := (isMinOn_iff.mp h) (fun _ : Fin 1 => 0) (Set.mem_univ _)
    norm_num [cSq] at hh
  · intro ι _
    let R := rl ι
    refine ⟨R, fun _ => rfl, d_eq, ?_, ?_⟩
    · intro f
      constructor
      · constructor
        · intro h
          simpa [Function.comp_def] using h.comp_linearMap R.toLinearMap
        · intro h
          exact h.comp_linearMap R.symm.toLinearMap
      · intro S γ x z
        simp only [isMinOn_iff, Set.forall_mem_image, LinearEquiv.symm_apply_apply]
        simp only [R, d_eq]
    · intros; simp
  · intro N L e b δ X
    rw [res_eq]
    apply and_congr_right
    intro _
    rw [isMinOn_iff, isMinOn_iff]
    let R := rl (Fin N × Fin L)
    change (∀ W, dataError e b W ≤ δ → nuclear X ≤ nuclear W) ↔ (∀ Y, realError e b Y ≤ δ → nuclear (R.symm (R X)) ≤ nuclear (R.symm Y))
    constructor
    · intro h Y hY
      have he := res_eq N L e b (R.symm Y)
      change realError e b (R (R.symm Y)) = _ at he
      rw [R.apply_symm_apply] at he
      simpa using h (R.symm Y) (he ▸ hY)
    · intro h W hW
      simpa using h (R W) (by change realError e b (realify W) ≤ δ; rwa [res_eq])
end
