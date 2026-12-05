import OMAStatements.S_arxiv_2503_09909

/-!
Write `d = x ^ 2 ∈ K`. If `N` fixes `x`, then `N₁₀ d - N₀₁ + (N₁₁ - N₀₀) x = 0`; since `x ∉ K`
this forces `N₁₁ = N₀₀` and `N₀₁ = N₁₀ d`, so `N₀₀ ^ 2 - d N₁₀ ^ 2 = det N`. Each `step` has
determinant `-1`, as has `unstep`, which gives both parts.
-/

namespace Arxiv250309909

open OMA.S_arxiv_2503_09909

theorem key (K : Subfield ℝ) (x : ℝ) (hx2 : x ^ 2 ∈ K) (hx : x ∉ K)
    (N : Matrix (Fin 2) (Fin 2) K) (h : FixedBy N x) :
    (N 0 0 : ℝ) ^ 2 - x ^ 2 * (N 1 0 : ℝ) ^ 2 = ((N.det : K) : ℝ) := by
  unfold FixedBy at h
  have hdiff : (N 1 1 : ℝ) = (N 0 0 : ℝ) := by
    by_contra hne
    apply hx
    have hne' : (N 1 1 : ℝ) - (N 0 0 : ℝ) ≠ 0 := sub_ne_zero.mpr hne
    have hxeq : x = ((N 0 1 : ℝ) - (N 1 0 : ℝ) * x ^ 2) / ((N 1 1 : ℝ) - (N 0 0 : ℝ)) := by
      rw [eq_div_iff hne']
      linear_combination -h
    rw [hxeq]
    exact K.div_mem (K.sub_mem (N 0 1).2 (K.mul_mem (N 1 0).2 hx2))
      (K.sub_mem (N 1 1).2 (N 0 0).2)
  have h01 : (N 0 1 : ℝ) = (N 1 0 : ℝ) * x ^ 2 := by
    rw [hdiff] at h
    linear_combination h
  rw [Matrix.det_fin_two]
  push_cast
  rw [hdiff, h01]
  ring

theorem det_step {F : Type} [CommRing F] (a : F) : (step a).det = -1 := by
  simp [step, Matrix.det_fin_two]

theorem det_unstep {F : Type} [CommRing F] (a : F) : (unstep a).det = -1 := by
  simp [unstep, Matrix.det_fin_two]

theorem det_continuant {F : Type} [CommRing F] (l : List F) :
    (continuant l).det = (-1) ^ l.length := by
  induction l with
  | nil => simp [continuant]
  | cons a l ih =>
    have e : continuant (a :: l) = step a * continuant l := by simp [continuant]
    rw [e, Matrix.det_mul, ih, det_step, List.length_cons, pow_succ]
    ring

end Arxiv250309909

open OMA.S_arxiv_2503_09909 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_09909.main := by
  intro K x hx2 hx period _
  refine ⟨fun h => ?_, fun a₀ => ?_⟩
  · rw [Arxiv250309909.key K x hx2 hx _ h, Arxiv250309909.det_continuant]
    push_cast
    rfl
  · intro M h
    have hk := Arxiv250309909.key K x hx2 hx _ h
    have e00 : (M * unstep a₀) 0 0 = M 0 1 := by
      simp [unstep, Matrix.mul_apply, Fin.sum_univ_two]
    have e10 : (M * unstep a₀) 1 0 = M 1 1 := by
      simp [unstep, Matrix.mul_apply, Fin.sum_univ_two]
    rw [e00, e10] at hk
    rw [hk, Matrix.det_mul, Arxiv250309909.det_unstep]
    have hM : M.det = -(-1) ^ period.length := by
      show (step a₀ * continuant period).det = _
      rw [Matrix.det_mul, Arxiv250309909.det_step, Arxiv250309909.det_continuant]
      ring
    rw [hM]
    push_cast
    ring
