import OMAStatements.S_mo_415057
import Mathlib
open OMA.S_mo_415057 Set
private abbrev U : Set (X 2) := {x | 0 < x 0 ∧ 0 < x 1}
private abbrev f : X 2 → ℝ := (fun x => x 0) * fun x => x 1
private lemma df (k : Fin 2) (x : X 2) : D k f x = x 0 * (Pi.single k 1 : X 2) 1 + x 1 * (Pi.single k 1 : X 2) 0 := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) (i := (0 : Fin 2)) x).mul (hasFDerivAt_apply (𝕜 := ℝ) (i := (1 : Fin 2)) x)
  simp [D,f,h.fderiv]
private abbrev A : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;1,2]
private abbrev P : Matrix (Fin 2) (Fin 2) ℝ := !![1,-1;-1,1]
private lemma op : IsOpen U := (isOpen_lt continuous_const (continuous_apply 0)).inter (isOpen_lt continuous_const (continuous_apply 1))
private lemma cv : Convex ℝ U := by
  intro x hx y hy a b ha hb hab
  change 0 < a*x 0 + b*y 0 ∧ 0 < a*x 1 + b*y 1
  rcases eq_or_lt_of_le ha with h|h
  · have : b = 1 := by linarith
    simpa [← h,this] using hy
  · exact ⟨add_pos_of_pos_of_nonneg (mul_pos h hx.1) (mul_nonneg hb hy.1.le),add_pos_of_pos_of_nonneg (mul_pos h hx.2) (mul_nonneg hb hy.2.le)⟩
private lemma pd : A.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose,A]
  · intro x hx
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,A]
    have hh : x 0 ≠ 0 ∨ x 1 ≠ 0 := by contrapose! hx; ext i; fin_cases i <;> simp [hx]
    rcases hh with h|h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1),sq_nonneg (x 0),sq_nonneg (x 1)]
private lemma sf : Sol U A P (fun _ => 1) (fun _ => f) := by
  intro i
  refine ⟨by change ContinuousOn (fun x : X 2 => x 0 * x 1) _; fun_prop, by change ContDiffOn ℝ 2 (fun x : X 2 => x 0 * x 1) _; fun_prop, ?_⟩
  intro x hx
  have d0 : D 0 f = fun x => x 1 := by funext y; simp [df,Pi.single_apply]
  have d1 : D 1 f = fun x => x 0 := by funext y; simp [df,Pi.single_apply]
  simp only [Fin.sum_univ_two,d0,d1]
  simp [D,(hasFDerivAt_apply (𝕜 := ℝ) _ _).fderiv,Pi.single_apply,A,P,f] <;> ring
private lemma sz : Sol U A P (fun _ => 1) (fun _ _ => 0) := by
  have dz (k : Fin 2) : D k (fun _ : X 2 => 0) = fun _ => 0 := by funext x; simp [D]
  intro i; refine ⟨continuousOn_const, contDiffOn_const, ?_⟩; simp [dz]
private lemma bd (x : X 2) (hx : x ∈ frontier U) : f x = 0 := by
  have h0 : 0 ≤ x 0 := (closure_minimal (s := U) (by intro y hy; exact hy.1.le) (isClosed_le continuous_const (continuous_apply 0))) hx.1
  have h1 : 0 ≤ x 1 := (closure_minimal (s := U) (by intro y hy; exact hy.2.le) (isClosed_le continuous_const (continuous_apply 1))) hx.1
  have hn := hx.2
  rw [op.interior_eq] at hn
  change x 0 * x 1 = 0
  by_cases h : x 0 = 0
  · simp [h]
  · have : x 1 = 0 := le_antisymm (not_lt.mp (fun hh => hn ⟨lt_of_le_of_ne h0 (Ne.symm h),hh⟩)) h1
    simp [this]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415057.main) := by
  intro H
  have hn : U.Nonempty := ⟨fun _ => 1, by norm_num [U]⟩
  have hres := H 2 (by decide) U hn op (cv.isConnected hn)
    (by intro x hx i; fin_cases i; exact hx.1; exact hx.2)
    A P (fun _ => 1) pd (by intro i; fin_cases i <;> rfl)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [P])
    (by intro i; fin_cases i <;> norm_num [Fin.sum_univ_two,P]) (by norm_num)
    _ _ sf sz ⟨0, by intro x hx i; simp [bd x hx]⟩
  have hbad := hres (fun _ => 1) (by norm_num [U]) 0
  norm_num [f] at hbad
