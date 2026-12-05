import OMAStatements.S_mo_240450
import Mathlib
open OMA.S_mo_240450 Filter Topology
open scoped BigOperators
private noncomputable def w (x : ℝ) : Fin 3 → ℝ := ![1/4, 1/2-x, 1/4+x]
private theorem wc (i : Fin 3) : Continuous (fun x => w x i) := by
  fin_cases i <;> simp [w] <;> fun_prop
private theorem wt (x : ℝ) (hx : 0 < x) : target (w x) = 1+x := by
  have h : ¬ (3/4 : ℝ) ≤ 1/4 + (1/2-x) := by linarith
  norm_num [target, Fin.sum_univ_three, q, w, h, Matrix.cons_val_two, show (1:Fin 3) ≤ 2 by decide] <;> ring_nf
private theorem wt0 : target (w 0) = 1/2 := by norm_num [target, Fin.sum_univ_three, q, w, show ¬ (2:Fin 3) ≤ 1 by decide]
theorem OMA.solution : type_of% @OMA.S_mo_240450.main := by
  classical
  intro n hn T
  let f := fun x : ℝ => ∑ s : Fin n → Fin 3, if T s ≤ 3/4 then ∏ j, w x (s j) else 0
  have hc : Continuous f := by
    apply continuous_finsetSum
    intro s _
    split_ifs
    · exact continuous_finsetProd _ fun j _ => wc (s j)
    · exact continuous_const
  have posw (x : ℝ) (h : 0 ≤ x) (h' : x < 1/2) : ∀ i, 0 < w x i := by
    intro i; fin_cases i <;> norm_num [w,Matrix.cons_val_two] <;> linarith
  have sumw (x : ℝ) : ∑ i, w x i = 1 := by simp [Fin.sum_univ_three,w,Matrix.cons_val_two]; ring
  by_cases h : 1/4 < f 0
  · have ev := hc.continuousAt.eventually (lt_mem_nhds h)
    have ev' : ∀ᶠ x in 𝓝[>] (0 : ℝ), 1/4 < f x := ev.filter_mono nhdsWithin_le_nhds
    have ep : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    have eh : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1/2 := (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds
    obtain ⟨x,hx,hb,hf⟩ := (ep.and (eh.and ev')).exists
    refine ⟨w x,posw x hx.le hb,sumw x,lt_of_lt_of_le hf ?_⟩
    unfold f
    apply Finset.sum_le_sum
    intro s _
    rw [wt x hx]
    have hp := Finset.prod_nonneg (s := Finset.univ) (fun j _ => (posw x hx.le hb (s j)).le)
    have ha := neg_le_abs (T s - (1+x))
    split_ifs <;> linarith
  · refine ⟨w 0,posw 0 le_rfl (by norm_num),sumw 0,?_⟩
    have total : (∑ s : Fin n → Fin 3, ∏ j, w 0 (s j)) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) i => w 0 i)]; simp [sumw]
    have bd : (∑ s : Fin n → Fin 3, ∏ j, w 0 (s j)) ≤ f 0 + (∑ s : Fin n → Fin 3, if |T s - target (w 0)| > 1/8 then ∏ j, w 0 (s j) else 0) := by
      unfold f
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro s _
      rw [wt0]
      have hp := Finset.prod_nonneg (s := Finset.univ) (fun j _ => (posw 0 le_rfl (by norm_num) (s j)).le)
      have ha := le_abs_self (T s - 1/2)
      split_ifs <;> linarith
    linarith
