import OMAStatements.S_mo_280274
import Mathlib
open OMA.S_mo_280274 Filter
private lemma coeff_le (a : Disc) (k : ℕ) : ‖a.val k‖ ≤ gauss a := by
  apply le_ciSup _ k
  exact a.property.norm.bddAbove_range
private lemma sum_bound {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → K) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Padic.nonarchimedean _ _).trans (max_le (h i (by simp)) (ih (fun j hj => h j (by simp [hj]))))
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280274.main) := by
  intro h
  have h0 := h (0,1)
  simp only [norm_zero] at h0
  have hl : 1 ≤ projective (0,1) := by
    unfold projective
    apply le_csInf
    · let a : Disc := ⟨fun n => if n = 1 then 1 else 0, by
          apply tendsto_const_nhds.congr'
          filter_upwards [eventually_gt_atTop 1] with n hn
          simp [ne_of_gt hn]⟩
      refine ⟨_, 1, fun _ => a, fun _ => 1, ?_, ?_, rfl⟩ <;> simp [a]
    · rintro r ⟨n,a,b,hc,hl,rfl⟩
      have hh := sum_bound Finset.univ (fun i => (a i).val 1 * b i) _ (Finset.le_sup' (f := fun j : Option (Fin n) => j.elim (0 : ℝ) (fun i => gauss (a i) * ‖b i‖)) (Finset.mem_univ none)) (by
        intro i hi
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (coeff_le _ _) (norm_nonneg _)).trans (Finset.le_sup' (f := fun j : Option (Fin n) => j.elim (0 : ℝ) (fun i => gauss (a i) * ‖b i‖)) (Finset.mem_univ (some i))))
      rw [hl] at hh
      exact (by simpa only [norm_one] using hh)
  linarith
