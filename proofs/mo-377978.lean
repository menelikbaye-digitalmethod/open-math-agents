import OMAStatements.S_mo_377978
import Mathlib

open Set Filter Topology OMA.S_mo_377978
namespace OMA.MO377978Proof
noncomputable section
def A (a b : ℂ) : M := !![1,a,b; 0,1,0; 0,0,1]
def D (t : ℝ) : M := !![(t:ℂ),0,0; 0,(t:ℂ),0; 0,0,1]
def U : M := !![1,0,0; 0,1,1; 0,0,1]
abbrev g := A 1 0
abbrev h := A 1 1
theorem Amem (a b : ℂ) : A a b ∈ invertibles := by
  change IsUnit _
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
  simp [A]
theorem Ac (a b : ℂ) : A a b ∈ C g := by
  let f := fun t : ℝ => A ((t:ℂ)*a) ((t:ℂ)*b)
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f,A] <;> fun_prop
  have hi := (isPreconnected_univ.image f hf.continuousOn).subset_connectedComponentIn (F := {x : M | x ∈ invertibles ∧ x*g = g*x}) (x := 1)
  apply hi
  · refine ⟨0, trivial, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [f,A,Matrix.one_apply]
  · rintro _ ⟨t, -, rfl⟩
    refine ⟨Amem _ _, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [f,g,A,Matrix.mul_apply,Fin.sum_univ_succ,add_comm]
  · exact ⟨1, trivial, by simp [f]⟩
theorem Dc {t : ℝ} (ht : 0 < t) : D t ∈ C g := by
  have hf : Continuous D := by
    apply continuous_matrix
    intro i j; fin_cases i <;> fin_cases j <;> simp [D] <;> fun_prop
  apply (isPreconnected_Ioi.image D hf.continuousOn).subset_connectedComponentIn (s := D '' Ioi (0:ℝ)) (x := 1)
  · refine ⟨1, by norm_num, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [D,Matrix.one_apply]
  · rintro _ ⟨s, hs, rfl⟩
    have hn : s ≠ 0 := ne_of_gt hs
    constructor
    · change IsUnit _
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
      simp [D, isUnit_iff_ne_zero, hn]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [D,g,A,Matrix.mul_apply,Fin.sum_univ_succ]
  · exact ⟨t,ht,rfl⟩
end
end OMA.MO377978Proof
open OMA.MO377978Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377978.main) := by
  intro H
  have hg : g ∈ orbit invertibles h := by
    refine ⟨U, ?_, ?_⟩
    · change IsUnit _
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
      simp [U]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [U,g,h,A,Matrix.mul_apply,Fin.sum_univ_succ]
  have hl : g ∈ closure (orbit (C g) h) := by
    have hf : Continuous (fun t : ℝ => A 1 (t:ℂ)) := by
      apply continuous_matrix
      intro i j; fin_cases i <;> fin_cases j <;> simp [A] <;> fun_prop
    apply mem_closure_of_tendsto (b := 𝓝[>] (0:ℝ)) (tendsto_nhdsWithin_of_tendsto_nhds (by simpa only [ContinuousAt, Complex.ofReal_zero] using hf.continuousAt (x := 0)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ⟨D t, Dc ht, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [D,h,A,Matrix.mul_apply,Fin.sum_univ_succ]
  obtain ⟨x,hx,he⟩ := H g (Amem _ _) h (Ac _ _) g (Ac _ _) hg hl
  obtain ⟨hu,hc⟩ := connectedComponentIn_subset _ _ hx
  rw [← hc] at he
  have eq := (show IsUnit x from hu).mul_left_cancel he
  have bad := congrArg (fun m : M => m 0 2) eq
  change (1 : ℂ) = 0 at bad
  exact one_ne_zero bad
