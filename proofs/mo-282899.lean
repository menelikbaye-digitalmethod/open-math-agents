import OMAStatements.S_mo_282899
import Mathlib
open Metric Set OMA.S_mo_282899
theorem OMA.solution : type_of% @OMA.S_mo_282899.main := by
  classical
  intro n ι _ u r S hS
  let i : ι := Classical.choice inferInstance
  have hc : IsCompact S := (isCompact_closedBall (u i) (r i)).of_isClosed_subset (isClosed_iInter fun _ => isClosed_closedBall) (iInter_subset _ i)
  have mx (c : Space n) : ∃ x ∈ S, radius S c = dist x c ∧ ∀ z ∈ S, dist z c ≤ radius S c := by
    obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn hS (continuous_id.dist (continuous_const (y := c))).continuousOn
    have hg : IsGreatest ((fun z => dist z c) '' S) (dist x c) := ⟨⟨x,hx,rfl⟩, by rintro _ ⟨z,hz,rfl⟩; exact hm hz⟩
    have e : radius S c = dist x c := hg.csSup_eq
    exact ⟨x,hx,e, fun z hz => (hm hz).trans_eq e.symm⟩
  constructor
  · intro c
    obtain ⟨x,hx,e,h⟩ := mx c
    exact ⟨x,hx,e,fun R => ⟨fun k => e.symm ▸ k hx, fun k z hz => (h z hz).trans k⟩⟩
  have ub (c d : Space n) : radius S c ≤ radius S d + dist c d := by
    obtain ⟨x,hx,e,_⟩ := mx c
    rw [e,dist_comm c d]
    exact (dist_triangle x d c).trans (add_le_add ((mx d).choose_spec.2.2 x hx) le_rfl)
  have L : LipschitzWith 1 (radius S) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro c d
    simp only [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
    have h := ub d c
    rw [dist_comm d c] at h
    constructor <;> linarith [ub c d]
  refine ⟨L,?_⟩
  obtain ⟨p,hp⟩ := hS
  have bd (c : Space n) := (mx c).choose_spec.2.2 p hp
  have pp : p ∈ closedBall p (radius S p) := bd p
  obtain ⟨c,hc',hm⟩ := (isCompact_closedBall p (radius S p)).exists_isMinOn ⟨p,pp⟩ L.continuous.continuousOn
  have low (z : Space n) : radius S c ≤ radius S z := by
    by_cases hz : z ∈ closedBall p (radius S p)
    · exact hm hz
    · have hh := hm pp
      simp only [mem_closedBall,dist_comm z p,not_le] at hz
      exact hh.trans (hz.le.trans (bd z))
  have least : IsLeast (range (radius S)) (radius S c) := ⟨⟨c,rfl⟩,by rintro _ ⟨z,rfl⟩; exact low z⟩
  refine ⟨c,least.csInf_eq.symm,?_⟩
  intro d hd
  change radius S d = _ at hd
  rw [least.csInf_eq] at hd
  let m := (2:ℝ)⁻¹ • (c+d)
  obtain ⟨x,hx,ex,_⟩ := mx m
  have h1 := (mx c).choose_spec.2.2 x hx
  have h2 := (mx d).choose_spec.2.2 x hx
  rw [hd] at h2
  have h3 := low m
  rw [ex] at h3
  have he : x - m = (2:ℝ)⁻¹ • ((x-c)+(x-d)) := by dsimp [m]; module
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)] at h3
  rw [dist_eq_norm] at h1 h2
  have H := parallelogram_law_with_norm_mul ℝ (x-c) (x-d)
  have eq : (x-c)-(x-d) = d-c := by abel
  rw [eq] at H
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [sq_nonneg ‖d-c‖,norm_nonneg (d-c),mul_self_le_mul_self (norm_nonneg _) h1,mul_self_le_mul_self (norm_nonneg _) h2,mul_self_le_mul_self ((norm_nonneg _).trans h1) h3]