import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R2

open EuclideanGeometry
open scoped Classical BigOperators
open OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2 (quadruple_degree_le)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R2.H2 := by
  intro n c hc S hs hcap G hG htotal
  let Q (u v : ℝ² × ℝ²) : Prop := ∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ,u.1,v.1] ≠ line[ℝ,u.2,v.2] ∧ z ∈ line[ℝ,u.1,v.1] ∧ z ∈ line[ℝ,u.2,v.2]
  let deg (v : ℝ² × ℝ²) : ℝ := (((S ×ˢ S).filter (fun u => Q u v ∧ u.1 0 ≠ v.1 0 ∧ u.2 0 ≠ v.2 0)).card : ℕ)
  let H := G.filter (fun v => c / 2 * n ≤ deg v)
  refine ⟨H,Finset.filter_subset ..,?_,fun v hv => (Finset.mem_filter.mp hv).2⟩
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have eqsum : c * (n:ℝ)^3 ≤ ∑ v ∈ G, deg v := by
    push_cast at htotal
    exact htotal
  have cap (v) (hv : v ∈ G) : deg v ≤ 4 * (n:ℝ) := by
    let full := (S ×ˢ S).filter (fun u => Q u v)
    have bound : full.card ≤ 4*S.card := by
      simpa only [full,Q] using quadruple_degree_le hcap (hG hv)
    have sub : (S ×ˢ S).filter (fun u => Q u v ∧ u.1 0 ≠ v.1 0 ∧ u.2 0 ≠ v.2 0) ⊆ full :=
      fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩
    dsimp only [deg]
    exact_mod_cast ((Finset.card_le_card sub).trans (bound.trans (Nat.mul_le_mul_left 4 hs)))
  have gc : (G.card : ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast ((Finset.card_le_card hG).trans (by simpa [pow_two] using Nat.mul_le_mul hs hs))
  let light := G.filter (fun v => ¬ c / 2 * n ≤ deg v)
  have split : (∑ v ∈ H, deg v) + (∑ v ∈ light, deg v) = ∑ v ∈ G, deg v :=
    Finset.sum_filter_add_sum_filter_not .. 
  have hheavy : (∑ v ∈ H, deg v) ≤ H.card * (4*(n:ℝ)) := by
    simpa using Finset.sum_le_sum (s:=H) (fun v hv => cap v (Finset.mem_filter.mp hv).1)
  have hlight : (∑ v ∈ light, deg v) ≤ (n:ℝ)^2 * (c/2*n) := by
    have hh : (light.card:ℝ) ≤ (n:ℝ)^2 := le_trans (Nat.cast_le.mpr (Finset.card_filter_le ..)) gc
    exact (Finset.sum_le_sum (s:=light) (fun v hv => (lt_of_not_ge (Finset.mem_filter.mp hv).2).le)).trans
      (by simpa using mul_le_mul_of_nonneg_right hh (show 0 ≤ c/2*(n:ℝ) by positivity))
  by_contra! hsmall
  have := mul_lt_mul_of_pos_right hsmall hn'
  nlinarith [mul_pos hc (pow_pos hn' 3)]
