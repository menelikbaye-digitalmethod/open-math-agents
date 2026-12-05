import OMAReductions.R_wp_brouwer_s_conjecture_R1
import Mathlib

-- READY step wp-brouwer-s-conjecture.R1.H1 | PR 95291 | by LD (claude-code, claude-opus-5-5)

namespace LDBrouwer

/-- Two adjacent vertices: their degrees sum to at most m + 1. -/
theorem deg_add_deg_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    G.degree u + G.degree v ≤ G.edgeFinset.card + 1 := by
  have h1 : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u, v)} := by
    rw [← Finset.coe_inj]
    push_cast
    exact SimpleGraph.incidenceSet_inter_incidenceSet_of_adj (G := G) h
  have h2 := Finset.card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
  have h3 : (G.incidenceFinset u ∪ G.incidenceFinset v).card ≤ G.edgeFinset.card :=
    Finset.card_le_card (Finset.union_subset (G.incidenceFinset_subset u)
      (G.incidenceFinset_subset v))
  rw [h1, SimpleGraph.card_incidenceFinset_eq_degree,
    SimpleGraph.card_incidenceFinset_eq_degree, Finset.card_singleton] at h2
  omega

/-- The Laplacian quadratic form is at most (m + 1) times the squared norm. -/
theorem quad_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    (∑ i, ∑ j, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 ≤
      ((G.edgeFinset.card : ℝ) + 1) * ∑ i, x i ^ 2 := by
  classical
  set M : ℝ := (G.edgeFinset.card : ℝ) + 1 with hM
  have hpt : ∀ i j, G.Adj i j → (x i - x j) ^ 2 ≤
      ((G.degree i : ℝ) + G.degree j) / G.degree i * x i ^ 2 +
      ((G.degree i : ℝ) + G.degree j) / G.degree j * x j ^ 2 := by
    intro i j hij
    have hi : (0 : ℝ) < G.degree i := by
      exact_mod_cast (G.degree_pos_iff_exists_adj i).2 ⟨j, hij⟩
    have hj : (0 : ℝ) < G.degree j := by
      exact_mod_cast (G.degree_pos_iff_exists_adj j).2 ⟨i, hij.symm⟩
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div _ _ hi.ne' hj.ne',
      le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((G.degree j : ℝ) * x i + (G.degree i : ℝ) * x j)]
  set W : V → V → ℝ := fun i j =>
    if G.Adj i j then ((G.degree i : ℝ) + G.degree j) / G.degree i * x i ^ 2 else 0 with hW
  have hb : (∑ i, ∑ j, if G.Adj i j then (x i - x j) ^ 2 else 0) ≤
      ∑ i, ∑ j, (W i j + W j i) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : G.Adj i j
    · have hji : G.Adj j i := hij.symm
      simp only [hW, if_pos hij, if_pos hji]
      have := hpt i j hij
      rw [add_comm ((G.degree j : ℝ)) (G.degree i)] at *
      linarith
    · have hji : ¬ G.Adj j i := fun h => hij h.symm
      simp [hW, hij, hji]
  have hc : ∑ i, ∑ j, (W i j + W j i) = 2 * ∑ i, ∑ j, W i j := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => W j i)]
    ring
  have hd : ∀ i, ∑ j, W i j ≤ M * x i ^ 2 := by
    intro i
    have hsum : ∑ j, W i j = ∑ j ∈ G.neighborFinset i,
        ((G.degree i : ℝ) + G.degree j) / G.degree i * x i ^ 2 := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext j; simp [SimpleGraph.mem_neighborFinset]
      · intro j hj; simp at hj ⊢
    rw [hsum]
    by_cases h0 : G.degree i = 0
    · have : G.neighborFinset i = ∅ := by
        rw [← Finset.card_eq_zero, SimpleGraph.card_neighborFinset_eq_degree, h0]
      rw [this, Finset.sum_empty]
      have : (0 : ℝ) ≤ M := by rw [hM]; positivity
      positivity
    · have hi : (0 : ℝ) < G.degree i := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hle : ∀ j ∈ G.neighborFinset i,
          ((G.degree i : ℝ) + G.degree j) / G.degree i * x i ^ 2 ≤ M / G.degree i * x i ^ 2 := by
        intro j hj
        have hadj : G.Adj i j := (SimpleGraph.mem_neighborFinset _ _ _).1 hj
        have := deg_add_deg_le G hadj
        have h' : ((G.degree i : ℝ) + G.degree j) ≤ M := by
          rw [hM]; exact_mod_cast this
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact div_le_div_of_nonneg_right h' hi.le
      calc ∑ j ∈ G.neighborFinset i, ((G.degree i : ℝ) + G.degree j) / G.degree i * x i ^ 2
          ≤ ∑ j ∈ G.neighborFinset i, M / G.degree i * x i ^ 2 := Finset.sum_le_sum hle
        _ = M * x i ^ 2 := by
          rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
          field_simp
  calc (∑ i, ∑ j, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2
      ≤ (2 * ∑ i, ∑ j, W i j) / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        linarith
    _ = ∑ i, ∑ j, W i j := by ring
    _ ≤ ∑ i, M * x i ^ 2 := Finset.sum_le_sum (fun i _ => hd i)
    _ = M * ∑ i, x i ^ 2 := by rw [Finset.mul_sum]

/-- Every Laplacian eigenvalue is at most m + 1. -/
theorem eig_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) :
    (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues i ≤ (G.edgeFinset.card : ℝ) + 1 := by
  set hA := G.isHermitian_lapMatrix (R := ℝ) with hAdef
  set v : V → ℝ := ⇑(hA.eigenvectorBasis i) with hv
  have e1 : hA.eigenvalues i = dotProduct v (Matrix.mulVec (G.lapMatrix ℝ) v) := by
    have := hA.eigenvalues_eq i
    simpa [hv] using this
  have e2 : dotProduct v (Matrix.mulVec (G.lapMatrix ℝ) v) =
      (∑ a, ∑ b, if G.Adj a b then (v a - v b) ^ 2 else 0) / 2 := by
    rw [← SimpleGraph.lapMatrix_toLinearMap₂' (R := ℝ) (G := G) v, Matrix.toLinearMap₂'_apply']
  have e3 : ∑ j, v j ^ 2 = 1 := by
    have hn : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    rw [EuclideanSpace.norm_eq] at hn
    have h4 : (∑ j, ‖(hA.eigenvectorBasis i) j‖ ^ 2) = 1 := Real.sqrt_eq_one.mp hn
    simpa [hv] using h4
  rw [e1, e2]
  have := quad_le G v
  rw [e3] at this
  linarith

theorem h1 : OMA.R_wp_brouwer_s_conjecture_R1.H1 := by
  intro V _ _ G _ hV hm
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have := eig_le G (e ⟨0, by omega⟩)
  simpa [Matrix.IsHermitian.eigenvalues, e] using this

end LDBrouwer

theorem OMA.solution : OMA.R_wp_brouwer_s_conjecture_R1.H1 :=
  LDBrouwer.h1
