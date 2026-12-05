import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R2.H1.R5.H2.R1.H1.R1.H2.R1.H1: a finite planar set has no five collinear points iff no five of its points have all orientation determinants zero.

open EuclideanGeometry

lemma det_of_collinear (G : Set ℝ²) (h : Collinear ℝ G) :
    ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  intro a ha b hb c hc
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem ha).1 h
  obtain ⟨r, hr⟩ := hv b hb
  obtain ⟨s, hs⟩ := hv c hc
  subst hr hs
  simp [vadd_eq_add]
  ring

lemma collinear_of_det (G : Set ℝ²) (a b : ℝ²) (ha : a ∈ G) (hab : a ≠ b)
    (h : ∀ c ∈ G, (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0) :
    Collinear ℝ G := by
  rw [collinear_iff_of_mem ha]
  refine ⟨b - a, fun c hc => ?_⟩
  have hd := h c hc
  have key : ∃ r : ℝ, c 0 - a 0 = r * (b 0 - a 0) ∧ c 1 - a 1 = r * (b 1 - a 1) := by
    by_cases h0 : b 0 - a 0 = 0
    · have h1 : b 1 - a 1 ≠ 0 := by
        intro h1
        apply hab
        ext i
        fin_cases i
        · show a 0 = b 0
          linarith
        · show a 1 = b 1
          linarith
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_, (div_mul_cancel₀ _ h1).symm⟩
      rw [h0, mul_zero]
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at hd
      exact (mul_eq_zero.1 hd).resolve_left h1
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), (div_mul_cancel₀ _ h0).symm, ?_⟩
      field_simp
      linear_combination hd
  obtain ⟨r, e0, e1⟩ := key
  refine ⟨r, ?_⟩
  ext i
  fin_cases i
  · show c 0 = r * (b 0 - a 0) + a 0
    linarith
  · show c 1 = r * (b 1 - a 1) + a 1
    linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R1_H2_R1.H1
  intro S
  constructor
  · intro h G hG hc hdet
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < G.card by omega)
    refine h (G : Set ℝ²) (Finset.coe_subset.2 hG) G.finite_toSet
      (by rw [Set.ncard_coe_finset, hc]) ?_
    exact collinear_of_det _ a b ha hab (fun c hc => hdet a ha b hb c hc)
  · intro h A hA hfin hcard hcol
    refine h hfin.toFinset ?_ ?_ ?_
    · intro x hx
      exact hA (hfin.mem_toFinset.1 hx)
    · rw [← Set.ncard_eq_toFinset_card A hfin, hcard]
    · intro a ha b hb c hc
      exact det_of_collinear A hcol a (hfin.mem_toFinset.1 ha) b (hfin.mem_toFinset.1 hb) c
        (hfin.mem_toFinset.1 hc)
