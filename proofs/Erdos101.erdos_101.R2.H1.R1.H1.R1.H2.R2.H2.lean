import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H2.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H2.R2
-- Credit: @davidtorcivia
-- Pigeonhole on the middle coordinate; on a fibre the first coordinate determines the line, hence the triple.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2.H2 := by
  classical
  intro δ hδ S T hS hinj hT
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hS
  haveI : Nonempty S := ⟨⟨a, ha⟩⟩
  let f : S → ℕ := fun y => (T.filter (fun e => e.2.1 = y)).card
  obtain ⟨y0, -, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hsum : T.card = ∑ y : S, f y :=
    Finset.card_eq_sum_card_fiberwise (f := fun e : S × S × S => e.2.1) (t := Finset.univ)
      (fun e _ => Finset.mem_univ _)
  have hle : T.card ≤ S.card * f y0 := by
    rw [hsum]
    have := Finset.sum_le_card_nsmul Finset.univ f (f y0) (fun y _ => hmax y (Finset.mem_univ y))
    simpa [smul_eq_mul] using this
  refine ⟨y0, ?_, ?_⟩
  · have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
    have h1 : (T.card : ℝ) ≤ (S.card : ℝ) * (f y0 : ℝ) := by exact_mod_cast hle
    have h2 : δ * (S.card : ℝ) * (S.card : ℝ) ≤ (f y0 : ℝ) * (S.card : ℝ) := by
      calc δ * (S.card : ℝ) * (S.card : ℝ) = δ * (S.card : ℝ) ^ 2 := by ring
        _ ≤ (T.card : ℝ) := hT
        _ ≤ (S.card : ℝ) * (f y0 : ℝ) := h1
        _ = (f y0 : ℝ) * (S.card : ℝ) := mul_comm _ _
    exact le_of_mul_le_mul_right h2 hSpos
  · apply Finset.card_image_of_injOn
    intro e he e' he' h
    rw [Finset.mem_coe, Finset.mem_filter] at he he'
    apply hinj he.1 he'.1
    have h' : e.1 = e'.1 := h
    show line[ℝ, ((e.1 : S) : EuclideanSpace ℝ (Fin 2)), ((e.2.1 : S) : EuclideanSpace ℝ (Fin 2))] =
      line[ℝ, ((e'.1 : S) : EuclideanSpace ℝ (Fin 2)), ((e'.2.1 : S) : EuclideanSpace ℝ (Fin 2))]
    rw [h', he.2, he'.2]
