import OMAStatements.S_mo_141123

open OMA.S_mo_141123
open MeasureTheory
private theorem compat (P : Measure (ℝ × ℝ)) [IsFiniteMeasure P] (f g : ℝ → ℝ)
    (hf : Measurable f) (hg : Measurable g) :
    independentVersion (obs f g P) = obs f g (independentVersion P) := by
  unfold independentVersion obs
  rw [← Measure.map_prod_map _ _ hf hg, Measure.map_map measurable_fst (hf.prodMap hg),
    Measure.map_map measurable_snd (hf.prodMap hg), Measure.map_map hf measurable_fst,
    Measure.map_map hg measurable_snd]
  rfl
theorem OMA.solution : type_of% @OMA.S_mo_141123.main := by
  intro P hp f g hf hg
  rw [compat P f g hf hg]
  have preserves (A B : Measure (ℝ × ℝ)) (h : A ≪ B) : obs f g A ≪ obs f g B := h.map (hf.prodMap hg)
  refine ⟨preserves _ _, preserves _ _, ?_⟩
  intro u v hu hv huf hvg
  have inv (A : Measure (ℝ × ℝ)) : obs u v (obs f g A) = A := by
    unfold obs
    rw [Measure.map_map (hu.prodMap hv) (hf.prodMap hg)]
    have e : Prod.map u v ∘ Prod.map f g = id := by
      funext ⟨x,y⟩
      simp [Function.comp_def,huf x,hvg y]
    rw [e, Measure.map_id]
  have reflects (A B : Measure (ℝ × ℝ)) (h : obs f g A ≪ obs f g B) : A ≪ B := by
    have hh : obs u v (obs f g A) ≪ obs u v (obs f g B) := h.map (hu.prodMap hv)
    rwa [inv,inv] at hh
  exact ⟨⟨preserves _ _,reflects _ _⟩,⟨preserves _ _,reflects _ _⟩⟩
