import OMAStatements.S_mo_389071

theorem OMA.solution : type_of% @OMA.S_mo_389071.main := by
  intro m a b v hv
  -- slack radius of constraint `i` (zero exactly when `i` is tight at `v`)
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin m → ℝ, ∀ i, δ i = (b i - inner ℝ (a i) v) / (‖a i‖ + 1) :=
    ⟨fun i => (b i - inner ℝ (a i) v) / (‖a i‖ + 1), fun i => rfl⟩
  have hδnn : ∀ i, 0 ≤ 1 / δ i := by
    intro i
    rw [hδ i]
    have h1 : 0 ≤ b i - inner ℝ (a i) v := sub_nonneg.mpr (hv i)
    have h2 : 0 < ‖a i‖ + 1 := by positivity
    exact one_div_nonneg.mpr (div_nonneg h1 h2.le)
  have hS : 0 ≤ ∑ i, 1 / δ i := Finset.sum_nonneg (fun i _ => hδnn i)
  refine ⟨1 / (1 + ∑ i, 1 / δ i), by positivity, ?_⟩
  intro r hr hrε
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_sphere, Set.mem_iInter]
  constructor
  · rintro ⟨hx, hxr⟩
    refine ⟨hxr, fun i hi => ?_⟩
    rw [inner_sub_right]
    linarith [hx i]
  · rintro ⟨hxr, hx⟩
    refine ⟨fun i => ?_, hxr⟩
    rcases (hv i).lt_or_eq with hlt | heq
    · -- a constraint that is not tight at `v`
      have hpos : 0 < b i - inner ℝ (a i) v := sub_pos.mpr hlt
      have hn : 0 < ‖a i‖ + 1 := by positivity
      have hδpos : 0 < δ i := by rw [hδ i]; exact div_pos hpos hn
      have hle : 1 / δ i ≤ ∑ j, 1 / δ j :=
        Finset.single_le_sum (fun j _ => hδnn j) (Finset.mem_univ i)
      have hεδ : 1 / (1 + ∑ j, 1 / δ j) < δ i := by
        have h3 := one_div_lt_one_div_of_lt (one_div_pos.mpr hδpos)
          (by linarith : 1 / δ i < 1 + ∑ j, 1 / δ j)
        rwa [one_div_one_div] at h3
      have hrδ : r < δ i := lt_trans hrε hεδ
      rw [hδ i, lt_div_iff₀ hn] at hrδ
      have hnorm : ‖x - v‖ = r := by rw [← dist_eq_norm]; exact hxr
      have hcs : inner ℝ (a i) (x - v) ≤ ‖a i‖ * r := by
        have h4 := real_inner_le_norm (a i) (x - v)
        rwa [hnorm] at h4
      have hsplit : inner ℝ (a i) x = inner ℝ (a i) v + inner ℝ (a i) (x - v) := by
        rw [inner_sub_right]; ring
      have h5 : ‖a i‖ * r ≤ r * (‖a i‖ + 1) := by nlinarith
      linarith
    · -- a constraint that is tight at `v`
      have h := hx i heq
      rw [inner_sub_right] at h
      linarith
