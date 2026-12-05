import OMAStatements.S_mo_474344

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_474344.main := by
  intro 𝕜 X _ _ _ _ _ _ A T hT f s t hs ht hInt
  have hcomm := (T t).intervalIntegral_comp_comm hInt
  refine ⟨hcomm, ?_⟩
  intro u hu
  have hsle : s ≤ t + s := by linarith
  have htotal : 0 ≤ t + s := add_nonneg ht hs
  obtain ⟨_, hus⟩ := hu s ⟨hs, hsle⟩
  obtain ⟨hwhole, hufull⟩ := hu (t + s) ⟨htotal, le_rfl⟩
  have hfirst : IntervalIntegrable (fun σ => T (t + s - σ) (f σ)) volume 0 s :=
    hwhole.mono_set (by
      rw [Set.uIcc_of_le hs, Set.uIcc_of_le htotal]
      exact Set.Icc_subset_Icc le_rfl hsle)
  have hsecond : IntervalIntegrable (fun σ => T (t + s - σ) (f σ)) volume s (t + s) :=
    hwhole.mono_set (by
      rw [Set.uIcc_of_le hsle, Set.uIcc_of_le htotal]
      exact Set.Icc_subset_Icc hs le_rfl)
  have hfactor :
      (∫ σ in 0..s, T (t + s - σ) (f σ)) = ∫ σ in 0..s, T t (T (s - σ) (f σ)) := by
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [Set.uIcc_of_le hs] at hσ
    change T (t + s - σ) (f σ) = T t (T (s - σ) (f σ))
    rw [show t + s - σ = t + (s - σ) by ring,
      hT.add_apply t (s - σ) ht (sub_nonneg.mpr hσ.2)]
  have hshift :
      (∫ σ in 0..t, T (t - σ) (f (s + σ))) = ∫ σ in s..(t + s), T (t + s - σ) (f σ) := by
    calc
      _ = ∫ σ in 0..t, T (t + s - (s + σ)) (f (s + σ)) := by
        apply intervalIntegral.integral_congr
        intro σ _
        change T (t - σ) (f (s + σ)) = T (t + s - (s + σ)) (f (s + σ))
        rw [show t + s - (s + σ) = t - σ by ring]
      _ = _ := by
        simpa only [add_zero, add_comm s t] using
          intervalIntegral.integral_comp_add_left (a := 0) (b := t)
            (fun σ => T (t + s - σ) (f σ)) s
  rw [hufull, hT.add_apply t s ht hs,
    ← intervalIntegral.integral_add_adjacent_intervals hfirst hsecond,
    hfactor, hcomm, ← hshift, hus, map_add, add_assoc]
