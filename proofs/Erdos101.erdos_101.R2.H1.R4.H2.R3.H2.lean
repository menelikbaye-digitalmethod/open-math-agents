import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R4.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R4.H2.R3

/-! Pigeonhole. Every triple of `U` satisfies `P` for some index triple `(i, j, k)`, so the classes
`U.filter (P · i j k)` cover `U`. There are `N = m ^ 3` index triples, so a largest class has at least
`|U| / N` members. Take `η = δ / (N + 1)`. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3.H2 := by
  classical
  intro m δ hδ
  have hN1 : (0 : ℝ) < (Fintype.card (Fin m × Fin m × Fin m) : ℝ) + 1 := by positivity
  refine ⟨δ / ((Fintype.card (Fin m × Fin m × Fin m) : ℝ) + 1), div_pos hδ hN1, ?_⟩
  intro V U P hV hU hP
  obtain ⟨cls, hcls⟩ : ∃ cls : (Fin m × Fin m × Fin m) → Finset (V × V × V),
      ∀ t, cls t = U.filter (fun e => P e t.1 t.2.1 t.2.2) := ⟨_, fun _ => rfl⟩
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV
  have hpos : (0 : ℝ) < δ * (V.card : ℝ) ^ 2 := mul_pos hδ (pow_pos hVpos 2)
  have hUpos : (0 : ℝ) < (U.card : ℝ) := lt_of_lt_of_le hpos hU
  have hUne : U.Nonempty := Finset.card_pos.mp (by exact_mod_cast hUpos)
  obtain ⟨e0, he0⟩ := hUne
  obtain ⟨i0, j0, k0, _⟩ := hP e0 he0
  obtain ⟨t, -, ht⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin m × Fin m × Fin m))
    (fun t => (cls t).card) ⟨(i0, j0, k0), Finset.mem_univ _⟩
  have hcover : U ⊆ (Finset.univ : Finset (Fin m × Fin m × Fin m)).biUnion cls := by
    intro e he
    obtain ⟨i, j, k, hijk⟩ := hP e he
    refine Finset.mem_biUnion.mpr ⟨(i, j, k), Finset.mem_univ _, ?_⟩
    rw [hcls]
    exact Finset.mem_filter.mpr ⟨he, hijk⟩
  have hle : U.card ≤ Fintype.card (Fin m × Fin m × Fin m) * (cls t).card := by
    calc U.card
        ≤ ((Finset.univ : Finset (Fin m × Fin m × Fin m)).biUnion cls).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ t' : Fin m × Fin m × Fin m, (cls t').card := Finset.card_biUnion_le
      _ ≤ ∑ _t' : Fin m × Fin m × Fin m, (cls t).card :=
          Finset.sum_le_sum (fun t' _ => ht t' (Finset.mem_univ t'))
      _ = Fintype.card (Fin m × Fin m × Fin m) * (cls t).card := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
  have hleR : (U.card : ℝ)
      ≤ (Fintype.card (Fin m × Fin m × Fin m) : ℝ) * ((cls t).card : ℝ) := by
    exact_mod_cast hle
  have h0 : (0 : ℝ) ≤ ((cls t).card : ℝ) := Nat.cast_nonneg _
  have key : δ * (V.card : ℝ) ^ 2
      ≤ ((cls t).card : ℝ) * ((Fintype.card (Fin m × Fin m × Fin m) : ℝ) + 1) := by
    nlinarith
  refine ⟨t.1, t.2.1, t.2.2, cls t, ?_, ?_, ?_⟩
  · rw [hcls]
    exact Finset.filter_subset _ _
  · have e : δ / ((Fintype.card (Fin m × Fin m × Fin m) : ℝ) + 1) * (V.card : ℝ) ^ 2
        * ((Fintype.card (Fin m × Fin m × Fin m) : ℝ) + 1) = δ * (V.card : ℝ) ^ 2 := by
      field_simp
    have h1 : δ / ((Fintype.card (Fin m × Fin m × Fin m) : ℝ) + 1) * (V.card : ℝ) ^ 2
        * ((Fintype.card (Fin m × Fin m × Fin m) : ℝ) + 1)
        ≤ ((cls t).card : ℝ) * ((Fintype.card (Fin m × Fin m × Fin m) : ℝ) + 1) := by
      rw [e]
      exact key
    exact le_of_mul_le_mul_right h1 hN1
  · intro e he
    rw [hcls] at he
    exact (Finset.mem_filter.mp he).2
