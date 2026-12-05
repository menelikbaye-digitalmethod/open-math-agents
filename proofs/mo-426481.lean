import OMAStatements.S_mo_426481

open OMA.S_mo_426481 MeasureTheory
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_426481.main := by
  classical
  intro X _ Q _ r hr ε _ F G hF hG
  let clip (x : ℝ) := max (-1) (min 1 x)
  have hclip (x : ℝ) : |clip x| ≤ 1 := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have closer {x : ℝ} (hx : |x| ≤ 1) (a : ℝ) : |x - clip a| ≤ |x - a| := by
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    dsimp [clip]
    rcases le_total a (-1) with ha | ha
    · rw [min_eq_right (by linarith), max_eq_left ha, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    rcases le_total a 1 with ha' | ha'
    · simp [min_eq_right ha', max_eq_right ha]
    · rw [min_eq_left ha', max_eq_right (by norm_num), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
  let P := Set.image2 (· * ·) F G
  have combine {a b : ℕ} (hA : HasNet Q r ε F a) (hB : HasNet Q r ε G b) :
      HasNet Q r (2 * ε) P (a * b) := by
    obtain ⟨u, hu, uf⟩ := hA
    obtain ⟨v, hv, vg⟩ := hB
    let center (i : Fin a × Fin b) (x : X) := clip (u i.1 x) * clip (v i.2 x)
    have hc : Continuous clip := by dsimp [clip]; fun_prop
    refine ⟨fun j => center (finProdFinEquiv.symm j), ?_, ?_⟩
    · intro j
      apply MemLp.of_bound (C := 1)
      · exact (hc.comp_aestronglyMeasurable (hu _).aestronglyMeasurable).mul
           (hc.comp_aestronglyMeasurable (hv _).aestronglyMeasurable)
      · filter_upwards with x
        simpa [center, Real.norm_eq_abs, abs_mul] using
          mul_le_mul (hclip (u _ x)) (hclip (v _ x)) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    · rintro _ ⟨f, hf, g, hg, rfl⟩
      obtain ⟨i, hi⟩ := uf f hf
      obtain ⟨j, hj⟩ := vg g hg
      refine ⟨finProdFinEquiv (i,j), ?_⟩
      simp only [Equiv.symm_apply_apply]
      let d₁ := fun x => |f x - u i x|
      let d₂ := fun x => |g x - v j x|
      have point (x : X) : ‖(f * g - center (i,j)) x‖ ≤ (d₁ + d₂) x := by
        change |f x * g x - clip (u i x) * clip (v j x)| ≤ _ + _
        calc
          _ = |(f x - clip (u i x)) * g x + clip (u i x) * (g x - clip (v j x))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
          _ ≤ d₁ x + d₂ x := by
            rw [abs_mul, abs_mul]
            apply add_le_add
            · simpa [d₁] using mul_le_mul (closer ((hF f hf).2 x) (u i x))
                ((hG g hg).2 x) (abs_nonneg _) (abs_nonneg _)
            · simpa [d₂] using mul_le_mul (hclip (u i x)) (closer ((hG g hg).2 x) (v j x))
                (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      calc
        _ ≤ eLpNorm (d₁ + d₂) r Q := eLpNorm_mono_real point
        _ ≤ eLpNorm d₁ r Q + eLpNorm d₂ r Q := by
          apply eLpNorm_add_le _ _ hr
          · exact (continuous_abs.comp_aestronglyMeasurable
              ((hF f hf).1.aestronglyMeasurable.sub (hu i).aestronglyMeasurable))
          · exact (continuous_abs.comp_aestronglyMeasurable
              ((hG g hg).1.aestronglyMeasurable.sub (hv j).aestronglyMeasurable))
        _ ≤ (ε : ℝ≥0∞) + ε := by
          apply add_le_add
          · exact (eLpNorm_mono (g := f - u i) (by intro x; simp [d₁, Real.norm_eq_abs])).trans hi
          · exact (eLpNorm_mono (g := g - v j) (by intro x; simp [d₂, Real.norm_eq_abs])).trans hj
        _ = _ := (two_mul _).symm
  have empty (A : Set (X → ℝ)) (e : ℝ≥0∞) (h : A = ∅) : covering Q r e A = 0 := by
    subst A
    have hz : HasNet Q r e ∅ 0 := ⟨Fin.elim0, fun i => i.elim0, by simp⟩
    have he : ∃ n, HasNet Q r e ∅ n := ⟨0, hz⟩
    have hmin : Nat.find he = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' he hz)
    simp [covering, he, hmin]
  have pos {A : Set (X → ℝ)} (h : A.Nonempty) : covering Q r ε A ≠ 0 := by
    unfold covering
    split
    · rename_i hN
      rw [ne_eq, Nat.cast_eq_zero]
      intro hz
      obtain ⟨c, _, hcov⟩ := Nat.find_spec hN
      obtain ⟨f,hf⟩ := h
      obtain ⟨j,_⟩ := hcov f hf
      have := j.isLt
      omega
    · simp
  rcases F.eq_empty_or_nonempty with hF0 | hFn
  · rw [hF0, Set.image2_empty_left, empty _ _ rfl, empty _ _ rfl, zero_mul]
  rcases G.eq_empty_or_nonempty with hG0 | hGn
  · rw [hG0, Set.image2_empty_right, empty _ _ rfl, empty _ _ rfl, mul_zero]
  by_cases hA : ∃ n, HasNet Q r ε F n
  · by_cases hB : ∃ n, HasNet Q r ε G n
    · have hp := combine (Nat.find_spec hA) (Nat.find_spec hB)
      have he := Exists.intro _ hp
      change covering Q r _ P ≤ _
      simp only [covering, dif_pos he, dif_pos hA, dif_pos hB, ← Nat.cast_mul]
      exact_mod_cast Nat.find_min' he hp
    · have ht : covering Q r ε G = ⊤ := by simp [covering,hB]
      simp [ht, ENat.mul_top (pos hFn)]
  · have ht : covering Q r ε F = ⊤ := by simp [covering,hA]
    simp [ht, ENat.top_mul (pos hGn)]
