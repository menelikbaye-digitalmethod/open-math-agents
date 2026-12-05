import OMAStatements.S_mo_257332

open Cardinal Set MeasureTheory

namespace OMA.P_mo_257332

/-- The monotone map attached to a set `B`: value 1 above the line `x0 + x1 = 1`, and on the
line exactly where `x0` lies in `B`. -/
noncomputable def TB (B : Set ℝ) (x : Fin 2 → NNReal) : NNReal := by
  classical
  exact if 1 < x 0 + x 1 ∨ (x 0 + x 1 = 1 ∧ ((x 0 : NNReal) : ℝ) ∈ B) then 1 else 0

theorem TB_mono (B : Set ℝ) : Monotone (TB B) := by
  classical
  intro x y hxy
  have h0 : ((x 0 : NNReal) : ℝ) ≤ y 0 := by exact_mod_cast hxy 0
  have h1 : ((x 1 : NNReal) : ℝ) ≤ y 1 := by exact_mod_cast hxy 1
  have key : (1 < x 0 + x 1 ∨ (x 0 + x 1 = 1 ∧ ((x 0 : NNReal) : ℝ) ∈ B)) →
      (1 < y 0 + y 1 ∨ (y 0 + y 1 = 1 ∧ ((y 0 : NNReal) : ℝ) ∈ B)) := by
    rintro (h | ⟨h, hB⟩)
    · left
      have h' : (1 : ℝ) < (x 0 : ℝ) + x 1 := by exact_mod_cast h
      have : (1 : ℝ) < (y 0 : ℝ) + y 1 := by linarith
      exact_mod_cast this
    · have h' : ((x 0 : NNReal) : ℝ) + x 1 = 1 := by exact_mod_cast h
      by_cases hs : 1 < y 0 + y 1
      · exact Or.inl hs
      · right
        have hs' : ¬ (1 : ℝ) < (y 0 : ℝ) + y 1 := by exact_mod_cast hs
        have hy : ((y 0 : NNReal) : ℝ) + y 1 = 1 := by linarith
        have hx0 : ((y 0 : NNReal) : ℝ) = x 0 := by linarith
        refine ⟨by exact_mod_cast hy, ?_⟩
        rw [hx0]
        exact hB
  unfold TB
  by_cases hx : (1 < x 0 + x 1 ∨ (x 0 + x 1 = 1 ∧ ((x 0 : NNReal) : ℝ) ∈ B))
  · rw [if_pos hx, if_pos (key hx)]
  · rw [if_neg hx]
    exact zero_le

/-- The segment from `(0,1)` to `(1,0)`, extended continuously. -/
noncomputable def g (t : ℝ) : Fin 2 → NNReal :=
  fun i => Real.toNNReal (if i = 0 then t else 1 - t)

theorem g_cont : Continuous g := by
  apply continuous_pi
  intro i
  by_cases hi : i = 0
  · simp only [g, hi, if_true]
    exact continuous_real_toNNReal
  · simp only [g, hi, if_false]
    exact continuous_real_toNNReal.comp (continuous_const.sub continuous_id)

theorem g_mem (B : Set ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TB B (g t) = 1 ↔ t ∈ B := by
  classical
  have e0 : g t 0 = Real.toNNReal t := by simp [g]
  have e1 : g t 1 = Real.toNNReal (1 - t) := by simp [g]
  have hsum : g t 0 + g t 1 = 1 := by
    rw [e0, e1, ← Real.toNNReal_add ht.1 (by linarith [ht.2])]
    simp
  have hc : ((g t 0 : NNReal) : ℝ) = t := by
    rw [e0, Real.coe_toNNReal t ht.1]
  unfold TB
  rw [hsum, hc]
  simp

theorem segment_eq (B : Set (Icc (0 : ℝ) 1)) :
    g ⁻¹' (TB (Subtype.val '' B) ⁻¹' {1}) ∩ Icc 0 1 = Subtype.val '' B := by
  ext t
  constructor
  · rintro ⟨h1, ht⟩
    exact (g_mem _ ht).1 h1
  · intro h
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨s, _, rfl⟩ := h
      exact s.2
    exact ⟨(g_mem _ ht).2 h, ht⟩

theorem borel_card : #{t : Set ℝ | MeasurableSet t} ≤ 𝔠 := by
  have hs : #(⋃ a : ℚ, ({Iio (a : ℝ)} : Set (Set ℝ))) ≤ 𝔠 :=
    ((Set.countable_iUnion fun _ => Set.countable_singleton _).le_aleph0).trans
      aleph0_le_continuum
  have h := MeasurableSpace.cardinal_measurableSet_le_continuum hs
  rw [← Real.borel_eq_generateFrom_Iio_rat] at h
  exact h

end OMA.P_mo_257332

open OMA.P_mo_257332 in
theorem OMA.solution : type_of% @OMA.S_mo_257332.main := by
  intro h
  have meas : ∀ B : Set (Icc (0 : ℝ) 1), MeasurableSet (Subtype.val '' B) := by
    intro B
    rw [← segment_eq B]
    have hT : Measurable (TB (Subtype.val '' B)) := h 2 _ (TB_mono _)
    exact (g_cont.measurable (hT (measurableSet_singleton 1))).inter measurableSet_Icc
  let F : Set (Icc (0 : ℝ) 1) → {t : Set ℝ | MeasurableSet t} :=
    fun B => ⟨Subtype.val '' B, meas B⟩
  have hF : Function.Injective F := by
    intro B B' hBB
    have : Subtype.val '' B = Subtype.val '' B' := congrArg Subtype.val hBB
    exact Subtype.val_injective.image_injective this
  have h1 := Cardinal.mk_le_of_injective hF
  rw [Cardinal.mk_set, Cardinal.mk_Icc_real zero_lt_one] at h1
  exact absurd (h1.trans borel_card) (not_le.mpr (Cardinal.cantor _))
