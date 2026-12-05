import OMAStatements.S_mo_335229
import Mathlib

/-!
Proof for mo-335229, following the answer with a slightly simpler density. With
`F j = Q(closedBall 0 j) < 1`, let `Λ = Q.withDensity g` where `g x = 1 / (1 - F ⌈‖x‖⌉₊)`, constant on
each shell `closedBall 0 j \ closedBall 0 (j - 1)`. On `closedBall 0 n` the density is at most
`1 / (1 - F n)`, so `Λ` is finite on compacts. For compact `K`, induct over the shells: adding the
shell `j` raises `-log(1 - Q(K ∩ closedBall 0 j))` by at most `(a' - a) / (1 - a') ≤ (a' - a) / (1 - F j)`,
using `log t ≤ t - 1`, which is the mass `Λ` gives to that shell.
-/

namespace OMA.P_mo_335229

open MeasureTheory Metric

lemma real_step {a a' F : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (haF : a' ≤ F) (hF : F < 1) :
    -Real.log (1 - a') ≤ -Real.log (1 - a) + 1 / (1 - F) * (a' - a) := by
  have h1 : 0 < 1 - a' := by linarith
  have h2 : 0 < 1 - a := by linarith
  have hlog : Real.log (1 - a) - Real.log (1 - a') ≤ (a' - a) / (1 - a') := by
    rw [← Real.log_div h2.ne' h1.ne']
    have := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    have e : (1 - a) / (1 - a') - 1 = (a' - a) / (1 - a') := by field_simp; ring
    linarith
  have hd : (a' - a) / (1 - a') ≤ 1 / (1 - F) * (a' - a) := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

lemma set_step (Q : Measure E) [IsProbabilityMeasure Q] (g : E → ENNReal) {A A' : Set E}
    (hA : MeasurableSet A) (hA' : MeasurableSet A') (hAA : A ⊆ A') {F : ℝ} (hF : F < 1)
    (haF : Q.real A' ≤ F)
    (hg : ∀ x ∈ A' \ A, g x = ENNReal.ofReal (1 / (1 - F)))
    (ih : ENNReal.ofReal (-Real.log (1 - Q.real A)) ≤ ∫⁻ x in A, g x ∂Q) :
    ENNReal.ofReal (-Real.log (1 - Q.real A')) ≤ ∫⁻ x in A', g x ∂Q := by
  have hdiff : MeasurableSet (A' \ A) := hA'.diff hA
  have hsplit : ∫⁻ x in A', g x ∂Q = ∫⁻ x in A, g x ∂Q + ∫⁻ x in A' \ A, g x ∂Q := by
    conv_lhs => rw [← Set.union_diff_cancel hAA]
    exact lintegral_union hdiff Set.disjoint_sdiff_right
  have hconst : ∫⁻ x in A' \ A, g x ∂Q = ENNReal.ofReal (1 / (1 - F)) * Q (A' \ A) := by
    rw [setLIntegral_congr_fun hdiff hg, setLIntegral_const]
  have hreal : Q.real (A' \ A) = Q.real A' - Q.real A := measureReal_diff hAA hA
  have hm : Q (A' \ A) = ENNReal.ofReal (Q.real A' - Q.real A) := by
    rw [← hreal, ofReal_measureReal]
  have ha0 : 0 ≤ Q.real A := measureReal_nonneg
  have haa : Q.real A ≤ Q.real A' := measureReal_mono hAA
  have key := real_step ha0 haa haF hF
  have hc : 0 ≤ 1 / (1 - F) := by
    have : 0 < 1 - F := by linarith
    positivity
  rw [hsplit, hconst, hm, ← ENNReal.ofReal_mul hc]
  calc ENNReal.ofReal (-Real.log (1 - Q.real A'))
      ≤ ENNReal.ofReal (-Real.log (1 - Q.real A) + 1 / (1 - F) * (Q.real A' - Q.real A)) :=
        ENNReal.ofReal_le_ofReal key
    _ ≤ ENNReal.ofReal (-Real.log (1 - Q.real A)) +
          ENNReal.ofReal (1 / (1 - F) * (Q.real A' - Q.real A)) := ENNReal.ofReal_add_le
    _ ≤ _ := by gcongr

noncomputable def Fb (Q : Measure E) (j : ℕ) : ℝ := Q.real (closedBall (0 : E) j)

noncomputable def dens (Q : Measure E) (x : E) : ENNReal :=
  ENNReal.ofReal (1 / (1 - Fb Q ⌈‖x‖⌉₊))

lemma Fb_lt (Q : Measure E) [IsProbabilityMeasure Q] (hQ : ∀ K : Set E, IsCompact K → Q K < 1)
    (j : ℕ) : Fb Q j < 1 := by
  have := (ENNReal.toReal_lt_toReal (measure_ne_top Q _) ENNReal.one_ne_top).2
    (hQ _ (isCompact_closedBall (0 : E) j))
  simpa [Fb, measureReal_def] using this

lemma ind (Q : Measure E) [IsProbabilityMeasure Q] (hQ : ∀ K : Set E, IsCompact K → Q K < 1)
    (K : Set E) (hK : MeasurableSet K) (j : ℕ) :
    ENNReal.ofReal (-Real.log (1 - Q.real (K ∩ closedBall 0 j))) ≤
      ∫⁻ x in K ∩ closedBall 0 j, dens Q x ∂Q := by
  induction j with
  | zero =>
    refine set_step Q (dens Q) MeasurableSet.empty (hK.inter measurableSet_closedBall)
      (Set.empty_subset _) (Fb_lt Q hQ 0) (measureReal_mono Set.inter_subset_right) ?_ ?_
    · intro x hx
      have h0 : ‖x‖ ≤ 0 := by
        have := hx.1.2
        simpa [mem_closedBall, dist_zero_right] using this
      simp only [dens, Nat.ceil_eq_zero.2 h0]
    · simp
  | succ j ih =>
    refine set_step Q (dens Q) (hK.inter measurableSet_closedBall)
      (hK.inter measurableSet_closedBall)
      (Set.inter_subset_inter_right _ (closedBall_subset_closedBall (by push_cast; linarith)))
      (Fb_lt Q hQ (j + 1)) (measureReal_mono Set.inter_subset_right) ?_ ih
    intro x hx
    have h1 : ‖x‖ ≤ ((j + 1 : ℕ) : ℝ) := by
      have := hx.1.2
      simpa [mem_closedBall, dist_zero_right] using this
    have h2 : ¬ ‖x‖ ≤ (j : ℝ) := by
      intro h
      exact hx.2 ⟨hx.1.1, by simpa [mem_closedBall, dist_zero_right] using h⟩
    have hc : ⌈‖x‖⌉₊ = j + 1 := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero j)]
      refine ⟨?_, h1⟩
      simpa using lt_of_not_ge h2
    simp only [dens, hc]

end OMA.P_mo_335229

open OMA.P_mo_335229 MeasureTheory Metric in
theorem OMA.solution : type_of% @OMA.S_mo_335229.main := by
  intro d Q hQp hQ
  refine ⟨Q.withDensity (dens Q), ?_, ?_⟩
  · have : IsFiniteMeasureOnCompacts (Q.withDensity (dens Q)) := by
      refine ⟨fun K hK => ?_⟩
      obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
      set n := ⌈r⌉₊
      have hKn : K ⊆ closedBall 0 (n : ℝ) := hr.trans (closedBall_subset_closedBall (Nat.le_ceil r))
      refine lt_of_le_of_lt (measure_mono hKn) ?_
      rw [withDensity_apply _ measurableSet_closedBall]
      have hb : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ),
          dens Q x ≤ ENNReal.ofReal (1 / (1 - Fb Q n)) := by
        intro x hx
        have hx' : ‖x‖ ≤ (n : ℝ) := by simpa [mem_closedBall, dist_zero_right] using hx
        have hcn : ⌈‖x‖⌉₊ ≤ n := Nat.ceil_le.2 hx'
        have hF : Fb Q ⌈‖x‖⌉₊ ≤ Fb Q n :=
          measureReal_mono (closedBall_subset_closedBall (by exact_mod_cast hcn))
        have h1 := Fb_lt Q hQ n
        apply ENNReal.ofReal_le_ofReal
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      calc ∫⁻ x in closedBall 0 (n : ℝ), dens Q x ∂Q
          ≤ ∫⁻ x in closedBall 0 (n : ℝ), ENNReal.ofReal (1 / (1 - Fb Q n)) ∂Q :=
            setLIntegral_mono' measurableSet_closedBall hb
        _ < ⊤ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    infer_instance
  · intro K hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    set n := ⌈r⌉₊
    have hKn : K ⊆ closedBall 0 (n : ℝ) := hr.trans (closedBall_subset_closedBall (Nat.le_ceil r))
    have := ind Q hQ K hK.isClosed.measurableSet n
    rw [Set.inter_eq_left.2 hKn] at this
    rw [withDensity_apply _ hK.isClosed.measurableSet]
    simpa [measureReal_def] using this
