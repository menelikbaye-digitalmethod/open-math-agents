import OMAStatements.S_mo_257788
import Mathlib
open MeasureTheory ProbabilityTheory Set OMA.S_mo_257788

private theorem empirical_mid_bound {k : ℕ} (hk : 0 < k) (s : Coloring (2*k-1) (2*k)) : |empirical s (1/2)| ≤ 1 := by
  have hfloor : ⌊(1/2 : ℝ) * (2*k : ℕ)⌋₊ = k := by push_cast; rw [show (1/2 : ℝ) * (2 * k) = k by ring]; simp
  let a := (s.val ∩ Finset.Icc 1 k).card
  have h₁ : a ≤ k := by
    have := Finset.card_le_card (Finset.inter_subset_right : s.val ∩ Finset.Icc 1 k ⊆ _)
    simpa [a, Nat.card_Icc] using this
  have hu : s.val ∪ Finset.Icc 1 k ⊆ Finset.Icc 1 (2*k) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact s.property.1 h
    · obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp h
      exact Finset.mem_Icc.mpr ⟨hl, by omega⟩
  have h₂ : k ≤ a + 1 := by
    have h := Finset.card_le_card hu
    have g := Finset.card_union_add_card_inter s.val (Finset.Icc 1 k)
    rw [s.property.2, Nat.card_Icc] at g
    rw [Nat.card_Icc] at h
    dsimp [a]; omega
  let m := 2*k-1
  have hm : 0 < m := by dsimp [m]; omega
  have he : m+1 = 2*k := by dsimp [m]; omega
  have hr : (m:ℝ)+1 = 2*(k:ℝ) := by exact_mod_cast he
  have hl : (k:ℝ) ≤ a+1 := by exact_mod_cast h₂
  have ht : (a:ℝ) ≤ k := by exact_mod_cast h₁
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hone : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs := Real.sq_sqrt hp.le
  have hpos := Real.sqrt_pos.2 hp
  have hroot : 1 ≤ Real.sqrt m := by simpa using Real.sqrt_le_sqrt hone
  unfold empirical
  rw [hfloor]
  change |Real.sqrt m * ((a:ℝ)/m - 1/2)| ≤ 1
  have hid : Real.sqrt m * ((a:ℝ)/m - 1/2) = (a - (m:ℝ)/2) / Real.sqrt m := by
    apply (eq_div_iff hpos.ne').2
    field_simp
    nlinarith [congrArg (fun x : ℝ => x*(2*(a:ℝ)-m)) hs]
  rw [hid, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul, abs_le]
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_257788.main := by
  let G := gaussianReal 0 (1/4)
  refine ⟨G (Ioi 2), ?_, ?_⟩
  · apply pos_iff_ne_zero.mpr
    intro h
    have hz := gaussianReal_absolutelyContinuous' 0 (v := 1/4) (by norm_num) h
    exact Measure.IsOpenPosMeasure.open_pos (μ := (volume : Measure ℝ)) _ isOpen_Ioi nonempty_Ioi hz
  · intro k hk Ω _ μ _ C _ _ B hB hLaw
    change gaussianReal 0 (1/4) (Ioi 2) ≤ _
    rw [← hLaw, Measure.map_apply hB measurableSet_Ioi]
    apply measure_mono
    intro ω hω
    change 2 < B (1/2) ω at hω
    change 1 < |empirical (C ω) (1/2) - B (1/2) ω|
    have h := (abs_le.mp (empirical_mid_bound hk (C ω))).2
    rw [abs_of_neg (by linarith)]
    linarith
