import OMAStatements.S_mo_129276

-- Problem: dyadic intervals meeting / contained in [0, π] (MathOverflow 129276)
-- Upstream: formal-conjectures statements/mo-129276.lean (declaration OMA.S_mo_129276.main)
-- Credit: @yhay81
-- With s = 2^n and N = ⌊π s⌋, the intervals meeting [0, π] are those with 0 ≤ i ≤ N and the
-- intervals contained in it are those with 0 ≤ i ≤ N - 1.

namespace OMA.P129276

theorem meet_iff (s : ℝ) (hs : 0 < s) (i : ℤ) :
    (Set.Ico ((i : ℝ) / s) (((i : ℝ) + 1) / s) ∩ Set.Icc 0 Real.pi).Nonempty ↔
      0 ≤ i ∧ i ≤ ⌊Real.pi * s⌋ := by
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, h3, h4⟩
    rw [div_le_iff₀ hs] at h1
    rw [lt_div_iff₀ hs] at h2
    have hx : 0 ≤ x * s := mul_nonneg h3 hs.le
    have hi : (-1 : ℝ) < i := by linarith
    have hi' : (-1 : ℤ) < i := by exact_mod_cast hi
    refine ⟨by omega, Int.le_floor.2 ?_⟩
    have : x * s ≤ Real.pi * s := mul_le_mul_of_nonneg_right h4 hs.le
    linarith
  · rintro ⟨h1, h2⟩
    have h1' : (0 : ℝ) ≤ i := by exact_mod_cast h1
    have h2' : (i : ℝ) ≤ Real.pi * s := (Int.le_floor.1 h2)
    refine ⟨(i : ℝ) / s, ⟨le_refl _, ?_⟩, div_nonneg h1' hs.le, ?_⟩
    · exact div_lt_div_of_pos_right (by linarith) hs
    · rw [div_le_iff₀ hs]; exact h2'

theorem sub_iff (s : ℝ) (hs : 0 < s) (i : ℤ) :
    Set.Ico ((i : ℝ) / s) (((i : ℝ) + 1) / s) ⊆ Set.Icc 0 Real.pi ↔
      0 ≤ i ∧ i ≤ ⌊Real.pi * s⌋ - 1 := by
  have hlt : (i : ℝ) / s < ((i : ℝ) + 1) / s := div_lt_div_of_pos_right (by linarith) hs
  constructor
  · intro h
    have h0 := h ⟨le_refl _, hlt⟩
    have hi : (0 : ℝ) ≤ (i : ℝ) / s := h0.1
    rw [le_div_iff₀ hs, zero_mul] at hi
    have hi' : (0 : ℤ) ≤ i := by exact_mod_cast hi
    refine ⟨hi', ?_⟩
    have hb : ((i : ℝ) + 1) / s ≤ Real.pi := by
      by_contra hc
      push Not at hc
      set m := max ((i : ℝ) / s) Real.pi
      have hm : m < ((i : ℝ) + 1) / s := max_lt hlt hc
      have hx := h ⟨le_trans (le_max_left _ _) (le_of_lt (left_lt_add_div_two.2 hm)),
        add_div_two_lt_right.2 hm⟩
      have : Real.pi < (m + ((i : ℝ) + 1) / s) / 2 :=
        lt_of_le_of_lt (le_max_right _ _) (left_lt_add_div_two.2 hm)
      linarith [hx.2]
    rw [div_le_iff₀ hs] at hb
    have : i + 1 ≤ ⌊Real.pi * s⌋ := Int.le_floor.2 (by push_cast; linarith)
    omega
  · rintro ⟨h1, h2⟩ x ⟨hx1, hx2⟩
    have h1' : (0 : ℝ) ≤ i := by exact_mod_cast h1
    have h3 : i + 1 ≤ ⌊Real.pi * s⌋ := by omega
    have h3' : ((i + 1 : ℤ) : ℝ) ≤ Real.pi * s := Int.le_floor.1 h3
    push_cast at h3'
    refine ⟨le_trans (div_nonneg h1' hs.le) hx1, ?_⟩
    have : ((i : ℝ) + 1) / s ≤ Real.pi := by rw [div_le_iff₀ hs]; exact h3'
    linarith

end OMA.P129276

open OMA.P129276 in
theorem OMA.solution : type_of% @OMA.S_mo_129276.main := by
  intro n
  have hs : (0 : ℝ) < 2 ^ n := zpow_pos (by norm_num) n
  set N := ⌊Real.pi * 2 ^ n⌋ with hN
  have hN0 : 0 ≤ N := Int.floor_nonneg.2 (mul_nonneg Real.pi_pos.le hs.le)
  have eA : {i : ℤ | (Set.Ico ((i : ℝ) / 2 ^ n) (((i : ℝ) + 1) / 2 ^ n) ∩
      Set.Icc 0 Real.pi).Nonempty} = ((Finset.Icc 0 N : Finset ℤ) : Set ℤ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc]
    exact meet_iff _ hs i
  have eB : {i : ℤ | Set.Ico ((i : ℝ) / 2 ^ n) (((i : ℝ) + 1) / 2 ^ n) ⊆
      Set.Icc 0 Real.pi} = ((Finset.Icc 0 (N - 1) : Finset ℤ) : Set ℤ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc]
    exact sub_iff _ hs i
  rw [eA, eB, Set.ncard_coe_finset, Set.ncard_coe_finset, Int.card_Icc, Int.card_Icc]
  omega
