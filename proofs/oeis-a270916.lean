import OMAStatements.S_oeis_a270916
import Mathlib

namespace OMA.S_oeis_a270916

open Real

lemma phi_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
lemma phi_gt : 1 < Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma choice_eq (s : ℝ) (n c : ℕ) (hc : 0 < c ∧ s + r n / c < 1)
    (hmin : ∀ m : ℕ, 0 < m ∧ s + r n / m < 1 → c ≤ m) : choice s n = c := by
  unfold choice
  apply le_antisymm
  · exact Nat.sInf_le hc
  · have hmem : sInf {m : ℕ | 0 < m ∧ s + r n / m < 1} ∈ {m : ℕ | 0 < m ∧ s + r n / m < 1} :=
      Nat.sInf_mem ⟨c, hc⟩
    exact hmin _ hmem

noncomputable def xk (k : ℕ) : ℝ := (1 / (((k + 1 : ℕ) : ℝ) + 1)) / f k

lemma step (k : ℕ) (hS : S (k + 1) = 1 - f k / Real.sqrt 2) (hf : 0 < f k) (hirr : Irrational (f k)) :
    choice (S (k + 1)) (k + 2) = ⌈xk k⌉₊ ∧ xk k < (⌈xk k⌉₊ : ℝ) := by
  have hp := phi_pos
  have hN : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
  have hx : 0 < xk k := by unfold xk; positivity
  have hne : ∀ c : ℕ, xk k ≠ c := by
    intro c hc
    have hc0 : (0 : ℝ) < c := by rw [← hc]; exact hx
    apply hirr
    refine ⟨1 / (((k : ℚ) + 2) * c), ?_⟩
    unfold xk at hc
    push_cast
    field_simp at hc ⊢
    push_cast at hc
    linarith
  have hlt : xk k < (⌈xk k⌉₊ : ℝ) := lt_of_le_of_ne (Nat.le_ceil _) (hne _)
  have hm0 : 0 < ⌈xk k⌉₊ := Nat.ceil_pos.mpr hx
  have hcond : ∀ m : ℕ, 0 < m → (S (k + 1) + r (k + 2) / m < 1 ↔ xk k < m) := by
    intro m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [hS]
    unfold r xk
    have e : (1 / (((k + 2 : ℕ) : ℝ) * Real.sqrt 2)) / m
        = (1 / ((((k + 1 : ℕ) : ℝ) + 1) * m)) / Real.sqrt 2 := by
      push_cast; field_simp; ring
    rw [e]
    have h1 : (1 - f k / Real.sqrt 2 + (1 / ((((k + 1 : ℕ) : ℝ) + 1) * m)) / Real.sqrt 2 < 1)
        ↔ (1 / ((((k + 1 : ℕ) : ℝ) + 1) * m)) < f k := by
      have h0 : 1 - f k / Real.sqrt 2 + (1 / ((((k + 1 : ℕ) : ℝ) + 1) * m)) / Real.sqrt 2 < 1
          ↔ (1 / ((((k + 1 : ℕ) : ℝ) + 1) * m)) / Real.sqrt 2 < f k / Real.sqrt 2 := by
        constructor <;> intro h <;> linarith
      rw [h0, div_lt_div_iff_of_pos_right hp]
    rw [h1, div_lt_iff₀ hf, div_lt_iff₀ (by positivity), div_lt_iff₀ hN]
    constructor <;> intro h <;> nlinarith
  refine ⟨?_, hlt⟩
  apply choice_eq
  · exact ⟨hm0, (hcond _ hm0).mpr hlt⟩
  · intro m hm
    exact Nat.ceil_le.mpr ((hcond m hm.1).mp hm.2).le

lemma Q (k : ℕ) : S (k + 1) = 1 - f k / Real.sqrt 2 ∧ 0 < f k ∧ Irrational (f k) := by
  induction k with
  | zero =>
    have hp := phi_pos
    have hg := phi_gt
    have hf0 : f 0 = Real.sqrt 2 - 1 := rfl
    have hch : choice 0 1 = 1 := by
      apply choice_eq
      · refine ⟨by norm_num, ?_⟩
        unfold r
        simp only [Nat.cast_one, one_mul, div_one, zero_add]
        rw [div_lt_one hp]; exact hg
      · intro m hm; exact hm.1
    have hS : S 1 = 1 / Real.sqrt 2 := by
      show S 0 + r 1 / (choice (S 0) 1 : ℝ) = _
      have : S 0 = 0 := rfl
      rw [this, hch]
      unfold r
      simp only [Nat.cast_one, one_mul, div_one, zero_add]
    refine ⟨?_, ?_, ?_⟩
    · rw [hS, hf0]
      field_simp
      ring
    · rw [hf0]; linarith
    · rw [hf0]
      simpa using irrational_sqrt_two.sub_natCast 1
  | succ k ih =>
    obtain ⟨hS, hf, hirr⟩ := ih
    obtain ⟨hch, hlt⟩ := step k hS hf hirr
    have hp := phi_pos
    have hN : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hm0 : 0 < ⌈xk k⌉₊ := Nat.ceil_pos.mpr (by unfold xk; positivity)
    have hm' : (0 : ℝ) < (⌈xk k⌉₊ : ℝ) := by exact_mod_cast hm0
    have hxk : 0 ≤ xk k := by unfold xk; positivity
    have hcast : ((⌈(1 / (((k + 1 : ℕ) : ℝ) + 1)) / f k⌉ : ℤ) : ℝ) = (⌈xk k⌉₊ : ℝ) := by
      have := Int.natCast_ceil_eq_ceil hxk
      unfold xk at this ⊢
      rw [← this]; simp
    have hfk : f (k + 1) = f k - (1 / (((k + 1 : ℕ) : ℝ) + 1)) / (⌈xk k⌉₊ : ℝ) := by
      show f k - (1 / (((k + 1 : ℕ) : ℝ) + 1)) / ((⌈(1 / (((k + 1 : ℕ) : ℝ) + 1)) / f k⌉ : ℤ) : ℝ) = _
      rw [hcast]
    have hSk : S (k + 1 + 1) = S (k + 1) + r (k + 1 + 1) / (⌈xk k⌉₊ : ℝ) := by
      show S (k + 1) + r (k + 1 + 1) / (choice (S (k + 1)) (k + 1 + 1) : ℝ) = _
      rw [show k + 1 + 1 = k + 2 from rfl, hch]
    refine ⟨?_, ?_, ?_⟩
    · rw [hSk, hfk, hS]
      unfold r
      push_cast
      field_simp
      ring
    · rw [hfk]
      have : (1 / (((k + 1 : ℕ) : ℝ) + 1)) / (⌈xk k⌉₊ : ℝ) < f k := by
        rw [div_lt_iff₀ hm']
        have h2 : (1 / (((k + 1 : ℕ) : ℝ) + 1)) / f k < (⌈xk k⌉₊ : ℝ) := hlt
        rw [div_lt_iff₀ hf] at h2
        linarith
      linarith
    · rw [hfk]
      have := hirr.sub_ratCast (1 / (((k : ℚ) + 2) * (⌈xk k⌉₊ : ℚ)))
      convert this using 2
      have hm0' : (⌈xk k⌉₊ : ℝ) ≠ 0 := hm'.ne'
      push_cast
      field_simp
      ring

end OMA.S_oeis_a270916

theorem OMA.solution : type_of% @OMA.S_oeis_a270916.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨hS, hf, hirr⟩ := OMA.S_oeis_a270916.Q k
  obtain ⟨hch, _⟩ := OMA.S_oeis_a270916.step k hS hf hirr
  have hxk : 0 ≤ OMA.S_oeis_a270916.xk k := by unfold OMA.S_oeis_a270916.xk; positivity
  have ha : OMA.S_oeis_a270916.a (k + 2) = ⌈OMA.S_oeis_a270916.xk k⌉₊ := by
    unfold OMA.S_oeis_a270916.a
    rw [show k + 2 - 1 = k + 1 from rfl]
    exact hch
  rw [ha, show k + 2 - 1 = k + 1 from rfl]
  unfold OMA.S_oeis_a270916.b
  rw [show k + 1 - 1 = k from rfl]
  rw [Int.natCast_ceil_eq_ceil hxk]
  unfold OMA.S_oeis_a270916.xk
  push_cast
  rfl
