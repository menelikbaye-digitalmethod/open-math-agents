import OMAStatements.S_mo_436034

/-!
Disproof: the fractional parts of the harmonic numbers are not equidistributed.
Take the interval [0, 1/2). Between exp(m + 1/2 - γ) and exp(m + 1 - γ) every harmonic number
lies in [m + 1/2, m + 1), so the count of hits stalls while n grows by a factor 3/2.
-/

open Real

namespace OMA.Sol436034

/-- Number of `k ∈ [1, n]` whose harmonic number has fractional part in `[0, 1/2)`. -/
noncomputable def cnt (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter
    (fun k => (0 : ℝ) ≤ Int.fract (harmonic k : ℝ) ∧ Int.fract (harmonic k : ℝ) < 1 / 2)).card

lemma harmonic_lower (k : ℕ) (hk : 1 ≤ k) :
    eulerMascheroniConstant + Real.log k < (harmonic k : ℝ) := by
  have h := eulerMascheroniConstant_lt_eulerMascheroniSeq' k
  have hk0 : k ≠ 0 := by omega
  simp only [eulerMascheroniSeq', hk0, if_false] at h
  linarith

lemma harmonic_upper (k : ℕ) :
    (harmonic k : ℝ) < eulerMascheroniConstant + Real.log (k + 1) := by
  have h := eulerMascheroniSeq_lt_eulerMascheroniConstant k
  simp only [eulerMascheroniSeq] at h
  linarith

lemma fract_ge_half (h : ℝ) (m : ℤ) (h1 : (m : ℝ) + 1 / 2 ≤ h) (h2 : h < m + 1) :
    1 / 2 ≤ Int.fract h := by
  have hf : ⌊h⌋ = m := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  rw [Int.fract, hf]
  linarith

end OMA.Sol436034

open OMA.Sol436034 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436034.main) := by
  intro H
  have hT := H 0 (1 / 2) le_rfl (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at hT
  obtain ⟨N0, hN0⟩ := hT (1 / 20) (by norm_num)
  have hbound : ∀ n : ℕ, N0 ≤ n → 0 < n →
      (9 / 20 : ℝ) * n < cnt n ∧ (cnt n : ℝ) < 11 / 20 * n := by
    intro n hn hpos
    have h0 := hN0 n hn
    change dist ((cnt n : ℝ) / n) (1 / 2 - 0) < 1 / 20 at h0
    rw [Real.dist_eq, abs_lt] at h0
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hpos
    obtain ⟨h1, h2⟩ := h0
    constructor
    · have h3 : 9 / 20 < (cnt n : ℝ) / n := by linarith
      rwa [lt_div_iff₀ hnpos] at h3
    · have h3 : (cnt n : ℝ) / n < 11 / 20 := by linarith
      rwa [div_lt_iff₀ hnpos] at h3
  have hγ2 : eulerMascheroniConstant < 2 / 3 := eulerMascheroniConstant_lt_two_thirds
  set γ := eulerMascheroniConstant with hγ
  set m : ℕ := N0 + 41 with hm
  have hm41 : (N0 : ℝ) + 41 ≤ m := by rw [hm]; push_cast; exact le_rfl
  set x : ℝ := Real.exp (m + 1 / 2 - γ) with hx
  set y : ℝ := Real.exp (m + 1 - γ) with hy
  have hxpos : 0 < x := Real.exp_pos _
  have hx_gt : (m : ℝ) < x := by
    have := Real.add_one_le_exp ((m : ℝ) + 1 / 2 - γ)
    linarith
  have hyx : 3 / 2 * x ≤ y := by
    have h1 : y = x * Real.exp (1 / 2) := by
      rw [hx, hy, ← Real.exp_add]
      congr 1
      ring
    have h2 := Real.add_one_le_exp (1 / 2 : ℝ)
    rw [h1]
    nlinarith
  set n1 : ℕ := ⌈x⌉₊ - 1 with hn1
  set n2 : ℕ := ⌊y⌋₊ - 1 with hn2
  have hceil_pos : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hxpos).ne'
  have hn1cast : (n1 : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
    rw [hn1, Nat.cast_sub hceil_pos]
    simp
  have hn1x : (n1 : ℝ) < x := by
    have := Nat.ceil_lt_add_one hxpos.le
    linarith
  have hn1x' : x ≤ (n1 : ℝ) + 1 := by
    have := Nat.le_ceil x
    linarith
  have hy1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hn2cast : (n2 : ℝ) = (⌊y⌋₊ : ℝ) - 1 := by
    rw [hn2, Nat.cast_sub hy1]
    simp
  have hn2y : (n2 : ℝ) + 1 ≤ y := by
    have := Nat.floor_le (show 0 ≤ y by linarith)
    linarith
  have hn2y' : y - 2 < n2 := by
    have := Nat.lt_floor_add_one y
    linarith
  have hkey : ∀ k : ℕ, n1 < k → k ≤ n2 → 1 / 2 ≤ Int.fract (harmonic k : ℝ) := by
    intro k hk1 hk2
    have hkpos : (0 : ℝ) < k := by
      have : 0 < k := by omega
      exact_mod_cast this
    apply fract_ge_half _ (m : ℤ)
    · have hk1' : x ≤ (k : ℝ) := by
        have : (n1 : ℝ) + 1 ≤ k := by exact_mod_cast hk1
        linarith
      have hlog : (m : ℝ) + 1 / 2 - γ ≤ Real.log k := by
        rw [Real.le_log_iff_exp_le hkpos]
        exact hk1'
      have := harmonic_lower k (by omega)
      push_cast
      linarith
    · have hk2' : (k : ℝ) + 1 ≤ y := by
        have : (k : ℝ) ≤ n2 := by exact_mod_cast hk2
        linarith
      have hlog : Real.log ((k : ℝ) + 1) ≤ m + 1 - γ := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        exact hk2'
      have := harmonic_upper k
      push_cast
      linarith
  have hsub : cnt n2 ≤ cnt n1 := by
    apply Finset.card_le_card
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    refine ⟨⟨hk.1.1, ?_⟩, hk.2⟩
    by_contra hcon
    rw [not_le] at hcon
    have := hkey k hcon hk.1.2
    linarith [hk.2.2]
  have hmn1 : m ≤ n1 := by
    have h1 : (m : ℝ) < n1 + 1 := by linarith
    have h2 : m < n1 + 1 := by exact_mod_cast h1
    omega
  have hN0n1 : N0 ≤ n1 := le_trans (by rw [hm]; omega) hmn1
  have hn1pos : 0 < n1 := lt_of_lt_of_le (by rw [hm]; omega) hmn1
  have hn1n2 : n1 ≤ n2 := by
    have h1 : (n1 : ℝ) ≤ n2 := by linarith
    exact_mod_cast h1
  have b1 := (hbound n1 hN0n1 hn1pos).2
  have b2 := (hbound n2 (le_trans hN0n1 hn1n2) (lt_of_lt_of_le hn1pos hn1n2)).1
  have hc : (cnt n2 : ℝ) ≤ cnt n1 := by exact_mod_cast hsub
  linarith
