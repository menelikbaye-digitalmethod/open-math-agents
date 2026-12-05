import OMAStatements.S_arxiv_2302_10129

-- Problem: arxiv-2302.10129 (statement written in this run, statements/arxiv-2302.10129.lean)
-- Credit: @julianibarz

open Finset

private theorem card_shifted_multiples (k w : ℕ) (hk : 0 < k) :
    ((range (k * w - 1)).filter fun m ↦ k ∣ m + 1).card = w - 1 := by
  rw [← card_range (w - 1)]
  symm
  refine card_bij (fun i _ ↦ k * (i + 1) - 1) ?_ ?_ ?_
  · intro i hi
    have hi' : i + 1 < w := by
      have := mem_range.mp hi
      omega
    have hpos : 0 < k * (i + 1) := Nat.mul_pos hk (by omega)
    have hlt := (Nat.mul_lt_mul_left hk).2 hi'
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨i + 1, ?_⟩⟩
    omega
  · intro i _ j _ hij
    have hi : 0 < k * (i + 1) := Nat.mul_pos hk (by omega)
    have hj : 0 < k * (j + 1) := Nat.mul_pos hk (by omega)
    have heq : k * (i + 1) = k * (j + 1) := by omega
    have := mul_left_cancel₀ hk.ne' heq
    omega
  · intro m hm
    obtain ⟨hm, n, hn⟩ := mem_filter.mp hm
    have hmlt := mem_range.mp hm
    have hpos : 0 < n := by
      by_contra! h
      have hn0 : n = 0 := by omega
      simp [hn0] at hn
    have hnlt : n < w := (Nat.mul_lt_mul_left hk).1 (by omega)
    have heq : n - 1 + 1 = n := by omega
    exact ⟨n - 1, mem_range.mpr (by omega), by rw [heq]; omega⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10129.main := by
  intro δ w₁ w₂ hδ hw₁ hw₂ hcop
  let d := δ * w₁ * w₂
  let a := δ * w₂
  let b := δ * w₁
  change ((range (d - 1)).filter fun m ↦ ¬(d ∣ (m + 1) * w₁) ∧
    ¬(d ∣ (m + 1) * w₂)).card = d + 1 - w₁ - w₂
  have ha : 0 < a := Nat.mul_pos hδ hw₂
  have hb : 0 < b := Nat.mul_pos hδ hw₁
  have hda : d = a * w₁ := by dsimp [d, a]; ac_rfl
  have hdb : d = b * w₂ := rfl
  have cancel₁ (m : ℕ) : (d ∣ (m + 1) * w₁) ↔ a ∣ m + 1 := by
    rw [hda, Nat.mul_dvd_mul_iff_right hw₁]
  have cancel₂ (m : ℕ) : (d ∣ (m + 1) * w₂) ↔ b ∣ m + 1 := by
    rw [hdb, Nat.mul_dvd_mul_iff_right hw₂]
  simp only [cancel₁, cancel₂, ← not_or]
  have hdisj : Disjoint ((range (d - 1)).filter fun m ↦ a ∣ m + 1)
      ((range (d - 1)).filter fun m ↦ b ∣ m + 1) := by
    rw [disjoint_left]
    intro m hm₁ hm₂
    obtain ⟨hm, h₁⟩ := mem_filter.mp hm₁
    have h₂ := (mem_filter.mp hm₂).2
    have hlcm : b.lcm a = d := by
      dsimp [a, b, d]
      rw [Nat.lcm_mul_left, hcop.lcm_eq_mul, Nat.mul_assoc]
    have hdvd : d ∣ m + 1 := hlcm ▸ Nat.lcm_dvd h₂ h₁
    have hle := Nat.le_of_dvd (Nat.succ_pos m) hdvd
    have := mem_range.mp hm
    omega
  have hcard₁ : ((range (d - 1)).filter fun m ↦ a ∣ m + 1).card = w₁ - 1 := by
    rw [hda]
    exact card_shifted_multiples a w₁ ha
  have hcard₂ : ((range (d - 1)).filter fun m ↦ b ∣ m + 1).card = w₂ - 1 := by
    rw [hdb]
    exact card_shifted_multiples b w₂ hb
  have hcount := card_filter_add_card_filter_not (s := range (d - 1))
    (fun m ↦ a ∣ m + 1 ∨ b ∣ m + 1)
  rw [filter_or, card_union_of_disjoint hdisj, hcard₁, hcard₂, card_range] at hcount
  have hd : 0 < d := Nat.mul_pos hb hw₂
  omega
