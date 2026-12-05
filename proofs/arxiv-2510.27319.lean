import OMAStatements.S_arxiv_2510_27319
import Mathlib

open OMA.S_arxiv_2510_27319 in
theorem OMA.comb (play : ℕ → ℕ) (arm t : ℕ) (scope : Finset ℕ) :
    ∃ m, (m ∈ scopedPulls play arm t scope ∨ (scopedPulls play arm t scope).card = 0) ∧
      (scopedPulls play arm t scope).card ≤ priorPulls play arm m + 1 := by
  by_cases h : (scopedPulls play arm t scope).Nonempty
  · refine ⟨(scopedPulls play arm t scope).max' h, Or.inl (Finset.max'_mem _ _), ?_⟩
    have hsub : scopedPulls play arm t scope ⊆
        insert ((scopedPulls play arm t scope).max' h)
          ((Finset.range ((scopedPulls play arm t scope).max' h)).filter (fun s => play s = arm)) := by
      intro s hs
      have hle := Finset.le_max' _ s hs
      rcases eq_or_lt_of_le hle with he | hl
      · rw [he]; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        simp only [scopedPulls, Finset.mem_filter, Finset.mem_range] at hs
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨hl, hs.2.2⟩
    calc (scopedPulls play arm t scope).card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_insert_le _ _
      _ = _ := rfl
  · refine ⟨0, Or.inr ?_, ?_⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h]; rfl
    · rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h]; simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_27319.main := by
  intro play arm t scope β ζ ψ ρ ν qρ qν hβ hζ hψ hρt hρν hν hq hgap hucb
  obtain ⟨m, hm, hN⟩ := OMA.comb play arm t scope
  set N := (OMA.S_arxiv_2510_27319.scopedPulls play arm t scope).card with hNdef
  set P := OMA.S_arxiv_2510_27319.priorPulls play arm m with hPdef
  set g := qρ - qν with hg
  have hgpos : 0 < g := by rw [hg]; linarith
  have hNR : (N : ℝ) ≤ (P : ℝ) + 1 := by exact_mod_cast hN
  have hρpos : 0 < ρ := by
    by_contra hc
    rw [not_lt] at hc
    have : ρ * (t : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg t)
    linarith
  have hνpos : 0 < ν := by linarith
  have hρtpos : 0 < ρ * (t : ℝ) := by linarith
  have hB0 : 0 ≤ 4 * ζ ^ 2 * β / g ^ 2 := by positivity
  -- bound 1
  have h1 : (N : ℝ) ≤ 4 * ζ ^ 2 * β / g ^ 2 + 1 := by
    by_cases hN0 : N = 0
    · rw [hN0]; push_cast; linarith
    rcases Nat.eq_zero_or_pos P with hP | hP
    · have : (N : ℝ) ≤ 1 := by rw [hP] at hNR; simpa using hNR
      linarith
    · have hmS : m ∈ OMA.S_arxiv_2510_27319.scopedPulls play arm t scope := by
        rcases hm with hm | hm
        · exact hm
        · exfalso; exact hN0 hm
      have hu := hucb m hmS hP
      have hPR : (0 : ℝ) < P := by exact_mod_cast hP
      have hsq : g ≤ 2 * Real.sqrt (ζ ^ 2 * β / P) := by rw [hg]; linarith
      have hA : 0 ≤ ζ ^ 2 * β / P := by positivity
      have hs2 := Real.sq_sqrt hA
      have hg2 : g ^ 2 ≤ 4 * (ζ ^ 2 * β / P) := by
        have := pow_le_pow_left₀ hgpos.le hsq 2
        nlinarith [this]
      have hPle : (P : ℝ) ≤ 4 * ζ ^ 2 * β / g ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have : g ^ 2 * P ≤ 4 * (ζ ^ 2 * β / P) * P := mul_le_mul_of_nonneg_right hg2 hPR.le
        have e : 4 * (ζ ^ 2 * β / P) * P = 4 * ζ ^ 2 * β := by field_simp
        nlinarith [this]
      linarith
  -- bound 2
  have hX : 4 * ζ ^ 2 * β / g ^ 2 ≤ 4 * β * (ρ * t) / (ψ * ν) := by
    have hA0 : 0 ≤ ν * ψ / (ρ * t) := by positivity
    have hsA := Real.sq_sqrt hA0
    have hsA0 := Real.sqrt_nonneg (ν * ψ / (ρ * t))
    have hgz : ζ * Real.sqrt (ν * ψ / (ρ * t)) ≤ g := by rw [hg]; linarith
    have hg2 : (ζ * Real.sqrt (ν * ψ / (ρ * t))) ^ 2 ≤ g ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgz 2
    rw [mul_pow, hsA] at hg2
    have hkey : ζ ^ 2 * (ν * ψ) ≤ ρ * t * g ^ 2 := by
      have : ρ * t * (ζ ^ 2 * (ν * ψ / (ρ * t))) = ζ ^ 2 * (ν * ψ) := by
        rw [mul_div_assoc', mul_div_assoc', mul_comm (ρ * (t:ℝ)), mul_div_assoc,
          div_self hρtpos.ne', mul_one]
      nlinarith [mul_le_mul_of_nonneg_left hg2 hρtpos.le]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hkey]
  have hX1 : 1 ≤ 4 * β * (ρ * t) / (ψ * ν) := by
    rw [le_div_iff₀ (by positivity)]
    have h4 : 1 ≤ 4 * β := by linarith
    have : ψ * ν ≤ ψ * 1 := mul_le_mul_of_nonneg_left hν (by linarith)
    nlinarith
  have e8 : 8 * β * (ρ * t) / (ψ * ν) = 2 * (4 * β * (ρ * t) / (ψ * ν)) := by ring
  refine ⟨h1, by linarith, by linarith⟩
