import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1
import Mathlib

/-!
Induction on the length bound `B`, for every target `T`. A product below `T` either has all
denominators above `M`, so it is at most `(1 + 1/M) ^ (B + 1) ≤ 1 + (T - 1) / 2`, or contains a factor
`1 + 1/j` with `j ≤ M`; the rest is then below `T / (1 + 1/j)` and the induction gives a gap for each of
the finitely many `j`.
-/

namespace OMA.GapBelow

theorem one_le_prod (s : Finset ℕ) (q : ℕ → ℕ) : (1 : ℚ) ≤ ∏ i ∈ s, (1 + ((q i : ℚ))⁻¹) :=
  Finset.prod_induction _ (fun x => (1 : ℚ) ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl (fun i _ => by have : (0 : ℚ) ≤ ((q i : ℚ))⁻¹ := by positivity
                          linarith)

theorem bern (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ k : ℕ, (1 + x) ^ k ≤ 1 + (2 ^ k - 1) * x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : (1 : ℚ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    calc (1 + x) ^ k * (1 + x) ≤ (1 + (2 ^ k - 1) * x) * (1 + x) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ ≤ 1 + (2 ^ (k + 1) - 1) * x := by
          have hxx : (2 ^ k - 1) * (x * x) ≤ (2 ^ k - 1) * x :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
          rw [pow_succ]; nlinarith [hxx]

theorem gap : ∀ B : ℕ, ∀ T : ℚ, ∃ ε : ℚ, 0 < ε ∧ ∀ (s : Finset ℕ) (q : ℕ → ℕ), s.card ≤ B →
    (∀ i ∈ s, 0 < q i) → (∏ i ∈ s, (1 + ((q i : ℚ))⁻¹)) < T →
    (∏ i ∈ s, (1 + ((q i : ℚ))⁻¹)) ≤ T - ε := by
  intro B
  induction B with
  | zero =>
    intro T
    by_cases hT : 1 < T
    · refine ⟨T - 1, by linarith, fun s q hs _ _ => ?_⟩
      have : s = ∅ := Finset.card_eq_zero.1 (by omega)
      subst this; simp
    · refine ⟨1, one_pos, fun s q _ _ hlt => ?_⟩
      have := one_le_prod s q; linarith
  | succ B ih =>
    intro T
    by_cases hT : 1 < T
    swap
    · refine ⟨1, one_pos, fun s q _ _ hlt => ?_⟩
      have := one_le_prod s q; linarith
    choose e he using ih
    obtain ⟨M, hM⟩ := exists_nat_gt (2 ^ (B + 2) / (T - 1))
    have hM1 : 1 ≤ M := by
      have : (0 : ℚ) < 2 ^ (B + 2) / (T - 1) := div_pos (by positivity) (by linarith)
      exact_mod_cast (show (1 : ℚ) ≤ M by
        rcases Nat.eq_zero_or_pos M with h | h
        · subst h; simp at hM; linarith
        · exact_mod_cast h)
    obtain ⟨j0, hj0, hmin⟩ := (Finset.Icc 1 M).exists_min_image
      (fun j : ℕ => e (T / (1 + ((j : ℚ))⁻¹))) ⟨1, by simp [hM1]⟩
    refine ⟨min ((T - 1) / 2) (e (T / (1 + ((j0 : ℚ))⁻¹))), lt_min (by linarith) (he _).1, ?_⟩
    intro s q hs hq hlt
    by_cases hall : ∀ i ∈ s, M < q i
    · have hMq : (0 : ℚ) < M := by exact_mod_cast hM1
      have hle : ∏ i ∈ s, (1 + ((q i : ℚ))⁻¹) ≤ ∏ _i ∈ s, (1 + ((M : ℚ))⁻¹) := by
        apply Finset.prod_le_prod
        · intro i _; have : (0 : ℚ) ≤ ((q i : ℚ))⁻¹ := by positivity
          linarith
        · intro i hi
          have : (M : ℚ) < q i := by exact_mod_cast hall i hi
          have := inv_anti₀ hMq this.le
          linarith
      rw [Finset.prod_const] at hle
      have hx0 : (0 : ℚ) ≤ ((M : ℚ))⁻¹ := by positivity
      have hx1 : ((M : ℚ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM1)
      have hp1 : (1 + ((M : ℚ))⁻¹) ^ s.card ≤ (1 + ((M : ℚ))⁻¹) ^ (B + 1) :=
        pow_le_pow_right₀ (by linarith) hs
      have hb := bern _ hx0 hx1 (B + 1)
      have hkey : (2 ^ (B + 1) - 1) * ((M : ℚ))⁻¹ ≤ (T - 1) / 2 := by
        have h1 : 2 ^ (B + 2) / (T - 1) < (M : ℚ) := hM
        have hT1 : 0 < T - 1 := by linarith
        rw [div_lt_iff₀ hT1] at h1
        have : (2 ^ (B + 1) - 1) * ((M : ℚ))⁻¹ ≤ 2 ^ (B + 1) * ((M : ℚ))⁻¹ := by
          have : (0 : ℚ) ≤ ((M : ℚ))⁻¹ := hx0
          nlinarith
        refine this.trans ?_
        rw [← div_eq_mul_inv, div_le_iff₀ hMq]
        have : (2 : ℚ) ^ (B + 2) = 2 * 2 ^ (B + 1) := by ring
        nlinarith
      have := min_le_left ((T - 1) / 2) (e (T / (1 + ((j0 : ℚ))⁻¹)))
      linarith
    · push Not at hall
      obtain ⟨i, hi, hiM⟩ := hall
      have hqi := hq i hi
      set j := q i with hj
      have hjI : j ∈ Finset.Icc 1 M := Finset.mem_Icc.2 ⟨hqi, hiM⟩
      have hf : (0 : ℚ) < 1 + ((j : ℚ))⁻¹ := by positivity
      rw [← Finset.mul_prod_erase s _ hi] at hlt ⊢
      set P := ∏ x ∈ s.erase i, (1 + ((q x : ℚ))⁻¹)
      have hP : P < T / (1 + ((j : ℚ))⁻¹) := by
        rw [lt_div_iff₀ hf]; linarith
      have hcard : (s.erase i).card ≤ B := by
        rw [Finset.card_erase_of_mem hi]; omega
      have h1 := (he (T / (1 + ((j : ℚ))⁻¹))).2 (s.erase i) q hcard
        (fun x hx => hq x (Finset.mem_of_mem_erase hx)) hP
      have h2 := hmin j hjI
      have h3 := min_le_right ((T - 1) / 2) (e (T / (1 + ((j0 : ℚ))⁻¹)))
      have hepos := (he (T / (1 + ((j : ℚ))⁻¹))).1
      have hge : (1 : ℚ) ≤ 1 + ((j : ℚ))⁻¹ := by
        have : (0 : ℚ) ≤ ((j : ℚ))⁻¹ := by positivity
        linarith
      have hmul : (1 + ((j : ℚ))⁻¹) * P ≤ T - (1 + ((j : ℚ))⁻¹) * e (T / (1 + ((j : ℚ))⁻¹)) := by
        have := mul_le_mul_of_nonneg_left h1 hf.le
        rw [mul_sub, mul_div_cancel₀ _ hf.ne'] at this
        exact this
      have : e (T / (1 + ((j : ℚ))⁻¹)) ≤ (1 + ((j : ℚ))⁻¹) * e (T / (1 + ((j : ℚ))⁻¹)) := by
        nlinarith
      linarith

end OMA.GapBelow

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1.H2 := by
  intro B
  obtain ⟨ε, hε, h⟩ := OMA.GapBelow.gap B 2
  obtain ⟨D, hD⟩ := exists_nat_gt (1 / ε)
  refine ⟨D, fun s q hs hq hlt => ?_⟩
  have h1 := h s q hs hq hlt
  have h2 : 1 / ((D : ℚ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hD
    nlinarith
  linarith
