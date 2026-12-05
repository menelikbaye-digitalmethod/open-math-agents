import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2

-- Step Erdos1052.erdos_1052.R4.H1.R2.H2.R2.H1: telescoping bound on the product of 1 + 1 / p ^ 2 over p at least 5, with at most one simple odd prime

namespace OMA.P_Erdos1052_oddbound158

-- One step of the telescoping bound: with x = 5 + y, (x - 1) / x * (1 + 1 / x ^ 2) ≤ x / (x + 1).
lemma step_ineq (y : ℚ) (hy : 0 ≤ y) :
    5 / 4 * ((4 + y) / (5 + y)) * (1 + 1 / (5 + y) ^ 2) ≤ 5 / 4 * ((4 + (y + 1)) / (5 + (y + 1))) := by
  have h5 : (0:ℚ) < 5 + y := by linarith
  have h6 : (0:ℚ) < 5 + (y + 1) := by linarith
  have h5' : (5 + y) ≠ 0 := h5.ne'
  have h6' : (5 + (y + 1)) ≠ 0 := h6.ne'
  have key : 5 / 4 * ((4 + (y + 1)) / (5 + (y + 1))) - 5 / 4 * ((4 + y) / (5 + y)) * (1 + 1 / (5 + y) ^ 2)
      = 5 / 4 * (1 / ((5 + y) ^ 3 * (5 + (y + 1)))) := by
    field_simp
    ring
  have hpos : (0:ℚ) ≤ 5 / 4 * (1 / ((5 + y) ^ 3 * (5 + (y + 1)))) := by positivity
  linarith

-- Telescoping: the product of 1 + 1 / k ^ 2 over 5 ≤ k < 5 + N is at most (5 / 4) * (4 + N) / (5 + N).
lemma tele (N : ℕ) :
    ∏ k ∈ Finset.Ico 5 (5 + N), (1 + 1 / ((k : ℚ) ^ 2)) ≤ 5 / 4 * ((4 + (N : ℚ)) / (5 + (N : ℚ))) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [show 5 + (N + 1) = 5 + N + 1 from rfl, Finset.prod_Ico_succ_top (by omega)]
    have h2 : (0:ℚ) ≤ 1 + 1 / (((5 + N : ℕ) : ℚ) ^ 2) := by positivity
    have h3 := mul_le_mul_of_nonneg_right ih h2
    have h4 := step_ineq (N : ℚ) (Nat.cast_nonneg N)
    push_cast at h3 ⊢
    linarith

-- Any finite set of integers k ≥ 5 has product of 1 + 1 / k ^ 2 at most 5 / 4.
lemma bound5 (W : Finset ℕ) (hW : ∀ k ∈ W, 5 ≤ k) : ∏ k ∈ W, (1 + 1 / ((k : ℚ) ^ 2)) ≤ 5 / 4 := by
  obtain ⟨M, hM⟩ := W.exists_nat_subset_range
  have hsub : W ⊆ Finset.Ico 5 (5 + M) := fun k hk =>
    Finset.mem_Ico.mpr ⟨hW k hk, by have := Finset.mem_range.mp (hM hk); omega⟩
  have h1 : ∏ k ∈ W, (1 + 1 / ((k : ℚ) ^ 2)) =
      ∏ k ∈ Finset.Ico 5 (5 + M), (if k ∈ W then (1 + 1 / ((k : ℚ) ^ 2)) else 1) := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hsub]
  rw [h1]
  refine le_trans (Finset.prod_le_prod (fun k _ => ?_) (fun k _ => ?_)) (le_trans (tele M) ?_)
  · split_ifs <;> positivity
  · split_ifs
    · exact le_rfl
    · have : (0:ℚ) ≤ 1 / ((k : ℚ) ^ 2) := by positivity
      linarith
  · have hM0 : (0:ℚ) ≤ M := Nat.cast_nonneg M
    have h5 : (0:ℚ) < 5 + M := by linarith
    have : (4 + (M:ℚ)) / (5 + M) ≤ 1 := by rw [div_le_one h5]; linarith
    linarith

lemma three (f u v w : ℚ) (h : f ≤ u) (hu : 0 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) : f ≤ u * v * w := by
  have h1 : u ≤ u * v := le_mul_of_one_le_right hu hv
  have h2 : u * v ≤ u * v * w := le_mul_of_one_le_right (mul_nonneg hu (by linarith)) hw
  linarith

-- A product whose factors are at most 4/3 at one index q, at most 10/9 at 3, and at most 1 + 1 / p ^ 2
-- at the remaining indices p ≥ 5 is at most (4/3) * (10/9) * (5/4) = 50/27 ≤ 15/8.
lemma key (T : Finset ℕ) (q : ℕ) (f : ℕ → ℚ)
    (hf0 : ∀ p ∈ T, 0 ≤ f p)
    (hq : ∀ p ∈ T, p = q → f p ≤ 4 / 3)
    (h3 : ∀ p ∈ T, p ≠ q → p = 3 → f p ≤ 10 / 9)
    (h5 : ∀ p ∈ T, p ≠ q → p ≠ 3 → 5 ≤ p ∧ f p ≤ 1 + 1 / ((p : ℚ) ^ 2)) :
    ∏ p ∈ T, f p ≤ 15 / 8 := by
  have hu1 : ∀ p : ℕ, (1:ℚ) ≤ (if p = q then (4 / 3 : ℚ) else 1) := fun p => by
    split_ifs <;> norm_num
  have hv1 : ∀ p : ℕ, (1:ℚ) ≤ (if p = 3 then (10 / 9 : ℚ) else 1) := fun p => by
    split_ifs <;> norm_num
  have hw1 : ∀ p : ℕ, (1:ℚ) ≤ (if 5 ≤ p then 1 + 1 / ((p : ℚ) ^ 2) else 1) := fun p => by
    split_ifs
    · have : (0:ℚ) ≤ 1 / ((p : ℚ) ^ 2) := by positivity
      linarith
    · exact le_rfl
  have hpt : ∀ p ∈ T, f p ≤ (if p = q then (4 / 3 : ℚ) else 1) * (if p = 3 then (10 / 9 : ℚ) else 1) *
      (if 5 ≤ p then 1 + 1 / ((p : ℚ) ^ 2) else 1) := by
    intro p hp
    have a1 := hu1 p
    have a2 := hv1 p
    have a3 := hw1 p
    by_cases hpq : p = q
    · have hfu : f p ≤ (if p = q then (4 / 3 : ℚ) else 1) := by
        rw [if_pos hpq]; exact hq p hp hpq
      exact three _ _ _ _ hfu (by linarith) a2 a3
    · by_cases hp3 : p = 3
      · have hfv : f p ≤ (if p = 3 then (10 / 9 : ℚ) else 1) := by
          rw [if_pos hp3]; exact h3 p hp hpq hp3
        have := three _ _ _ _ hfv (by linarith) a1 a3
        linarith
      · obtain ⟨h5p, hfp⟩ := h5 p hp hpq hp3
        have hfw : f p ≤ (if 5 ≤ p then 1 + 1 / ((p : ℚ) ^ 2) else 1) := by
          rw [if_pos h5p]; exact hfp
        have := three _ _ _ _ hfw (by linarith) a1 a2
        linarith
  have hU : ∏ p ∈ T, (if p = q then (4 / 3 : ℚ) else 1) ≤ 4 / 3 := by
    rw [Finset.prod_ite_eq']; split_ifs <;> norm_num
  have hV : ∏ p ∈ T, (if p = 3 then (10 / 9 : ℚ) else 1) ≤ 10 / 9 := by
    rw [Finset.prod_ite_eq']; split_ifs <;> norm_num
  have hW : ∏ p ∈ T, (if 5 ≤ p then 1 + 1 / ((p : ℚ) ^ 2) else 1) ≤ 5 / 4 := by
    rw [← Finset.prod_filter]
    exact bound5 _ (fun k hk => (Finset.mem_filter.mp hk).2)
  have hV0 : (0:ℚ) ≤ ∏ p ∈ T, (if p = 3 then (10 / 9 : ℚ) else 1) :=
    Finset.prod_nonneg (fun p _ => by linarith [hv1 p])
  have hW0 : (0:ℚ) ≤ ∏ p ∈ T, (if 5 ≤ p then 1 + 1 / ((p : ℚ) ^ 2) else 1) :=
    Finset.prod_nonneg (fun p _ => by linarith [hw1 p])
  refine le_trans (Finset.prod_le_prod hf0 hpt) ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have h1 := mul_le_mul hU hV hV0 (by norm_num : (0:ℚ) ≤ 4 / 3)
  have h2 := mul_le_mul h1 hW hW0 (by norm_num : (0:ℚ) ≤ 4 / 3 * (10 / 9))
  linarith

theorem step : ∀ n : ℕ, (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ 1 →
    8 * (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ≤
      15 * (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) := by
  intro n hcard
  obtain ⟨q, hq⟩ := Finset.card_le_one_iff_subset_singleton.mp hcard
  have hTp : ∀ p ∈ n.primeFactors.erase 2, p.Prime ∧ p ≠ 2 ∧ 1 ≤ n.factorization p ∧
      (p ≠ q → 2 ≤ n.factorization p) := by
    intro p hp
    have hp2 := (Finset.mem_erase.mp hp).1
    have hpm := (Finset.mem_erase.mp hp).2
    obtain ⟨hpp, hpd, hn0⟩ := Nat.mem_primeFactors.mp hpm
    have h1 : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hn0 hpd
    refine ⟨hpp, hp2, h1, fun hne => ?_⟩
    by_contra hlt
    have he : n.factorization p = 1 := by omega
    have := hq (Finset.mem_filter.mpr ⟨hpm, hp2, he⟩)
    exact hne (Finset.mem_singleton.mp this)
  have hkey : ∏ p ∈ n.primeFactors.erase 2, (1 + 1 / ((p : ℚ) ^ n.factorization p)) ≤ 15 / 8 := by
    refine key (n.primeFactors.erase 2) q (fun p => 1 + 1 / ((p : ℚ) ^ n.factorization p)) ?_ ?_ ?_ ?_
    · intro p hp
      show (0:ℚ) ≤ 1 + 1 / ((p : ℚ) ^ n.factorization p)
      positivity
    · intro p hp hpq
      show (1:ℚ) + 1 / ((p : ℚ) ^ n.factorization p) ≤ 4 / 3
      obtain ⟨hpp, hp2, h1, -⟩ := hTp p hp
      have h3 : 3 ≤ p := by have := hpp.two_le; omega
      have h3' : (3:ℚ) ≤ (p : ℚ) := by exact_mod_cast h3
      have hx : (3:ℚ) ≤ (p : ℚ) ^ n.factorization p :=
        calc (3:ℚ) ≤ (p : ℚ) := h3'
          _ = (p : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℚ) ^ n.factorization p := pow_le_pow_right₀ (by linarith) h1
      have := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 3) hx
      linarith
    · intro p hp hpq hp3
      show (1:ℚ) + 1 / ((p : ℚ) ^ n.factorization p) ≤ 10 / 9
      obtain ⟨hpp, hp2, h1, h2⟩ := hTp p hp
      have he := h2 hpq
      have h3' : (3:ℚ) = (p : ℚ) := by rw [hp3]; norm_num
      have hx : (9:ℚ) ≤ (p : ℚ) ^ n.factorization p :=
        calc (9:ℚ) = (p : ℚ) ^ 2 := by rw [← h3']; norm_num
          _ ≤ (p : ℚ) ^ n.factorization p := pow_le_pow_right₀ (by linarith) he
      have := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 9) hx
      linarith
    · intro p hp hpq hp3
      show 5 ≤ p ∧ (1:ℚ) + 1 / ((p : ℚ) ^ n.factorization p) ≤ 1 + 1 / ((p : ℚ) ^ 2)
      obtain ⟨hpp, hp2, h1, h2⟩ := hTp p hp
      have he := h2 hpq
      have h4 : p ≠ 4 := by
        intro h
        rw [h] at hpp
        exact absurd hpp (by norm_num)
      have h5 : 5 ≤ p := by have := hpp.two_le; omega
      have h5' : (5:ℚ) ≤ (p : ℚ) := by exact_mod_cast h5
      have hx : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n.factorization p := pow_le_pow_right₀ (by linarith) he
      have hpos : (0:ℚ) < (p : ℚ) ^ 2 := pow_pos (by linarith) 2
      have := one_div_le_one_div_of_le hpos hx
      exact ⟨h5, by linarith⟩
  have hfac : ∏ p ∈ n.primeFactors.erase 2, (1 + (p : ℚ) ^ n.factorization p) =
      (∏ p ∈ n.primeFactors.erase 2, (1 + 1 / ((p : ℚ) ^ n.factorization p))) *
        ∏ p ∈ n.primeFactors.erase 2, (p : ℚ) ^ n.factorization p := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hx : (p : ℚ) ^ n.factorization p ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (hTp p hp).1.ne_zero)
    rw [add_mul, one_mul, one_div, inv_mul_cancel₀ hx, add_comm]
  have hB0 : (0:ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (p : ℚ) ^ n.factorization p :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have hq' : (8:ℚ) * ∏ p ∈ n.primeFactors.erase 2, (1 + (p : ℚ) ^ n.factorization p) ≤
      15 * ∏ p ∈ n.primeFactors.erase 2, (p : ℚ) ^ n.factorization p := by
    rw [hfac]
    have := mul_le_mul_of_nonneg_right hkey hB0
    linarith
  exact_mod_cast hq'

end OMA.P_Erdos1052_oddbound158

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2.H1 :=
  OMA.P_Erdos1052_oddbound158.step
