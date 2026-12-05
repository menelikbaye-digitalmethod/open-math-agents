import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R2
import Mathlib

/-!
# Pre-verified proof of PR #39683 H1 (`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R2.H1`)
Credit: @DPS0340
-/

namespace Scratch39683H1

open Finset

-- Shortening: replace the custom Boolean primality reflection with a direct kernel-checked
-- finite certificate. Other prime divisors below 42 already exclude every unwanted q < 499.
private lemma classify_lt_499 {q : ℕ} (hqlt : q < 499) (hp : q.Prime) (h5 : 5 ∣ q + 1)
    (honly : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5) :
    q = 19 ∨ q = 79 ∨ q = 199 := by
  have hcases : ∀ q : Fin 499, 5 ∣ q.val + 1 → q.val.Prime →
      (∀ c : Fin 42, c.val.Prime → c.val ≠ 2 → c.val ∣ q.val + 1 → c.val = 5) →
      q.val = 19 ∨ q.val = 79 ∨ q.val = 199 := by
    decide +kernel
  exact hcases ⟨q, hqlt⟩ h5 hp (fun c hc hc2 hd => honly c hc hc2 hd)

private noncomputable def term (q : ℕ) : ℚ :=
  if q = 19 then (800 / 729 : ℚ) else ((q : ℚ) + 1) / ((q : ℚ) - 1)

private lemma term_pos {q : ℕ} (hp : q.Prime) : 0 < term q := by
  unfold term
  split_ifs with h
  · norm_num
  · have h2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hp.two_le
    exact div_pos (by linarith) (by linarith)

private lemma term_le_499 {q : ℕ} (hq : 499 ≤ q) : term q ≤ 500 / 498 := by
  unfold term
  rw [if_neg (by omega)]
  have hq' : (499 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma term_le_big {q : ℕ} (hp : q.Prime) (h5 : 5 ∣ q + 1)
    (honly : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5) (hne199 : q ≠ 199) :
    term q ≤ 800 / 729 := by
  by_cases hlt : q < 499
  · rcases classify_lt_499 hlt hp h5 honly with rfl | rfl | rfl
    · unfold term; norm_num
    · unfold term; norm_num
    · exact (hne199 rfl).elim
  · exact (term_le_499 (by omega)).trans (by norm_num)

theorem five_leaf_prod_bound :
    ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ 5 ∣ q + 1 ∧
        (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5)) →
      (¬ 5 ^ 3 ∣ ∏ q ∈ L, (q + 1)) → ¬ (19 ∈ L ∧ 79 ∈ L) →
      (∏ q ∈ L, (if q = 19 then (800 / 729 : ℚ) else ((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤
        (800 / 729) * (500 / 498) := by
  intro L hL hno5 hno19_79
  change (∏ q ∈ L, term q) ≤ (800 / 729) * (500 / 498)
  have hcard_le : L.card ≤ 2 := by
    by_contra! hgt
    apply hno5
    have hpow : 5 ^ L.card ∣ ∏ q ∈ L, (q + 1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (hL q hq).2.1
    exact (pow_dvd_pow 5 (show 3 ≤ L.card by omega)).trans hpow
  interval_cases hc : L.card
  · rw [Finset.card_eq_zero.mp hc, Finset.prod_empty]; norm_num
  · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hc
    rw [Finset.prod_singleton]
    by_cases h199 : q = 199
    · subst h199; unfold term; norm_num
    · exact (term_le_big (hL q (by simp)).1 (hL q (by simp)).2.1 (hL q (by simp)).2.2 h199).trans
        (by norm_num)
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    rw [Finset.prod_pair hab]
    have ha := hL a (by simp)
    have hb := hL b (by simp)
    have hnot199_a : a ≠ 199 := by
      rintro rfl
      apply hno5
      rw [Finset.prod_pair hab]
      have h25 : 25 ∣ 199 + 1 := by norm_num
      exact (show 5 ^ 3 = 25 * 5 by norm_num) ▸ mul_dvd_mul h25 hb.2.1
    have hnot199_b : b ≠ 199 := by
      rintro rfl
      apply hno5
      rw [Finset.prod_pair hab]
      have h25 : 25 ∣ 199 + 1 := by norm_num
      exact (show 5 ^ 3 = 5 * 25 by norm_num) ▸ mul_dvd_mul ha.2.1 h25
    by_cases ha499 : 499 ≤ a
    · calc term a * term b = term b * term a := mul_comm _ _
        _ ≤ (800 / 729) * (500 / 498) :=
          mul_le_mul (term_le_big hb.1 hb.2.1 hb.2.2 hnot199_b) (term_le_499 ha499)
            (term_pos ha.1).le (by norm_num)
    · by_cases hb499 : 499 ≤ b
      · exact mul_le_mul (term_le_big ha.1 ha.2.1 ha.2.2 hnot199_a) (term_le_499 hb499)
          (term_pos hb.1).le (by norm_num)
      · exfalso
        have ca := classify_lt_499 (by omega) ha.1 ha.2.1 ha.2.2
        have cb := classify_lt_499 (by omega) hb.1 hb.2.1 hb.2.2
        rcases ca with rfl | rfl | rfl <;> rcases cb with rfl | rfl | rfl
        · exact hab rfl
        · exact hno19_79 ⟨by simp, by simp⟩
        · exact hnot199_b rfl
        · exact hno19_79 ⟨by simp, by simp⟩
        · exact hab rfl
        · exact hnot199_b rfl
        · exact hnot199_a rfl
        · exact hnot199_a rfl
        · exact hnot199_a rfl

end Scratch39683H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R2.H1 := Scratch39683H1.five_leaf_prod_bound
