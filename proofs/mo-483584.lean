import OMAStatements.S_mo_483584
import Mathlib

open OMA.S_mo_483584

namespace MO483584

private lemma tree_1_1 : tree 1 1 := ⟨by omega, Or.inl (by norm_num)⟩
private lemma tree_2_1 : tree 2 1 := ⟨by omega, Or.inl (by norm_num)⟩
private lemma tree_3_0 : tree 3 0 := ⟨by omega, Or.inr ⟨rfl, by norm_num, by omega⟩⟩
private lemma tree_4_1 : tree 4 1 := ⟨by omega, Or.inl (by norm_num)⟩
private lemma tree_6_1 : tree 6 1 := ⟨by omega, Or.inl (by norm_num)⟩
private lemma tree_10_1 : tree 10 1 := ⟨by omega, Or.inl (by norm_num)⟩

private lemma not_prime_sq (a : ℕ) : ¬ Nat.Prime (a ^ 2) := by
  intro hp
  have h2 := hp.two_le
  rcases hp.eq_one_or_self_of_dvd a ⟨a, by ring⟩ with h | h <;> nlinarith

private lemma tree_norm_ge_two {a b : ℕ} (h : tree a b) : 2 ≤ a ^ 2 + b ^ 2 := by
  rcases h with ⟨_, hp | ⟨rfl, ha, _⟩⟩
  · exact hp.two_le
  · have := ha.two_le
    nlinarith

private lemma tree_a_ge_three_of_b_zero {a : ℕ} (h : tree a 0) : 3 ≤ a := by
  rcases h with ⟨_, hp | ⟨_, ha, hmod⟩⟩
  · exfalso
    have hp' : Nat.Prime (a ^ 2) := by simpa using hp
    exact not_prime_sq a hp'
  · have := ha.two_le
    omega

private lemma tree_not_three_mul {a b : ℕ} (h : tree a b) : a ≠ 3 * b := by
  intro hab
  rcases eq_or_ne b 0 with rfl | hb
  · have h2 := tree_norm_ge_two h
    subst hab
    norm_num at h2
  · rcases h with ⟨_, hp | ⟨hb0, _, _⟩⟩
    · subst hab
      have hdvd : 2 ∣ (3 * b) ^ 2 + b ^ 2 := ⟨5 * b ^ 2, by ring⟩
      have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd
      have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
      nlinarith
    · exact hb hb0

private lemma tree_gap_five {a b : ℕ} (h : tree a b) (hlt : a ^ 2 + b ^ 2 < 17) :
    9 ≤ ((a : ℤ) - 5 * (b : ℤ)) ^ 2 := by
  rcases eq_or_ne b 0 with rfl | hb
  · have ha : 3 ≤ a := tree_a_ge_three_of_b_zero h
    have : (3 : ℤ) ≤ a := by exact_mod_cast ha
    push_cast
    nlinarith
  · by_contra hlt9
    push Not at hlt9
    have hab : -2 ≤ (a : ℤ) - 5 * (b : ℤ) ∧ (a : ℤ) - 5 * (b : ℤ) ≤ 2 := by
      constructor <;> nlinarith
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
    have hb_lt : b < 2 := by
      by_contra hb2
      push Not at hb2
      have ha8 : 8 ≤ a := by omega
      nlinarith
    have hb_eq : b = 1 := by omega
    subst hb_eq
    have ha_lo : 3 ≤ a := by omega
    have ha_eq : a = 3 := by nlinarith
    subst ha_eq
    rcases h with ⟨_, hp | ⟨hb0, _, _⟩⟩
    · norm_num at hp
    · omega

private lemma tree_gap_seven {a b : ℕ} (h : tree a b) (hlt : a ^ 2 + b ^ 2 < 37) :
    9 ≤ ((a : ℤ) - 7 * (b : ℤ)) ^ 2 := by
  rcases eq_or_ne b 0 with rfl | hb
  · have ha : 3 ≤ a := tree_a_ge_three_of_b_zero h
    have : (3 : ℤ) ≤ a := by exact_mod_cast ha
    push_cast
    nlinarith
  · by_contra hlt9
    push Not at hlt9
    have hab : -2 ≤ (a : ℤ) - 7 * (b : ℤ) ∧ (a : ℤ) - 7 * (b : ℤ) ≤ 2 := by
      constructor <;> nlinarith
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
    have hb_lt : b < 2 := by
      by_contra hb2
      push Not at hb2
      have ha12 : 12 ≤ a := by omega
      nlinarith
    have hb_eq : b = 1 := by omega
    subst hb_eq
    have ha_lo : 5 ≤ a := by omega
    have ha_eq : a = 5 := by nlinarith
    subst ha_eq
    rcases h with ⟨_, hp | ⟨hb0, _, _⟩⟩
    · norm_num at hp
    · omega

private lemma tree_gap_nine {a b : ℕ} (h : tree a b) (hlt : a ^ 2 + b ^ 2 < 101) :
    9 ≤ ((a : ℤ) - 9 * (b : ℤ)) ^ 2 := by
  rcases eq_or_ne b 0 with rfl | hb
  · have ha : 3 ≤ a := tree_a_ge_three_of_b_zero h
    have : (3 : ℤ) ≤ a := by exact_mod_cast ha
    push_cast
    nlinarith
  · by_contra hlt9
    push Not at hlt9
    have hab : -2 ≤ (a : ℤ) - 9 * (b : ℤ) ∧ (a : ℤ) - 9 * (b : ℤ) ≤ 2 := by
      constructor <;> nlinarith
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
    have hb_lt : b < 2 := by
      by_contra hb2
      push Not at hb2
      have ha16 : 16 ≤ a := by omega
      nlinarith
    have hb_eq : b = 1 := by omega
    subst hb_eq
    have ha_lo : 7 ≤ a := by omega
    have ha_hi : a ≤ 9 := by nlinarith
    rcases h with ⟨_, hp | ⟨hb0, _, _⟩⟩
    · interval_cases a <;> norm_num at hp
    · omega

private lemma nat_sq_add_sq_lt {a b : ℕ} {R : ℝ} {n : ℕ}
    (h1 : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ R ^ 2) (h2 : R ^ 2 < (n : ℝ)) :
    a ^ 2 + b ^ 2 < n := by
  have hlt : ((a ^ 2 + b ^ 2 : ℕ) : ℝ) < (n : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hlt

private lemma blocked_imp {R r : ℝ} (hbl : blocked R r) :
    2 ≤ R ^ 2 ∧ criticalSq (R ^ 2) ≤ r ^ 2 := by
  constructor
  · obtain ⟨a, b, ht, hR, _⟩ := hbl 0 (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
      exact_mod_cast tree_norm_ge_two ht
    linarith
  · unfold criticalSq
    split_ifs with h9 h17 h37 h101
    · obtain ⟨a, b, ht, hR, hdist⟩ := hbl 0 (by norm_num) (by norm_num)
      have hlt : a ^ 2 + b ^ 2 < 9 := nat_sq_add_sq_lt hR (by norm_num; exact h9)
      have hb : 1 ≤ b := by
        by_contra hb0
        have hb_eq : b = 0 := by omega
        subst hb_eq
        have ha := tree_a_ge_three_of_b_zero ht
        nlinarith
      have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
      nlinarith
    · obtain ⟨a, b, ht, hR, hdist⟩ := hbl (1 / 5) (by norm_num) (by norm_num)
      have hlt : a ^ 2 + b ^ 2 < 17 := nat_sq_add_sq_lt hR (by norm_num; exact h17)
      have hgap : (9 : ℝ) ≤ ((a : ℝ) - 5 * (b : ℝ)) ^ 2 := by
        exact_mod_cast tree_gap_five ht hlt
      nlinarith
    · obtain ⟨a, b, ht, hR, hdist⟩ := hbl (1 / 7) (by norm_num) (by norm_num)
      have hlt : a ^ 2 + b ^ 2 < 37 := nat_sq_add_sq_lt hR (by norm_num; exact h37)
      have hgap : (9 : ℝ) ≤ ((a : ℝ) - 7 * (b : ℝ)) ^ 2 := by
        exact_mod_cast tree_gap_seven ht hlt
      nlinarith
    · obtain ⟨a, b, ht, hR, hdist⟩ := hbl (1 / 9) (by norm_num) (by norm_num)
      have hlt : a ^ 2 + b ^ 2 < 101 := nat_sq_add_sq_lt hR (by norm_num; exact h101)
      have hgap : (9 : ℝ) ≤ ((a : ℝ) - 9 * (b : ℝ)) ^ 2 := by
        exact_mod_cast tree_gap_nine ht hlt
      nlinarith
    · obtain ⟨a, b, ht, _, hdist⟩ := hbl (1 / 3) (by norm_num) (by norm_num)
      have hne : (a : ℤ) - 3 * (b : ℤ) ≠ 0 := by
        intro heq
        apply tree_not_three_mul ht
        omega
      have hgap_z : (1 : ℤ) ≤ ((a : ℤ) - 3 * (b : ℤ)) ^ 2 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      have hgap : (1 : ℝ) ≤ ((a : ℝ) - 3 * (b : ℝ)) ^ 2 := by
        exact_mod_cast hgap_z
      nlinarith

private lemma dist_le_of_le {a b : ℕ} {c r t : ℝ} (hc : c ≤ r ^ 2)
    (h : ((a : ℝ) * t - b) ^ 2 ≤ c * (1 + t ^ 2)) :
    ((a : ℝ) * t - b) ^ 2 ≤ r ^ 2 * (1 + t ^ 2) :=
  h.trans (mul_le_mul_of_nonneg_right hc (by positivity))

private lemma cover_ge_one_third {R r t : ℝ}
    (hR : 5 ≤ R ^ 2) (hr : 1 / 10 ≤ r ^ 2) (ht0 : 1 / 3 ≤ t) (ht1 : t ≤ 1) :
    ∃ a b : ℕ, tree a b ∧ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ R ^ 2 ∧
      ((a : ℝ) * t - b) ^ 2 ≤ r ^ 2 * (1 + t ^ 2) := by
  by_cases h23 : t ≤ 2 / 3
  · refine ⟨2, 1, tree_2_1, by norm_num; linarith, dist_le_of_le hr ?_⟩
    push_cast
    have hprod : 0 ≤ (t - 1 / 3) * (2 / 3 - t) := by nlinarith
    nlinarith
  · refine ⟨1, 1, tree_1_1, by norm_num; linarith, dist_le_of_le hr ?_⟩
    push_cast
    have hprod : 0 ≤ (t - 2 / 3) * (1 - t) := by nlinarith
    nlinarith

private lemma cover_one_fifth_to_one_third {R r t : ℝ}
    (hR : 17 ≤ R ^ 2) (hr : 1 / 10 ≤ r ^ 2) (ht0 : 1 / 5 ≤ t) (ht1 : t ≤ 1 / 3) :
    ∃ a b : ℕ, tree a b ∧ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ R ^ 2 ∧
      ((a : ℝ) * t - b) ^ 2 ≤ r ^ 2 * (1 + t ^ 2) := by
  refine ⟨4, 1, tree_4_1, by norm_num; linarith, dist_le_of_le hr ?_⟩
  push_cast
  have hprod : 0 ≤ (t - 1 / 5) * (1 / 3 - t) := by nlinarith
  nlinarith

private lemma imp_blocked {R r : ℝ} (hR2 : 2 ≤ R ^ 2) (hcrit : criticalSq (R ^ 2) ≤ r ^ 2) :
    blocked R r := by
  intro t ht0 ht1
  unfold criticalSq at hcrit
  split_ifs at hcrit with h9 h17 h37 h101
  · refine ⟨1, 1, tree_1_1, by norm_num; linarith, dist_le_of_le hcrit ?_⟩
    push_cast
    nlinarith
  · push Not at h9
    by_cases h15 : t ≤ 1 / 5
    · refine ⟨3, 0, tree_3_0, by norm_num; linarith, dist_le_of_le hcrit ?_⟩
      push_cast
      nlinarith
    · by_cases h13 : t ≤ 1 / 3
      · refine ⟨2, 1, tree_2_1, by norm_num; linarith, dist_le_of_le hcrit ?_⟩
        push_cast
        have hprod : 0 ≤ (t - 1 / 5) * (1 / 3 - t) := by nlinarith
        nlinarith
      · exact cover_ge_one_third (by linarith) (by linarith) (by linarith) ht1
  · push Not at h9 h17
    by_cases h17t : t ≤ 1 / 7
    · refine ⟨3, 0, tree_3_0, by norm_num; linarith, dist_le_of_le hcrit ?_⟩
      push_cast
      nlinarith
    · by_cases h13 : t ≤ 1 / 3
      · refine ⟨4, 1, tree_4_1, by norm_num; linarith, dist_le_of_le hcrit ?_⟩
        push_cast
        have hprod : 0 ≤ (t - 1 / 7) * (1 / 3 - t) := by nlinarith
        nlinarith
      · exact cover_ge_one_third (by linarith) (by linarith) (by linarith) ht1
  · push Not at h9 h17 h37
    by_cases h19 : t ≤ 1 / 9
    · refine ⟨3, 0, tree_3_0, by norm_num; linarith, dist_le_of_le hcrit ?_⟩
      push_cast
      nlinarith
    · by_cases h15 : t ≤ 1 / 5
      · refine ⟨6, 1, tree_6_1, by norm_num; linarith, dist_le_of_le hcrit ?_⟩
        push_cast
        have hprod : 0 ≤ (t - 1 / 9) * (1 / 5 - t) := by nlinarith
        nlinarith
      · by_cases h13 : t ≤ 1 / 3
        · exact cover_one_fifth_to_one_third (by linarith) (by linarith) (by linarith) h13
        · exact cover_ge_one_third (by linarith) (by linarith) (by linarith) ht1
  · push Not at h9 h17 h37 h101
    by_cases h110 : t ≤ 1 / 10
    · refine ⟨3, 0, tree_3_0, by norm_num; linarith, dist_le_of_le hcrit ?_⟩
      push_cast
      nlinarith
    · by_cases h18 : t ≤ 1 / 8
      · refine ⟨10, 1, tree_10_1, by norm_num; linarith, dist_le_of_le hcrit ?_⟩
        push_cast
        have hprod : 0 ≤ (t - 1 / 10) * (1 / 8 - t) := by nlinarith
        nlinarith
      · by_cases h15 : t ≤ 1 / 5
        · refine ⟨6, 1, tree_6_1, by norm_num; linarith, dist_le_of_le hcrit ?_⟩
          push_cast
          have hprod : 0 ≤ (t - 1 / 8) * (1 / 5 - t) := by nlinarith
          nlinarith
        · by_cases h13 : t ≤ 1 / 3
          · exact cover_one_fifth_to_one_third (by linarith) (by linarith) (by linarith) h13
          · exact cover_ge_one_third (by linarith) (by linarith) (by linarith) ht1

end MO483584

theorem OMA.solution : type_of% @OMA.S_mo_483584.main := by
  intro R r _ _
  exact ⟨MO483584.blocked_imp, fun ⟨hR2, hcrit⟩ => MO483584.imp_blocked hR2 hcrit⟩
