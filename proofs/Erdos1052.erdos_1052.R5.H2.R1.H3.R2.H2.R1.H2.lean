import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H2_R1
import Mathlib

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- The distinct prime divisors congruent to one modulo twice the exponent.
In these ten cases the respective counts are 1, 1, 1, 1, 2, 1, 1, 1, 2, 1. -/
private theorem primitive_divisor_count {a : ℕ} (ha : 10 ≤ a) (ha' : a ≤ 19) :
    ((2 ^ a + 1).primeFactors.filter (fun p => 2 * a ∣ p - 1)).card ≤ 2 := by
  interval_cases a <;> decide +kernel

open Finset

private theorem product_upper_idx {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℕ) {t : ℚ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hS : ∀ p ∈ S, ((f p : ℚ)⁻¹) ≤ t) :
    (∏ p ∈ S, (1 + (f p : ℚ)⁻¹)) ≤ 1 + ((2 : ℚ)^S.card - 1) * t := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have hfactor : 1 + (f x : ℚ)⁻¹ ≤ 1 + t := by
      have := hS x (by simp)
      linarith
    have hrest := ih (fun y hy => hS y (Finset.mem_insert_of_mem hy))
    have hpow : 0 ≤ (2 : ℚ)^S.card - 1 := by
      exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    calc
      _ ≤ (1 + t) * (1 + ((2 : ℚ)^S.card - 1) * t) :=
        mul_le_mul hfactor hrest (Finset.prod_nonneg fun _ _ => by positivity) (by linarith)
      _ ≤ _ := by
        rw [pow_succ]
        nlinarith only [mul_nonneg hpow (mul_nonneg ht (sub_nonneg.mpr ht1))]

private theorem small_factor_idx {α : Type*} [DecidableEq α]
    {c : ℚ} (hc : 1 < c) (k : ℕ) :
    ∃ B : ℕ, ∀ (S : Finset α) (f : α → ℕ), S.card ≤ k →
      (∏ p ∈ S, (1 + (f p : ℚ)⁻¹)) = c → ∃ x ∈ S, f x ≤ B := by
  have hc0 : 0 < c - 1 := by linarith
  obtain ⟨b, hb⟩ := exists_nat_gt ((2 : ℚ)^k / (c - 1))
  have hB : ((2 : ℚ)^k / (c - 1)) < (b + 1 : ℕ) := by
    push_cast
    linarith
  have hB0 : (0 : ℚ) < (b + 1 : ℕ) := by positivity
  have hB1 : (1 : ℚ) ≤ (b + 1 : ℕ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le b))
  have hcut : (2 : ℚ)^k * ((b + 1 : ℕ) : ℚ)⁻¹ < c - 1 := by
    rw [← div_eq_mul_inv]
    exact (div_lt_iff₀ hB0).2 (by
      simpa [mul_comm] using (div_lt_iff₀ hc0).1 hB)
  refine ⟨b + 1, ?_⟩
  intro S f hcard heq
  by_contra! hnone
  let t : ℚ := ((b + 1 : ℕ) : ℚ)⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr hB0.le
  have ht1 : t ≤ 1 := by simpa [t] using (inv_anti₀ (by norm_num : (0 : ℚ) < 1) hB1)
  have hS (x : α) (hx : x ∈ S) : (f x : ℚ)⁻¹ ≤ t :=
    inv_anti₀ hB0 (by exact_mod_cast (hnone x hx).le)
  have hpow : (2 : ℚ)^S.card ≤ (2 : ℚ)^k := pow_le_pow_right₀ (by norm_num) hcard
  have hprod := product_upper_idx S f ht ht1 hS
  rw [heq] at hprod
  change (2 : ℚ)^k * t < c - 1 at hcut
  linarith [mul_le_mul_of_nonneg_right hpow ht]

private theorem finite_abundancy_product_idx {α : Type*} [DecidableEq α]
    (k : ℕ) (c : ℚ) :
    ∃ B : ℕ, ∀ (S : Finset α) (f : α → ℕ), S.card ≤ k →
      (∀ p ∈ S, 0 < f p) →
      (∏ p ∈ S, (1 + (f p : ℚ)⁻¹)) = c → ∀ p ∈ S, f p ≤ B := by
  classical
  induction k generalizing c with
  | zero =>
    refine ⟨0, ?_⟩
    intro S f hcard _ _ p hp
    have hne := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  | succ k ih =>
    by_cases hc : 1 < c
    · obtain ⟨B, hB⟩ := small_factor_idx (α := α) hc (k + 1)
      choose bound hbound using (fun x : ℕ => @ih (c / (1 + (x : ℚ)⁻¹)))
      refine ⟨max B ((Finset.range (B + 1)).sup bound), ?_⟩
      intro S f hcard hpositive hproduct p hp
      obtain ⟨q, hq, hqB⟩ := hB S f hcard hproduct
      by_cases hpq : p = q
      · subst p
        exact hqB.trans (le_max_left _ _)
      · have hc' : (S.erase q).card ≤ k := by
          rw [Finset.card_erase_of_mem hq]
          omega
        have hproduct' : (∏ y ∈ S.erase q, (1 + (f y : ℚ)⁻¹)) =
            c / (1 + (f q : ℚ)⁻¹) := by
          apply (eq_div_iff (by positivity)).2
          rw [mul_comm, Finset.mul_prod_erase S (fun y : α => 1 + (f y : ℚ)⁻¹) hq, hproduct]
        have hp' := hbound (f q) (S.erase q) f hc'
          (fun y hy => hpositive y (Finset.mem_of_mem_erase hy)) hproduct'
          p (Finset.mem_erase.mpr ⟨hpq, hp⟩)
        have hfrange : f q ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
        exact hp'.trans ((Finset.le_sup (f := bound) hfrange).trans (le_max_right _ _))
    · refine ⟨0, ?_⟩
      intro S f hcard hpositive hproduct p hp
      have hrest : (1 : ℚ) ≤ ∏ x ∈ S.erase p, (1 + (f x : ℚ)⁻¹) :=
        Finset.one_le_prod (fun x _ => le_add_of_nonneg_right (by positivity))
      have hinv : 0 < (f p : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast hpositive p hp)
      have hfactor : 1 < 1 + (f p : ℚ)⁻¹ := by linarith
      have hstrict := hfactor.trans_le (le_mul_of_one_le_right (by positivity) hrest)
      rw [Finset.mul_prod_erase S (fun y : α => 1 + (f y : ℚ)⁻¹) hp, hproduct] at hstrict
      exact (hc hstrict).elim

private lemma prod_ratio_two (s : Finset ℕ) (x : ℕ → ℕ) (hx : ∀ p ∈ s, 0 < x p)
    (heq : (∏ p ∈ s, (1 + x p)) = 2 * (∏ p ∈ s, x p)) :
    (∏ p ∈ s, (1 + (x p : ℚ)⁻¹)) = 2 := by
  classical
  have hpos (p : ℕ) (hp : p ∈ s) : 0 < (x p : ℚ) := by exact_mod_cast hx p hp
  have hnz (p : ℕ) (hp : p ∈ s) : (x p : ℚ) ≠ 0 := ne_of_gt (hpos p hp)
  have hnonzero : (∏ p ∈ s, (x p : ℚ)) ≠ 0 := ne_of_gt (Finset.prod_pos (fun p hp => hpos p hp))
  have hcast : (∏ p ∈ s, ((1 + x p : ℕ) : ℚ)) = (2 : ℚ) * (∏ p ∈ s, (x p : ℚ)) := by
    exact_mod_cast heq
  have hmul : (∏ p ∈ s, (1 + (x p : ℚ)⁻¹)) * (∏ p ∈ s, (x p : ℚ)) =
      (∏ p ∈ s, ((1 + x p : ℕ) : ℚ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    norm_num [hnz p hp]
    field_simp [hnz p hp]
    ring
  rw [hcast] at hmul
  exact (mul_right_cancel₀ hnonzero (by simpa [mul_assoc] using hmul))

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H2_R1.H2 := by
  classical
  unfold OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H2_R1.H2
  intro k
  obtain ⟨B, hB⟩ := @finite_abundancy_product_idx ℕ _ k 2
  refine ⟨B, ?_⟩
  intro S hcard x hxpos heq p hp
  exact hB S x hcard hxpos (prod_ratio_two S x hxpos heq) p hp