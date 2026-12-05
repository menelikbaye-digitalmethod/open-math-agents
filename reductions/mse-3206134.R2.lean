import OMAStatements.S_mse_3206134
import Mathlib

namespace OMA.R_mse_3206134_R2

open Finset OMA.S_mse_3206134

def H1 : Prop := ∀ length value : ℕ, 6 ≤ length → 0 < value → IsPalindrome value →
  let center := sInf {root : ℕ | 2 ^ length * value < root ^ length}
  ∀ first ∈ value.divisors, 2 * first < center → first * (center - first) ∣ value →
    length - 1 ∣ center - 2 * first → (center - 2 * first - 1) ^ 2 < 4 * first →
    (∏ index ∈ range length, (first + index * ((center - 2 * first) / (length - 1)))) ≠ value

def H2 : Prop := ∀ length step : ℕ, 6 ≤ length → 0 < step → ∀ first : ℕ, 0 < first →
  4 * first ≤ ((length - 1) * step - 1) ^ 2 →
  ¬ IsPalindrome (∏ index ∈ range length, (first + index * step))

private theorem pair_upper (first left right : ℕ) :
    (2 * (first + left)) * (2 * (first + right)) ≤ (2 * first + (left + right)) ^ 2 := by
  have over_int : (2 * ((first : ℤ) + left)) * (2 * ((first : ℤ) + right)) ≤
      (2 * (first : ℤ) + ((left : ℤ) + right)) ^ 2 := by
    nlinarith only [sq_nonneg ((left : ℤ) - right)]
  exact_mod_cast over_int

private theorem pair_lower (first left right predecessor : ℕ)
    (parts : left + right = predecessor + 1) (narrow : predecessor ^ 2 < 4 * first) :
    (2 * first + predecessor) ^ 2 < (2 * (first + left)) * (2 * (first + right)) := by
  calc
    (2 * first + predecessor) ^ 2 = 4 * first ^ 2 + 4 * first * predecessor + predecessor ^ 2 := by ring
    _ < 4 * first ^ 2 + 4 * first * predecessor + 4 * first := by omega
    _ = 4 * first * (first + (left + right)) := by rw [parts]; ring
    _ ≤ (2 * (first + left)) * (2 * (first + right)) := by nlinarith only [Nat.zero_le (left * right)]

theorem center_bracket (length first step : ℕ) (long : 2 ≤ length)
    (first_pos : 0 < first) (step_pos : 0 < step)
    (narrow : ((length - 1) * step - 1) ^ 2 < 4 * first) :
    let center := 2 * first + (length - 1) * step
    let scaled := 2 ^ length * ∏ index ∈ range length, (first + index * step)
    (center - 1) ^ length < scaled ∧ scaled < center ^ length := by
  let span := (length - 1) * step
  let center := 2 * first + span
  let scaled := 2 ^ length * ∏ index ∈ range length, (first + index * step)
  let factor (index : ℕ) := 2 * (first + index * step)
  let paired (index : ℕ) := factor index * factor (length - 1 - index)
  have span_pos : 0 < span := Nat.mul_pos (by omega) step_pos
  have split (index : ℕ) (hi : index ∈ range length) :
      index * step + (length - 1 - index) * step = span := by
    have within := mem_range.mp hi
    rw [← Nat.add_mul, show index + (length - 1 - index) = length - 1 by omega]
  have lower (index : ℕ) (hi : index ∈ range length) : (center - 1) ^ 2 < paired index := by
    have parts := split index hi
    have pred : center - 1 = 2 * first + (span - 1) := by dsimp only [center]; omega
    rw [pred]
    exact pair_lower first _ _ (span - 1) (by omega) narrow
  have upper (index : ℕ) (hi : index ∈ range length) : paired index ≤ center ^ 2 := by
    dsimp only [paired, factor, center]
    rw [← split index hi]
    exact pair_upper first _ _
  have strict : paired 0 < center ^ 2 := by
    change 2 * (first + 0 * step) * (2 * (first + (length - 1 - 0) * step)) < center ^ 2
    simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
    change 2 * first * (2 * (first + span)) < (2 * first + span) ^ 2
    have square_pos : 0 < span ^ 2 := by positivity
    nlinarith only [square_pos]
  have doubled : ∏ index ∈ range length, factor index = scaled := by
    simp only [factor, scaled, prod_mul_distrib, prod_const, card_range]
  have pairs : ∏ index ∈ range length, paired index = scaled ^ 2 := by
    change (∏ index ∈ range length, factor index * factor (length - 1 - index)) = scaled ^ 2
    rw [prod_mul_distrib, prod_range_reflect, doubled, pow_two]
  have zero_mem : 0 ∈ range length := mem_range.mpr (by omega)
  have previous_pos : 0 < center - 1 := by dsimp only [center]; omega
  have lower_product := prod_lt_prod_of_nonempty (s := range length)
    (f := fun _ => (center - 1) ^ 2) (g := paired) (fun _ _ => by positivity) lower ⟨0, zero_mem⟩
  have upper_product := prod_lt_prod (s := range length) (f := paired) (g := fun _ => center ^ 2)
    (fun index _ => by dsimp [paired, factor]; positivity) upper ⟨0, zero_mem, strict⟩
  have exchange (base : ℕ) : (base ^ 2) ^ length = (base ^ length) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 length]
  rw [prod_const, card_range, exchange, pairs] at lower_product
  rw [pairs, prod_const, card_range, exchange] at upper_product
  change (center - 1) ^ length < scaled ∧ scaled < center ^ length
  constructor
  · by_contra! contrary
    exact (not_le_of_gt lower_product) (Nat.pow_le_pow_left contrary 2)
  · by_contra! contrary
    exact (not_le_of_gt upper_product) (Nat.pow_le_pow_left contrary 2)

theorem main : H1 → H2 → type_of% @OMA.S_mse_3206134.main := by
  intro recovered bounded length first step long first_pos step_pos palindrome
  by_cases wide : 4 * first ≤ ((length - 1) * step - 1) ^ 2
  · exact bounded length step long step_pos first first_pos wide palindrome
  let span := (length - 1) * step
  let center := 2 * first + span
  let value := ∏ index ∈ range length, (first + index * step)
  have span_pos : 0 < span := Nat.mul_pos (by omega) step_pos
  have value_pos : 0 < value := prod_pos fun index _ => by positivity
  have narrow : (span - 1) ^ 2 < 4 * first := lt_of_not_ge wide
  obtain ⟨below, above⟩ := center_bracket length first step (by omega) first_pos step_pos narrow
  change (center - 1) ^ length < 2 ^ length * value at below
  change 2 ^ length * value < center ^ length at above
  let candidates := {root : ℕ | 2 ^ length * value < root ^ length}
  have center_mem : center ∈ candidates := above
  have recover : sInf candidates = center := by
    refine le_antisymm (Nat.sInf_le center_mem) ?_
    have threshold := Nat.sInf_mem (show candidates.Nonempty from ⟨center, center_mem⟩)
    change 2 ^ length * value < (sInf candidates) ^ length at threshold
    by_contra! smaller
    have limit : sInf candidates ≤ center - 1 := by omega
    exact (not_lt_of_ge ((Nat.pow_le_pow_left limit length).trans below.le)) threshold
  have subset : ({0, length - 1} : Finset ℕ) ⊆ range length := by
    intro index hi
    simp only [mem_insert, mem_singleton] at hi
    apply mem_range.mpr
    omega
  have endpoint_dvd : first * (first + span) ∣ value := by
    have distinct : 0 ≠ length - 1 := by omega
    simpa [value, span, distinct] using
      (prod_dvd_prod_of_subset {0, length - 1} (range length) (fun index => first + index * step) subset)
  have first_dvd : first ∣ value := (show first ∣ first * (first + span) from ⟨_, rfl⟩).trans endpoint_dvd
  have right_end : center - first = first + span := by dsimp only [center]; omega
  have diameter : center - 2 * first = span := by dsimp only [center]; omega
  have gap : span / (length - 1) = step := Nat.mul_div_cancel_left step (by omega)
  have check := recovered length value long value_pos palindrome
  change ∀ first ∈ value.divisors, 2 * first < sInf candidates → first * (sInf candidates - first) ∣ value →
    length - 1 ∣ sInf candidates - 2 * first → (sInf candidates - 2 * first - 1) ^ 2 < 4 * first →
    (∏ index ∈ range length, (first + index * ((sInf candidates - 2 * first) / (length - 1)))) ≠ value at check
  rw [recover] at check
  have impossible := check first (Nat.mem_divisors.mpr ⟨first_dvd, value_pos.ne'⟩)
    (by dsimp only [center]; omega) (by simpa only [right_end] using endpoint_dvd)
    (by rw [diameter]; exact ⟨step, rfl⟩) (by simpa only [diameter] using narrow)
  rw [diameter, gap] at impossible
  exact impossible rfl

end OMA.R_mse_3206134_R2
