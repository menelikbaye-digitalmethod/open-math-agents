import OMAStatements.S_oeis_a269469

/-!
# A269469 by inclusion–exclusion

For an alphabet of size m, subtract the three constant-triple events and the
event that positions 1, 2, 4, 5 agree. The only overlaps not forcing all five
letters equal are the constant four-letter prefix and suffix. Inclusion–exclusion
therefore gives m^5 - 3*m^3 + m^2 + m. With m = n+1 this is the stated quintic;
its sixth difference and coefficientwise multiplication give the other clauses.
-/

namespace A269469InclusionExclusion

open Finset OMA.S_oeis_a269469

theorem good_indicator {α : Type*} [DecidableEq α] (a b c d e : α) :
    (if (a = b ∧ b = c) ∨ (b = c ∧ c = d) ∨ (c = d ∧ d = e) ∨
      (a = b ∧ a = d ∧ d = e) then (0 : ℤ) else 1) =
    1 - (if b = a ∧ c = a then 1 else 0)
      - (if c = b ∧ d = b then 1 else 0)
      - (if d = c ∧ e = c then 1 else 0)
      - (if b = a ∧ d = a ∧ e = a then 1 else 0)
      + (if b = a ∧ c = a ∧ d = a then 1 else 0)
      + (if c = b ∧ d = b ∧ e = b then 1 else 0)
      + (if b = a ∧ c = a ∧ d = a ∧ e = a then 1 else 0) := by
  grind

theorem total (n : ℕ) :
    (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
      ∑ d : Fin (n + 1), ∑ e : Fin (n + 1),
      if (a = b ∧ b = c) ∨ (b = c ∧ c = d) ∨ (c = d ∧ d = e) ∨
        (a = b ∧ a = d ∧ d = e) then (0 : ℤ) else 1) =
    ((n : ℤ) + 1)^5 - 3 * (n + 1)^3 + (n + 1)^2 + (n + 1) := by
  simp only [good_indicator, sum_sub_distrib, sum_add_distrib]
  simp [ite_and, Finset.sum_ite_irrel]
  ring

theorem count_eq (n : ℕ) :
    (count n : ℤ) = ((n : ℤ) + 1)^5 - 3 * (n + 1)^3 + (n + 1)^2 + (n + 1) := by
  classical
  unfold count
  rw [Finset.card_filter]
  push_cast
  simp only [Fintype.sum_prod_type]
  rw [← total n]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  by_cases h : bad (a, b, c, d, e) <;> simp_all [bad]

theorem terms_eq (j : ℕ) :
    terms j = (j : ℤ)^5 + 5*j^4 + 7*j^3 + 2*j^2 - j := by
  cases j with
  | zero => rfl
  | succ k => rw [terms, count_eq]; push_cast; ring

open PowerSeries in
theorem gf : ((1 : PowerSeries ℤ) - X)^6 * PowerSeries.mk terms =
    (2*X * (7 + 45*X + 9*X^2 - X^3) : PowerSeries ℤ) := by
  have e1 : ((1 - X)^6 : PowerSeries ℤ) =
      1 - C 6 * X^1 + C 15 * X^2 - C 20 * X^3 + C 15 * X^4 - C 6 * X^5 + X^6 := by
    simp only [map_ofNat, pow_one]; ring
  have e2 : (2*X * (7 + 45*X + 9*X^2 - X^3) : PowerSeries ℤ) =
      C 14 * X^1 + C 90 * X^2 + C 18 * X^3 - C 2 * X^4 := by
    simp only [map_ofNat, pow_one]; ring
  rw [e1, e2]
  ext k
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul,
    coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge k 6 with hk | hk
  · interval_cases k <;> norm_num [terms_eq]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
    simp (disch := omega) [terms_eq, Nat.add_sub_assoc]
    ring

end A269469InclusionExclusion

theorem OMA.solution : type_of% @OMA.S_oeis_a269469.main := by
  refine ⟨?_, ?_, A269469InclusionExclusion.gf⟩ <;>
    intro n <;> simp only [A269469InclusionExclusion.terms_eq] <;> push_cast <;> ring
