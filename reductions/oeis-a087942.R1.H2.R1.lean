import OMAReductions.R_oeis_a087942_R1

-- Reduction oeis-a087942.R1.H2.R1 of step oeis-a087942.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a087942_R1_H2_R1

open ArithmeticFunction
open scoped BigOperators

/-- A lower bound for the von Mangoldt convolution on large even integers. -/
def H1 : Prop :=
  ∀ m : ℕ, Even m → 10 ^ 12 ≤ m →
    (m : ℝ) / 2 ≤ ∑ a ∈ Finset.range (m + 1), Λ a * Λ (m - a)

/-- An upper bound from counting proper prime powers. -/
def H2 : Prop :=
  ∀ m : ℕ, 10 ^ 12 ≤ m →
    2 * (((Finset.range (m + 1)).filter
      (fun a => IsPrimePow a ∧ ¬ a.Prime)).card : ℝ) *
        Real.log (m : ℝ) ^ 2 < (m : ℝ) / 2

/-- A bounded check of prime complements up to the midpoint. -/
def H3 : Prop :=
  ∀ m : ℕ, Even m → 4 ≤ m → m < 10 ^ 12 →
    ∃ a ∈ Finset.range (m / 2 + 1), a.Prime ∧ (m - a).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a087942_R1.H2 := by
  intro hconv hpowers hsmall m hm hm4
  rcases lt_or_ge m (10 ^ 12) with hsmall_m | hlarge
  · obtain ⟨a, ha, hap, hbp⟩ := hsmall m hm hm4 hsmall_m
    have ha' := Finset.mem_range.mp ha
    exact ⟨a, m - a, hap, hbp, by omega⟩
  by_contra hno
  let bad := (Finset.range (m + 1)).filter (fun a => IsPrimePow a ∧ ¬ a.Prime)
  let allowance (a : ℕ) : ℝ := if a ∈ bad then Real.log (m : ℝ) ^ 2 else 0
  have hlog : 0 ≤ Real.log (m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hweight (a : ℕ) (ha : a ≤ m) : Λ a ≤ Real.log (m : ℝ) := by
    by_cases ha0 : a = 0
    · simpa [ha0] using hlog
    · exact vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero ha0)) (by exact_mod_cast ha))
  have hallowance (a : ℕ) : 0 ≤ allowance a := by
    unfold allowance
    split_ifs <;> positivity
  have hpoint (a : ℕ) (ha : a ∈ Finset.range (m + 1)) :
      Λ a * Λ (m - a) ≤ allowance a + allowance (m - a) := by
    by_cases hz : Λ a * Λ (m - a) = 0
    · rw [hz]
      exact add_nonneg (hallowance a) (hallowance (m - a))
    have ham := Finset.mem_range.mp ha
    have haPow : IsPrimePow a :=
      vonMangoldt_ne_zero_iff.mp (fun h => hz (by rw [h, zero_mul]))
    have hbPow : IsPrimePow (m - a) :=
      vonMangoldt_ne_zero_iff.mp (fun h => hz (by rw [h, mul_zero]))
    have hmul : Λ a * Λ (m - a) ≤ Real.log (m : ℝ) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul (hweight a (by omega)) (hweight (m - a) (Nat.sub_le m a))
        vonMangoldt_nonneg hlog
    by_cases hap : a.Prime
    · have hbp : ¬ (m - a).Prime := fun hp => hno ⟨a, m - a, hap, hp, by omega⟩
      have hbBad : m - a ∈ bad :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbPow, hbp⟩
      change Λ a * Λ (m - a) ≤ allowance a + (if m - a ∈ bad then _ else _)
      rw [if_pos hbBad]
      exact hmul.trans (le_add_of_nonneg_left (hallowance a))
    · have haBad : a ∈ bad := Finset.mem_filter.mpr ⟨ha, haPow, hap⟩
      change Λ a * Λ (m - a) ≤ (if a ∈ bad then _ else _) + allowance (m - a)
      rw [if_pos haBad]
      exact hmul.trans (le_add_of_nonneg_right (hallowance (m - a)))
  have hreflect :
      (∑ a ∈ Finset.range (m + 1), allowance (m - a)) =
        ∑ a ∈ Finset.range (m + 1), allowance a := by
    simpa using Finset.sum_range_reflect allowance (m + 1)
  have hsum : (∑ a ∈ Finset.range (m + 1), allowance a) =
      (bad.card : ℝ) * Real.log (m : ℝ) ^ 2 := by
    unfold allowance
    rw [← Finset.sum_filter]
    have hf : (Finset.range (m + 1)).filter (fun a => a ∈ bad) = bad := by
      ext a
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun ha => ⟨Finset.filter_subset _ _ ha, ha⟩⟩
    rw [hf]
    simp [nsmul_eq_mul]
  have hupper : (∑ a ∈ Finset.range (m + 1), Λ a * Λ (m - a)) < (m : ℝ) / 2 := by
    calc
      (∑ a ∈ Finset.range (m + 1), Λ a * Λ (m - a)) ≤
          ∑ a ∈ Finset.range (m + 1), (allowance a + allowance (m - a)) :=
        Finset.sum_le_sum hpoint
      _ = 2 * (bad.card : ℝ) * Real.log (m : ℝ) ^ 2 := by
        rw [Finset.sum_add_distrib, hreflect, hsum]
        ring
      _ < (m : ℝ) / 2 := hpowers m hlarge
  exact (not_lt_of_ge (hconv m hm hlarge)) hupper

end OMA.R_oeis_a087942_R1_H2_R1
