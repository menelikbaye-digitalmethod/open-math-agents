import OMAStatements.S_mo_306341
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_306341.main := by
  intro n a α hα hα1 ha
  -- tangent line bound for t ↦ t ^ r, r ≥ 1
  have tangent : ∀ X Y r : ℝ, 0 ≤ X → 0 < Y → 1 ≤ r →
      Y ^ r + r * Y ^ (r - 1) * (X - Y) ≤ X ^ r := by
    intro X Y r hX hY hr
    have hb := one_add_mul_self_le_rpow_one_add (s := X / Y - 1)
      (by have : 0 ≤ X / Y := div_nonneg hX hY.le; linarith) hr
    rw [show 1 + (X / Y - 1) = X / Y by ring, Real.div_rpow hX hY.le] at hb
    have hYr : 0 < Y ^ r := Real.rpow_pos_of_pos hY r
    rw [le_div_iff₀ hYr] at hb
    have h1 : Y ^ (r - 1) = Y ^ r / Y := Real.rpow_sub_one hY.ne' r
    rw [h1]
    have e : Y ^ r + r * (Y ^ r / Y) * (X - Y) = (1 + r * (X / Y - 1)) * Y ^ r := by
      field_simp
    rw [e]; exact hb
  -- key two-term inequality
  have core : ∀ p q x y : ℝ, 1 ≤ q → q ≤ p → 0 ≤ x → 0 ≤ y →
      ((1 ≤ y ∧ y ≤ x) ∨ (x ≤ y ∧ y ≤ 1)) →
      0 ≤ q * x ^ p - p * x ^ q + p * y ^ q - q * y ^ p := by
    intro p q x y hq hqp hx hy hcase
    have hq0 : 0 < q := by linarith
    set r := p / q with hr
    have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hq0]; linarith
    have hpqr : p = q * r := by rw [hr]; field_simp
    have hxp : x ^ p = (x ^ q) ^ r := by rw [hpqr, Real.rpow_mul hx]
    have hyp : y ^ p = (y ^ q) ^ r := by rw [hpqr, Real.rpow_mul hy]
    rw [hxp, hyp, hpqr]
    set X := x ^ q with hXd
    set Y := y ^ q with hYd
    have hX : 0 ≤ X := Real.rpow_nonneg hx q
    -- reduce to X ^ r - Y ^ r ≥ r * (X - Y)
    suffices h : r * (X - Y) ≤ X ^ r - Y ^ r by nlinarith
    rcases hcase with ⟨hy1, hyx⟩ | ⟨hxy, hy1⟩
    · have hY1 : 1 ≤ Y := Real.one_le_rpow hy1 hq0.le
      have hYX : Y ≤ X := Real.rpow_le_rpow hy hyx hq0.le
      have hT := tangent X Y r hX (by linarith) hr1
      have hYr1 : 1 ≤ Y ^ (r - 1) := Real.one_le_rpow hY1 (by linarith)
      have : r * (X - Y) ≤ r * Y ^ (r - 1) * (X - Y) := by
        have h0 : 0 ≤ (Y ^ (r - 1) - 1) * (X - Y) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      linarith
    · rcases hy.lt_or_eq with hy0 | hy0
      · have hYpos : 0 < Y := Real.rpow_pos_of_pos hy0 q
        have hY1 : Y ≤ 1 := Real.rpow_le_one hy hy1 hq0.le
        have hXY : X ≤ Y := Real.rpow_le_rpow hx hxy hq0.le
        have hT := tangent X Y r hX hYpos hr1
        have hYr1 : Y ^ (r - 1) ≤ 1 := Real.rpow_le_one hYpos.le hY1 (by linarith)
        have : r * (X - Y) ≤ r * Y ^ (r - 1) * (X - Y) := by
          have h0 : 0 ≤ (1 - Y ^ (r - 1)) * (Y - X) := mul_nonneg (by linarith) (by linarith)
          nlinarith
        linarith
      · have hx0 : x = 0 := by linarith
        have hX0 : X = 0 := by rw [hXd, hx0, Real.zero_rpow hq0.ne']
        have hY0 : Y = 0 := by rw [hYd, ← hy0, Real.zero_rpow hq0.ne']
        rw [hX0, hY0, Real.zero_rpow (by linarith)]
        simp
  have ha0 : ∀ i, 0 ≤ a i := by
    intro i; rcases ha with ⟨_, h⟩ | ⟨_, h⟩
    · linarith [h i]
    · exact (h i).1
  let f : Fin n → Fin n → ℝ := fun i j => α j * a i ^ α i - α i * a i ^ α j
  have hle : ∀ i j, i ≤ j → 0 ≤ f i j + f j i := by
    intro i j hij
    have := core (α i) (α j) (a i) (a j) (hα1 j) (hα hij) (ha0 i) (ha0 j) (by
      rcases ha with ⟨hm, h⟩ | ⟨hm, h⟩
      · exact Or.inl ⟨h j, hm hij⟩
      · exact Or.inr ⟨hm hij, (h j).2⟩)
    simp only [f]; linarith
  have hpair : ∀ i j, 0 ≤ f i j + f j i := by
    intro i j
    rcases le_total i j with h | h
    · exact hle i j h
    · rw [add_comm]; exact hle j i h
  have hsym : ∑ i, ∑ j, f i j = ∑ i, ∑ j, f j i := Finset.sum_comm
  have hsum : 0 ≤ ∑ i, ∑ j, f i j := by
    have h2 : 0 ≤ ∑ i, ∑ j, (f i j + f j i) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hpair i j
    simp only [Finset.sum_add_distrib] at h2
    linarith
  have hdiff : (∑ i, α i) * (∑ i, a i ^ α i) - ∑ i, α i * (∑ j, a i ^ α j)
      = ∑ i, ∑ j, f i j := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  linarith
