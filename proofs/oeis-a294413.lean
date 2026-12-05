import OMAStatements.S_oeis_a294413
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_oeis_a294413 Finset Filter

private lemma pigeonhole_le {a b : ℕ → ℕ} (h : Solution a b) {N k : ℕ}
    (ha : N < a k) (hb : N < b k) : N ≤ 2 * k := by
  classical
  have hsub : Icc 1 N ⊆ (range k).image a ∪ (range k).image b := fun m hm => by
    have ⟨hm1, hmN⟩ := mem_Icc.mp hm
    rcases h.cover m (by omega) with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · refine mem_union_left _ (mem_image.mpr ⟨i, mem_range.mpr ?_, rfl⟩)
      by_contra hge; have := h.strict_a.monotone (show k ≤ i by omega); omega
    · refine mem_union_right _ (mem_image.mpr ⟨j, mem_range.mpr ?_, rfl⟩)
      by_contra hge; have := h.strict_b.monotone (show k ≤ j by omega); omega
  have h1 := card_le_card hsub
  have h2 : ((range k).image a ∪ (range k).image b).card ≤ 2 * k :=
    (card_union_le _ _).trans <| (add_le_add card_image_le card_image_le).trans (by simp; omega)
  simp only [Nat.card_Icc] at h1
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a294413.main := by
  intro a b h
  have hab : ∀ n, 3 * n ≤ a n + 1 ∧ (2 ≤ n → b n ≤ 2 * n + 1) := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => exact ⟨by rw [h.a_zero]; omega, by omega⟩
      | 1 => exact ⟨by rw [h.a_one]; omega, by omega⟩
      | 2 =>
        have ha2 : a 2 = 6 := by
          have := h.recurrence 0; change (a 2 : ℤ) = a 1 + a 0 - b 1 + 6 at this
          rw [h.a_zero, h.a_one, h.b_one] at this; omega
        exact ⟨by omega, fun _ => by by_contra hgt; have := pigeonhole_le h (N := 5) (k := 2) (by omega) (by omega); omega⟩
      | n + 3 =>
        have h1 := (ih (n + 1) (by omega)).1
        have h2 := (ih (n + 2) (by omega)).1
        have hb2 := (ih (n + 2) (by omega)).2 (by omega)
        have hrec := h.recurrence (n + 1)
        change (a (n + 3) : ℤ) = a (n + 2) + a (n + 1) - b (n + 2) + 6 at hrec
        refine ⟨by omega, fun _ => by
          by_contra hgt
          have := pigeonhole_le h (N := 2 * (n + 3) + 1) (k := n + 3) (by omega) (by omega)
          omega⟩
  have hb_le : ∀ n, b n ≤ 2 * n + 2 := fun n => by
    match n with
    | 0 => rw [h.b_zero]
    | 1 => rw [h.b_one]
    | n + 2 => have := (hab (n + 2)).2 (by omega); omega
  have hquad : ∀ n, n ^ 2 ≤ 4 * a n := fun n => by
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => rw [h.a_one]; omega
      | succ n =>
        have hrec := h.recurrence n
        have ha := (hab n).1
        have hb := hb_le (n + 1)
        have hstep : a (n + 1) + n + 1 ≤ a (n + 2) := by omega
        nlinarith
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  set ψ : ℝ := (1 - Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt1 : 1 < Real.sqrt 5 := by simpa using Real.sqrt_lt_sqrt (by norm_num) (show (1 : ℝ) < 5 by norm_num)
  have hsqrt5_lt : Real.sqrt 5 < 7 / 3 := by nlinarith
  have hψ_abs : |ψ| ≤ 2 / 3 := by dsimp [ψ]; rw [abs_le]; constructor <;> linarith
  have hφψ_add : φ + ψ = 1 := by dsimp [φ, ψ]; ring
  have hφψ_mul : φ * ψ = -1 := by dsimp [φ, ψ]; nlinarith
  let d : ℕ → ℝ := fun n => (a (n + 1) : ℝ) - φ * (a n : ℝ)
  have hd_bound : ∀ n, |d n| ≤ 6 * (n : ℝ) + 30 := fun n => by
    induction n with
    | zero =>
      dsimp [d, φ]; rw [h.a_zero, h.a_one, abs_le]; push_cast; constructor <;> linarith
    | succ n ih =>
      have hrec : (a (n + 2) : ℝ) = (a (n + 1) : ℝ) + (a n : ℝ) - (b (n + 1) : ℝ) + 6 := by
        exact_mod_cast h.recurrence n
      have hd_rec : d (n + 1) = ψ * d n + (6 - (b (n + 1) : ℝ)) := by
        dsimp [d]; rw [hrec]; nlinarith [hφψ_add, hφψ_mul]
      have hbR : (b (n + 1) : ℝ) ≤ 2 * (n : ℝ) + 4 := by exact_mod_cast hb_le (n + 1)
      have hb_abs : |6 - (b (n + 1) : ℝ)| ≤ 2 * (n : ℝ) + 10 := by
        rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (b (n + 1))]
      rw [hd_rec]
      calc |ψ * d n + (6 - (b (n + 1) : ℝ))|
          ≤ |ψ| * |d n| + |6 - (b (n + 1) : ℝ)| := (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ (2 / 3) * (6 * (n : ℝ) + 30) + (2 * (n : ℝ) + 10) :=
            add_le_add (mul_le_mul hψ_abs ih (abs_nonneg _) (by norm_num)) hb_abs
        _ ≤ 6 * ((n + 1 : ℕ) : ℝ) + 30 := by push_cast; linarith
  have hupper : Tendsto (fun n : ℕ => (144 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 144
  have hdiff : Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ) - φ) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hupper.neg) hupper ?_ ?_
    all_goals
      refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have ha_pos : (0 : ℝ) < a n := by
        have := h.strict_a.monotone (Nat.zero_le n); rw [h.a_zero] at this; exact_mod_cast (show 0 < a n by omega)
      have hq : (n : ℝ) ^ 2 / 4 ≤ a n := by
        have : ((n ^ 2 : ℕ) : ℝ) ≤ 4 * (a n : ℝ) := by exact_mod_cast hquad n
        push_cast at this; linarith
      have habs : |(a (n + 1) : ℝ) / (a n : ℝ) - φ| ≤ 144 / (n : ℝ) := by
        rw [show (a (n + 1) : ℝ) / (a n : ℝ) - φ = d n / (a n : ℝ) by dsimp [d]; field_simp,
          abs_div, abs_of_pos ha_pos]
        calc |d n| / (a n : ℝ) ≤ (6 * (n : ℝ) + 30) / ((n : ℝ) ^ 2 / 4) :=
              div_le_div₀ (by linarith) (hd_bound n) (by positivity) hq
          _ ≤ 144 / (n : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      first | exact (abs_le.mp habs).1 | exact (abs_le.mp habs).2
  simpa using hdiff.add_const φ
