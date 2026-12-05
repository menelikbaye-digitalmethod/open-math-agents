import OMAStatements.S_mo_133708
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_133708.main := by
  intro s hs
  let a : ℕ → ℝ := fun n => 1 / (Nat.factorial n : ℝ) ^ s
  let r : ℝ := (1 / 2 : ℝ) ^ s
  have hfac_pos : ∀ n : ℕ, 0 < (Nat.factorial n : ℝ) := by
    intro n
    exact_mod_cast Nat.factorial_pos n
  have hr_pos : 0 < r := by
    dsimp [r]
    exact Real.rpow_pos_of_pos (by norm_num) s
  have hr_lt_one : r < 1 := by
    dsimp [r]
    have h := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hs
    simpa [Real.one_rpow] using h
  have hgeom : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_lt_one (le_of_lt hr_pos) hr_lt_one
  have htail : Summable (fun n : ℕ => a (n + 1)) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hgeom
    · intro n
      dsimp [a]
      exact div_nonneg (by norm_num) (le_of_lt (Real.rpow_pos_of_pos (hfac_pos (n + 1)) s))
    · intro n
      induction n with
      | zero =>
          dsimp [a, r]
          simp
      | succ n ih =>
          have hstep : a (n + 1 + 1) = a (n + 1) * (1 / (n + 1 + 1 : ℝ)) ^ s := by
            dsimp [a]
            have hfac : ((n + 1 + 1).factorial : ℝ) = (n + 1 + 1 : ℝ) * ((n + 1).factorial : ℝ) := by
              rw [Nat.factorial_succ]
              push_cast
              ring
            rw [hfac]
            rw [Real.mul_rpow (by positivity) (le_of_lt (hfac_pos (n + 1)))]
            rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ (n + 1 + 1 : ℝ))]
            simp only [Real.one_rpow]
            rw [one_div_mul_one_div]
            congr 1
            rw [mul_comm]
          have hratio : (1 / (n + 1 + 1 : ℝ)) ^ s ≤ r := by
            dsimp [r]
            apply Real.rpow_le_rpow
            · positivity
            · have h2 : (2 : ℝ) ≤ n + 1 + 1 := by
                have : (0 : ℝ) ≤ n := by positivity
                linarith
              exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2
            · exact le_of_lt hs
          have ha_nonneg : 0 ≤ a (n + 1) := by
            dsimp [a]
            exact div_nonneg (by norm_num) (le_of_lt (Real.rpow_pos_of_pos (hfac_pos (n + 1)) s))
          calc
            a (n + 1 + 1) = a (n + 1) * (1 / (n + 1 + 1 : ℝ)) ^ s := hstep
            _ ≤ a (n + 1) * r := by
              exact mul_le_mul_of_nonneg_left hratio ha_nonneg
            _ ≤ r ^ n * r := by
              exact mul_le_mul_of_nonneg_right ih (le_of_lt hr_pos)
            _ = r ^ (n + 1) := by rw [pow_succ]
  have hsum : Summable a := by
    exact (summable_nat_add_iff (f := a) 1).mp htail
  simpa [a] using hsum
