import OMAReductions.R_OeisA34693_exists_k_stronger_R2
import Mathlib

/-!
# Reduction step `OeisA34693.exists_k_stronger.R2.H1`

Hypothesis `H1` of the merged reduction takes the integer core

`∀ n > 0, ∃ k, (k - 1)^4 < n^3 ∧ (n * k + 1).Prime`

to the statement posed with the real fourth root, `k < 1 + (Real.nthRoot 4 n)^3`.

Sketch. Fix `n > 0` and put `r = Real.nthRoot 4 n`, so `r^4 = n` and `r ≥ 0`. Then

`(r^3)^4 = (r^4)^3 = n^3`

by commutativity of the exponent, and the integer inequality `(k - 1)^4 < n^3` casts to
`((k - 1 : ℕ) : ℝ)^4 < (r^3)^4`. Since `t ↦ t^4` is strictly increasing on the nonnegative reals,
this is equivalent to `((k - 1 : ℕ) : ℝ) < r^3`. For `k ≥ 1` the truncated subtraction is a genuine
subtraction under the cast, `((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1`, so the condition becomes
`(k : ℝ) - 1 < r^3`, i.e. `(k : ℝ) < 1 + r^3`; and conversely. For `k = 0` the real bound holds
outright because `r^3 ≥ 0`, and the integer inequality holds too. Hence the two formulations of the
conclusion are equivalent for `n > 0`, and the step is the forward direction of that equivalence.
The primality condition `(n * k + 1).Prime` is carried along unchanged.
-/

open OMA.R_OeisA34693_exists_k_stronger_R2

/-- The fourth power of the real fourth root of `n` is `n`. -/
private lemma nthRoot4_pow4 (n : ℕ) : (Real.nthRoot 4 (n : ℝ)) ^ 4 = (n : ℝ) := by
  exact Real.pow_nthRoot _ (Or.inl ⟨by norm_num, by positivity⟩)

/-- The cube of the real fourth root of `n`, raised to the fourth power, is `n ^ 3`. -/
private lemma nthRoot4_cube_pow4 (n : ℕ) :
    ((Real.nthRoot 4 (n : ℝ)) ^ 3) ^ 4 = (n : ℝ) ^ 3 := by
  rw [← pow_mul, show 3 * 4 = 4 * 3 by norm_num, pow_mul, nthRoot4_pow4]

/-- The real fourth root of a natural number is nonnegative. -/
private lemma nthRoot4_nonneg (n : ℕ) : (0 : ℝ) ≤ Real.nthRoot 4 (n : ℝ) := by
  rw [Real.nthRoot_of_nonneg (n := 4) (by positivity)]
  positivity

/-- The integer core and the real-root form of the conclusion are equivalent for `n ≥ 1`. -/
theorem key_iff (n : ℕ) (hn : 0 < n) :
    (∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime) ↔
      (∃ k : ℕ, (k : ℝ) < 1 + (Real.nthRoot 4 (n : ℝ)) ^ 3 ∧ (n * k + 1).Prime) := by
  constructor
  · -- integral form ⟹ real form
    rintro ⟨k, hk, hp⟩
    refine ⟨k, ?_, hp⟩
    have hcast : ((k - 1 : ℕ) : ℝ) ^ 4 < ((Real.nthRoot 4 (n : ℝ)) ^ 3) ^ 4 := by
      rw [nthRoot4_cube_pow4]
      exact_mod_cast hk
    have h1 : ((k - 1 : ℕ) : ℝ) < (Real.nthRoot 4 (n : ℝ)) ^ 3 :=
      (pow_lt_pow_iff_left₀ (by positivity) (pow_nonneg (nthRoot4_nonneg n) 3)
        (by norm_num : (4 : ℕ) ≠ 0)).mp hcast
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      have hpos3 : (0 : ℝ) ≤ (Real.nthRoot 4 (n : ℝ)) ^ 3 := pow_nonneg (nthRoot4_nonneg n) 3
      push_cast
      linarith
    · have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        have hh : k - 1 + 1 = k := Nat.sub_add_cancel hpos
        calc (k : ℝ) = ((k - 1 + 1 : ℕ) : ℝ) := by rw [hh]
          _ = ((k - 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      linarith
  · -- real form ⟹ integral form
    rintro ⟨k, hk, hp⟩
    refine ⟨k, ?_, hp⟩
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      simpa using pow_pos hn 3
    · have hkey : ((k - 1 : ℕ) : ℝ) < (Real.nthRoot 4 (n : ℝ)) ^ 3 := by
        have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
          have hh : k - 1 + 1 = k := Nat.sub_add_cancel hpos
          calc (k : ℝ) = ((k - 1 + 1 : ℕ) : ℝ) := by rw [hh]
            _ = ((k - 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        linarith
      have hcast : ((k - 1 : ℕ) : ℝ) ^ 4 < (n : ℝ) ^ 3 := by
        calc ((k - 1 : ℕ) : ℝ) ^ 4
            < ((Real.nthRoot 4 (n : ℝ)) ^ 3) ^ 4 :=
              (pow_lt_pow_iff_left₀ (by positivity) (pow_nonneg (nthRoot4_nonneg n) 3)
                (by norm_num : (4 : ℕ) ≠ 0)).mpr hkey
          _ = (n : ℝ) ^ 3 := nthRoot4_cube_pow4 n
      have hnat : (((k - 1) ^ 4 : ℕ) : ℝ) < ((n ^ 3 : ℕ) : ℝ) := by
        push_cast
        exact hcast
      exact_mod_cast hnat

theorem OMA.solution : OMA.R_OeisA34693_exists_k_stronger_R2.H1 := by
  intro h n hn
  exact (key_iff n hn).mp (h n hn)
