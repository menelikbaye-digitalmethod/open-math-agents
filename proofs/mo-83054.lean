import OMAStatements.S_mo_83054
import Mathlib

open OMA.S_mo_83054

theorem lag0 (k : ℕ) (x : ℝ) : lag 0 k x = 1 := by
  simp [lag]

theorem lag1 (k : ℕ) (x : ℝ) : lag 1 k x = (k : ℝ) + 1 - x := by
  simp [lag, Finset.sum_range_succ, Nat.choose_one_right]
  ring

theorem hexp (t : ℝ) : HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp t

theorem OMA.solution : type_of% @OMA.S_mo_83054.main := by
  intro x y t
  have H1 := hexp t
  refine ⟨?_, ?_⟩
  · convert H1 using 1
    funext k
    rw [lag0, lag0]
    simp
    ring
  · intro ht
    set e : ℕ → ℝ := fun n => t ^ n / (n.factorial : ℝ) with he
    have H3 : HasSum (fun n => e (n + 1)) (Real.exp t - 1) := by
      have := (hasSum_nat_add_iff' 1).mpr H1
      simpa [he] using this
    have H2 : HasSum (fun n : ℕ => (n : ℝ) * e n) (t * Real.exp t) := by
      refine (hasSum_nat_add_iff' 1).mp ?_
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
      have h : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * e (n + 1)) = fun n => t * e n := by
        funext n
        simp only [he, Nat.factorial_succ]
        push_cast
        field_simp
        ring
      rw [h]
      exact H1.mul_left t
    have H := ((H2.add H1).sub (H1.mul_left (x + y))).add (H3.mul_left (x * y / t))
    convert H using 1
    · rfl
    · funext k
      rw [lag1, lag1]
      rw [Nat.add_comm 1 k]
      simp only [he, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    · field_simp
      ring
