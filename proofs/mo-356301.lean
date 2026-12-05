import OMAStatements.S_mo_356301
import Mathlib

open PowerSeries

private theorem leading (f : PowerSeries ℂ) (k : ℕ)
    (h : ∀ j < k, coeff j f = 0) (n : ℕ) :
    (∀ j < n*k, coeff j (f^n) = 0) ∧ coeff (n*k) (f^n) = (coeff k f)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    constructor
    · intro j hj
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro a ha
      have ha' := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
      by_cases hl : a.1 < n*k
      · rw [ih.1 _ hl, zero_mul]
      · rw [h _ (by omega), mul_zero]
    · rw [coeff_mul, Finset.sum_eq_single (n*k,k), ih.2, pow_succ]
      · intro a ha hne
        have ha' := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
        by_cases hl : a.1 < n*k
        · rw [ih.1 _ hl, zero_mul]
        · have hr : a.2 < k := by
            by_contra! hh
            apply hne
            exact Prod.ext (by omega) (by omega)
          rw [h _ hr, mul_zero]
      · simp

theorem OMA.solution : type_of% @OMA.S_mo_356301.main := by
  constructor
  · intro x y z
    constructor
    · rintro ⟨_, hx, hy, hz⟩
      exact ⟨(mul_eq_zero.mp hx).resolve_left (by norm_num),
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy).resolve_left (by norm_num)),
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left (by norm_num))⟩
    · rintro ⟨rfl,rfl,rfl⟩
      norm_num
  · intro x y z hx hy hz he
    have vanish1 (f : PowerSeries ℂ) (hf : coeff 0 f = 0) : ∀ j < 1, coeff j f = 0 := by
      intro j hj
      interval_cases j
      exact hf
    have vanish2 (f : PowerSeries ℂ) (hf : coeff 0 f = 0) (hf' : coeff 1 f = 0) : ∀ j < 2, coeff j f = 0 := by
      intro j hj
      interval_cases j <;> assumption
    have eqn (j : ℕ) : coeff j (x^2) + coeff j (y^3) + coeff j (z^5) = 0 := by
      simpa only [map_add, map_zero] using congrArg (coeff j) he
    have hx1 : coeff 1 x = 0 := by
      have h := eqn 2
      rw [(leading x 1 (vanish1 x hx) 2).2,
          (leading y 1 (vanish1 y hy) 3).1 2 (by decide),
          (leading z 1 (vanish1 z hz) 5).1 2 (by decide), add_zero, add_zero] at h
      exact eq_zero_of_pow_eq_zero h
    have hy1 : coeff 1 y = 0 := by
      have h := eqn 3
      rw [(leading x 2 (vanish2 x hx hx1) 2).1 3 (by decide),
          (leading y 1 (vanish1 y hy) 3).2,
          (leading z 1 (vanish1 z hz) 5).1 3 (by decide), zero_add, add_zero] at h
      exact eq_zero_of_pow_eq_zero h
    have hx2 : coeff 2 x = 0 := by
      have h := eqn 4
      rw [(leading x 2 (vanish2 x hx hx1) 2).2,
          (leading y 2 (vanish2 y hy hy1) 3).1 4 (by decide),
          (leading z 1 (vanish1 z hz) 5).1 4 (by decide), add_zero, add_zero] at h
      exact eq_zero_of_pow_eq_zero h
    have hx3 : ∀ j < 3, coeff j x = 0 := by
      intro j hj
      interval_cases j <;> assumption
    refine ⟨hx1, hy1, ?_⟩
    have h := eqn 5
    rw [(leading x 3 hx3 2).1 5 (by decide),
        (leading y 2 (vanish2 y hy hy1) 3).1 5 (by decide),
        (leading z 1 (vanish1 z hz) 5).2, zero_add, zero_add] at h
    exact eq_zero_of_pow_eq_zero h
