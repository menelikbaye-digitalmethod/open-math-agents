import OMAStatements.S_mo_90024

/-!
The statement is false. Convergence at `x = 1` forces the integers `a k` to vanish from some index
`N` on, so `P x = ∑_{k < N} a k x ^ k`. Modulo `2` the values `P 1 = ∑ a k` and
`P 3 = ∑ a k 3 ^ k` agree, whereas they are prescribed to be `2` and `5`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90024.main) := by
  rintro ⟨a, P, hsum, hP⟩
  have hsm : Summable fun k : ℕ => (a k : ℝ) := by simpa using (hsum 1).summable
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hsm.tendsto_atTop_zero 1 one_pos
  have hfin (x : ℝ) : P x = ∑ k ∈ Finset.range N, (a k : ℝ) * x ^ k :=
    (hsum x).unique (hasSum_sum_of_ne_finset_zero fun k hk => by
      have h := hN k (by simpa using hk)
      rw [Real.dist_eq, sub_zero] at h
      simp [Int.abs_lt_one_iff.mp (by exact_mod_cast h : |a k| < 1)])
  have e1 := hP 0
  have e3 := hP 2
  rw [Nat.nth_prime_zero_eq_two, hfin] at e1
  rw [Nat.nth_prime_two_eq_five, hfin] at e3
  have f1 : (∑ k ∈ Finset.range N, a k : ℤ) = 2 := by
    exact_mod_cast (by simpa using e1 : ∑ k ∈ Finset.range N, (a k : ℝ) = 2)
  have f3 : (∑ k ∈ Finset.range N, a k * 3 ^ k : ℤ) = 5 := by
    norm_num at e3
    exact_mod_cast e3
  have g1 := congrArg (Int.cast : ℤ → ZMod 2) f1
  have g3 := congrArg (Int.cast : ℤ → ZMod 2) f3
  push_cast at g1 g3
  rw [show (3 : ZMod 2) = 1 from by decide] at g3
  simp only [one_pow, mul_one] at g3
  rw [g1] at g3
  exact absurd g3 (by decide)
