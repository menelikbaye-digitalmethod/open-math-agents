import OMAStatements.S_oeis_a265741

-- Problem: A265741: Integers in the interval [e*k - 1/k, e*k + 1/k] for some k > 0.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! For every real α, infinitely many k >= 1 have an integer within 1/k of α k (Dirichlet's
approximation theorem if α is irrational, multiples of the denominator if α is rational). For
α = e > 2.7 the integer m found for k is at least 2.7 k - 1, so these integers are unbounded. -/

namespace OMA.P_oeis_a265741

/-- For every real α there are infinitely many k >= 1 with an integer within 1/k of α k:
by Dirichlet's approximation theorem when α is irrational (the argument of the merged proof
proofs/oeis-a265739.lean on main, for α = π), and through the multiples of the denominator when
α is rational. -/
theorem dirichlet_inf (α : ℝ) :
    Set.Infinite {k : ℕ | 1 ≤ k ∧ ∃ m : ℤ, |α * (k : ℝ) - (m : ℝ)| ≤ 1 / (k : ℝ)} := by
  by_cases hα : Irrational α
  · refine Set.infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨j, hj, hmin⟩ := Set.exists_min_image (Set.Icc 1 (N + 1))
      (fun j : ℕ => |(j : ℝ) * α - round ((j : ℝ) * α)|) (Set.finite_Icc _ _) ⟨1, by simp⟩
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2
      ((hα.natCast_mul (Nat.ne_of_gt hj.1)).ne_int (round ((j : ℝ) * α)))))
    obtain ⟨k, hk, hkM, h⟩ := Real.exists_nat_abs_mul_sub_round_le α M.succ_pos
    refine ⟨k, ⟨hk, round (k * α), ?_⟩, ?_⟩
    · rw [mul_comm α]
      exact h.trans (one_div_le_one_div_of_le (Nat.cast_pos.2 hk) (by norm_cast; omega))
    · by_contra! hkN
      exact not_lt_of_ge (hmin k ⟨hk, by omega⟩)
        ((h.trans (one_div_le_one_div_of_le (by positivity) (by norm_num))).trans_lt hM)
  · unfold Irrational at hα
    push Not at hα
    obtain ⟨q, hq⟩ := hα
    refine Set.infinite_of_forall_exists_gt fun N => ?_
    refine ⟨q.den * (N + 1), ⟨?_, q.num * (N + 1), ?_⟩, ?_⟩
    · have := q.den_pos
      have : 1 ≤ N + 1 := by omega
      nlinarith
    · have hqd : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
      have heq : α * ((q.den * (N + 1) : ℕ) : ℝ) - ((q.num * (N + 1) : ℤ) : ℝ) = 0 := by
        rw [← hq]
        push_cast
        rw [← hqd]
        ring
      rw [heq, abs_zero]
      positivity
    · have := q.den_pos
      nlinarith

end OMA.P_oeis_a265741

theorem OMA.solution : type_of% @OMA.S_oeis_a265741.main := by
  have hK := OMA.P_oeis_a265741.dirichlet_inf (Real.exp 1)
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨k, ⟨hk, m, hm⟩, hNk⟩ := hK.exists_gt N.toNat
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hinv : 1 / (k : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hk1
  have hlo := (abs_le.mp hm).2
  have hNk' : ((N.toNat : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
    have h' : N.toNat + 1 ≤ k := hNk
    exact_mod_cast h'
  have hN : (N : ℝ) ≤ ((N.toNat : ℕ) : ℝ) := by
    have : N ≤ (N.toNat : ℤ) := by omega
    exact_mod_cast this
  have h1 := (abs_le.mp hm).1
  have hmk : Real.exp 1 * k - 1 ≤ (m : ℝ) := by linarith
  have hm' : (N : ℝ) < (m : ℝ) := by nlinarith
  refine ⟨m, ?_, by exact_mod_cast hm'⟩
  simp only [OMA.S_oeis_a265741.S, Set.mem_setOf_eq]
  exact ⟨k, by omega, by linarith, by linarith⟩
