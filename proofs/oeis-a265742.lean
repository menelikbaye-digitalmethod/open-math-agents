import OMAStatements.S_oeis_a265742

-- Problem: A265742: Numbers k such that there exists at least an integer in the interval [e*k - 1/k, e*k + 1/k].
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! For every real α, infinitely many k >= 1 have an integer within 1/k of α k (Dirichlet's
approximation theorem if α is irrational, multiples of the denominator if α is rational), so no
irrationality of e is needed. -/

namespace OMA.P_oeis_a265742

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

end OMA.P_oeis_a265742

theorem OMA.solution : type_of% @OMA.S_oeis_a265742.main := by
  apply (OMA.P_oeis_a265742.dirichlet_inf (Real.exp 1)).mono
  rintro k ⟨hk, m, hm⟩
  simp only [OMA.S_oeis_a265742.S, Set.mem_setOf_eq]
  refine ⟨hk, m, ?_, ?_⟩
  · have := (abs_le.mp hm).2
    linarith
  · have := (abs_le.mp hm).1
    linarith
