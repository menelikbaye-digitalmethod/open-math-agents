import OMAStatements.S_arxiv_2411_17670

-- Theorem 2.3 of arXiv:2411.17670 via the Leibniz formula for iterated derivatives within a set:
-- (-1)^n (f g)^(n) is a sum of binomial multiples of ((-1)^i f^(i)) ((-1)^(n-i) g^(n-i)).
-- A degenerate interval (at most one point) is handled separately: derivatives within it vanish.

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17670.main := by
  intro I f g hI hf hg
  obtain ⟨hfc, hfn⟩ := hf
  obtain ⟨hgc, hgn⟩ := hg
  refine ⟨hfc.mul hgc, fun n x hx => ?_⟩
  by_cases hsub : I.Subsingleton
  · cases n with
    | zero =>
      have h1 := hfn 0 x hx
      have h2 := hgn 0 x hx
      simp only [pow_zero, one_mul, iteratedDerivWithin_zero] at h1 h2 ⊢
      exact mul_nonneg h1 h2
    | succ n =>
      have hacc : ¬ AccPt x (Filter.principal I) := by
        intro h
        obtain ⟨y, hne, hy⟩ := (accPt_iff_frequently.mp h).exists
        exact hne (hsub hy hx)
      rw [iteratedDerivWithin_succ, derivWithin_zero_of_not_accPt hacc]
      simp
  · have hU : UniqueDiffOn ℝ I := by
      refine uniqueDiffOn_convex hI.convex ?_
      rw [Set.not_subsingleton_iff] at hsub
      obtain ⟨a, ha, b, hb, hab⟩ := hsub
      wlog hlt : a < b generalizing a b
      · exact this b hb a ha hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
      refine ⟨(a + b) / 2, mem_interior.mpr ⟨Set.Ioo a b, ?_, isOpen_Ioo, ?_⟩⟩
      · exact Set.Ioo_subset_Icc_self.trans (hI.out ha hb)
      · constructor <;> linarith
    have hfx : ContDiffWithinAt ℝ n f I x := (hfc x hx).of_le (by exact_mod_cast le_top)
    have hgx : ContDiffWithinAt ℝ n g I x := (hgc x hx).of_le (by exact_mod_cast le_top)
    have key := iteratedDerivWithin_mul hx hU hfx hgx
    have hfun : (fun x => f x * g x) = f * g := rfl
    rw [hfun, key, Finset.mul_sum]
    refine Finset.sum_nonneg fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e : (-1 : ℝ) ^ n * ((n.choose i : ℝ) * iteratedDerivWithin i f I x *
        iteratedDerivWithin (n - i) g I x) = (n.choose i : ℝ) *
        (((-1 : ℝ) ^ i * iteratedDerivWithin i f I x) *
          ((-1 : ℝ) ^ (n - i) * iteratedDerivWithin (n - i) g I x)) := by
      have : (-1 : ℝ) ^ n = (-1) ^ i * (-1) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hi']
      rw [this]; ring
    rw [e]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hfn i x hx) (hgn (n - i) x hx))
