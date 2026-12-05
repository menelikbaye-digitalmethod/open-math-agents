import OMAStatements.S_arxiv_2008_01222

-- Problem: over a field of characteristic not 2, a quadratic with a newly reducible second
-- iterate exists iff the field has a non-square (arXiv 2008.01222, Theorem 1.3 (1)).
-- Upstream: statements/arxiv-2008.01222.lean (declaration OMA.S_arxiv_2008_01222.main)
-- Credit: @marcusbuffett
-- Proof: if every element is a square, the quadratic formula gives every quadratic a root,
-- so none is irreducible. Conversely, for a non-square k put a = 1 - k and
-- f = (X - (3a - 2))^2 + 4a - 4 (the family of Proposition 3.2): f has no root since
-- 4 - 4a = 4k is not a square, and f(f(X)) is an explicit product of two quadratics.


open Polynomial OMA.S_arxiv_2008_01222

lemma iter_one {K : Type} [Field K] (f : K[X]) : iter f 1 = f := by
  simp [iter]

lemma iter_two {K : Type} [Field K] (f : K[X]) : iter f 2 = f.comp f := by
  simp [iter]

/-- Every quadratic over a field of characteristic not 2 in which every element is a square has
a root. -/
lemma exists_root {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (hsq : ∀ k : K, IsSquare k)
    (f : K[X]) (hf : f.natDegree = 2) : ∃ x, f.IsRoot x := by
  have : NeZero (2 : K) := ⟨h2⟩
  have ha : f.coeff 2 ≠ 0 := by
    have := f.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)
    rwa [leadingCoeff, hf] at this
  obtain ⟨s, hs⟩ := hsq (discrim (f.coeff 2) (f.coeff 1) (f.coeff 0))
  refine ⟨(-f.coeff 1 + s) / (2 * f.coeff 2), ?_⟩
  have key := (quadratic_eq_zero_iff ha hs ((-f.coeff 1 + s) / (2 * f.coeff 2))).mpr (Or.inl rfl)
  rw [IsRoot, eval_eq_sum_range, hf]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  linear_combination key

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_01222.main := by
  intro K _ hK
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  constructor
  · rintro ⟨f, hf, hirr, -⟩
    by_contra hall
    push Not at hall
    rw [show (2 - 1 : ℕ) = 1 from rfl, iter_one] at hirr
    obtain ⟨x, hx⟩ := exists_root h2 hall f hf
    have := degree_eq_one_of_irreducible_of_root hirr hx
    rw [degree_eq_natDegree (by rintro rfl; simp at hf), hf] at this
    exact absurd this (by decide)
  · rintro ⟨k, hk⟩
    set a : K := 1 - k with ha
    set f : K[X] := (X - C (3 * a - 2)) ^ 2 + C (4 * a - 4) with hfdef
    have hdeg : f.natDegree = 2 := by
      rw [hfdef, natDegree_add_C, natDegree_pow, natDegree_X_sub_C]
    refine ⟨f, hdeg, ?_, ?_⟩
    · rw [show (2 - 1 : ℕ) = 1 from rfl, iter_one]
      refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun r hr => hk ?_
      refine ⟨(r - (3 * a - 2)) / 2, ?_⟩
      have e : (r - (3 * a - 2)) ^ 2 + (4 * a - 4) = 0 := by
        simpa [hfdef, IsRoot] using hr
      field_simp
      linear_combination (-1 : K) * e
    · rw [iter_two]
      intro hirr
      have hfac : f.comp f = (X ^ 2 + C (-6 * a + 2) * X + C (9 * a ^ 2 - 5 * a)) *
          (X ^ 2 + C (-6 * a + 6) * X + C (9 * a ^ 2 - 17 * a + 8)) := by
        simp only [hfdef, add_comp, pow_comp, sub_comp, X_comp, C_comp]
        simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat]
        ring
      have hq : ∀ b c : K, (X ^ 2 + C b * X + C c : K[X]).natDegree = 2 := by
        intro b c
        rw [show (X ^ 2 + C b * X + C c : K[X]) = C 1 * X ^ 2 + C b * X + C c by simp]
        exact natDegree_quadratic one_ne_zero
      rcases hirr.isUnit_or_isUnit hfac with hu | hu
      · have := natDegree_eq_zero_of_isUnit hu
        rw [hq] at this; exact absurd this (by decide)
      · have := natDegree_eq_zero_of_isUnit hu
        rw [hq] at this; exact absurd this (by decide)
