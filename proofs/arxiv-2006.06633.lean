import OMAStatements.S_arxiv_2006_06633

open Polynomial

private theorem multiplicity_bound (lam : ℂ) (hint : IsIntegral ℚ lam) (p : ℚ[X])
    (hp : p ≠ 0) :
    (p.map (algebraMap ℚ ℂ)).rootMultiplicity lam * (minpoly ℚ lam).natDegree ≤
      p.natDegree := by
  let m := minpoly ℚ lam
  let f := algebraMap ℚ ℂ
  have hm : m ≠ 0 := minpoly.ne_zero hint
  have hmroot : ((m.map f).rootMultiplicity lam) = 1 := by
    apply le_antisymm
    · exact rootMultiplicity_le_one_of_separable (minpoly.irreducible hint).separable.map _
    · apply Nat.succ_le_of_lt
      apply (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff f.injective).2 hm)).2
      show (m.map f).eval lam = 0
      rw [← eval₂_eq_eval_map, ← aeval_def]
      exact minpoly.aeval ℚ lam
  have powers (k : ℕ) (q : ℚ[X]) (hq : q ≠ 0)
      (hk : k ≤ (q.map f).rootMultiplicity lam) : m ^ k ∣ q := by
    induction k generalizing q with
    | zero => simp
    | succ k ih =>
      have hq' := (Polynomial.map_ne_zero_iff f.injective).2 hq
      have hr : IsRoot (q.map f) lam := by
        by_contra h
        have := rootMultiplicity_eq_zero h
        omega
      have ha : aeval lam q = 0 := by
        rw [aeval_def, eval₂_eq_eval_map]
        exact hr
      obtain ⟨r, rfl⟩ := minpoly.dvd ℚ lam ha
      have hr' : r ≠ 0 := right_ne_zero_of_mul hq
      rw [Polynomial.map_mul, rootMultiplicity_mul (by simpa only [Polynomial.map_mul] using hq'),
        hmroot] at hk
      obtain ⟨s, hs⟩ := ih r hr' (by omega)
      refine ⟨s, ?_⟩
      rw [hs, pow_succ', mul_assoc]
  have hpow := powers _ p hp le_rfl
  simpa [m, f, natDegree_pow] using natDegree_le_of_dvd hpow hp

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_06633.main := by
  intro n A lam hl
  simpa using multiplicity_bound lam hl A.charpoly A.charpoly_monic.ne_zero
