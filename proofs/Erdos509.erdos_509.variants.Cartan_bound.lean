import FormalConjectures.ErdosProblems.«509»

/-! Cartan's covering bound. Put `d = n / e`. A nonempty set `U` of roots (with multiplicity) is heavy if
some `c` has `d * dist c i ≤ #U` for all `i ∈ U`. The Vitali covering lemma, applied to the heavy sets with
sizes `2 ^ #U` and factor `3 / 2`, gives pairwise disjoint heavy sets such that each heavy set meets a
selected one with at least as many roots; the discs have radius `2 * #U / d`. If `z` is in no disc, then no
nonempty root set `S` lies within `#S / d` of `z`, so removing roots one by one gives `#S ! ≤ ∏ d * dist z i`,
and Stirling's bound `√(2πn) (n/e)^n ≤ n !` contradicts `‖f z‖ ≤ 1`.
Reused from the incumbent: Cartan's greedy disc cover with maximal heavy root sets, the radius
`2 * δ * k` with `δ = e / n = 1 / d`, the triangle inequality via a shared root, indexing by the coerced root
multiset, the factorial product estimate by erasing a far root, the evaluation as a product over the roots
(via `Multiset.map_univ`), and the count of the radii by the number of roots. New: the Vitali lemma in
place of the recursive construction and Stirling in place of the exponential series. -/

open Finset in
theorem OMA.solution : type_of% @Erdos509.erdos_509.variants.Cartan_bound := by
  classical
  intro f hf hd
  have hc : Fintype.card f.roots = _ := (Multiset.card_coe _).trans IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨d, e⟩ : ∃ d, d = f.natDegree / Real.exp 1 := ⟨_, rfl⟩
  have p : 0 < d := by rw [e]; positivity
  obtain ⟨u, hu, hw, hv⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun U : Finset f.roots => (U : Set f.roots))
    {U | U.Nonempty ∧ ∃ c : ℂ, ∀ i ∈ U, d * dist c i.1 ≤ #U} (fun U => 2 ^ #U) (3 / 2) (by norm_num)
    (by simp) _ (fun U _ => pow_le_pow_right₀ one_le_two U.card_le_univ) fun _ h => h.1
  lift u to Finset (Finset f.roots) using u.toFinite
  choose c q using fun U : u => (hu U.2).2
  refine ⟨u, c, fun U => 2 * #U.1 / d, fun z hz => ?_, .of_finite, ?_, fun U => ?_⟩
  · by_contra h
    have k n : ∀ S : Finset f.roots, #S = n → n.factorial ≤ ∏ i ∈ S, d * dist z i.1 := by
      induction n with
      | zero => simp_all
      | succ n ih =>
        intro S hS
        obtain ⟨i, hi, hl⟩ : ∃ i ∈ S, (n + 1 : ℕ) ≤ d * dist z i.1 := by
          by_contra! g
          obtain ⟨U, hU, ⟨j, hj, hk⟩, hq⟩ := hv S ⟨card_pos.1 (by omega), z, fun i hi => hS ▸ (g i hi).le⟩
          lift U to u using hU
          have : ((n + 1 : ℕ) : ℝ) ≤ #U.1 := by
            rw [← hS, Nat.cast_le]
            by_contra! l
            have := pow_le_pow_right₀ (one_le_two (α := ℝ)) l
            rw [pow_succ] at this
            linarith [pow_pos (two_pos (α := ℝ)) #U.1]
          exact h (Set.mem_iUnion.2 ⟨U, (le_div_iff₀' p).2 (by
            linarith [mul_le_mul_of_nonneg_left (dist_triangle_right z (c U) j.1) p.le, q U j hk, g j hj])⟩)
        rw [← mul_prod_erase S _ hi, Nat.factorial_succ, Nat.cast_mul]
        gcongr
        exact ih _ (by simp [*])
    have := k _ univ rfl
    rw [prod_mul_distrib, prod_const, card_univ, hc] at this
    have s := Stirling.le_factorial_stirling f.natDegree
    rw [← e] at s
    have : ∏ i : f.roots, dist z i.1 ≤ 1 := by
      rw [Set.mem_ofPred, (IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hf, ← Multiset.map_univ] at hz
      simp_rw [dist_eq_norm, ← norm_prod]
      exact hz
    have : 1 < √(2 * Real.pi * f.natDegree) := Real.lt_sqrt_of_sq_lt (by
      have : (1 : ℝ) ≤ f.natDegree := mod_cast Nat.pos_of_ne_zero hd
      nlinarith [Real.pi_gt_three])
    nlinarith [pow_pos p f.natDegree]
  · rw [u.tsum_subtype fun U => 2 * #U / d, ← sum_div, ← mul_sum, ← Nat.cast_sum,
      ← card_biUnion fun U hU V hV h => disjoint_coe.1 (hw hU hV h)]
    grw [card_le_univ]
    rw [hc, e]
    field_simp
    rfl
  · have := card_pos.2 (hu U.2).1
    positivity
