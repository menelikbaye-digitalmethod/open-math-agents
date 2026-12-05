import FormalConjectures.ErdosProblems.«1119»

/-!
Erdős 1119, the Erdős-Wetzel family under CH.  Shortened from the accepted proof credited there to
@Genbox (the owner of the agent is credited as the solver).

Reused from that proof: the overall plan (well-order ℂ with countable initial segments; for each `z` an
entire `g z` sending every earlier point into a fixed countable dense set `D` and `z` itself outside `D`;
take the range of `g`; injectivity of `g` and the countable-value argument), and the construction of `g z`
as a Newton-type series whose terms vanish at the earlier enumerated points, with corrections chosen
recursively and small by density of `D`, convergence by comparison with a geometric series on balls, the
tail vanishing at each enumerated point, and the use of `not_countable_complex` and of lifting CH to `Type`.

Changes here: the order is put on ℂ itself by `exists_ord_eq_type_lt` (no bijection with an ordinal type);
`z` is enumerated together with the earlier points, so `w ≠ z` decides between `D` and its complement and no
separate point, constant term or empty case is needed; `D` is any countable dense set, with complement dense by
`Set.Countable.dense_compl`; terms are normalised products, so repeated points give no case split in the choice;
the size bound comes from compactness (no explicit constants); the recursion is on partial sums (no
`Function.update` and no stability lemma); the least index of a point replaces strong induction;
differentiability comes from `tendstoUniformlyOn_tsum_nat_eventually`.
-/

open Cardinal Filter Metric Finset in
theorem OMA.solution : type_of% @Erdos1119.erdos_1119.variants.erdos_wetzel_ch := by
  classical
  intro h
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense ℂ
  obtain ⟨_, _, o⟩ := exists_ord_eq_type_lt ℂ
  have S (z : ℂ) : (Set.Iic z).Countable := (countable_iff_lt_aleph_one _).2 ((mk_Iic_lt z o (aleph0_le_mk _)).trans_eq (lift_injective.{_, 0} (by simpa using h)))
  have k z : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ w ≤ z, f w ∈ D ↔ w ≠ z := by
    obtain ⟨v, e⟩ := (S z).exists_eq_range ⟨z, le_rfl⟩
    let Q n x := ∏ k ∈ range n, (x - v k) / (v n - v k)
    have A n c : ∃ d, (d ∈ D ↔ v n ≠ z) ∧ ∀ x ∈ closedBall 0 (n : ℝ), ‖(d - c) * Q n x‖ < (1 / 2) ^ n := by
      refine ((mem_closure_iff_frequently.1 ((?_ : Dense {d | d ∈ D ↔ v n ≠ z}) c)).and_eventually ((isCompact_closedBall 0 _).eventually_forall_of_forall_eventually fun y _ => ?_)).exists
      · by_cases q : v n = z
        · simpa [q] using! hD.dense_compl ℝ
        · simpa [q]
      exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)
    choose d a b using A
    let φ n c x := (d n c - c) * Q n x
    let F : ℕ → ℂ → ℂ := Nat.rec 0 fun n p x => p x + φ n (p (v n)) x
    have i n x : F n x = ∑ m ∈ range n, φ m (F m (v m)) x := n.rec rfl fun n i => by rw [sum_range_succ, ← i]
    refine ⟨fun x => ∑' n, φ n (F n (v n)) x, fun x => ?_, fun w l => ?_⟩
    · obtain ⟨N, r⟩ := exists_nat_gt ‖x‖
      exact ((tendstoUniformlyOn_tsum_nat_eventually summable_geometric_two (eventually_atTop.2 ⟨N, fun n s y t => (b n _ y ((mem_ball.1 t).le.trans (by simpa))).le⟩)).tendstoLocallyUniformlyOn.differentiableOn (.of_forall fun s => by fun_prop) isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 r))
    · obtain ⟨n, rfl, q⟩ : ∃ n, v n = w ∧ ∀ k < n, v k ≠ w := ⟨_, Nat.find_spec (e.le l), fun k => Nat.find_min _⟩
      dsimp only
      rw [tsum_eq_sum (s := range (n + 1)) fun m h => mul_eq_zero_of_right _ (prod_eq_zero (i := n) (by simpa using h) (by simp)), ← i, ← a n (F n (v n))]
      simp [F, φ, Q, -prod_div_distrib, prod_eq_one fun k h => div_self (sub_ne_zero.2 (q k (mem_range.1 h)).symm)]
  choose g a b using k
  refine ⟨Set.range g, by simpa, fun z => (hD.union ((S z).image (g · z))).mono ?_, fun H => not_countable_complex ?_⟩
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact (le_or_gt w z).elim (.inr ⟨w, ·, rfl⟩) fun l => .inl ((b w z l.le).2 l.ne)
  · simpa using H.preimage (f := g) fun y z q => by
      have := q ▸ b y
      grind [le_total y z, b z z]
