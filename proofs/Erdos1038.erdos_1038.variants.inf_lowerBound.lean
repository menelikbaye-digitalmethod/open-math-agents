import FormalConjectures.ErdosProblems.«1038»

/-!
Credits. The cubic tail argument is due to J. Koizumi (19 December 2025), formalized by @Genbox in
PR #962 (https://www.erdosproblems.com/forum/thread/1038). Reused from the incumbent: the cubic
identity `1 - t (t - 3a/4)² = (a - t) (t - a/4)²` with `a³ = 16`, the estimate
`|y - r| ≤ 1 - y r ≤ exp (-y r)` on the central interval with the case split on the sign of the sum
of the roots (the sign being absorbed by a reflection), the splitting of `f` from the count of roots,
and the passage from `ℝ≥0∞` to `ℝ`.

Changed. `{|f| ≤ 1}` and `{|f| < 1}` differ by the finitely many roots of `f² - 1`, so strictness is
never tracked. The measure estimate is a single cover: for `E` the (possibly reflected) closed
sublevel set, every `x ∈ (0, a - 1)` is in `E ∩ (0, ∞)`, or `x - 3a/4` is in `E \ (0, ∞)`; translation
invariance and the splitting of `E` by `(0, ∞)` finish. Products stay over the multiset of roots.
-/

open MeasureTheory Set Polynomial Multiset Real

theorem OMA.solution : type_of% @Erdos1038.erdos_1038.variants.inf_lowerBound := by
  refine le_iInf ?_
  rintro ⟨f, m, n, h⟩
  have e := eq_of_le_of_card_le (filter_le _ _) (f.card_roots'.trans h.ge)
  have k := filter_eq_self.1 e
  rw [e] at h
  have v := (splits_iff_card_roots.2 h).eval_eq_prod_roots_of_monic m
  have q (g : ℝ → ℝ) (i : ∀ r ∈ f.roots, |g r| ≤ 1) : |(f.roots.map g).prod| ≤ 1 :=
    prod_induction (|·| ≤ 1) _
      (fun _ _ s t => by rw [abs_mul]; exact mul_le_one₀ s (abs_nonneg _) t) (by simp) (forall_mem_map_iff.2 i)
  obtain ⟨z, o, j⟩ : ∃ z : ℝ, (z = 1 ∨ z = -1) ∧ 0 ≤ z * f.roots.sum :=
    (le_total 0 f.roots.sum).elim (fun _ => ⟨1, by simpa⟩) fun _ => ⟨-1, by simpa⟩
  let a : ℝ := 2 ^ (4 / 3 : ℝ)
  have b : a ^ 3 = 16 := by norm_num [a, ← rpow_mul_natCast]
  have l : a < 4 := by nlinarith [sq_nonneg (a + 2)]
  let E := {x | |f.eval (z * x)| ≤ 1}
  have u : Ioo 0 (a - 1) ⊆ E ∩ Ioi 0 ∪ (· + -(3 * a / 4)) ⁻¹' (E \ Ioi 0) := by
    rintro x ⟨s, t⟩
    by_cases i : x ∈ E
    · exact .inl ⟨i, s⟩
    have y : 1 < x := by
      by_contra!
      have p := q (fun r => (z * x - r) * (z * x * r).exp) fun r t => by
        obtain ⟨_, _⟩ := k r t
        rw [abs_mul, abs_exp, ← le_div_iff₀ (exp_pos _), one_div, ← exp_neg]
        exact (abs_le.2 (by rcases o with rfl | rfl <;> constructor <;> nlinarith)).trans
          (one_sub_le_exp_neg _)
      have w := exp_multiset_sum (f.roots.map (z * x * ·))
      simp only [Multiset.map_map, Function.comp_def] at w
      rw [prod_map_mul, ← v, ← w, abs_mul, abs_exp] at p
      refine i ((le_mul_of_one_le_right (abs_nonneg _) (one_le_exp ?_)).trans p)
      rw [sum_map_mul_left, map_id']
      nlinarith
    refine .inr ⟨?_, by simp; linarith⟩
    by_contra w
    have p := q (fun r => (z * x - r) * (z * (x + -(3 * a / 4)) - r) ^ 2) fun r t => by
      obtain ⟨_, _⟩ := k r t
      have : 0 ≤ x - z * r ∧ 0 ≤ a - (x - z * r) := by
        rcases o with rfl | rfl <;> constructor <;> linarith
      have l := mul_nonneg this.1 (sq_nonneg (x - z * r - 3 * a / 4))
      have := mul_nonneg this.2 (sq_nonneg (x - z * r - a / 4))
      exact abs_le.2 (by rcases o with rfl | rfl <;> constructor <;> linarith)
    rw [prod_map_mul, prod_map_pow, ← v, ← v, abs_mul, abs_pow] at p
    exact p.not_gt (one_lt_mul (not_le.1 i).le (one_lt_pow₀ (not_le.1 w) two_ne_zero))
  calc
    _ = volume (Ioo 0 (a - 1)) := by
      rw [volume_Ioo, sub_zero, ENNReal.ofReal_sub _ zero_le_one,
        ← ENNReal.ofReal_rpow_of_pos two_pos]
      simp
    _ ≤ volume E := by
      rw [← measure_inter_add_sdiff E measurableSet_Ioi, ← measure_preimage_add_right _ _ (E \ _)]
      exact (measure_mono u).trans (measure_union_le _ _)
    _ = volume {x | |f.eval x| ≤ 1} := by
      have := Measure.measure_preimage_neg volume {x | |f.eval x| ≤ 1}
      rcases o with rfl | rfl <;> simpa [E]
    _ ≤ _ := measure_mono_ae (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((finite_setOfPred_isRoot (sub_ne_zero.2 fun i =>
        n (m.eq_one_of_isUnit (.of_pow_eq_one (n := 2) i two_ne_zero)))).measure_zero volume)] with x i p
      exact p.lt_of_ne fun j => i (by simp [← sq_abs, j]))
