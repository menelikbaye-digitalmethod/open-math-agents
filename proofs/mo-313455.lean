import OMAStatements.S_mo_313455
import Mathlib

namespace OMA.W277

lemma grad_zero_max {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (hg : ContDiff ℝ 1 g) (hc : ConcaveOn ℝ Set.univ g) (x : EuclideanSpace ℝ (Fin m))
    (h0 : gradient g x = 0) (w : EuclideanSpace ℝ (Fin m)) : g w ≤ g x := by
  by_contra hlt
  push Not at hlt
  have hfd : fderiv ℝ g x = 0 := by
    have : fderiv ℝ g x = (InnerProductSpace.toDual ℝ _) (gradient g x) := by
      simp [gradient]
    rw [this, h0, map_zero]
  have hdiff : DifferentiableAt ℝ g x := (hg.differentiable (by norm_num)) x
  have hcv : ConvexOn ℝ Set.univ (fun t : ℝ => -(g (AffineMap.lineMap x w t))) := by
    have h := (hc.comp_affineMap (AffineMap.lineMap x w : ℝ →ᵃ[ℝ] _)).neg
    rw [Set.preimage_univ] at h
    exact h
  have hd : HasDerivAt (fun t : ℝ => -(g (AffineMap.lineMap x w t))) (-(fderiv ℝ g x (w - x))) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => AffineMap.lineMap x w t) (w - x) 0 := AffineMap.hasDerivAt_lineMap
    have h2 : HasFDerivAt g (fderiv ℝ g x) (AffineMap.lineMap x w (0:ℝ)) := by
      simpa using hdiff.hasFDerivAt
    exact (h2.comp_hasDerivAt 0 h1).neg
  have := hcv.le_slope_of_hasDerivAt (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) zero_lt_one hd
  rw [hfd] at this
  simp [slope] at this
  linarith

end OMA.W277

open Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_313455.main := by
  intro m r g y hr hg hc ⟨z, hz⟩ hb hstep hlim
  set M := g z with hM
  have hgc : Continuous g := hg.continuous
  have hgrad : Continuous (gradient g) := by
    have : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp this
  have hdiff : Differentiable ℝ g := hg.differentiable (by norm_num)
  set K := closure (Set.range y) with hK
  have hKc : IsCompact K := hb.isCompact_closure
  have hyK : ∀ k, y k ∈ K := fun k => subset_closure (Set.mem_range_self k)
  -- A
  have hA : ∀ δ > 0, ∃ η > 0, ∀ x ∈ K, g x ≤ M - δ → η ≤ ‖gradient g x‖ := by
    intro δ hδ
    have hSc : IsCompact (K ∩ {x | g x ≤ M - δ}) := hKc.inter_right (isClosed_le hgc continuous_const)
    by_cases hS : (K ∩ {x | g x ≤ M - δ}).Nonempty
    · obtain ⟨x0, hx0, hmin⟩ := hSc.exists_isMinOn hS (continuous_norm.comp hgrad).continuousOn
      refine ⟨‖gradient g x0‖, ?_, fun x hx hgx => hmin ⟨hx, hgx⟩⟩
      rcases (norm_nonneg (gradient g x0)).lt_or_eq with h | h
      · exact h
      · exfalso
        have h0 : gradient g x0 = 0 := norm_eq_zero.mp h.symm
        have := OMA.W277.grad_zero_max g hg hc x0 h0 z
        have := hx0.2
        simp only [Set.mem_setOf_eq] at this
        linarith
    · refine ⟨1, one_pos, fun x hx hgx => ?_⟩
      exact absurd ⟨x, hx, hgx⟩ hS
  -- A'
  have hA' : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ε ≤ ‖gradient g x‖ → g x ≤ M - δ := by
    intro ε hε
    have hSc : IsCompact (K ∩ {x | ε ≤ ‖gradient g x‖}) :=
      hKc.inter_right (isClosed_le continuous_const (continuous_norm.comp hgrad))
    by_cases hS : (K ∩ {x | ε ≤ ‖gradient g x‖}).Nonempty
    · obtain ⟨x0, hx0, hmax⟩ := hSc.exists_isMaxOn hS hgc.continuousOn
      refine ⟨M - g x0, ?_, fun x hx hgx => ?_⟩
      · by_contra hle
        push Not at hle
        have hloc : IsLocalMax g x0 := Filter.Eventually.of_forall (fun w => by
          have := hz w; linarith)
        have h0 : gradient g x0 = 0 := by
          simp [gradient, hloc.fderiv_eq_zero]
        have := hx0.2
        simp only [Set.mem_setOf_eq, h0, norm_zero] at this
        linarith
      · have := hmax ⟨hx, hgx⟩
        simp only [Set.mem_setOf_eq] at this
        linarith
    · refine ⟨1, one_pos, fun x hx hgx => ?_⟩
      exact absurd ⟨x, hx, hgx⟩ hS
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδK⟩ := hA' ε hε
  obtain ⟨η, hη, hηK⟩ := hA (δ / 2) (by linarith)
  set c := r * η ^ 2 with hc_def
  have hcpos : 0 < c := by positivity
  set e := min (c / 2) (δ / 2) with he
  have hepos : 0 < e := lt_min (by linarith) (by linarith)
  have he1 : e ≤ c / 2 := min_le_left _ _
  have he2 : e ≤ δ / 2 := min_le_right _ _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim e hepos
  have hN' : ∀ k ≥ N, g (OMA.S_mo_313455.step r g (y k)) - e < g (y (k + 1)) := by
    intro k hk
    have := hN k hk
    rw [Real.dist_eq, sub_zero, abs_lt] at this
    linarith [this.1]
  have hak : ∀ k, 0 ≤ r * ‖gradient g (y k)‖ ^ 2 := fun k => by positivity
  have step1 : ∀ k ≥ N, g (y k) ≤ M - δ / 2 → g (y k) + c / 2 < g (y (k + 1)) := by
    intro k hk hv
    have hη' : η ≤ ‖gradient g (y k)‖ := hηK _ (hyK k) hv
    have : c ≤ r * ‖gradient g (y k)‖ ^ 2 := by
      rw [hc_def]
      apply mul_le_mul_of_nonneg_left _ hr.le
      exact pow_le_pow_left₀ hη.le hη' 2
    have := hstep k
    have := hN' k hk
    linarith
  have step2 : ∀ k ≥ N, M - δ / 2 < g (y k) → M - δ < g (y (k + 1)) := by
    intro k hk hv
    have := hstep k
    have := hN' k hk
    have := hak k
    linarith
  have step3 : ∃ k0 ≥ N, M - δ / 2 < g (y k0) := by
    by_contra hcon
    push Not at hcon
    have hind : ∀ n : ℕ, g (y N) + n * (c / 2) ≤ g (y (N + n)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := step1 (N + n) (by omega) (hcon _ (by omega))
        push_cast
        rw [← add_assoc]
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((M - g (y N)) / (c / 2))
    have h1 := hind n
    have h2 := hz (y (N + n))
    rw [div_lt_iff₀ (by linarith)] at hn
    linarith
  obtain ⟨k0, hk0N, hk0⟩ := step3
  have step4 : ∀ n : ℕ, M - δ < g (y (k0 + n)) := by
    intro n
    induction n with
    | zero => simpa using (by linarith : M - δ < g (y k0))
    | succ n ih =>
      rw [← add_assoc]
      by_cases hv : g (y (k0 + n)) ≤ M - δ / 2
      · have := step1 (k0 + n) (by omega) hv
        linarith
      · push Not at hv
        exact step2 (k0 + n) (by omega) hv
  refine ⟨k0, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra hge
  push Not at hge
  have h1 := hδK _ (hyK n) hge
  have h2 := step4 (n - k0)
  rw [Nat.add_sub_cancel' hn] at h2
  linarith
