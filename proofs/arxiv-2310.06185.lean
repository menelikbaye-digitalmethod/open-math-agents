import OMAStatements.S_arxiv_2310_06185

open OMA.S_arxiv_2310_06185
open scoped InnerProductSpace
open Filter

private lemma eventually_back {n : ℕ} (v a : Space n) (ρ : ℝ) (hρ : 0 < ρ)
    (hv : v ≠ 0) (ha : a ∉ Submodule.span ℝ {v}) :
    ∀ᶠ k in atTop, ⟪v, center ρ v a k⟫_ℝ ≤ 0 := by
  let L := Submodule.span ℝ ({v} : Set (Space n))
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp L.closed_of_finiteDimensional.isOpen_compl a ha
  have hdist (z : ℝ) : ε ≤ ‖a - z • v‖ := by
    by_contra! h
    have hm : z • v ∈ Metric.ball a ε := by
      rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact hball hm (Submodule.mem_span_singleton.mpr ⟨z, rfl⟩)
  let t : ℕ → ℝ := Nat.rec 0 (fun _ z => z + ‖a - z • v‖ / ρ)
  have step (k : ℕ) : t (k+1) = t k + ‖a - t k • v‖ / ρ := rfl
  have lower (k : ℕ) : (k : ℝ) * (ε / ρ) ≤ t k := by
    induction k with
    | zero => simp [t]
    | succ k ih =>
      rw [step, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (div_le_div_of_nonneg_right (hdist _) hρ.le)
  have repr (k : ℕ) : center ρ v a k = radial ρ (a - t k • v) := by
    induction k with
    | zero => simp [center, t]
    | succ k ih =>
      rw [center, ih, step]
      let w := a - t k • v
      change radial ρ ((ρ / ‖w‖) • w - v) = radial ρ (a - (t k + ‖w‖ / ρ) • v)
      have hw : 0 < ‖w‖ := hε.trans_le (hdist _)
      have hq : 0 < ρ / ‖w‖ := div_pos hρ hw
      have eq : (ρ / ‖w‖) • w - v =
          (ρ / ‖w‖) • (a - (t k + ‖w‖ / ρ) • v) := by
        have h1 : ρ / ‖w‖ * (‖w‖ / ρ) = 1 := by field_simp
        calc
          (ρ / ‖w‖) • w - v = (ρ / ‖w‖) • w - (ρ / ‖w‖) • ((‖w‖ / ρ) • v) := by
            rw [smul_smul, h1, one_smul]
          _ = _ := by rw [← smul_sub, add_smul, ← sub_sub]
      rw [eq]
      generalize (a - (t k + ‖w‖ / ρ) • v) = u
      by_cases hu : u = 0
      · simp [hu, radial]
      · simp only [radial, norm_smul, Real.norm_eq_abs, abs_of_pos hq, smul_smul]
        congr 1
        field_simp [ne_of_gt hq, norm_ne_zero_iff.mpr hu, ne_of_gt hw, ne_of_gt hρ]
  have hvv := real_inner_self_pos.mpr hv
  have hc : 0 < (ε / ρ) * ⟪v, v⟫_ℝ := mul_pos (div_pos hε hρ) hvv
  obtain ⟨N, hN⟩ := exists_nat_gt (⟪v, a⟫_ℝ / ((ε / ρ) * ⟪v, v⟫_ℝ))
  apply eventually_atTop.2 ⟨N, ?_⟩
  intro k hk
  have hbound : ⟪v, a⟫_ℝ ≤ t k * ⟪v, v⟫_ℝ := by
    have hcast : (N : ℝ) ≤ k := by exact_mod_cast hk
    have h' := (div_lt_iff₀ hc).mp (hN.trans_le hcast)
    rw [← mul_assoc] at h'
    exact h'.le.trans (mul_le_mul_of_nonneg_right (lower k) hvv.le)
  rw [repr, radial, real_inner_smul_right, inner_sub_right, real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hρ.le (norm_nonneg _)) (sub_nonpos.mpr hbound)

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_06185.main := by
  intro n m a b v R ρ _ _ hv _ hρ _ _ _ _ ha _
  have he : ∀ᶠ k in atTop, ∀ i, ⟪v, center ρ v (a i) k⟫_ℝ ≤ 0 :=
    eventually_all.mpr fun i => eventually_back v (a i) ρ hρ hv (ha i)
  obtain ⟨k, hk⟩ := he.exists
  refine ⟨k, fun hm => ?_⟩
  have hconv : Convex ℝ {x : Space n | ⟪v, x⟫_ℝ ≤ 0} := by
    intro x hx y hy c d hc hd _
    change ⟪v, c • x + d • y⟫_ℝ ≤ 0
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hx) (mul_nonpos_of_nonneg_of_nonpos hd hy)
  have hs : Set.range (fun i => center ρ v (a i) k) ⊆ {x : Space n | ⟪v, x⟫_ℝ ≤ 0} := by
    rintro _ ⟨i, rfl⟩
    exact hk i
  exact (not_le_of_gt (real_inner_self_pos.mpr hv)) (convexHull_min hs hconv hm)
