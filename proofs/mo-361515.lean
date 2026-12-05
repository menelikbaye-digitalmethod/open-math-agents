import OMAStatements.S_mo_361515

/-!
# Proof of MathOverflow 361515 (Principle of Condensation of Singularities)

We prove the Banach-space quantifier swap using the Baire Category Theorem.
For each (i, M) : ℕ × ℕ, the set
  U(i, M) = {x : V | ∃ j : ℕ, (M : ℝ) < ‖φ i j x‖}
is open (as a union of preimages of open rays under continuous seminorms) and dense
(by perturbing any x in the direction of a vector v witnessing unboundedness for i).
Since V is a complete metric space, V is a Baire space, so ⋂ p : ℕ × ℕ, U p is dense
and hence nonempty; any element f in this intersection satisfies sup_j ‖φ i j f‖ = ∞
for all i.
-/

theorem OMA.solution : type_of% @OMA.S_mo_361515.main := by
  intro 𝕜 _ V _ _ _ φ
  constructor
  · intro h
    have h_top_gt : ∀ (i : ℕ) (w : V),
        (⨆ j : ℕ, ENNReal.ofReal ‖φ i j w‖) = ⊤ → ∀ R : ℝ, ∃ j : ℕ, R < ‖φ i j w‖ := by
      intro i w hw R
      obtain ⟨j, hj⟩ := iSup_eq_top.mp hw (ENNReal.ofReal (max R 0)) ENNReal.ofReal_lt_top
      exact ⟨j, lt_of_le_of_lt (le_max_left R 0)
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right R 0)).mp hj)⟩
    let U : ℕ × ℕ → Set V := fun p => {x : V | ∃ j : ℕ, (p.2 : ℝ) < ‖φ p.1 j x‖}
    have hU_open : ∀ p : ℕ × ℕ, IsOpen (U p) := by
      intro p
      have hU_eq : U p = ⋃ j : ℕ, {x : V | (p.2 : ℝ) < ‖φ p.1 j x‖} := by
        ext x
        simp [U]
      rw [hU_eq]
      exact isOpen_iUnion fun j => isOpen_lt continuous_const (φ p.1 j).continuous.norm
    have hU_dense : ∀ p : ℕ × ℕ, Dense (U p) := by
      intro p
      rw [Metric.dense_iff]
      intro x ε hε
      obtain ⟨v, hv⟩ := h p.1
      have hv_ne : v ≠ 0 := by
        rintro rfl
        obtain ⟨j, hj⟩ := h_top_gt p.1 0 hv 0
        simp at hj
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let t : ℝ := ε / (2 * ‖v‖)
      have ht_pos : 0 < t := div_pos hε (by linarith)
      obtain ⟨j, hj⟩ := h_top_gt p.1 v hv ((2 * (p.2 : ℝ) + 1) / t)
      by_cases hx : (p.2 : ℝ) < ‖φ p.1 j x‖
      · exact ⟨x, Metric.mem_ball_self hε, ⟨j, hx⟩⟩
      · have hx' : ‖φ p.1 j x‖ ≤ (p.2 : ℝ) := not_lt.mp hx
        refine ⟨x + (t : 𝕜) • v, ?_, ⟨j, ?_⟩⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            RCLike.norm_ofReal, abs_of_pos ht_pos]
          have hmul : t * ‖v‖ = ε / 2 := by
            dsimp only [t]
            rw [div_mul_eq_div_div, div_eq_mul_inv (ε / 2) ‖v‖,
              inv_mul_cancel_right₀ hv_pos.ne' (ε / 2)]
          linarith
        · have hmap : φ p.1 j (x + (t : 𝕜) • v) = φ p.1 j x + (t : 𝕜) * φ p.1 j v := by
            rw [map_add, map_smul, smul_eq_mul]
          have htri : ‖(t : 𝕜) * φ p.1 j v‖ ≤
              ‖φ p.1 j x + (t : 𝕜) * φ p.1 j v‖ + ‖φ p.1 j x‖ := by
            simpa only [add_sub_cancel_left] using
              norm_sub_le (φ p.1 j x + (t : 𝕜) * φ p.1 j v) (φ p.1 j x)
          have hnorm : ‖(t : 𝕜) * φ p.1 j v‖ = t * ‖φ p.1 j v‖ := by
            rw [norm_mul, RCLike.norm_ofReal, abs_of_pos ht_pos]
          have hgt : 2 * (p.2 : ℝ) + 1 < t * ‖φ p.1 j v‖ := by
            rw [mul_comm t]
            exact (div_lt_iff₀ ht_pos).mp hj
          rw [hmap]
          linarith
    have h_dense : Dense (⋂ p : ℕ × ℕ, U p) :=
      dense_iInter_of_isOpen hU_open hU_dense
    obtain ⟨f, hf⟩ := h_dense.nonempty_iff.mpr ⟨0⟩
    refine ⟨f, fun i => ?_⟩
    rw [iSup_eq_top]
    intro b hb
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hb.ne
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (M : ℝ) < ‖φ i j f‖ := Set.mem_iInter.mp hf (i, M)
    exact ⟨j, hM.trans (ENNReal.natCast_lt_ofReal.mpr hj)⟩
  · rintro ⟨f, hf⟩ i
    exact ⟨f, hf i⟩
