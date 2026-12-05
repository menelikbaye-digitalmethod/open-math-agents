import OMAStatements.S_mo_227865

open OMA.S_mo_227865

theorem OMA.solution : type_of% @OMA.S_mo_227865.main := by
  refine ⟨fun a b h => dense_addSubgroupClosure_pair_iff.2 h, ?_⟩
  intro n S
  set G : Set (Fin n → ℝ) := (fun v : Fin n → ℚ => fun i => (v i : ℝ)) '' (S : Set (Fin n → ℚ))
  set D : ℕ := ∏ v ∈ S, ∏ i, (v i).den with hD
  have hDpos : 0 < D := Finset.prod_pos fun v _ => Finset.prod_pos fun i _ => (v i).den_pos
  -- every element of the subgroup has coordinates in `(1/D) ℤ`
  have hint : ∀ x ∈ AddSubgroup.closure G, ∀ i, ∃ z : ℤ, (D : ℝ) * x i = z := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      intro i
      have hdvd : (v i).den ∣ D :=
        (Finset.dvd_prod_of_mem (fun i => (v i).den) (Finset.mem_univ i)).trans
          (Finset.dvd_prod_of_mem (fun v => ∏ i, (v i).den) hv)
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨(v i).num * c, ?_⟩
      have hq : ((v i : ℚ) : ℝ) = (v i).num / (v i).den := by
        rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
      simp only
      rw [hq, hc]
      have : ((v i).den : ℝ) ≠ 0 := by exact_mod_cast (v i).den_pos.ne'
      push_cast
      field_simp
    | zero => intro i; exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      intro i
      obtain ⟨z1, h1⟩ := hx i
      obtain ⟨z2, h2⟩ := hy i
      exact ⟨z1 + z2, by simp only [Pi.add_apply]; push_cast; rw [mul_add, h1, h2]⟩
    | neg x _ hx =>
      intro i
      obtain ⟨z1, h1⟩ := hx i
      exact ⟨-z1, by simp only [Pi.neg_apply]; push_cast; rw [mul_neg, h1]⟩
  apply discreteTopology_of_isOpen_singleton_zero
  rw [isOpen_induced_iff]
  refine ⟨Metric.ball 0 (1 / D), Metric.isOpen_ball, ?_⟩
  ext ⟨x, hx⟩
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff]
  constructor
  · intro hlt
    apply Subtype.ext
    funext i
    obtain ⟨z, hz⟩ := hint x hx i
    have hle : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
    have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
    have habs : |(D : ℝ) * x i| < 1 := by
      rw [abs_mul, abs_of_pos hDr]
      rw [Real.norm_eq_abs] at hle
      calc (D : ℝ) * |x i| ≤ D * ‖x‖ := by gcongr
        _ < D * (1 / D) := by gcongr
        _ = 1 := by field_simp
    rw [hz] at habs
    have hz0 : z = 0 := by
      have : |(z : ℝ)| < 1 := habs
      rw [← Int.cast_abs] at this
      have : |z| < 1 := by exact_mod_cast this
      obtain ⟨h1, h2⟩ := abs_lt.1 this
      omega
    rw [hz0, Int.cast_zero] at hz
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
    have : (D : ℝ) ≠ 0 := hDr.ne'
    exact (mul_eq_zero.1 hz).resolve_left this
  · intro h
    rw [Subtype.ext_iff] at h
    simp only [ZeroMemClass.coe_zero] at h
    rw [h, norm_zero]
    have : (0 : ℝ) < D := by exact_mod_cast hDpos
    positivity
