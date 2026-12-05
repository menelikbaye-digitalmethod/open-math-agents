import OMAStatements.S_mo_297860

open Filter OMA.S_mo_297860
open scoped ENNReal Topology

private abbrev V := lp (fun _ : ℕ => ℝ) ∞
private abbrev EndV := V →L[ℝ] V

private noncomputable def weight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private theorem weight_le_one (n : ℕ) : weight n ≤ 1 := by
  unfold weight
  apply (div_le_one (by positivity)).2
  linarith [Nat.cast_nonneg (α := ℝ) n]

private noncomputable def weights : V :=
  ⟨weight, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    change ‖weight n‖ ≤ 1
    rw [Real.norm_of_nonneg (weight_pos n).le]
    exact weight_le_one n⟩⟩

private noncomputable def diag : EndV := ContinuousLinearMap.mul ℝ V weights

private theorem diag_apply (v : V) (n : ℕ) : (diag v) n = weight n * v n := rfl

private theorem norm_diag_le : ‖diag‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_mul_apply_le ℝ V weights).trans (lp.norm_le_of_forall_le' 1 ?_)
  intro n
  change ‖weight n‖ ≤ 1
  rw [Real.norm_of_nonneg (weight_pos n).le]
  exact weight_le_one n

private noncomputable def e (n : ℕ) : V := lp.single ∞ n 1

private theorem norm_e (n : ℕ) : ‖e n‖ = 1 := by
  simp [e, lp.norm_single (by simp : (0 : ℝ≥0∞) < ∞)]

private theorem norm_diag_e (n : ℕ) : ‖diag (e n)‖ ≤ weight n := by
  apply lp.norm_le_of_forall_le' (weight n)
  intro j
  rw [diag_apply]
  by_cases hj : j = n
  · subst j
    simp [e, Real.norm_of_nonneg (weight_pos n).le]
  · have hzero : e n j = 0 := lp.single_apply_ne ∞ n 1 hj
    rw [hzero, mul_zero, norm_zero]
    exact (weight_pos n).le

-- Use the operator norm and addition, with the product a ⋆ b = a ∘ diag ∘ b.
private def WeightedOperators := EndV

private def toEnd (a : WeightedOperators) : EndV := a

private noncomputable abbrev weightedRing : NonUnitalRing WeightedOperators :=
  { (inferInstance : NonUnitalRing EndV) with
    mul := fun a b => (toEnd a).comp (diag.comp (toEnd b))
    mul_assoc := by
      intro a b c
      rfl
    zero_mul := by
      intro a
      change (0 : EndV).comp (diag.comp (toEnd a)) = 0
      exact ContinuousLinearMap.zero_comp _
    mul_zero := by
      intro a
      change (toEnd a).comp (diag.comp (0 : EndV)) = 0
      simp
    left_distrib := by
      intro a b c
      change (toEnd a).comp (diag.comp (toEnd b + toEnd c)) =
        (toEnd a).comp (diag.comp (toEnd b)) + (toEnd a).comp (diag.comp (toEnd c))
      rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add]
    right_distrib := by
      intro a b c
      change (toEnd a + toEnd b).comp (diag.comp (toEnd c)) =
        (toEnd a).comp (diag.comp (toEnd c)) + (toEnd b).comp (diag.comp (toEnd c))
      exact ContinuousLinearMap.add_comp _ _ _ }

private noncomputable instance : NonUnitalNormedRing WeightedOperators where
  toNonUnitalRing := weightedRing
  toMetricSpace := (inferInstance : MetricSpace EndV)
  toNorm := (inferInstance : Norm EndV)
  norm_mul_le := fun a b => by
    change ‖(toEnd a).comp (diag.comp (toEnd b))‖ ≤ ‖toEnd a‖ * ‖toEnd b‖
    calc
      _ ≤ ‖toEnd a‖ * ‖diag.comp (toEnd b)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖toEnd a‖ * (‖diag‖ * ‖toEnd b‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ _ := by
        nth_rw 2 [← one_mul ‖toEnd b‖]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right norm_diag_le (norm_nonneg _))
          (norm_nonneg _)
  dist_eq := fun x y => dist_eq_norm_neg_add (toEnd x) (toEnd y)

private instance : Nontrivial V :=
  ⟨⟨e 0, 0, by
    intro he
    have hn := norm_e 0
    rw [he, norm_zero] at hn
    norm_num at hn⟩⟩

private noncomputable instance : NormedSpace ℝ WeightedOperators :=
  inferInstanceAs (NormedSpace ℝ EndV)

private instance : CompleteSpace WeightedOperators :=
  inferInstanceAs (CompleteSpace EndV)

private instance : IsScalarTower ℝ WeightedOperators WeightedOperators :=
  ⟨fun c a b => by
    change (c • (toEnd a)).comp (diag.comp (toEnd b)) = c • (toEnd a).comp (diag.comp (toEnd b))
    rfl⟩

private instance : SMulCommClass ℝ WeightedOperators WeightedOperators :=
  ⟨fun c a b => by
    change c • (toEnd a).comp (diag.comp (toEnd b)) = (toEnd a).comp (diag.comp (c • (toEnd b)))
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul]⟩

private noncomputable def action : WeightedOperators →ₙₐ[ℝ] EndV where
  toFun a := (toEnd a).comp diag
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def coord (n : ℕ) : V →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v => v n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun v => by
      change ‖v n‖ ≤ 1 * ‖v‖
      simpa only [one_mul] using lp.norm_apply_le_norm ENNReal.top_ne_zero v n)

private theorem action_irreducible : IrreducibleAction (fun a x => action a x) := by
  intro x hx y
  have hj : ∃ j, x j ≠ 0 := by
    by_contra! hz
    apply hx
    apply Subtype.ext
    funext j
    exact hz j
  obtain ⟨j, hj⟩ := hj
  have hd : (diag x) j ≠ 0 := by
    rw [diag_apply]
    exact mul_ne_zero (weight_pos j).ne' hj
  refine ⟨(coord j).smulRight (((diag x) j)⁻¹ • y), ?_⟩
  change (diag x) j • (((diag x) j)⁻¹ • y) = y
  rw [smul_smul, mul_inv_cancel₀ hd, one_smul]

private theorem incomplete_has_index {ι : Type*} {U : Ultrafilter ι}
    (hU : CountablyIncomplete U) :
    ∃ ind : ι → ℕ, ∀ N : ℕ, ∀ᶠ i in (U : Filter ι), N ≤ ind i := by
  classical
  obtain ⟨s, hs, hwhole⟩ := hU
  let ind (i : ι) := if h : ∃ n, i ∉ s n then Nat.find h else 0
  refine ⟨ind, fun N => ?_⟩
  have hmissing : ∀ᶠ i in (U : Filter ι), ∃ n, i ∉ s n := by
    have hc : ∀ᶠ i in (U : Filter ι), i ∈ (⋂ n, s n)ᶜ :=
      U.compl_mem_iff_notMem.mpr hwhole
    simpa only [Set.mem_compl_iff, Set.mem_iInter, not_forall] using hc
  have hprefix : ∀ᶠ i in (U : Filter ι), ∀ n ∈ Finset.range N, i ∈ s n :=
    (eventually_all_finset _).2 (fun n _ => hs n)
  filter_upwards [hmissing, hprefix] with i hi hp
  dsimp [ind]
  rw [dif_pos hi]
  by_contra! hn
  exact Nat.find_spec hi (hp _ (Finset.mem_range.mpr hn))

/-- The diagonal weights preserve algebraic irreducibility at each nonzero vector.
Unit vectors on coordinates escaping to infinity lose this property in the ultrapower. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297860.main) := by
  intro h
  have hb : ∃ C : ℝ, ∀ a : WeightedOperators, ∀ x : V, ‖action a x‖ ≤ C * ‖a‖ * ‖x‖ := by
    refine ⟨1, fun a x => ?_⟩
    change ‖(toEnd a) (diag x)‖ ≤ 1 * ‖(toEnd a)‖ * ‖x‖
    calc
      _ ≤ ‖(toEnd a)‖ * ‖diag x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
        rw [one_mul]
        gcongr
        exact (diag.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right norm_diag_le (norm_nonneg x))
  obtain ⟨ι, U, hU, hirr⟩ := h ℝ WeightedOperators V action hb action_irreducible
  obtain ⟨ind, hind⟩ := incomplete_has_index hU
  let x : ι → V := fun i => e (ind i)
  let y : ι → V := fun _ => e 0
  have hx : NormBounded x := ⟨1, fun i => le_of_eq (norm_e (ind i))⟩
  have hy : NormBounded y := ⟨1, fun _ => le_of_eq (norm_e 0)⟩
  have hxn : ¬ Tendsto (fun i => ‖x i‖) (U : Filter ι) (𝓝 0) := by
    simp only [x, norm_e, tendsto_const_nhds_iff, one_ne_zero, not_false_eq_true]
  obtain ⟨a, ⟨C, hC⟩, ha⟩ := hirr x hx hxn y hy
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C)
  have hsmall : ∀ᶠ i in (U : Filter ι), ‖action (a i) (x i) - y i‖ < (1/2 : ℝ) :=
    ha.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨i, hni, hsi⟩ := ((hind N).and hsmall).exists
  have hbound : ‖action (a i) (x i)‖ < (1/2 : ℝ) := by
    change ‖(toEnd (a i)) (diag (e (ind i)))‖ < _
    calc
      _ ≤ ‖(toEnd (a i))‖ * ‖diag (e (ind i))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * weight (ind i) :=
        mul_le_mul (hC i) (norm_diag_e (ind i)) (norm_nonneg _) ((norm_nonneg _).trans (hC i))
      _ < _ := by
        unfold weight
        rw [mul_one_div]
        apply (div_lt_iff₀ (by positivity)).2
        exact (show C < (1 / 2 : ℝ) * ((ind i : ℝ) + 1) by
          have hcast : (N : ℝ) ≤ (ind i : ℝ) := by exact_mod_cast hni
          linarith)
  have ht := norm_sub_le (action (a i) (x i)) (action (a i) (x i) - y i)
  rw [sub_sub_cancel] at ht
  change ‖e 0‖ ≤ _ at ht
  rw [norm_e] at ht
  linarith
