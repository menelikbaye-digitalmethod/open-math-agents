import OMAStatements.S_mo_153191

namespace OMA.Mo153191

open Filter Topology BoundedContinuousFunction S_mo_153191

abbrev Block := ℝ × ℝ × ℝ
abbrev Space := ℕ →ᵇ Block

noncomputable def weight (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

theorem weight_pos (i : ℕ) : 0 < weight i := by
  unfold weight
  positivity

theorem weight_antitone : Antitone weight := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)

theorem weight_le_one (i : ℕ) : weight i ≤ 1 :=
  (weight_antitone (Nat.zero_le i)).trans (by norm_num [weight])

theorem weight_tendsto : Tendsto weight atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

-- Observe the left endpoint, midpoint, and right endpoint. Only the midpoint
-- sees the third coordinate, and its coefficient tends to zero.
noncomputable def observe (i : ℕ) (p : Block) : Block :=
  (p.1 - p.2.1, p.1 + weight i * p.2.2, p.1 + p.2.1)

theorem block_le {p q : Block} :
    p ≤ q ↔ p.1 ≤ q.1 ∧ p.2.1 ≤ q.2.1 ∧ p.2.2 ≤ q.2.2 := Iff.rfl

theorem observe_zero (i : ℕ) : observe i 0 = 0 := by
  simp [observe]

theorem observe_add (i : ℕ) (p q : Block) :
    observe i (p + q) = observe i p + observe i q := by
  apply Prod.ext
  · simp [observe]
    ring
  · apply Prod.ext <;> simp [observe] <;> ring

theorem observe_sub (i : ℕ) (p q : Block) :
    observe i (p - q) = observe i p - observe i q := by
  apply Prod.ext
  · simp [observe]
    ring
  · apply Prod.ext <;> simp [observe] <;> ring

theorem observe_neg (i : ℕ) (p : Block) :
    observe i (-p) = -observe i p := by
  simpa [observe_zero] using observe_sub i 0 p

theorem observe_smul (i : ℕ) (a : ℝ) (p : Block) :
    observe i (a • p) = a • observe i p := by
  apply Prod.ext
  · simp [observe, smul_eq_mul]
    ring
  · apply Prod.ext <;> simp [observe, smul_eq_mul] <;> ring

theorem observe_injective (i : ℕ) (p : Block) (h : observe i p = 0) : p = 0 := by
  have h₁ : p.1 - p.2.1 = 0 := congrArg Prod.fst h
  have h₂ : p.1 + weight i * p.2.2 = 0 := congrArg (fun q => q.2.1) h
  have h₃ : p.1 + p.2.1 = 0 := congrArg (fun q => q.2.2) h
  have ha : p.1 = 0 := by linarith
  have hb : p.2.1 = 0 := by linarith
  have hc : weight i * p.2.2 = 0 := by simpa [ha] using h₂
  exact Prod.ext ha (Prod.ext hb ((mul_eq_zero.mp hc).resolve_left (weight_pos i).ne'))

theorem observe_continuous (i : ℕ) : Continuous (observe i) := by
  unfold observe
  fun_prop

def cone : Set Space := {f | ∀ i, 0 ≤ observe i (f i)}

theorem mem_cone {f : Space} : f ∈ cone ↔ ∀ i, 0 ≤ observe i (f i) := Iff.rfl

theorem sub_mem_cone (f g : Space) :
    f - g ∈ cone ↔ ∀ i, observe i (g i) ≤ observe i (f i) := by
  simp only [mem_cone, BoundedContinuousFunction.sub_apply, observe_sub, sub_nonneg]

theorem cone_closed : IsClosed cone := by
  have he : cone = ⋂ i : ℕ, {f : Space | 0 ≤ observe i (f i)} := by
    ext f
    simp [cone]
  rw [he]
  exact isClosed_iInter fun i =>
    isClosed_le continuous_const ((observe_continuous i).comp (continuous_eval_const i))

theorem cone_add (f : Space) (hf : f ∈ cone) (g : Space) (hg : g ∈ cone) :
    f + g ∈ cone := by
  intro i
  change 0 ≤ observe i (f i + g i)
  rw [observe_add]
  exact add_nonneg (hf i) (hg i)

theorem cone_smul (a : ℝ) (ha : 0 ≤ a) (f : Space) (hf : f ∈ cone) :
    a • f ∈ cone := by
  intro i
  change 0 ≤ observe i (a • f i)
  rw [observe_smul]
  exact smul_nonneg ha (hf i)

theorem cone_pointed (f : Space) (hf : f ∈ cone) (hn : -f ∈ cone) : f = 0 := by
  apply DFunLike.ext
  intro i
  have hi : 0 ≤ observe i (-(f i)) := hn i
  rw [observe_neg, neg_nonneg] at hi
  exact observe_injective i (f i) (le_antisymm hi (hf i))

theorem cone_solid : (interior cone).Nonempty := by
  let e : Space := const ℕ (1, 0, 0)
  refine ⟨e, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨1 / 4, by norm_num, ?_⟩)⟩
  intro f hf i
  have hd : ‖f - e‖ < 1 / 4 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hf
  have hnorm := (norm_coe_le_norm (f - e) i).trans_lt hd
  change ‖((f i).1 - 1, (f i).2.1 - 0, (f i).2.2 - 0)‖ < 1 / 4 at hnorm
  simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_lt, sub_zero] at hnorm
  have hc : -(1 / 4 : ℝ) ≤ weight i * (f i).2.2 := calc
    -(1 / 4 : ℝ) ≤ weight i * (-(1 / 4 : ℝ)) := by linarith [weight_le_one i]
    _ ≤ weight i * (f i).2.2 :=
      mul_le_mul_of_nonneg_left hnorm.2.2.1.le (weight_pos i).le
  change 0 ≤ (f i).1 - (f i).2.1 ∧
      0 ≤ (f i).1 + weight i * (f i).2.2 ∧ 0 ≤ (f i).1 + (f i).2.1
  exact ⟨by linarith [hnorm.1.1, hnorm.2.1.2], by linarith [hnorm.1.1],
    by linarith [hnorm.1.1, hnorm.2.1.1]⟩

structure Index where
  block : ℕ
  side : Bool

-- Both sides of a block occur in every tail starting at that block.
instance : Preorder Index where
  le a b := a.block ≤ b.block
  le_refl _ := le_rfl
  le_trans _ _ _ := Nat.le_trans

instance : IsDirected Index (· ≤ ·) where
  directed a b := by
    refine ⟨⟨max a.block b.block, false⟩, ?_, ?_⟩
    · exact le_max_left a.block b.block
    · exact le_max_right a.block b.block

instance : Nonempty Index := ⟨⟨0, false⟩⟩

noncomputable def spikeBlock (i : ℕ) (s : Bool) : Block :=
  (weight i, if s then weight i else -weight i, 0)

theorem observe_spike_false (i : ℕ) :
    observe i (spikeBlock i false) = (2 * weight i, weight i, 0) := by
  simp [observe, spikeBlock, two_mul, sub_neg_eq_add]

theorem observe_spike_true (i : ℕ) :
    observe i (spikeBlock i true) = (0, weight i, 2 * weight i) := by
  simp [observe, spikeBlock, two_mul]

theorem spikeBlock_norm (i : ℕ) (s : Bool) : ‖spikeBlock i s‖ = weight i := by
  cases s <;> simp [spikeBlock, Prod.norm_def, Real.norm_eq_abs, abs_of_pos (weight_pos i),
    (weight_pos i).le]

noncomputable def topBlock (i : ℕ) : Block := (2 * weight i, 0, -1)

-- In the observed coordinates this is the pointwise maximum of the two spikes.
theorem observe_topBlock (i : ℕ) :
    observe i (topBlock i) = (2 * weight i, weight i, 2 * weight i) := by
  simp [observe, topBlock, two_mul]

theorem observe_spike_nonneg (i : ℕ) (s : Bool) : 0 ≤ observe i (spikeBlock i s) := by
  have hw : 0 ≤ 2 * weight i := by linarith [weight_pos i]
  cases s
  · rw [observe_spike_false, block_le]
    exact ⟨hw, (weight_pos i).le, le_rfl⟩
  · rw [observe_spike_true, block_le]
    exact ⟨le_rfl, (weight_pos i).le, hw⟩

theorem observe_top_nonneg (i : ℕ) : 0 ≤ observe i (topBlock i) := by
  rw [observe_topBlock, block_le]
  have hw : 0 ≤ 2 * weight i := by linarith [weight_pos i]
  exact ⟨hw, (weight_pos i).le, hw⟩

theorem observe_spike_le_top (i : ℕ) (s : Bool) :
    observe i (spikeBlock i s) ≤ observe i (topBlock i) := by
  have hw : 0 ≤ 2 * weight i := by linarith [weight_pos i]
  cases s
  · rw [observe_spike_false, observe_topBlock, block_le]
    exact ⟨le_rfl, le_rfl, hw⟩
  · rw [observe_spike_true, observe_topBlock, block_le]
    exact ⟨hw, le_rfl, le_rfl⟩

noncomputable def spike (a : Index) : Space :=
  ofNormedAddCommGroupDiscrete
    (fun i => if i = a.block then spikeBlock a.block a.side else 0) (weight a.block) (by
      intro i
      split
      · rw [spikeBlock_norm]
      · simpa using (weight_pos a.block).le)

theorem spike_on (a : Index) : spike a a.block = spikeBlock a.block a.side := by
  simp [spike]

theorem spike_off (a : Index) {i : ℕ} (hi : i ≠ a.block) : spike a i = 0 := by
  simp [spike, hi]

theorem spike_norm (a : Index) : ‖spike a‖ ≤ weight a.block := by
  apply norm_le_of_nonempty.mpr
  intro i
  by_cases h : i = a.block
  · subst i
    rw [spike_on, spikeBlock_norm]
  · rw [spike_off a h, norm_zero]
    exact (weight_pos a.block).le

theorem spike_mem (a : Index) : spike a ∈ cone := by
  intro i
  by_cases h : i = a.block
  · subst i
    rw [spike_on]
    exact observe_spike_nonneg _ _
  · rw [spike_off a h, observe_zero]

noncomputable def upper (n : ℕ) : Space :=
  ofNormedAddCommGroupDiscrete (fun i => if n ≤ i then topBlock i else 0) 2 (by
    intro i
    split
    · simpa [topBlock, Prod.norm_def, Real.norm_eq_abs, abs_of_pos (weight_pos i)]
        using weight_le_one i
    · simp)

theorem upper_on {n i : ℕ} (h : n ≤ i) : upper n i = topBlock i := by
  simp [upper, h]

theorem upper_off {n i : ℕ} (h : ¬ n ≤ i) : upper n i = 0 := by
  simp [upper, h]

theorem upper_mem (n : ℕ) : upper n ∈ cone := by
  intro i
  by_cases h : n ≤ i
  · rw [upper_on h]
    exact observe_top_nonneg i
  · rw [upper_off h, observe_zero]

theorem upper_norm (n : ℕ) : 1 ≤ ‖upper n‖ := by
  apply le_trans _ (norm_coe_le_norm (upper n) n)
  rw [upper_on le_rfl]
  simp [topBlock, Prod.norm_def]

theorem spike_tendsto : Tendsto spike atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (weight_tendsto.eventually (gt_mem_nhds hε))
  filter_upwards [eventually_ge_atTop (⟨N, false⟩ : Index)] with a ha
  rw [dist_zero_right]
  exact (spike_norm a).trans_lt (hN a.block ha)

theorem upper_not_tendsto : ¬ Tendsto (fun a : Index => upper a.block) atTop (𝓝 0) := by
  intro h
  obtain ⟨a, ha⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h 1 zero_lt_one)
  exact (not_lt_of_ge (upper_norm a.block)) (by simpa only [dist_zero_right] using ha a le_rfl)

theorem tail_inf (a : Index) :
    IsInfK cone {v | ∃ b : Index, a ≤ b ∧ spike b = v} 0 := by
  constructor
  · rintro _ ⟨b, _, rfl⟩
    simpa only [sub_zero] using spike_mem b
  · intro u hu
    apply (sub_mem_cone 0 u).mpr
    intro i
    change observe i (u i) ≤ observe i (0 : Block)
    let b : Index := ⟨max a.block (i + 1), false⟩
    have hab : a ≤ b := le_max_left a.block (i + 1)
    have hib : i ≠ b.block :=
      ne_of_lt ((Nat.lt_succ_self i).trans_le (le_max_right a.block (i + 1)))
    have h := (sub_mem_cone (spike b) u).mp (hu (spike b) ⟨b, hab, rfl⟩) i
    simpa only [spike_off b hib] using h

theorem tail_sup (a : Index) :
    IsSupK cone {v | ∃ b : Index, a ≤ b ∧ spike b = v} (upper a.block) := by
  constructor
  · rintro _ ⟨b, hab, rfl⟩
    apply (sub_mem_cone (upper a.block) (spike b)).mpr
    intro i
    by_cases hi : i = b.block
    · subst i
      rw [spike_on, upper_on (show a.block ≤ b.block from hab)]
      exact observe_spike_le_top _ _
    · rw [spike_off b hi, observe_zero]
      exact upper_mem a.block i
  · intro u hu
    apply (sub_mem_cone u (upper a.block)).mpr
    intro i
    by_cases hi : a.block ≤ i
    · rw [upper_on hi, observe_topBlock, block_le]
      have hl := (sub_mem_cone u (spike ⟨i, false⟩)).mp
        (hu _ ⟨⟨i, false⟩, hi, rfl⟩) i
      have hr := (sub_mem_cone u (spike ⟨i, true⟩)).mp
        (hu _ ⟨⟨i, true⟩, hi, rfl⟩) i
      rw [show spike ⟨i, false⟩ i = spikeBlock i false from spike_on _, observe_spike_false,
        block_le] at hl
      rw [show spike ⟨i, true⟩ i = spikeBlock i true from spike_on _, observe_spike_true,
        block_le] at hr
      exact ⟨hl.1, hl.2.1, hr.2.2⟩
    · rw [upper_off hi]
      have h := (sub_mem_cone u (spike a)).mp (hu _ ⟨a, le_rfl, rfl⟩) i
      have hne : i ≠ a.block := ne_of_lt (Nat.lt_of_not_ge hi)
      simpa only [spike_off a hne] using h

theorem cone_not_normal :
    ¬ ∃ C : ℝ, ∀ x y : Space, x ∈ cone → y - x ∈ cone → ‖x‖ ≤ C * ‖y‖ := by
  rintro ⟨C, hC⟩
  have hlim : Tendsto (fun n => C * (2 * weight n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (weight_tendsto.const_mul 2).const_mul C
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  let y : Space := const ℕ (2 * weight n, 0, 0)
  have hy : y - upper n ∈ cone := by
    apply (sub_mem_cone y (upper n)).mpr
    intro i
    have hyi : observe i (y i) = (2 * weight n, 2 * weight n, 2 * weight n) := by
      simp [y, observe]
    rw [hyi]
    by_cases hi : n ≤ i
    · rw [upper_on hi, observe_topBlock, block_le]
      have h₂ : 2 * weight i ≤ 2 * weight n := by linarith [weight_antitone hi]
      have h₁ : weight i ≤ 2 * weight i := by linarith [weight_pos i]
      exact ⟨h₂, h₁.trans h₂, h₂⟩
    · rw [upper_off hi, observe_zero, block_le]
      have hw : 0 ≤ 2 * weight n := by linarith [weight_pos n]
      exact ⟨hw, hw, hw⟩
  have hnorm : ‖y‖ = 2 * weight n := by
    simp [y, Prod.norm_def, Real.norm_eq_abs, (weight_pos n).le]
  have hle := (upper_norm n).trans (hC (upper n) y (upper_mem n) hy)
  rw [hnorm] at hle
  exact (not_lt_of_ge hle) hn

end OMA.Mo153191

open OMA.Mo153191

theorem OMA.solution : type_of% @OMA.S_mo_153191.main := by
  refine ⟨Space, inferInstance, inferInstance, inferInstance, cone, cone_closed,
    cone_add, cone_smul, cone_pointed, cone_solid, cone_not_normal, Index,
    inferInstance, inferInstance, inferInstance, spike, fun _ => 0, fun a => upper a.block,
    0, spike_tendsto, tail_inf, tail_sup, fun h => upper_not_tendsto h.2⟩
