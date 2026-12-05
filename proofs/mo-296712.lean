import OMAStatements.S_mo_296712

namespace MO296712Proof

open OMA.S_mo_296712 MeasureTheory Metric Filter Finset
open scoped Pointwise Topology ENNReal RealInnerProductSpace

noncomputable section

lemma directions_eq_univ_iff {n : ℕ} (A : M n) (a : Fin n → ℝ) (r : ℝ)
    (hr : 0 < r) (ha : ∀ i, 0 ≤ a i) :
    directions A a r = Set.univ ↔ ∀ i, r * ‖row A i‖ ≤ a i := by
  constructor
  · intro huniv i
    by_cases hv : row A i = 0
    · simp [hv, ha i]
    · have hnorm_pos : 0 < ‖row A i‖ := norm_pos_iff.mpr hv
      let u : E n := ‖row A i‖⁻¹ • row A i
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hu_mem : (⟨u, by rwa [mem_sphere_zero_iff_norm]⟩ : sphere (0 : E n) 1) ∈ directions A a r := by
        rw [huniv]; trivial
      have hi := hu_mem i
      have hinner : inner ℝ (row A i) u = ‖row A i‖ := by
        simp only [u, inner_smul_right, real_inner_self_eq_norm_sq, sq]
        field_simp [hnorm_pos.ne']
      rw [hinner, abs_of_pos hnorm_pos] at hi
      exact hi
  · intro hall
    ext ⟨u, hu⟩
    simp only [Set.mem_univ, iff_true]
    intro i
    rw [mem_sphere_zero_iff_norm] at hu
    have hcs : |inner ℝ (row A i) u| ≤ ‖row A i‖ := by
      simpa [hu] using abs_real_inner_le_norm (row A i) u
    exact (mul_le_mul_of_nonneg_left hcs hr.le).trans (hall i)

lemma step_pos (m : ℕ) : 0 < step m := by
  unfold step; positivity

lemma err_nonneg (n m : ℕ) : 0 ≤ err n m := by
  unfold err; exact mul_nonneg (Nat.cast_nonneg n) (step_pos m).le

lemma err_antitone (n : ℕ) : Antitone (err n) := by
  intro m₁ m₂ hm
  unfold err step
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  apply inv_anti₀ (by positivity)
  have : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
  linarith

lemma tendsto_err_zero (n : ℕ) : Tendsto (err n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun m : ℕ => (n : ℝ) * ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using h1.const_mul (n : ℝ)
  exact h2

lemma padded_nonneg {n : ℕ} (A : M n) (a : Fin n → ℝ) (r : ℝ)
    (ha : ∀ i, 0 ≤ a i) (i : Fin n) : 0 ≤ padded A a r i := by
  unfold padded
  split_ifs <;> linarith [ha i]

lemma relaxed_mono_dist {n : ℕ} (A : M n) (b : Fin n → ℝ) (r e δ : ℝ)
    (hr : 0 < r) (hb : ∀ i, 0 ≤ b i)
    {x y : E n} (hx : x ∈ relaxed A b r e) (hdist : ‖y - x‖ ≤ δ) :
    y ∈ relaxed A b r (e + δ) := by
  rcases hx with ⟨hxnorm, hxrow⟩
  refine ⟨?_, ?_⟩
  · have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
      simpa [sub_add_cancel] using norm_add_le (y - x) x |>.trans_eq (add_comm _ _)
    linarith
  · intro i
    have hcs : |inner ℝ (row A i) (y - x)| ≤ ‖row A i‖ * δ :=
      (abs_real_inner_le_norm (row A i) (y - x)).trans
        (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
    have hsplit : inner ℝ (row A i) y = inner ℝ (row A i) x + inner ℝ (row A i) (y - x) := by
      rw [← inner_add_right, add_sub_cancel]
    have habs : |inner ℝ (row A i) y| ≤ |inner ℝ (row A i) x| + ‖row A i‖ * δ := by
      rw [hsplit]
      linarith [abs_add_le (inner ℝ (row A i) x) (inner ℝ (row A i) (y - x))]
    have hnorm_x : ‖x‖ ≤ ‖y‖ + δ := by
      have h1 : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - y) y |>.trans_eq (add_comm _ _)
      rw [norm_sub_rev] at h1
      linarith
    have h1 := mul_le_mul_of_nonneg_left habs hr.le
    have h2 := hxrow i
    have h3 := mul_le_mul_of_nonneg_left hnorm_x (hb i)
    nlinarith

lemma relaxed_mono_e {n : ℕ} (A : M n) (b : Fin n → ℝ) (r e₁ e₂ : ℝ)
    (hr : 0 < r) (hb : ∀ i, 0 ≤ b i) (he : e₁ ≤ e₂) :
    relaxed A b r e₁ ⊆ relaxed A b r e₂ := by
  intro x hx
  have h0 : ‖x - x‖ ≤ e₂ - e₁ := by simp; linarith
  have h := relaxed_mono_dist A b r e₁ (e₂ - e₁) hr hb hx h0
  simpa [add_sub_cancel] using h

lemma relaxed_padded_zero_eq {n : ℕ} (A : M n) (a : Fin n → ℝ) (r : ℝ) (hr : 0 < r) :
    relaxed A (padded A a r) r 0 = relaxed A a r 0 := by
  ext x
  simp only [relaxed, Set.mem_ofPred_eq, add_zero, mul_zero]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  unfold padded
  split_ifs with hred
  · constructor
    · intro _
      exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (row A i) x) hr.le).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hred (norm_nonneg x))
    · intro h
      nlinarith [norm_nonneg x]
  · rfl

lemma isClosed_relaxed {n : ℕ} (A : M n) (b : Fin n → ℝ) (r e : ℝ) :
    IsClosed (relaxed A b r e) := by
  have h1 : IsClosed {x : E n | ‖x‖ ≤ 1 + e} := isClosed_le continuous_norm continuous_const
  have h2 : IsClosed (⋂ i : Fin n, {x : E n |
      r * |inner ℝ (row A i) x| ≤ b i * ‖x‖ + (r * ‖row A i‖ + b i) * e}) := by
    refine isClosed_iInter fun i => isClosed_le ?_ ?_
    · exact continuous_const.mul (continuous_abs.comp (continuous_const.inner continuous_id))
    · exact (continuous_const.mul continuous_norm).add continuous_const
  have heq : relaxed A b r e = {x : E n | ‖x‖ ≤ 1 + e} ∩
      ⋂ i : Fin n, {x : E n |
        r * |inner ℝ (row A i) x| ≤ b i * ‖x‖ + (r * ‖row A i‖ + b i) * e} := by
    ext x; simp [relaxed]
  rw [heq]
  exact h1.inter h2

def cube {n m : ℕ} (g : Grid n m) : Set (E n) :=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun i => Set.Ico (low (g i)) (low (g i) + step m))

lemma mem_cube_iff {n m : ℕ} (g : Grid n m) (x : E n) :
    x ∈ cube g ↔ ∀ i : Fin n, low (g i) ≤ x.ofLp i ∧ x.ofLp i < low (g i) + step m := by
  simp [cube, Set.mem_pi, Set.mem_Ico]

lemma measurableSet_cube {n m : ℕ} (g : Grid n m) : MeasurableSet (cube g) := by
  have hm : MeasurableSet (Set.univ.pi fun i : Fin n => Set.Ico (low (g i)) (low (g i) + step m)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  exact (PiLp.volume_preserving_ofLp (Fin n)).measurable hm

lemma volume_cube {n m : ℕ} (g : Grid n m) :
    volume (cube g) = ENNReal.ofReal (step m) ^ n := by
  have hm : MeasurableSet (Set.univ.pi fun i : Fin n => Set.Ico (low (g i)) (low (g i) + step m)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hmp := PiLp.volume_preserving_ofLp (Fin n)
  rw [cube, hmp.measure_preimage hm.nullMeasurableSet]
  change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  simp [Real.volume_Ico]

lemma pairwiseDisjoint_cube {n m : ℕ} :
    Set.PairwiseDisjoint (Set.univ : Set (Grid n m)) cube := by
  intro g₁ _ g₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext i
  have h1 := (mem_cube_iff g₁ x).mp hx₁ i
  have h2 := (mem_cube_iff g₂ x).mp hx₂ i
  by_contra hij
  have hval : (g₁ i).val ≠ (g₂ i).val := fun h => hij (Fin.ext h)
  have hstep : 0 < step m := step_pos m
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hsucc : ((g₁ i).val : ℝ) + 1 ≤ ((g₂ i).val : ℝ) := by exact_mod_cast hlt
    have hlow : low (g₁ i) + step m ≤ low (g₂ i) := by
      unfold low; nlinarith
    linarith
  · have hsucc : ((g₂ i).val : ℝ) + 1 ≤ ((g₁ i).val : ℝ) := by exact_mod_cast hgt
    have hlow : low (g₂ i) + step m ≤ low (g₁ i) := by
      unfold low; nlinarith
    linarith

lemma volume_biUnion_cube {n m : ℕ} (S : Finset (Grid n m)) :
    volume (⋃ g ∈ S, cube g) = (S.card : ℝ≥0∞) * ENNReal.ofReal (step m) ^ n := by
  rw [measure_biUnion_finset]
  · simp [volume_cube]
  · intro g₁ _ g₂ _ hne
    exact pairwiseDisjoint_cube (Set.mem_univ g₁) (Set.mem_univ g₂) hne
  · intro g _
    exact measurableSet_cube g

lemma norm_sub_corner_le {n m : ℕ} (hn : 0 < n) (g : Grid n m) {x : E n} (hx : x ∈ cube g) :
    ‖x - corner g‖ ≤ err n m := by
  have hsq : ‖x - corner g‖ ^ 2 ≤ (err n m) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hle_sum : (∑ i : Fin n, ((x - corner g).ofLp i) ^ 2) ≤ ∑ _i : Fin n, (step m) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi := (mem_cube_iff g x).mp hx i
      have hsub : (x - corner g).ofLp i = x.ofLp i - low (g i) := rfl
      rw [hsub]
      have h0 : 0 ≤ x.ofLp i - low (g i) := by linarith
      have h1 : x.ofLp i - low (g i) ≤ step m := by linarith
      nlinarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle_sum
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hmul : (n : ℝ) * (step m) ^ 2 ≤ (n : ℝ) ^ 2 * (step m) ^ 2 :=
      mul_le_mul_of_nonneg_right hnsq (sq_nonneg _)
    have herr : (err n m) ^ 2 = (n : ℝ) ^ 2 * (step m) ^ 2 := by unfold err; ring
    linarith
  nlinarith [norm_nonneg (x - corner g), err_nonneg n m]

lemma exists_cube_of_norm_le_one {n m : ℕ} {x : E n} (hx : ‖x‖ ≤ 1) :
    ∃ g : Grid n m, x ∈ cube g := by
  have hcoord : ∀ i : Fin n, -1 ≤ x.ofLp i ∧ x.ofLp i ≤ 1 := by
    intro i
    have hle : |x.ofLp i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact abs_le.mp (hle.trans hx)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let idx : Fin n → ℕ := fun i => Nat.floor ((x.ofLp i + 2) * ((m : ℝ) + 1))
  have hidx_lt : ∀ i : Fin n, idx i < 4 * (m + 1) := by
    intro i
    have hi := hcoord i
    have hlt : (x.ofLp i + 2) * ((m : ℝ) + 1) < ((4 * (m + 1) : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact (Nat.floor_lt (by nlinarith)).mpr hlt
  let g : Grid n m := fun i => ⟨idx i, hidx_lt i⟩
  refine ⟨g, (mem_cube_iff g x).mpr fun i => ?_⟩
  have hi := hcoord i
  have hnonneg : 0 ≤ (x.ofLp i + 2) * ((m : ℝ) + 1) := by nlinarith
  have hfl_le : (idx i : ℝ) ≤ (x.ofLp i + 2) * ((m : ℝ) + 1) := Nat.floor_le hnonneg
  have hfl_lt : (x.ofLp i + 2) * ((m : ℝ) + 1) < (idx i : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · show (idx i : ℝ) * ((m : ℝ) + 1)⁻¹ - 2 ≤ x.ofLp i
    have := (mul_inv_le_iff₀ hm_pos).mpr hfl_le
    linarith
  · show x.ofLp i < (idx i : ℝ) * ((m : ℝ) + 1)⁻¹ - 2 + ((m : ℝ) + 1)⁻¹
    have h1 : x.ofLp i + 2 < ((idx i : ℝ) + 1) * ((m : ℝ) + 1)⁻¹ :=
      (lt_mul_inv_iff₀ hm_pos).mpr hfl_lt
    linarith

lemma area_eq_volume_cone {n : ℕ} (hn : 0 < n) (A : M n) (a : Fin n → ℝ) (r : ℝ) :
    area A a r = ENNReal.ofReal r ^ (n - 1) * (n : ℝ≥0∞) * volume (relaxed A a r 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (E n) := by
    refine ⟨0, WithLp.toLp 2 (fun _ => (1 : ℝ)), ?_⟩
    intro h
    have := congrArg (fun v : E n => v.ofLp ⟨0, hn⟩) h
    norm_num at this
  have hclosed_dir : IsClosed (directions A a r) := by
    have heq : directions A a r =
        ⋂ i : Fin n, {u : sphere (0 : E n) 1 | r * |inner ℝ (row A i) (u : E n)| ≤ a i} := by
      ext u; simp [directions]
    rw [heq]
    refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
    exact continuous_const.mul
      (continuous_abs.comp (continuous_const.inner continuous_subtype_val))
  unfold area
  rw [Measure.toSphere_apply' volume hclosed_dir.measurableSet, finrank_euclideanSpace_fin,
    ← mul_assoc]
  congr 1
  set coneOpen := Set.Ioo (0 : ℝ) 1 • (Subtype.val '' directions A a r)
  have hconeOpen_eq : coneOpen =
      {x : E n | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ∀ i, r * |inner ℝ (row A i) x| ≤ a i * ‖x‖} := by
    ext x
    constructor
    · rintro ⟨t, ht, _, ⟨⟨u, hu_sph⟩, hu_dir, rfl⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu_sph
      have ht0 : 0 < t := ht.1
      have hnorm : ‖t • u‖ = t := by simp [norm_smul, abs_of_pos ht0, hu_sph]
      refine ⟨by rw [hnorm]; exact ht.1, by rw [hnorm]; exact ht.2, fun i => ?_⟩
      rw [hnorm, inner_smul_right, abs_mul, abs_of_pos ht0]
      have hi := hu_dir i
      nlinarith
    · rintro ⟨h0, h1, hrow⟩
      let u : E n := ‖x‖⁻¹ • x
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ h0.ne']
      have hu_dir : (⟨u, by rwa [mem_sphere_zero_iff_norm]⟩ : sphere (0 : E n) 1) ∈ directions A a r := by
        intro i
        have hi := hrow i
        simp only [u, inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr h0)]
        have : r * (‖x‖⁻¹ * |inner ℝ (row A i) x|) = (r * |inner ℝ (row A i) x|) * ‖x‖⁻¹ := by ring
        rw [this]
        exact (mul_inv_le_iff₀ h0).mpr hi
      refine ⟨‖x‖, ⟨h0, h1⟩, u, ⟨⟨u, by rwa [mem_sphere_zero_iff_norm]⟩, hu_dir, rfl⟩, ?_⟩
      simp [u, smul_smul, mul_inv_cancel₀ h0.ne']
  have hsub1 : coneOpen ⊆ relaxed A a r 0 := by
    rw [hconeOpen_eq]
    rintro x ⟨_, h1, hrow⟩
    refine ⟨by linarith, fun i => by simpa using hrow i⟩
  have hsub2 : relaxed A a r 0 \ coneOpen ⊆ ({0} : Set (E n)) ∪ sphere (0 : E n) 1 := by
    rw [hconeOpen_eq]
    rintro x ⟨⟨hx1, hxrow⟩, hnot⟩
    by_cases hx0 : x = 0
    · left; exact Set.mem_singleton_iff.mpr hx0
    · right
      rw [mem_sphere_zero_iff_norm]
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      by_contra hne1
      have hlt1 : ‖x‖ < 1 := lt_of_le_of_ne (by linarith) hne1
      exact hnot ⟨hpos, hlt1, fun i => by simpa using hxrow i⟩
  have hnull : volume (relaxed A a r 0 \ coneOpen) = 0 := by
    refine measure_mono_null hsub2 ?_
    rw [measure_union_null_iff]
    exact ⟨measure_singleton 0, Measure.addHaar_sphere volume (0 : E n) 1⟩
  have hle1 : volume coneOpen ≤ volume (relaxed A a r 0) := measure_mono hsub1
  have hle2 : volume (relaxed A a r 0) ≤ volume coneOpen := by
    calc volume (relaxed A a r 0)
        ≤ volume (coneOpen ∪ (relaxed A a r 0 \ coneOpen)) :=
          measure_mono (fun x hx => by by_cases h : x ∈ coneOpen <;> simp [h, hx])
      _ ≤ volume coneOpen + volume (relaxed A a r 0 \ coneOpen) := measure_union_le _ _
      _ = volume coneOpen := by rw [hnull, add_zero]
  exact le_antisymm hle1 hle2

lemma volume_quad_cone_zero {n : ℕ} (hn : 0 < n) {v : E n} {r c : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (hstrict : c < r * ‖v‖) :
    volume {x : E n | r * |inner ℝ v x| = c * ‖x‖} = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hv_pos : 0 < ‖v‖ := by nlinarith
  let u : E (k + 1) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hortho : Orthonormal ℝ (({(0 : Fin (k + 1))} : Set (Fin (k + 1))).domRestrict (fun _ => u)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 = 0 := i.2
    have hj : j.1 = 0 := j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    simp [hu_norm]
  have hdim : Module.finrank ℝ (E (k + 1)) = Fintype.card (Fin (k + 1)) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  rcases hortho.exists_orthonormalBasis_extension_of_card_eq hdim with ⟨b, hb0⟩
  have hb0_eq : b 0 = u := hb0 0 (Set.mem_singleton 0)
  let c₁ : ℝ := (r * ‖v‖) ^ 2 - c ^ 2
  let c₂ : ℝ := c ^ 2
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; nlinarith
  let e₁ : E (k + 1) ≃ᵐ (Fin (k + 1) → ℝ) :=
    (b.repr.toHomeomorph.toMeasurableEquiv).trans (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm
  let e : E (k + 1) ≃ᵐ ℝ × (Fin k → ℝ) :=
    e₁.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0)
  have hmp_e₁ : MeasurePreserving e₁ volume volume :=
    (PiLp.volume_preserving_ofLp (Fin (k + 1))).comp (LinearIsometryEquiv.measurePreserving b.repr)
  have hmp_e : MeasurePreserving e volume (volume.prod volume) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).comp hmp_e₁
  let S : Set (ℝ × (Fin k → ℝ)) :=
    {p | c₁ * p.1 ^ 2 = c₂ * ∑ j : Fin k, (p.2 j) ^ 2}
  have hS_closed : IsClosed S := by
    refine isClosed_eq ?_ ?_
    · exact continuous_const.mul ((continuous_pow 2).comp continuous_fst)
    · exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
        (continuous_pow 2).comp ((continuous_apply j).comp continuous_snd))
  have hsub : {x : E (k + 1) | r * |inner ℝ v x| = c * ‖x‖} ⊆ e ⁻¹' S := by
    intro x hx
    have hxeq : r * |inner ℝ v x| = c * ‖x‖ := hx
    have hsq : (r * |inner ℝ v x|) ^ 2 = (c * ‖x‖) ^ 2 := by rw [hxeq]
    rw [mul_pow, sq_abs, mul_pow] at hsq
    have hbx_norm : ‖x‖ ^ 2 = (e x).1 ^ 2 + ∑ j : Fin k, ((e x).2 j) ^ 2 := by
      have h1 : ‖x‖ = ‖b.repr x‖ := (b.repr.norm_map x).symm
      rw [h1, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [Fin.sum_univ_succ]
      rfl
    have hinner : inner ℝ v x = ‖v‖ * (e x).1 := by
      have hv_eq : v = ‖v‖ • b 0 := by
        rw [hb0_eq]; simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']
      conv_lhs => rw [hv_eq]
      rw [inner_smul_left]
      simp only [conj_trivial]
      congr 1
      exact (b.repr_apply_apply x 0).symm
    rw [hinner, hbx_norm] at hsq
    show c₁ * (e x).1 ^ 2 = c₂ * ∑ j : Fin k, ((e x).2 j) ^ 2
    dsimp only [c₁, c₂]
    linarith
  have hvolS : (volume.prod volume) S = 0 := by
    rw [Measure.prod_apply_symm hS_closed.measurableSet]
    have hzero : ∀ z : Fin k → ℝ, volume ((fun t : ℝ => (t, z)) ⁻¹' S) = 0 := by
      intro z
      let rhs := c₂ * ∑ j : Fin k, (z j) ^ 2
      have hfin : ((fun t : ℝ => (t, z)) ⁻¹' S).Finite := by
        refine (Set.Finite.insert (Real.sqrt (rhs / c₁))
          (Set.finite_singleton (-Real.sqrt (rhs / c₁)))).subset ?_
        intro t ht
        have heq : c₁ * t ^ 2 = rhs := ht
        have htsq : t ^ 2 = rhs / c₁ := (eq_div_iff hc₁_pos.ne').mpr (by linarith)
        have hrhs_nn : 0 ≤ rhs / c₁ := div_nonneg (mul_nonneg (sq_nonneg c)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hc₁_pos.le
        have hsq_eq : t ^ 2 = (Real.sqrt (rhs / c₁)) ^ 2 := by
          rw [htsq, Real.sq_sqrt hrhs_nn]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h1 | h2
        · left; exact h1
        · right; exact h2
      exact hfin.measure_zero volume
    simp [hzero]
  refine measure_mono_null hsub ?_
  rw [hmp_e.measure_preimage hS_closed.measurableSet.nullMeasurableSet, hvolS]

lemma main_proof (n : ℕ) (hn : 0 < n) (A : M n) (a : Fin n → ℝ) (r : ℝ)
    (hr : 0 < r) (ha : ∀ i, 0 ≤ a i) :
    (directions A a r = Set.univ ↔ ∀ i, r * ‖row A i‖ ≤ a i) ∧
    (∀ m, lower A a r m ≤ area A a r ∧ area A a r ≤ upper A a r m) ∧
    Tendsto (upper A a r) atTop (𝓝 (area A a r)) ∧
    Tendsto (lower A a r) atTop (𝓝 (area A a r)) := by
  have hpad : ∀ i, 0 ≤ padded A a r i := padded_nonneg A a r ha
  set C : ℝ≥0∞ := ENNReal.ofReal r ^ (n - 1) * (n : ℝ≥0∞)
  have hC_ne_top : C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.natCast_ne_top n)
  have harea : area A a r = C * volume (relaxed A a r 0) := area_eq_volume_cone hn A a r
  have hupper_le : ∀ m, volume (relaxed A a r 0) ≤ (kept A a r m).card * ENNReal.ofReal (step m) ^ n := by
    intro m
    rw [← volume_biUnion_cube (kept A a r m)]
    refine measure_mono fun x hx => ?_
    have hx1 : ‖x‖ ≤ 1 := by simpa using hx.1
    rcases exists_cube_of_norm_le_one (m := m) hx1 with ⟨g, hxg⟩
    have hdist : ‖corner g - x‖ ≤ err n m := by
      rw [norm_sub_rev]; exact norm_sub_corner_le hn g hxg
    have hcg : corner g ∈ relaxed A a r (err n m) := by
      simpa using relaxed_mono_dist A a r 0 (err n m) hr ha hx hdist
    refine Set.mem_biUnion ?_ hxg
    classical
    simp [kept, hcg]
  have hupper_ge : ∀ m, (kept A a r m).card * ENNReal.ofReal (step m) ^ n ≤
      volume (relaxed A a r (2 * err n m)) := by
    intro m
    rw [← volume_biUnion_cube (kept A a r m)]
    refine measure_mono fun x hx => ?_
    rcases Set.mem_iUnion₂.mp hx with ⟨g, hg, hxg⟩
    have hcg : corner g ∈ relaxed A a r (err n m) := by
      classical
      simpa [kept] using hg
    have hdist : ‖x - corner g‖ ≤ err n m := norm_sub_corner_le hn g hxg
    have hxrel := relaxed_mono_dist A a r (err n m) (err n m) hr ha hcg hdist
    simpa [two_mul] using hxrel
  have hlower_le : ∀ m, (innerKept A a r m).card * ENNReal.ofReal (step m) ^ n ≤
      volume (relaxed A a r 0) := by
    intro m
    rw [← volume_biUnion_cube (innerKept A a r m), ← relaxed_padded_zero_eq A a r hr]
    refine measure_mono fun x hx => ?_
    rcases Set.mem_iUnion₂.mp hx with ⟨g, hg, hxg⟩
    have hcg : corner g ∈ relaxed A (padded A a r) r (-err n m) := by
      classical
      simpa [innerKept] using hg
    have hdist : ‖x - corner g‖ ≤ err n m := norm_sub_corner_le hn g hxg
    have hxrel := relaxed_mono_dist A (padded A a r) r (-err n m) (err n m) hr hpad hcg hdist
    simpa using hxrel
  have hlower_ge : ∀ m, volume (relaxed A (padded A a r) r (-2 * err n m)) ≤
      (innerKept A a r m).card * ENNReal.ofReal (step m) ^ n := by
    intro m
    rw [← volume_biUnion_cube (innerKept A a r m)]
    refine measure_mono fun x hx => ?_
    have hx1 : ‖x‖ ≤ 1 := by
      have := hx.1
      have := err_nonneg n m
      linarith
    rcases exists_cube_of_norm_le_one (m := m) hx1 with ⟨g, hxg⟩
    have hdist : ‖corner g - x‖ ≤ err n m := by
      rw [norm_sub_rev]; exact norm_sub_corner_le hn g hxg
    have hcg := relaxed_mono_dist A (padded A a r) r (-2 * err n m) (err n m) hr hpad hx hdist
    have hcg' : corner g ∈ relaxed A (padded A a r) r (-err n m) := by
      have : -2 * err n m + err n m = -err n m := by ring
      rwa [this] at hcg
    refine Set.mem_biUnion ?_ hxg
    classical
    simp [innerKept, hcg']
  refine ⟨directions_eq_univ_iff A a r hr ha, ?_, ?_, ?_⟩
  · intro m
    rw [harea, lower, upper]
    exact ⟨by gcongr; exact hlower_le m, by gcongr; exact hupper_le m⟩
  · have hanti : Antitone (fun m => relaxed A a r (2 * err n m)) := fun m₁ m₂ hm =>
      relaxed_mono_e A a r _ _ hr ha (by linarith [err_antitone n hm])
    have hfin : volume (relaxed A a r (2 * err n 0)) ≠ ⊤ := by
      have hsub : relaxed A a r (2 * err n 0) ⊆ closedBall (0 : E n) (1 + 2 * err n 0) :=
        fun x hx => by simpa [mem_closedBall_zero_iff] using hx.1
      exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hsub)
    have hinter : (⋂ m, relaxed A a r (2 * err n m)) = relaxed A a r 0 := by
      ext x
      simp only [Set.mem_iInter, relaxed, Set.mem_ofPred_eq, add_zero, mul_zero]
      constructor
      · intro h
        refine ⟨?_, fun i => ?_⟩
        · have ht : Tendsto (fun m => 1 + 2 * err n m) atTop (𝓝 (1 + 2 * 0)) :=
            tendsto_const_nhds.add ((tendsto_err_zero n).const_mul 2)
          simpa using ge_of_tendsto ht (Eventually.of_forall fun m => (h m).1)
        · have ht : Tendsto (fun m => a i * ‖x‖ + (r * ‖row A i‖ + a i) * (2 * err n m))
              atTop (𝓝 (a i * ‖x‖ + (r * ‖row A i‖ + a i) * (2 * 0))) :=
            tendsto_const_nhds.add (((tendsto_err_zero n).const_mul 2).const_mul _)
          simpa using ge_of_tendsto ht (Eventually.of_forall fun m => (h m).2 i)
      · intro hx m
        have hx0 : x ∈ relaxed A a r 0 := ⟨by simpa using hx.1, fun i => by simpa using hx.2 i⟩
        exact relaxed_mono_e A a r 0 (2 * err n m) hr ha (by linarith [err_nonneg n m]) hx0
    have ht_outer : Tendsto (fun m => volume (relaxed A a r (2 * err n m)))
        atTop (𝓝 (volume (relaxed A a r 0))) := by
      rw [← hinter]
      exact tendsto_measure_iInter_atTop
        (fun m => (isClosed_relaxed A a r (2 * err n m)).measurableSet.nullMeasurableSet)
        hanti ⟨0, hfin⟩
    have ht_mid : Tendsto (fun m => ((kept A a r m).card : ℝ≥0∞) * ENNReal.ofReal (step m) ^ n)
        atTop (𝓝 (volume (relaxed A a r 0))) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_outer hupper_le hupper_ge
    rw [harea]
    change Tendsto (fun m => C * (((kept A a r m).card : ℝ≥0∞) * ENNReal.ofReal (step m) ^ n))
      atTop (𝓝 (C * volume (relaxed A a r 0)))
    exact ENNReal.Tendsto.const_mul ht_mid (Or.inr hC_ne_top)
  · have hmono : Monotone (fun m => relaxed A (padded A a r) r (-2 * err n m)) := fun m₁ m₂ hm =>
      relaxed_mono_e A (padded A a r) r _ _ hr hpad (by linarith [err_antitone n hm])
    have ht_inner : Tendsto (fun m => volume (relaxed A (padded A a r) r (-2 * err n m)))
        atTop (𝓝 (volume (⋃ m, relaxed A (padded A a r) r (-2 * err n m)))) :=
      tendsto_measure_iUnion_atTop hmono
    set strictCone : Set (E n) :=
      {x | ‖x‖ < 1 ∧ ∀ i, r * |inner ℝ (row A i) x| < padded A a r i * ‖x‖}
    have hstrict_sub : strictCone ⊆ ⋃ m, relaxed A (padded A a r) r (-2 * err n m) := by
      intro x hx
      have hev1 : ∀ᶠ m in atTop, ‖x‖ ≤ 1 + (-2 * err n m) := by
        have ht : Tendsto (fun m => 1 + (-2 * err n m)) atTop (𝓝 (1 + (-2 * 0))) :=
          tendsto_const_nhds.add ((tendsto_err_zero n).const_mul (-2))
        have hlt : ‖x‖ < 1 + (-2 * 0) := by simpa using hx.1
        exact (ht.eventually (Ioi_mem_nhds hlt)).mono fun m hm => hm.le
      have hev2 : ∀ᶠ m in atTop, ∀ i : Fin n,
          r * |inner ℝ (row A i) x| ≤
            padded A a r i * ‖x‖ + (r * ‖row A i‖ + padded A a r i) * (-2 * err n m) := by
        rw [Filter.eventually_all]
        intro i
        have ht : Tendsto (fun m =>
            padded A a r i * ‖x‖ + (r * ‖row A i‖ + padded A a r i) * (-2 * err n m))
            atTop (𝓝 (padded A a r i * ‖x‖ + (r * ‖row A i‖ + padded A a r i) * (-2 * 0))) :=
          tendsto_const_nhds.add (((tendsto_err_zero n).const_mul (-2)).const_mul _)
        have hlt : r * |inner ℝ (row A i) x| <
            padded A a r i * ‖x‖ + (r * ‖row A i‖ + padded A a r i) * (-2 * 0) := by
          simpa using hx.2 i
        exact (ht.eventually (Ioi_mem_nhds hlt)).mono fun m hm => hm.le
      rcases (hev1.and hev2).exists with ⟨m, hm1, hm2⟩
      exact Set.mem_iUnion.mpr ⟨m, hm1, hm2⟩
    have hdiff_null : volume (relaxed A a r 0 \ strictCone) = 0 := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have : Nontrivial (E n) := by
        refine ⟨0, WithLp.toLp 2 (fun _ => (1 : ℝ)), ?_⟩
        intro h; have := congrArg (fun v : E n => v.ofLp ⟨0, hn⟩) h; norm_num at this
      let bad : Fin n → Set (E n) := fun i =>
        if a i < r * ‖row A i‖ then {x : E n | r * |inner ℝ (row A i) x| = a i * ‖x‖} else ∅
      have hsub : relaxed A a r 0 \ strictCone ⊆
          ({0} : Set (E n)) ∪ sphere (0 : E n) 1 ∪ ⋃ i : Fin n, bad i := by
        rintro x ⟨⟨hx1, hxrow⟩, hnot⟩
        by_cases hx0 : x = 0
        · left; left; exact Set.mem_singleton_iff.mpr hx0
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          by_cases h1 : ‖x‖ = 1
          · left; right; rwa [mem_sphere_zero_iff_norm]
          · right
            have hlt1 : ‖x‖ < 1 := lt_of_le_of_ne (by linarith) h1
            have hex : ∃ i, ¬ r * |inner ℝ (row A i) x| < padded A a r i * ‖x‖ := by
              by_contra hall
              push Not at hall
              exact hnot ⟨hlt1, hall⟩
            rcases hex with ⟨i, hi⟩
            refine Set.mem_iUnion.mpr ⟨i, ?_⟩
            have hnotred : ¬ r * ‖row A i‖ ≤ a i := by
              intro hred
              have hcs : r * |inner ℝ (row A i) x| ≤ a i * ‖x‖ :=
                (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (row A i) x) hr.le).trans
                  (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hred hx_pos.le)
              have hpad_eq : padded A a r i = a i + 1 := if_pos hred
              rw [hpad_eq] at hi
              nlinarith
            have hstrict : a i < r * ‖row A i‖ := lt_of_not_ge hnotred
            have hpad_eq : padded A a r i = a i := if_neg hnotred
            rw [hpad_eq] at hi
            simp only [bad, if_pos hstrict, Set.mem_ofPred_eq]
            have hle_i : r * |inner ℝ (row A i) x| ≤ a i * ‖x‖ := by simpa using hxrow i
            linarith
      refine measure_mono_null hsub ?_
      rw [measure_union_null_iff, measure_union_null_iff]
      refine ⟨⟨measure_singleton 0, Measure.addHaar_sphere volume (0 : E n) 1⟩, ?_⟩
      rw [measure_iUnion_null_iff]
      intro i
      dsimp only [bad]
      split_ifs with hstrict
      · exact volume_quad_cone_zero hn hr (ha i) hstrict
      · exact measure_empty
    have hvol_union : volume (⋃ m, relaxed A (padded A a r) r (-2 * err n m)) =
        volume (relaxed A a r 0) := by
      apply le_antisymm
      · refine measure_mono (Set.iUnion_subset fun m => ?_)
        rw [← relaxed_padded_zero_eq A a r hr]
        exact relaxed_mono_e A (padded A a r) r _ 0 hr hpad (by linarith [err_nonneg n m])
      · calc volume (relaxed A a r 0)
            ≤ volume (strictCone ∪ (relaxed A a r 0 \ strictCone)) :=
              measure_mono (fun x hx => by by_cases h : x ∈ strictCone <;> simp [h, hx])
          _ ≤ volume strictCone + volume (relaxed A a r 0 \ strictCone) := measure_union_le _ _
          _ = volume strictCone := by rw [hdiff_null, add_zero]
          _ ≤ volume (⋃ m, relaxed A (padded A a r) r (-2 * err n m)) := measure_mono hstrict_sub
    rw [hvol_union] at ht_inner
    have ht_mid : Tendsto (fun m => ((innerKept A a r m).card : ℝ≥0∞) * ENNReal.ofReal (step m) ^ n)
        atTop (𝓝 (volume (relaxed A a r 0))) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le ht_inner tendsto_const_nhds hlower_ge hlower_le
    rw [harea]
    change Tendsto (fun m => C * (((innerKept A a r m).card : ℝ≥0∞) * ENNReal.ofReal (step m) ^ n))
      atTop (𝓝 (C * volume (relaxed A a r 0)))
    exact ENNReal.Tendsto.const_mul ht_mid (Or.inr hC_ne_top)

end
end MO296712Proof

theorem OMA.solution : type_of% @OMA.S_mo_296712.main :=
  MO296712Proof.main_proof
