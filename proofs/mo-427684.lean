import OMAStatements.S_mo_427684

open OMA.S_mo_427684 Set Filter
open scoped Topology

private noncomputable def score {n : ℕ} (p b : Fin n → ℝ) (f : ℝ) : ℝ :=
  ∑ i ∈ support p, p i * (b i / (1 + b i * f))

private theorem differentiates {n : ℕ} {p b : Fin n → ℝ} {f : ℝ} (hf : solvent p b f) :
    HasDerivAt (growth p b) (score p b f) f := by
  apply HasDerivAt.fun_sum
  intro i hi
  have h : HasDerivAt (fun x : ℝ => 1 + b i * x) (b i) f := by
    simpa using (((hasDerivAt_id f).const_mul (b i)).const_add 1)
  simpa [div_eq_inv_mul, mul_comm] using (h.log (hf i hi).ne').const_mul (p i)

private theorem tangent {n : ℕ} {p b : Fin n → ℝ} {f g : ℝ} (hp : ∀ i, 0 ≤ p i)
    (hf : solvent p b f) (hg : solvent p b g) :
    growth p b g - growth p b f ≤ score p b f * (g-f) := by
  unfold growth score
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have ha := hf i hi
  have hb := hg i hi
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have he : (1+b i*g)/(1+b i*f)-1 = b i/(1+b i*f)*(g-f) := by
    field_simp
    <;> ring
  rw [he] at h
  convert mul_le_mul_of_nonneg_left h (hp i) using 1 <;> ring

private theorem clearScore {n : ℕ} {p b : Fin n → ℝ} {f : ℝ} (hf : solvent p b f) :
    numerator p b f = score p b f * ∏ i ∈ support p, (1 + b i * f) := by
  unfold numerator score
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_prod_erase (support p) (fun i => 1 + b i * f) hi]
  field_simp [(hf i hi).ne']
  <;> simp [mul_comm]

private theorem attains {n : ℕ} {p b : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ∃ f ∈ Icc (0 : ℝ) 1, solvent p b f ∧
      ∀ g ∈ Icc (0 : ℝ) 1, solvent p b g → growth p b g ≤ growth p b f := by
  classical
  let wealth (x : ℝ) := ∏ i ∈ support p, (max (1 + b i * x) 0) ^ p i
  have hc : Continuous wealth := by
    apply continuous_finsetProd
    intro i _
    exact (Real.continuous_rpow_const (hp i)).comp
      ((continuous_const.add (continuous_const.mul continuous_id)).max continuous_const)
  have hzero : wealth 0 = 1 := by simp [wealth]
  have agree (x : ℝ) (hx : solvent p b x) : Real.exp (growth p b x) = wealth x := by
    rw [growth, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i hi
    rw [max_eq_left (hx i hi).le, Real.rpow_def_of_pos (hx i hi), mul_comm]
  let S := Icc (0 : ℝ) 1 ∩ {x | 1 ≤ wealth x}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hc)
  have hzS : 0 ∈ S := ⟨by simp, hzero.ge⟩
  obtain ⟨u, hu, hlast⟩ := hS.exists_isMaxOn ⟨0, hzS⟩ (continuous_id.continuousOn)
  have hu0 : u ∈ Icc (0 : ℝ) 1 := hu.1
  have hwu : 1 ≤ wealth u := hu.2
  have su : solvent p b u := by
    intro i hi
    by_contra! hn
    have hpi : 0 < p i := (Finset.mem_filter.mp hi).2
    have hruin : wealth u = 0 := by
      apply Finset.prod_eq_zero hi
      rw [max_eq_right hn, Real.zero_rpow hpi.ne']
    linarith
  have safe (x : ℝ) (hx : x ∈ Icc (0 : ℝ) u) : solvent p b x := by
    intro i hi
    by_cases hb : 0 ≤ b i
    · have := mul_nonneg hb hx.1
      linarith
    · have h := mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge hb)
      linarith [su i hi]
  have hgc : ContinuousOn (growth p b) (Icc 0 u) :=
    fun x hx => (differentiates (safe x hx)).continuousAt.continuousWithinAt
  have h0u : 0 ∈ Icc (0 : ℝ) u := ⟨le_rfl, hu0.1⟩
  obtain ⟨f, hf, hbest⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0u⟩ hgc
  refine ⟨f, ⟨hf.1, hf.2.trans hu0.2⟩, safe f hf, ?_⟩
  intro g hg sg
  by_cases hgu : g ≤ u
  · exact isMaxOn_iff.mp hbest g ⟨hg.1, hgu⟩
  · have hlow : wealth g < 1 := by
      by_contra! h
      exact hgu (isMaxOn_iff.mp hlast g ⟨hg, h⟩)
    have hbelow : growth p b g ≤ growth p b 0 := by
      apply Real.exp_le_exp.mp
      rw [agree g sg, agree 0 (safe 0 h0u), hzero]
      exact hlow.le
    exact hbelow.trans (isMaxOn_iff.mp hbest 0 h0u)

theorem OMA.solution : type_of% @OMA.S_mo_427684.main := by
  intro n p b hp _
  refine ⟨attains hp, ?_⟩
  intro f hf hsol
  have hpos : 0 < ∏ i ∈ support p, (1 + b i * f) := Finset.prod_pos hsol
  rw [clearScore hsol]
  have hnprod (x : ℝ) : x * (∏ i ∈ support p, (1 + b i * f)) ≤ 0 ↔ x ≤ 0 := by
    simpa using (mul_le_mul_iff_of_pos_right hpos : x * _ ≤ 0 * _ ↔ x ≤ 0)
  simp only [hnprod, mul_nonneg_iff_of_pos_right hpos,
    mul_eq_zero, hpos.ne', or_false]
  constructor
  · intro hm
    have hn : ∀ᶠ g in 𝓝 f, solvent p b g := by
      change ∀ᶠ g in 𝓝 f, ∀ i ∈ support p, 0 < 1 + b i * g
      rw [Filter.eventually_all_finset]
      intro i hi
      exact (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))).mem_nhds (hsol i hi)
    have hm' : IsLocalMaxOn (growth p b) (Icc 0 1) f := by
      filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with g hg hI
      exact hm g hI hg
    have bound (g : ℝ) (hg : g ∈ Icc (0 : ℝ) 1) :
        (g-f) * score p b f ≤ 0 := by
      have hd := hm'.hasFDerivWithinAt_nonpos (differentiates hsol).hasFDerivAt.hasFDerivWithinAt
        (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc (0:ℝ) 1).segment_subset hf hg))
      simpa using hd
    have h0 := bound 0 (by simp)
    have h1 := bound 1 (by simp)
    rcases hf.1.eq_or_lt with h | h
    · left; subst f; simp_all
    rcases hf.2.eq_or_lt with h' | h'
    · right; right; subst f; simp_all
    · exact Or.inr (Or.inl ⟨h, h', le_antisymm
        (nonpos_of_mul_nonpos_right h1 (sub_pos.mpr h'))
        (by by_contra! hneg; have := mul_pos_of_neg_of_neg (sub_neg.mpr h) hneg; linarith)⟩)
  · intro h g hg hgs
    have ht := tangent hp hsol hgs
    rcases h with ⟨rfl, hs⟩ | ⟨_, _, hs⟩ | ⟨rfl, hs⟩
    · have hprod := mul_nonpos_of_nonpos_of_nonneg hs hg.1
      linarith
    · rw [hs, zero_mul] at ht
      linarith
    · have hprod := mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hg.2)
      linarith
