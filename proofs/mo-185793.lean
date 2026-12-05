import OMAStatements.S_mo_185793

open Set MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_185793
open scoped BigOperators ENNReal InnerProductSpace
namespace HilbertExample

abbrev H := lp (fun _ : ℕ => ℝ) 2
noncomputable def e (n : ℕ) : H := lp.single 2 n 1
-- The nth atom lies n units along a new coordinate direction.
noncomputable def atom (n : ℕ) : H := (n:ℝ) • e n
noncomputable def halfP : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
lemma half_ne : halfP ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num [halfP] at this
noncomputable abbrev μ := geometricMeasure halfP

lemma atom_norm (n : ℕ) : ‖atom n‖ = (n:ℝ) := by
  simp [atom, e, norm_smul, lp.norm_single (by norm_num : 0 < (2:ℝ≥0∞))]

lemma atom_int : Integrable atom μ := by
  rw [integrable_geometricMeasure_iff half_ne]
  have hh := (summable_pow_mul_geometric_of_norm_lt_one 1
    (r := (1/2:ℝ)) (by norm_num)).mul_left (1/2:ℝ)
  convert hh using 1
  congr 1
  funext n
  rw [atom_norm]
  norm_num [halfP]
  ring

noncomputable def term (u : H) (n : ℕ) : ℝ :=
  Real.exp (inner ℝ u (atom n)) * ((1/2:ℝ)^n*(1/2))
noncomputable def mass (u : H) : ℝ≥0∞ := ∑' n, ENNReal.ofReal (term u n)

lemma mass_repr (u : H) :
    (∫⁻ n, ENNReal.ofReal (Real.exp (inner ℝ u (atom n))) ∂μ) = mass u := by
  rw [lintegral_countable']
  unfold mass
  congr 1
  funext n
  rw [geometricMeasure_singleton half_ne, term, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  norm_num [halfP]

lemma mass_lt_top (u : H) (hu : ‖u‖ < Real.log 2) : mass u < ⊤ := by
  apply Summable.tsum_ofReal_lt_top
  let r := Real.exp ‖u‖ / 2
  have hr : |r| < 1 := by
    have h := Real.exp_lt_exp.mpr hu
    rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at h
    dsimp [r]
    rw [abs_of_nonneg (by positivity)]
    linarith
  apply Summable.of_nonneg_of_le (fun n => show 0 ≤ term u n by unfold term; positivity)
    (f := fun n : ℕ => r^n)
  · intro n
    have hin := real_inner_le_norm u (atom n)
    rw [atom_norm] at hin
    have hh := Real.exp_le_exp.mpr hin
    rw [mul_comm ‖u‖, Real.exp_nat_mul] at hh
    unfold term r
    calc
      _ ≤ (Real.exp ‖u‖)^n * ((1/2:ℝ)^n*(1/2)) := by gcongr
      _ ≤ (Real.exp ‖u‖)^n * (1/2:ℝ)^n := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_of_le_one_right (by positivity) (by norm_num)
      _ = _ := by simp [div_eq_mul_inv, mul_pow]
  · exact summable_geometric_of_norm_lt_one hr

lemma atom_bound (u : H) (n : ℕ) :
    ((n * inner ℝ u (e n) - (n+1)*Real.log 2 : ℝ) : EReal) ≤ ENNReal.log (mass u) := by
  have ht : 0 < term u n := by unfold term; positivity
  have h := ENNReal.log_le_log (ENNReal.le_tsum (f := fun k => ENNReal.ofReal (term u k)) n)
  rw [ENNReal.log_ofReal_of_pos ht] at h
  change _ ≤ ENNReal.log (mass u) at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  unfold term atom
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, real_inner_smul_right,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_div (by norm_num) (by norm_num)]
  simp only [Real.log_one, zero_sub]
  ring

-- The atom at zero controls small projections. For larger projections
-- the nth atom alone bounds the transform at the nth unit vector.
lemma e_bound (u : H) {n : ℕ} (hn : 1 ≤ n) :
    ((inner ℝ u (e n) : ℝ) : EReal) - ENNReal.log (mass u) ≤ ((2*Real.log 2 : ℝ) : EReal) := by
  have hz : ((- Real.log 2 : ℝ) : EReal) ≤ ENNReal.log (mass u) := by
    simpa only [Nat.cast_zero, zero_mul, zero_add, one_mul, zero_sub] using atom_bound u 0
  have h : ((inner ℝ u (e n) - 2*Real.log 2 : ℝ) : EReal) ≤ ENNReal.log (mass u) := by
    by_cases hc : inner ℝ u (e n) ≤ Real.log 2
    · apply le_trans _ hz
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    · apply le_trans _ (atom_bound u n)
      apply EReal.coe_le_coe_iff.mpr
      have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr (le_of_not_ge hc))]
  apply (EReal.sub_le_sub (le_refl _) h).trans
  norm_cast
  linarith

-- A finite sublevel containing these vectors cannot be compact.
lemma separated (m n : ℕ) (hmn : m ≠ n) : 1 ≤ dist (e m) (e n) := by
  rw [dist_eq_norm]
  have h := lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) (e m - e n) m
  simpa [e, lp.coeFn_sub, lp.single_apply_self, Pi.single_apply, hmn, Ne.symm hmn] using h

end HilbertExample

open HilbertExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185793.main) := by
  intro h
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  obtain ⟨Ω,mΩ,P,N,hm,hl,hi,hP⟩ := exists_iid ℕ μ
  let X (i : ℕ) := atom ∘ N i
  have hmA : Measurable atom := measurable_of_countable _
  have hmX (i : ℕ) : Measurable (X i) := hmA.comp (hm i)
  have hp : MeasurePreserving (N 0) P μ := ⟨hm 0,(hl 0).map_eq⟩
  have hcg (u : H) : cumulant P (X 0) u = ENNReal.log (mass u) := by
    unfold cumulant
    congr 1
    exact ((hl 0).lintegral_comp (f := fun n => ENNReal.ofReal (Real.exp (inner ℝ u (atom n))))
      (measurable_of_countable _).aemeasurable).trans (mass_repr u)
  have hdom : (0:H) ∈ interior {u : H | cumulant P (X 0) u < ⊤} := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨Real.log 2, Real.log_pos (by norm_num), ?_⟩
    intro u hu
    change cumulant P (X 0) u < ⊤
    rw [hcg, ENNReal.log_lt_top_iff]
    apply mass_lt_top
    simpa [Metric.mem_ball] using hu
  have hgood := (h H Ω P X hmX (hp.integrable_comp_of_integrable atom_int)
    (hi.comp (fun _ => atom) (fun _ => hmA))
    (fun i => ((hl i).identDistrib (hl 0)).comp hmA) hdom).1 (2*Real.log 2)
  have hmem (n : ℕ) : rate P (X 0) (e (n+1)) ≤ ((2*Real.log 2 : ℝ) : EReal) := by
    apply iSup_le
    intro u
    rw [hcg]
    exact e_bound u (by omega)
  obtain ⟨a,_,φ,hφ,hlim⟩ := hgood.tendsto_subseq (x := fun n => e (n+1)) hmem
  obtain ⟨j,hj⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 (by norm_num)
  have hh := hj j le_rfl (j+1) (by omega)
  have hne : φ j + 1 ≠ φ (j+1) + 1 := Nat.succ_ne_succ_iff.mpr (hφ (Nat.lt_succ_self j)).ne
  exact (not_lt_of_ge (separated _ _ hne)) hh
