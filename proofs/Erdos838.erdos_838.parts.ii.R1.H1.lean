import OMAReductions.R_Erdos838_erdos_838_parts_ii_R1

-- Credit: @Oceanswave
/-! Parabola non-trilinear witness, dyadic exponential Cauchy pinching, and `Nat.log 2 / logb 2 → 1`
transfer for `Erdos838.erdos_838.parts.ii.R1.H1`. -/

open Filter EuclideanGeometry
open scoped Topology Classical

private lemma exists_nonTrilinear_parabola (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) := by
  let pt : Fin n → ℝ² := fun i => WithLp.toLp 2 ![((i.1 + 1 : ℕ) : ℝ), ((i.1 + 1 : ℕ) : ℝ) ^ 2]
  have hpt_inj : Function.Injective pt := by
    intro i j hij
    have h0 := congrArg (fun p : ℝ² => p.ofLp 0) hij
    simp only [pt, Matrix.cons_val_zero] at h0
    have : i.1 + 1 = j.1 + 1 := by exact_mod_cast h0
    exact Fin.ext (by omega)
  let P : Finset ℝ² := Finset.univ.image pt
  refine ⟨P, by rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_fin], ?_⟩
  intro p hp q hq r hr hpq hqr hpr hcol
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨i, -, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hq) with ⟨j, -, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hr) with ⟨k, -, rfl⟩
  have hij : ((i.1 + 1 : ℕ) : ℝ) ≠ ((j.1 + 1 : ℕ) : ℝ) :=
    fun h => hpq (congrArg pt (Fin.ext (Nat.add_right_cancel (Nat.cast_injective h))))
  have hik : ((i.1 + 1 : ℕ) : ℝ) ≠ ((k.1 + 1 : ℕ) : ℝ) :=
    fun h => hpr (congrArg pt (Fin.ext (Nat.add_right_cancel (Nat.cast_injective h))))
  have hjk : ((j.1 + 1 : ℕ) : ℝ) ≠ ((k.1 + 1 : ℕ) : ℝ) :=
    fun h => hqr (congrArg pt (Fin.ext (Nat.add_right_cancel (Nat.cast_injective h))))
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  rcases hcol with ⟨p₀, v, hv⟩
  obtain ⟨c₁, hc₁⟩ := hv (pt i) (by simp)
  obtain ⟨c₂, hc₂⟩ := hv (pt j) (by simp)
  obtain ⟨c₃, hc₃⟩ := hv (pt k) (by simp)
  have hx1 : ((i.1 + 1 : ℕ) : ℝ) = c₁ * v.ofLp 0 + p₀.ofLp 0 := by simpa [pt] using congrArg (fun z : ℝ² => z.ofLp 0) hc₁
  have hy1 : ((i.1 + 1 : ℕ) : ℝ) ^ 2 = c₁ * v.ofLp 1 + p₀.ofLp 1 := by simpa [pt] using congrArg (fun z : ℝ² => z.ofLp 1) hc₁
  have hx2 : ((j.1 + 1 : ℕ) : ℝ) = c₂ * v.ofLp 0 + p₀.ofLp 0 := by simpa [pt] using congrArg (fun z : ℝ² => z.ofLp 0) hc₂
  have hy2 : ((j.1 + 1 : ℕ) : ℝ) ^ 2 = c₂ * v.ofLp 1 + p₀.ofLp 1 := by simpa [pt] using congrArg (fun z : ℝ² => z.ofLp 1) hc₂
  have hx3 : ((k.1 + 1 : ℕ) : ℝ) = c₃ * v.ofLp 0 + p₀.ofLp 0 := by simpa [pt] using congrArg (fun z : ℝ² => z.ofLp 0) hc₃
  have hy3 : ((k.1 + 1 : ℕ) : ℝ) ^ 2 = c₃ * v.ofLp 1 + p₀.ofLp 1 := by simpa [pt] using congrArg (fun z : ℝ² => z.ofLp 1) hc₃
  set t₁ : ℝ := ((i.1 + 1 : ℕ) : ℝ)
  set t₂ : ℝ := ((j.1 + 1 : ℕ) : ℝ)
  set t₃ : ℝ := ((k.1 + 1 : ℕ) : ℝ)
  have hdet : (t₂ - t₁) * (t₃ ^ 2 - t₁ ^ 2) - (t₂ ^ 2 - t₁ ^ 2) * (t₃ - t₁) = 0 := by
    rw [hy1, hy2, hy3, hx1, hx2, hx3]
    ring
  have hfac : (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) = 0 := by linear_combination hdet
  rcases mul_eq_zero.mp hfac with h12 | h32
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact hij (by linarith)
    · exact hik (by linarith)
  · exact hjk (by linarith)

private lemma numConvexSubsets_pos (P : Finset ℝ²) : 1 ≤ Erdos838.numConvexSubsets P := by
  unfold Erdos838.numConvexSubsets
  have hfin : {S : Finset ℝ² | S ⊆ P ∧ ConvexIndep (S : Set ℝ²)}.Finite :=
    P.powerset.finite_toSet.subset fun S hS => Finset.mem_coe.mpr (Finset.mem_powerset.mpr hS.1)
  refine (Set.ncard_pos hfin).mpr ⟨∅, Finset.empty_subset P, ?_⟩
  intro x hx
  simp at hx

private lemma tendsto_natLog_div_logb_sq :
    Tendsto (fun n : ℕ => ((Nat.log 2 n : ℝ) / Real.logb 2 (n : ℝ)) ^ 2) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ) / (Nat.log 2 n : ℝ)) atTop (𝓝 1) := by
    have hlog_inf : Tendsto (fun n : ℕ => (Nat.log 2 n : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨k, hk⟩ := exists_nat_gt b
      refine ⟨2 ^ k, fun n hn => ?_⟩
      have hle : k ≤ Nat.log 2 n := by
        rw [← Nat.log_pow (by omega : 1 < 2) k]
        exact Nat.log_mono_right hn
      have hkr : (k : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hle
      linarith
    have hinv0 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (Nat.log 2 n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (Nat.log 2 n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog_inf
      simpa using tendsto_const_nhds.add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv0 ?_ ?_
    · rw [eventually_atTop]
      refine ⟨4, fun n hn => ?_⟩
      have hlog_pos : (0 : ℝ) < (Nat.log 2 n : ℝ) := by
        have : 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
        exact_mod_cast (by omega : 0 < Nat.log 2 n)
      rw [le_div_iff₀ hlog_pos, one_mul]
      have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlb
    · rw [eventually_atTop]
      refine ⟨4, fun n hn => ?_⟩
      have hlog_pos : (0 : ℝ) < (Nat.log 2 n : ℝ) := by
        have : 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
        exact_mod_cast (by omega : 0 < Nat.log 2 n)
      rw [div_le_iff₀ hlog_pos]
      have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by omega : 1 < 2) n).le
      have hlb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by exact_mod_cast (by omega : 0 < n)) hpow
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlb
      have hsplit : (1 + 1 / (Nat.log 2 n : ℝ)) * (Nat.log 2 n : ℝ) = (Nat.log 2 n : ℝ) + 1 := by
        field_simp
      rw [hsplit]
      push_cast at hlb
      exact hlb
  have hinv := (h1.inv₀ one_ne_zero).pow 2
  simp only [inv_one, one_pow] at hinv
  refine hinv.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  refine ⟨4, fun n _ => ?_⟩
  simp [inv_div]

theorem OMA.solution : OMA.R_Erdos838_erdos_838_parts_ii_R1.H1 := by
  intro h2
  let v : ℕ → ℝ := fun n => Real.logb 2 (Erdos838.f n : ℝ) / (Nat.log 2 n : ℝ) ^ 2
  have hv_trap : ∀ k : ℕ, 1 ≤ k → ∃ p q N : ℕ, 1 ≤ q ∧ 4 ≤ N ∧ ∀ n ≥ N,
      (p : ℝ) / (q : ℝ) ≤ v n ∧ v n ≤ (p : ℝ) / (q : ℝ) + 1 / (k : ℝ) := by
    intro k hk
    obtain ⟨p, q, N, hq, hN4, hstep⟩ := h2 k hk
    refine ⟨p, q, N, hq, hN4, fun n hn => ?_⟩
    have hn4 : 4 ≤ n := hN4.trans hn
    have hlog_ge2 : 2 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
    have hlog_pos : (0 : ℝ) < (Nat.log 2 n : ℝ) := by exact_mod_cast (by omega : 0 < Nat.log 2 n)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hne : {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧
        Erdos838.numConvexSubsets P = m}.Nonempty := by
      obtain ⟨P, hPc, hPnt⟩ := exists_nonTrilinear_parabola n
      exact ⟨Erdos838.numConvexSubsets P, P, hPc, hPnt, rfl⟩
    obtain ⟨Pmin, hPmin_card, hPmin_nt, hPmin_eq⟩ := Nat.sInf_mem hne
    have hf_eq : Erdos838.f n = Erdos838.numConvexSubsets Pmin := hPmin_eq.symm
    have hf_pos : 1 ≤ Erdos838.f n := hf_eq ▸ numConvexSubsets_pos Pmin
    have hf_rpos : (0 : ℝ) < (Erdos838.f n : ℝ) := by exact_mod_cast (by omega : 0 < Erdos838.f n)
    obtain ⟨hlow, Pmax, hPmax_card, hPmax_nt, hup⟩ := hstep n hn
    constructor
    · have hnat : 2 ^ (p * (Nat.log 2 n) ^ 2) ≤ (Erdos838.f n) ^ q :=
        hf_eq ▸ hlow Pmin hPmin_card hPmin_nt
      have hreal : (2 : ℝ) ^ (p * (Nat.log 2 n) ^ 2) ≤ (Erdos838.f n : ℝ) ^ q := by exact_mod_cast hnat
      have hlb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hreal
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
        Real.logb_pow] at hlb
      push_cast at hlb
      dsimp only [v]
      rw [div_le_div_iff₀ hq_pos (by positivity)]
      linarith
    · have hf_le : Erdos838.f n ≤ Erdos838.numConvexSubsets Pmax :=
        Erdos838.f_le hPmax_card hPmax_nt
      have hnat : (Erdos838.f n) ^ (k * q) ≤ 2 ^ ((k * p + q) * (Nat.log 2 n) ^ 2) :=
        (Nat.pow_le_pow_left hf_le (k * q)).trans hup
      have hreal : (Erdos838.f n : ℝ) ^ (k * q) ≤ (2 : ℝ) ^ ((k * p + q) * (Nat.log 2 n) ^ 2) := by
        exact_mod_cast hnat
      have hlb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (pow_pos hf_rpos _) hreal
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlb
      push_cast at hlb
      dsimp only [v]
      have hcomb : (p : ℝ) / (q : ℝ) + 1 / (k : ℝ) = ((k : ℝ) * (p : ℝ) + (q : ℝ)) / ((k : ℝ) * (q : ℝ)) := by
        field_simp
      rw [hcomb, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk1 : 1 ≤ k := by
      have : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk
      have : 0 < k := by exact_mod_cast this
      omega
    obtain ⟨p, q, N, _, _, htrap⟩ := hv_trap k hk1
    refine ⟨N, fun n hn m hm => ?_⟩
    obtain ⟨hn1, hn2⟩ := htrap n hn
    obtain ⟨hm1, hm2⟩ := htrap m hm
    have h1k : 1 / (k : ℝ) < ε := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      rw [div_lt_iff₀ hk_pos]
      have := (div_lt_iff₀ hε).mp hk
      linarith
    rw [Real.dist_eq]
    have habs : |v n - v m| ≤ 1 / (k : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    exact lt_of_le_of_lt habs h1k
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨L / Real.log 2, ?_⟩
  have hprod : Tendsto (fun n : ℕ => (v n / Real.log 2) * ((Nat.log 2 n : ℝ) / Real.logb 2 (n : ℝ)) ^ 2)
      atTop (𝓝 ((L / Real.log 2) * 1)) :=
    (hL.div_const (Real.log 2)).mul tendsto_natLog_div_logb_sq
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  refine ⟨4, fun n hn => ?_⟩
  have hlog_ne : (Nat.log 2 n : ℝ) ≠ 0 := by
    have : 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
    exact_mod_cast (by omega : Nat.log 2 n ≠ 0)
  have hlogn_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  dsimp only [v]
  rw [Real.logb, Real.logb]
  field_simp [hlog_ne, hlogn_ne, hlog2_pos.ne']
