import OMAStatements.S_mo_311809

/-!
# Proof of mo-311809

We bound `∏ i, (z + (1 - z) * exp (-δ_i))` against `∏ i, exp (-(1 - z) * δ_i) = exp (-(1 - z) * M)`
via an elementary telescoping product inequality (`abs_prod_sub_prod_le`) with factor bound
`B_i = exp (|1 - z| * δ_i) ≥ 1` and quadratic Taylor error `|u_i - v_i| ≤ (|1 - z| + |1 - z| ^ 2) * δ_i ^ 2`.
-/

namespace OMA.Proof_mo_311809

open Filter MeasureTheory
open scoped ENNReal Topology

private lemma abs_exp_sub_one_sub_le {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - 1 - t| ≤ t ^ 2 := by
  calc
    |Real.exp t - 1 - t| = ‖((Real.exp t - 1 - t : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
    _ = ‖Complex.exp (t : ℂ) - 1 - (t : ℂ)‖ := by simp [Complex.ofReal_exp]
    _ ≤ ‖(t : ℂ)‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le (by simpa using ht)
    _ = t ^ 2 := by simp

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (u v B : ι → ℝ)
    (hBu : ∀ i ∈ s, |u i| ≤ B i) (hBv : ∀ i ∈ s, |v i| ≤ B i)
    (hB1 : ∀ i ∈ s, 1 ≤ B i) :
    |∏ i ∈ s, u i - ∏ i ∈ s, v i| ≤ (∏ i ∈ s, B i) * ∑ i ∈ s, |u i - v i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, Finset.sum_insert has]
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    have hBu_s : ∀ i ∈ s, |u i| ≤ B i := fun i hi => hBu i (Finset.mem_insert_of_mem hi)
    have hBv_s : ∀ i ∈ s, |v i| ≤ B i := fun i hi => hBv i (Finset.mem_insert_of_mem hi)
    have hB1_s : ∀ i ∈ s, 1 ≤ B i := fun i hi => hB1 i (Finset.mem_insert_of_mem hi)
    have hB_nonneg : 0 ≤ ∏ i ∈ s, B i :=
      Finset.prod_nonneg fun i hi => zero_le_one.trans (hB1_s i hi)
    have hU_le : |∏ i ∈ s, u i| ≤ ∏ i ∈ s, B i := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod (fun i _ => abs_nonneg _) hBu_s
    have h1 : |u a - v a| * |∏ i ∈ s, u i| ≤ (B a * ∏ i ∈ s, B i) * |u a - v a| := by
      rw [mul_comm (B a * ∏ i ∈ s, B i)]
      exact mul_le_mul_of_nonneg_left
        (hU_le.trans (le_mul_of_one_le_left hB_nonneg (hB1 a ha_mem))) (abs_nonneg _)
    have h2 : |v a| * |∏ i ∈ s, u i - ∏ i ∈ s, v i| ≤
        (B a * ∏ i ∈ s, B i) * ∑ i ∈ s, |u i - v i| := by
      calc
        |v a| * |∏ i ∈ s, u i - ∏ i ∈ s, v i|
            ≤ B a * ((∏ i ∈ s, B i) * ∑ i ∈ s, |u i - v i|) :=
          mul_le_mul (hBv a ha_mem) (ih hBu_s hBv_s hB1_s) (abs_nonneg _)
            (zero_le_one.trans (hB1 a ha_mem))
        _ = (B a * ∏ i ∈ s, B i) * ∑ i ∈ s, |u i - v i| := (mul_assoc _ _ _).symm
    calc
      |u a * ∏ i ∈ s, u i - v a * ∏ i ∈ s, v i|
          = |(u a - v a) * ∏ i ∈ s, u i + v a * (∏ i ∈ s, u i - ∏ i ∈ s, v i)| := by ring_nf
      _ ≤ |(u a - v a) * ∏ i ∈ s, u i| + |v a * (∏ i ∈ s, u i - ∏ i ∈ s, v i)| :=
        abs_add_le _ _
      _ = |u a - v a| * |∏ i ∈ s, u i| + |v a| * |∏ i ∈ s, u i - ∏ i ∈ s, v i| := by
        rw [abs_mul, abs_mul]
      _ ≤ (B a * ∏ i ∈ s, B i) * |u a - v a| + (B a * ∏ i ∈ s, B i) * ∑ i ∈ s, |u i - v i| :=
        add_le_add h1 h2
      _ = (∏ i ∈ insert a s, B i) * (|u a - v a| + ∑ i ∈ s, |u i - v i|) := by
        rw [Finset.prod_insert has]
        ring

private lemma abs_term_le_exp {z δ : ℝ} (hδ : 0 ≤ δ) :
    |z + (1 - z) * Real.exp (-δ)| ≤ Real.exp (|1 - z| * δ) := by
  have hexp_le : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ)
  have h1_sub : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have habs : |1 - Real.exp (-δ)| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    |z + (1 - z) * Real.exp (-δ)| = |1 - (1 - z) * (1 - Real.exp (-δ))| := by ring_nf
    _ ≤ |(1 : ℝ)| + |(1 - z) * (1 - Real.exp (-δ))| := abs_sub _ _
    _ = 1 + |1 - z| * |1 - Real.exp (-δ)| := by rw [abs_one, abs_mul]
    _ ≤ 1 + |1 - z| * δ := by gcongr
    _ ≤ Real.exp (|1 - z| * δ) := by linarith [Real.add_one_le_exp (|1 - z| * δ)]

private lemma abs_term_sub_exp_le {z δ : ℝ} (hδ1 : |δ| ≤ 1) (hzδ1 : |1 - z| * |δ| ≤ 1) :
    |z + (1 - z) * Real.exp (-δ) - Real.exp (-(1 - z) * δ)| ≤
      (|1 - z| + |1 - z| ^ 2) * δ ^ 2 := by
  have h1 : |Real.exp (-δ) - 1 - (-δ)| ≤ δ ^ 2 := by
    simpa [abs_neg, neg_sq] using abs_exp_sub_one_sub_le (t := -δ) (by simpa [abs_neg] using hδ1)
  have h2 : |Real.exp (-(1 - z) * δ) - 1 - (-(1 - z) * δ)| ≤ ((1 - z) * δ) ^ 2 := by
    have ht : |-(1 - z) * δ| ≤ 1 := by rw [abs_mul, abs_neg]; exact hzδ1
    exact (abs_exp_sub_one_sub_le ht).trans_eq (by ring)
  have hid :
      z + (1 - z) * Real.exp (-δ) - Real.exp (-(1 - z) * δ) =
        (1 - z) * (Real.exp (-δ) - 1 - (-δ)) -
          (Real.exp (-(1 - z) * δ) - 1 - (-(1 - z) * δ)) := by
    ring
  calc
    |z + (1 - z) * Real.exp (-δ) - Real.exp (-(1 - z) * δ)|
        ≤ |(1 - z) * (Real.exp (-δ) - 1 - (-δ))| +
            |Real.exp (-(1 - z) * δ) - 1 - (-(1 - z) * δ)| := by
          rw [hid]
          exact abs_sub _ _
    _ = |1 - z| * |Real.exp (-δ) - 1 - (-δ)| +
          |Real.exp (-(1 - z) * δ) - 1 - (-(1 - z) * δ)| := by rw [abs_mul]
    _ ≤ |1 - z| * δ ^ 2 + ((1 - z) * δ) ^ 2 := add_le_add
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2
    _ = (|1 - z| + |1 - z| ^ 2) * δ ^ 2 := by
        rw [mul_pow, ← sq_abs (1 - z)]
        ring

end OMA.Proof_mo_311809

theorem OMA.solution : type_of% @OMA.S_mo_311809.main := by
  intro X _ _ _ μ _ A hA k P hPmeas hPdisj hPunion hmesh z
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := (μ A).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  set C : ℝ := |1 - z| + |1 - z| ^ 2
  have hC_nonneg : 0 ≤ C := by positivity
  set D : ℝ := Real.exp (|1 - z| * M) * C * M + 1
  have hD_pos : 0 < D := by
    have : 0 ≤ Real.exp (|1 - z| * M) * C * M := by positivity
    linarith
  set ε₀ : ℝ := min (min 1 ((|1 - z| + 1)⁻¹)) (ε / D)
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min one_pos (inv_pos.mpr (by positivity))) (div_pos hε hD_pos)
  obtain ⟨N, hN⟩ := hmesh ε₀ hε₀_pos
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hsum : ∑ i : Fin (k n), (μ (P n i)).toReal = M := by
    have hμA : μ A = ∑ i : Fin (k n), μ (P n i) := by
      rw [← hPunion n, MeasureTheory.measure_iUnion (hPdisj n) (hPmeas n), tsum_fintype]
    have hfin : ∀ i : Fin (k n), μ (P n i) ≠ ⊤ := fun i =>
      ne_top_of_le_ne_top hA.ne
        (MeasureTheory.measure_mono (hPunion n ▸ Set.subset_iUnion (P n) i))
    rw [← ENNReal.toReal_sum (fun i _ => hfin i), ← hμA]
  have hprod_v :
      ∏ i : Fin (k n), Real.exp (-(1 - z) * (μ (P n i)).toReal) = Real.exp (-(1 - z) * M) := by
    rw [← Real.exp_sum, ← Finset.mul_sum, hsum]
  have hB1 : ∀ i ∈ (Finset.univ : Finset (Fin (k n))),
      1 ≤ Real.exp (|1 - z| * (μ (P n i)).toReal) := fun i _ =>
    Real.one_le_exp (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
  have hBu : ∀ i ∈ (Finset.univ : Finset (Fin (k n))),
      |z + (1 - z) * Real.exp (-(μ (P n i)).toReal)| ≤
        Real.exp (|1 - z| * (μ (P n i)).toReal) := fun i _ =>
    OMA.Proof_mo_311809.abs_term_le_exp ENNReal.toReal_nonneg
  have hBv : ∀ i ∈ (Finset.univ : Finset (Fin (k n))),
      |Real.exp (-(1 - z) * (μ (P n i)).toReal)| ≤ Real.exp (|1 - z| * (μ (P n i)).toReal) := by
    intro i _
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_abs _) ENNReal.toReal_nonneg)
  have hprod_B :
      ∏ i : Fin (k n), Real.exp (|1 - z| * (μ (P n i)).toReal) = Real.exp (|1 - z| * M) := by
    rw [← Real.exp_sum, ← Finset.mul_sum, hsum]
  have hterm_diff : ∀ i : Fin (k n),
      |z + (1 - z) * Real.exp (-(μ (P n i)).toReal) -
          Real.exp (-(1 - z) * (μ (P n i)).toReal)| ≤
        C * (μ (P n i)).toReal ^ 2 := by
    intro i
    have hδ_nonneg : 0 ≤ (μ (P n i)).toReal := ENNReal.toReal_nonneg
    have hδ_lt : (μ (P n i)).toReal < ε₀ := hN n hn i
    have hδ1 : |(μ (P n i)).toReal| ≤ 1 := by
      rw [abs_of_nonneg hδ_nonneg]
      exact (hδ_lt.le.trans (min_le_left _ _)).trans (min_le_left _ _)
    have hzδ1 : |1 - z| * |(μ (P n i)).toReal| ≤ 1 := by
      rw [abs_of_nonneg hδ_nonneg]
      calc
        |1 - z| * (μ (P n i)).toReal
            ≤ (|1 - z| + 1) * (|1 - z| + 1)⁻¹ := by
          gcongr
          · linarith
          · exact (hδ_lt.le.trans (min_le_left _ _)).trans (min_le_right _ _)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    exact OMA.Proof_mo_311809.abs_term_sub_exp_le hδ1 hzδ1
  have hsum_diff :
      ∑ i : Fin (k n),
          |z + (1 - z) * Real.exp (-(μ (P n i)).toReal) -
            Real.exp (-(1 - z) * (μ (P n i)).toReal)| ≤
        C * ε₀ * M := by
    calc
      ∑ i : Fin (k n),
          |z + (1 - z) * Real.exp (-(μ (P n i)).toReal) -
            Real.exp (-(1 - z) * (μ (P n i)).toReal)|
          ≤ ∑ i : Fin (k n), C * (μ (P n i)).toReal ^ 2 :=
        Finset.sum_le_sum fun i _ => hterm_diff i
      _ ≤ ∑ i : Fin (k n), C * (ε₀ * (μ (P n i)).toReal) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hN n hn i).le ENNReal.toReal_nonneg) hC_nonneg
      _ = C * ε₀ * ∑ i : Fin (k n), (μ (P n i)).toReal := by
        simp_rw [← mul_assoc, ← Finset.mul_sum]
      _ = C * ε₀ * M := by rw [hsum]
  calc
    |∏ i : Fin (k n), (z + (1 - z) * Real.exp (-(μ (P n i)).toReal)) - Real.exp (-(1 - z) * M)|
        = |∏ i : Fin (k n), (z + (1 - z) * Real.exp (-(μ (P n i)).toReal)) -
            ∏ i : Fin (k n), Real.exp (-(1 - z) * (μ (P n i)).toReal)| := by rw [hprod_v]
    _ ≤ (∏ i : Fin (k n), Real.exp (|1 - z| * (μ (P n i)).toReal)) *
          ∑ i : Fin (k n),
            |z + (1 - z) * Real.exp (-(μ (P n i)).toReal) -
              Real.exp (-(1 - z) * (μ (P n i)).toReal)| :=
      OMA.Proof_mo_311809.abs_prod_sub_prod_le Finset.univ _ _ _ hBu hBv hB1
    _ ≤ Real.exp (|1 - z| * M) * (C * ε₀ * M) := by
      rw [hprod_B]
      exact mul_le_mul_of_nonneg_left hsum_diff (Real.exp_pos _).le
    _ = Real.exp (|1 - z| * M) * C * M * ε₀ := by ring
    _ ≤ Real.exp (|1 - z| * M) * C * M * (ε / D) := by
      have hε₀_le : ε₀ ≤ ε / D := min_le_right _ _
      have hpre : 0 ≤ Real.exp (|1 - z| * M) * C * M := by positivity
      exact mul_le_mul_of_nonneg_left hε₀_le hpre
    _ < D * (ε / D) := by
      have hpos : 0 < ε / D := div_pos hε hD_pos
      have hlt : Real.exp (|1 - z| * M) * C * M < D := by dsimp [D]; linarith
      exact mul_lt_mul_of_pos_right hlt hpos
    _ = ε := mul_div_cancel₀ ε hD_pos.ne'
