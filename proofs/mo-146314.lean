import OMAStatements.S_mo_146314
import Mathlib
open Filter Topology ComplexConjugate
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_146314.main := by
  classical
  intro X S _ _ _ _ _ _ e c K i j q hc hb hK hi hj hq hs
  let C := Real.sqrt (‖j‖ * (‖i‖ * |K|))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have est (a : ℕ → ℂ) (t : Finset ℕ) (N : ℕ) (ht : t ⊆ Finset.range N) :
      ‖∑ n ∈ t, a n • i (e n)‖ ≤ C * Real.sqrt (∑ n ∈ t, ‖a n‖ ^ 2) := by
    by_cases hz : ‖∑ n ∈ t, a n • i (e n)‖ = 0
    · rw [hz]; positivity
    obtain ⟨g,hg,hv⟩ := exists_dual_vector ℂ _ hz
    let d := fun n => g (i (e n))
    let f : X →L⋆[ℂ] ℂ := {
      toFun := fun x => conj (g (i (∑ n ∈ Finset.range N, c n x • e n)))
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro r x; simp [← smul_smul, ← Finset.smul_sum, smul_eq_mul]
      cont := by fun_prop }
    have hf : ‖f‖ ≤ ‖i‖ * |K| := by
      apply f.opNorm_le_bound (by positivity)
      intro x
      change ‖conj (g (i _))‖ ≤ _
      rw [RCLike.norm_conj]
      apply (g.le_opNorm _).trans
      rw [hg, one_mul, mul_assoc]
      apply (i.le_opNorm _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (hK N x).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))
    have he : j f = ∑ n ∈ Finset.range N, conj (d n) • i (e n) := by
      apply hq; funext m
      change q m (j f) = q m _
      rw [hj]; change conj (g (i _)) = _
      by_cases hm : m < N <;> simp [map_sum, hi, hc, d, mul_ite, ite_smul, smul_eq_mul, eq_comm, hm]
    have hsq : (∑ n ∈ Finset.range N, ‖d n‖ ^ 2) ≤ ‖j‖ * (‖i‖ * |K|) := by
      have hval : g (j f) = ((∑ n ∈ Finset.range N, ‖d n‖ ^ 2 : ℝ) : ℂ) := by
        rw [he, map_sum, Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro n hn
        rw [map_smul]; change conj (d n) * d n = _
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hh := g.le_opNorm (j f)
      rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity), hg, one_mul] at hh
      exact hh.trans ((j.le_opNorm f).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _)))
    have H := Real.sum_mul_le_sqrt_mul_sqrt t (fun n => ‖a n‖) (fun n => ‖d n‖)
    calc _ = ‖g (∑ n ∈ t, a n • i (e n))‖ := by rw [hv]; simp
         _ ≤ ∑ n ∈ t, ‖a n‖ * ‖d n‖ := by simpa [map_sum, norm_smul, d] using (norm_sum_le t (fun n => a n • d n))
         _ ≤ _ := H.trans (by rw [mul_comm C]; apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _); apply Real.sqrt_le_sqrt; exact (Finset.sum_le_sum_of_subset_of_nonneg ht (by intros; positivity)).trans hsq)
  refine ⟨C, ?_⟩; intro a ha
  let u := fun N => ∑ n ∈ Finset.range N, a n • i (e n)
  let v := fun N => ∑ n ∈ Finset.range N, ‖a n‖ ^ 2
  let L := ∑' n, ‖a n‖ ^ 2
  have hv : Tendsto v atTop (𝓝 L) := ha.hasSum.tendsto_sum_nat
  have htail : Tendsto (fun n => C * Real.sqrt (L - v n)) atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := L)).sub hv).sqrt
  have hvle (n) : v n ≤ L := ha.sum_le_tsum _ (by intros; positivity)
  have hu : CauchySeq u := by
    apply Metric.cauchySeq_iff'.2; intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (htail.eventually_lt_const hε)
    refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (hN N le_rfl)⟩
    rw [dist_eq_norm]; dsimp only [u]; rw [← Finset.sum_Ico_eq_sub _ hn]
    apply (est a _ n (by intro m hm; exact Finset.mem_range.2 (Finset.mem_Ico.1 hm).2)).trans
    rw [Finset.sum_Ico_eq_sub _ hn]; gcongr; exact hvle n
  obtain ⟨s,h⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨s, fun n => tendsto_nhds_unique (((q n).continuous.tendsto s).comp h) ?_, ?_⟩
  · apply tendsto_const_nhds.congr'; filter_upwards [eventually_gt_atTop n] with N hN
    simp [u, map_sum, hi, hc, mul_ite, smul_eq_mul, hN]
  · apply le_of_tendsto' h.norm; intro n
    exact (est a _ n (by rfl)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hvle n)) hC)
