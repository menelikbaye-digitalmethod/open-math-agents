import OMAStatements.S_mo_230832
import Mathlib
open OMA.S_mo_230832 Filter Set Topology
private abbrev H := lp (fun _ : ℕ => ℝ) 2
private noncomputable def e (n : ℕ) : H := lp.single 2 n 1
private theorem onto (z : D (D H)) : ∃ x, NormedSpace.inclusionInDoubleDual ℝ H x = z := by
  let R := InnerProductSpace.toDual ℝ H
  obtain ⟨x,hx⟩ := R.surjective (z.comp R.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨x, ?_⟩
  ext f
  obtain ⟨y,rfl⟩ := R.surjective f
  have h := DFunLike.congr_fun hx y
  change inner ℝ y x = z (R y)
  change inner ℝ x y = z (R y) at h
  rw [real_inner_comm]; exact h
private theorem conv : Tendsto (J ∘ e) atTop (𝓝 0) := by
  rw [show 𝓝 (0 : WeakDual ℝ (D H)) = comap (fun z : WeakDual ℝ (D H) => fun f : D H => z f) (𝓝 (fun _ : D H => (0 : ℝ))) from nhds_induced .., tendsto_comap_iff, tendsto_pi_nhds]
  
  intro f
  obtain ⟨y,rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective f
  change Tendsto (fun n => inner ℝ y (lp.single 2 n 1)) atTop (𝓝 0)
  simp only [lp.inner_single_right, RCLike.inner_apply, conj_trivial, mul_one, one_mul]
  have hs := y.property
  change Memℓp _ 2 at hs
  have hs' : Summable (fun n => ‖y n‖ ^ (2 : ℝ)) := by simpa [Memℓp] using hs
  have ht := hs'.tendsto_atTop_zero
  rw [Metric.tendsto_nhds] at ht ⊢
  intro ε hε
  filter_upwards [ht (ε^2) (sq_pos_of_pos hε)] with n hn
  simp [Real.rpow_two, Real.dist_eq] at hn ⊢
  have ha := sq_abs (y n : ℝ)
  nlinarith [abs_nonneg (y n : ℝ)] 
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230832.main) := by
  intro h
  have quant : ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (T : Y →L[ℝ] H), wk T ≤ (1 : NNReal) * ucAdj T := by
    intro Y _ _ _ T
    have hz : wk T = 0 := by
      apply le_antisymm _ bot_le
      unfold wk
      apply iSup_le; intro z; apply iSup_le; intro _
      obtain ⟨x,hx⟩ := onto (WeakDual.toStrongDual z)
      exact iInf_le_of_le x (by simp [hx])
    simp [hz]
  obtain ⟨C,_,hc⟩ := h H ⟨1,one_pos,quant⟩
  have hb : Bornology.IsBounded (range e) := (Metric.isBounded_closedBall (x := (0 : H)) (r := 1)).subset (by rintro _ ⟨n,rfl⟩; simp [e, lp.norm_single (by norm_num : (0 : ENNReal) < 2)])
  have hd : delta e = 0 := by
    apply EMetric.diam_subsingleton
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb',rfl⟩
    have uniq (z : WeakDual ℝ (D H)) (hz : MapClusterPt z atTop (J ∘ e)) : z = 0 := by
      have hn : (𝓝 z ⊓ 𝓝 (0 : WeakDual ℝ (D H))).NeBot := Filter.NeBot.mono hz (inf_le_inf_left _ conv)
      exact eq_of_nhds_neBot hn
    have ea := uniq a ha
    have eb := uniq b hb'
    rw [ea, eb]
  have lo : 1 ≤ ca e := by
    apply le_iInf; intro n
    apply le_iSup_of_le n; apply le_iSup_of_le le_rfl
    apply le_iSup_of_le (n+1); apply le_iSup_of_le (Nat.le_succ n)
    rw [edist_dist, dist_eq_norm]
    have b := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (e n - e (n+1)) n
    simp [e, lp.single_apply, Pi.single_apply] at b
    exact_mod_cast ENNReal.ofReal_le_ofReal b
  simpa [hd, show ca e = 0 from le_antisymm (by simpa [hd] using hc e hb) bot_le] using lo
