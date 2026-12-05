import OMAStatements.S_mo_497861
import Mathlib

namespace Port497861
open Filter Topology OMA.S_mo_497861

abbrev X := lp (fun _ : ℕ => ℝ) 1

noncomputable def x (n : ℕ) : X := lp.single (E := fun _ : ℕ => ℝ) 1 n (1:ℝ)

lemma x_self (n : ℕ) : (x n) n = 1 := lp.single_apply_self (E := fun _ : ℕ => ℝ) 1 n (1:ℝ)

lemma x_ne (n k : ℕ) (h : k ≠ n) : (x n) k = 0 := lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 n (1:ℝ) h

lemma norm_x (n : ℕ) : ‖x n‖ = 1 := by
  unfold x
  rw [lp.norm_single (by norm_num)]
  simp

noncomputable def coord (j : ℕ) : StrongDual ℝ X :=
  LinearMap.mkContinuous
    ({ toFun := fun y : X => y j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      X →ₗ[ℝ] ℝ) 1
    (fun y => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) y j)

lemma coord_apply (j : ℕ) (y : X) : coord j y = y j := rfl

lemma summable_X (y : X) : Summable (fun k => ‖y k‖) := by
  have := (lp.memℓp y).summable (by norm_num : 0 < (1:ENNReal).toReal)
  simpa using this

noncomputable def sumF : StrongDual ℝ X :=
  LinearMap.mkContinuous
    ({ toFun := fun y : X => ∑' k, y k
       map_add' := fun y z => by
         simp only [lp.coeFn_add, Pi.add_apply]
         exact (summable_X y).of_norm.tsum_add (summable_X z).of_norm
       map_smul' := fun c y => by
         simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
         exact tsum_mul_left } : X →ₗ[ℝ] ℝ) 1
    (fun y => by
       rw [one_mul]
       have h1 := lp.norm_eq_tsum_rpow (by norm_num : 0 < (1:ENNReal).toReal) y
       simp at h1
       rw [h1]
       exact norm_tsum_le_tsum_norm (summable_X y))

lemma sumF_apply (y : X) : sumF y = ∑' k, y k := rfl

lemma sumF_x (m : ℕ) : sumF (x m) = 1 := by
  rw [sumF_apply, tsum_eq_single m (fun k hk => x_ne m k hk), x_self]

lemma basic : IsBasicSeq ℝ x := by
  intro y _
  refine ⟨fun i => y i, ?_, ?_⟩
  · have h := (lp.hasSum_single (by norm_num : (1:ENNReal) ≠ ⊤) y).tendsto_sum_nat
    refine h.congr fun n => Finset.sum_congr rfl fun i _ => ?_
    show lp.single (E := fun _ : ℕ => ℝ) 1 i (y i) = y i • lp.single (E := fun _ : ℕ => ℝ) 1 i (1:ℝ)
    rw [← lp.single_smul]
    simp
  · intro a ha
    funext j
    have h1 : Tendsto (fun n => coord j (∑ i ∈ Finset.range n, a i • x i)) atTop
        (𝓝 (coord j y)) := ((coord j).continuous.tendsto y).comp ha
    have h2 : Tendsto (fun n => coord j (∑ i ∈ Finset.range n, a i • x i)) atTop (𝓝 (a j)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop j] with n hn
        rw [map_sum, Finset.sum_eq_single j]
        · rw [map_smul, coord_apply, x_self, smul_eq_mul, mul_one]
        · intro i _ hij
          rw [map_smul, coord_apply, x_ne i j (Ne.symm hij), smul_zero]
        · intro h; exact absurd (Finset.mem_range.2 hn) h)
    exact tendsto_nhds_unique h2 h1

noncomputable def phi (n : ℕ) : WeakDual ℝ (StrongDual ℝ X) :=
  StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ X (x n))

noncomputable def ev (g : StrongDual ℝ X) : WeakDual ℝ (StrongDual ℝ X) →ₗ[ℝ] ℝ where
  toFun F := F g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ev_cont (g : StrongDual ℝ X) : Continuous (ev g) := WeakDual.eval_continuous g

lemma ev_phi (g : StrongDual ℝ X) (n : ℕ) : ev g (phi n) = g (x n) := rfl

end Port497861

open Port497861 Filter Topology OMA.S_mo_497861

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497861.main) := by
  intro h
  have hw := h ℝ X x basic
  have hK := WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := StrongDual ℝ X) 0 1
  have hmem : ∀ n, phi n ∈ (WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1) := by
    intro n
    rw [Set.mem_preimage, Metric.mem_closedBall]
    refine le_trans (le_of_eq ?_) ((NormedSpace.double_dual_bound ℝ X (x n)).trans (norm_x n).le)
    exact dist_zero_right (NormedSpace.inclusionInDoubleDual ℝ X (x n))
  obtain ⟨F, hFK, hF⟩ := hK.exists_clusterPt (f := map phi atTop)
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hmem)))
  have hFcl : F ∈ closure (Submodule.span ℝ (Set.range phi) :
      Set (WeakDual ℝ (StrongDual ℝ X))) := by
    rw [mem_closure_iff_clusterPt]
    exact hF.mono (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun n =>
      Submodule.subset_span (Set.mem_range_self n))))
  obtain ⟨a, ha, -⟩ := hw F hFcl
  have key : ∀ (g : StrongDual ℝ X) (L : ℝ),
      Tendsto (fun m => g (x m)) atTop (𝓝 L) → ev g F = L := by
    intro g L hL
    have h1 : ClusterPt (ev g F) (map (ev g ∘ phi) atTop) := by
      have := hF.map (ev_cont g).continuousAt tendsto_map
      rwa [Filter.map_map] at this
    have h2 : ClusterPt (ev g F) (𝓝 L) := h1.mono hL
    exact eq_of_nhds_neBot h2
  have key2 : ∀ g : StrongDual ℝ X,
      Tendsto (fun n => ∑ i ∈ Finset.range n, a i * g (x i)) atTop (𝓝 (ev g F)) := by
    intro g
    have := ((ev_cont g).tendsto F).comp ha
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, map_sum, map_smul, smul_eq_mul]
    rfl
  have ha0 : ∀ j, a j = 0 := by
    intro j
    have h1 : ev (coord j) F = 0 := key (coord j) 0 (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop j] with m hm
      rw [coord_apply, x_ne m j (by omega)]))
    have h2 : Tendsto (fun n => ∑ i ∈ Finset.range n, a i * coord j (x i)) atTop (𝓝 (a j)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop j] with n hn
        rw [Finset.sum_eq_single j]
        · rw [coord_apply, x_self, mul_one]
        · intro i _ hij
          rw [coord_apply, x_ne i j (Ne.symm hij), mul_zero]
        · intro h; exact absurd (Finset.mem_range.2 hn) h)
    have := tendsto_nhds_unique h2 (key2 (coord j))
    rw [this, h1]
  have h1 : ev sumF F = 1 := key sumF 1 (by simp [sumF_x])
  have h2 := key2 sumF
  simp only [ha0, zero_mul, Finset.sum_const_zero] at h2
  have := tendsto_nhds_unique h2 tendsto_const_nhds
  rw [h1] at this
  exact one_ne_zero this
