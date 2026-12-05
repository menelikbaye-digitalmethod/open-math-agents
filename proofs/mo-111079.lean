import OMAStatements.S_mo_111079
import Mathlib

namespace OMA_Proof_111079

open OMA.S_mo_111079 NormedSpace

lemma Phi_apply_inclusion {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X →L[𝕜] X) (x : X) :
    Phi T (inclusionInDoubleDual 𝕜 X x) = inclusionInDoubleDual 𝕜 X (T x) := by
  ext f
  rfl

lemma exists_pos_dist {𝕜 X E : Type} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ι : X →ₗᵢ[𝕜] E) (x₀ : E) (hx₀ : x₀ ∉ Set.range ι) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : X, r ≤ ‖x₀ - ι x‖ := by
  by_contra h
  push Not at h
  have hseq : ∀ n : ℕ, ∃ x : X, ‖x₀ - ι x‖ < 1 / ((n : ℝ) + 1) :=
    fun n => h (1 / ((n : ℝ) + 1)) (by positivity)
  choose u hu using hseq
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hiso : ‖u m - u n‖ = ‖ι (u m) - ι (u n)‖ := by
      rw [← map_sub, ι.norm_map]
    rw [hiso]
    have htri : ‖ι (u m) - ι (u n)‖ ≤ ‖x₀ - ι (u m)‖ + ‖x₀ - ι (u n)‖ := by
      have heq : ι (u m) - ι (u n) = -(x₀ - ι (u m)) + (x₀ - ι (u n)) := by abel
      rw [heq]
      calc ‖-(x₀ - ι (u m)) + (x₀ - ι (u n))‖
          ≤ ‖-(x₀ - ι (u m))‖ + ‖x₀ - ι (u n)‖ := norm_add_le _ _
        _ = ‖x₀ - ι (u m)‖ + ‖x₀ - ι (u n)‖ := by rw [norm_neg]
    have hm1 : 1 / ((m : ℝ) + 1) < ε / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hNm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h2 : 2 < ε * (N : ℝ) := by have := (div_lt_iff₀ hε).mp hN; linarith
      nlinarith
    have hn1 : 1 / ((n : ℝ) + 1) < ε / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : 2 < ε * (N : ℝ) := by have := (div_lt_iff₀ hε).mp hN; linarith
      nlinarith
    linarith [hu m, hu n]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hzero : ‖x₀ - ι x‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    rw [Metric.tendsto_atTop] at hx
    obtain ⟨N₁, hN₁⟩ := hx (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
    let n := max N₁ N₂
    have h1 : ‖u n - x‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN₁ n (le_max_left _ _)
    have h2 : 1 / ((n : ℝ) + 1) < ε / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hNn : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N₁ N₂
      have h2' : 2 < ε * (N₂ : ℝ) := by have := (div_lt_iff₀ hε).mp hN₂; linarith
      nlinarith
    have htri : ‖x₀ - ι x‖ ≤ ‖x₀ - ι (u n)‖ + ‖ι (u n) - ι x‖ := by
      have heq : x₀ - ι x = (x₀ - ι (u n)) + (ι (u n) - ι x) := by abel
      rw [heq]
      exact norm_add_le _ _
    have hiso : ‖ι (u n) - ι x‖ = ‖u n - x‖ := by rw [← map_sub, ι.norm_map]
    linarith [hu n]
  exact hx₀ ⟨x, (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm⟩

lemma exists_annihilator {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (M : Submodule 𝕜 E) (x₀ : E) (hx₀M : x₀ ∉ M) (r : ℝ) (hr_pos : 0 < r)
    (hr : ∀ m ∈ M, r ≤ ‖x₀ - m‖) :
    ∃ ψ : StrongDual 𝕜 E, (∀ m ∈ M, ψ m = 0) ∧ ψ x₀ ≠ 0 := by
  let W : Submodule 𝕜 E := M ⊔ Submodule.span 𝕜 {x₀}
  have hmemW : ∀ z : W, ∃! c : 𝕜, ∃ m ∈ M, (z : E) = m + c • x₀ := by
    intro ⟨z, hz⟩
    rw [Submodule.mem_sup] at hz
    obtain ⟨m, hm, y, hy, rfl⟩ := hz
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    refine ⟨c, ⟨m, hm, rfl⟩, ?_⟩
    rintro c' ⟨m', hm', heq⟩
    by_contra hne
    have h1 : (c' - c) • x₀ = m - m' := by
      rw [sub_smul]
      calc c' • x₀ - c • x₀ = (m' + c' • x₀) - (m' + c • x₀) := by abel
        _ = (m + c • x₀) - (m' + c • x₀) := by rw [← heq]
        _ = m - m' := by abel
    have h2 : x₀ = (c' - c)⁻¹ • (m - m') := by
      rw [← h1, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
    exact hx₀M (h2 ▸ M.smul_mem _ (M.sub_mem hm hm'))
  let coeffW : W → 𝕜 := fun z => Classical.choose (hmemW z)
  have hcoeffW_spec : ∀ z : W, ∃ m ∈ M, (z : E) = m + coeffW z • x₀ :=
    fun z => (Classical.choose_spec (hmemW z)).1
  have hcoeffW_uniq : ∀ (z : W) (c : 𝕜), (∃ m ∈ M, (z : E) = m + c • x₀) → coeffW z = c :=
    fun z c hc => ((Classical.choose_spec (hmemW z)).2 c hc).symm
  let fLin : W →ₗ[𝕜] 𝕜 :=
    { toFun := coeffW
      map_add' := fun z₁ z₂ => by
        obtain ⟨m₁, hm₁, h₁⟩ := hcoeffW_spec z₁
        obtain ⟨m₂, hm₂, h₂⟩ := hcoeffW_spec z₂
        apply hcoeffW_uniq (z₁ + z₂) (coeffW z₁ + coeffW z₂)
        refine ⟨m₁ + m₂, M.add_mem hm₁ hm₂, ?_⟩
        change (z₁ : E) + (z₂ : E) = _
        rw [h₁, h₂, add_smul]
        abel
      map_smul' := fun a z => by
        obtain ⟨m, hm, hz⟩ := hcoeffW_spec z
        apply hcoeffW_uniq (a • z) (a * coeffW z)
        refine ⟨a • m, M.smul_mem a hm, ?_⟩
        change a • (z : E) = _
        rw [hz, smul_add, smul_smul] }
  have hf_bound : ∀ z : W, ‖fLin z‖ ≤ r⁻¹ * ‖z‖ := by
    intro z
    obtain ⟨m, hm, hz⟩ := hcoeffW_spec z
    set c : 𝕜 := coeffW z
    change ‖c‖ ≤ r⁻¹ * ‖z‖
    by_cases hc : c = 0
    · rw [hc, norm_zero]; positivity
    · have hm' : -c⁻¹ • m ∈ M := M.smul_mem _ hm
      have hdist : r ≤ ‖x₀ - (-c⁻¹ • m)‖ := hr _ hm'
      have heq : (z : E) = c • (x₀ - (-c⁻¹ • m)) := by
        rw [hz, smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hc, neg_smul, one_smul,
          sub_neg_eq_add, add_comm]
      have hnormz : ‖z‖ = ‖c‖ * ‖x₀ - (-c⁻¹ • m)‖ := by
        change ‖(z : E)‖ = _
        rw [heq, norm_smul]
      have hmul : r * ‖c‖ ≤ ‖z‖ := by
        rw [hnormz]
        calc r * ‖c‖ = ‖c‖ * r := mul_comm _ _
          _ ≤ ‖c‖ * ‖x₀ - (-c⁻¹ • m)‖ := mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
      rw [inv_mul_eq_div, le_div_iff₀ hr_pos]
      linarith
  let fCLM : W →L[𝕜] 𝕜 := fLin.mkContinuous r⁻¹ hf_bound
  obtain ⟨ψ, hψ_ext, -⟩ := exists_extension_norm_eq W fCLM
  refine ⟨ψ, fun m hm => ?_, ?_⟩
  · have hmem : m ∈ W := Submodule.mem_sup_left hm
    rw [hψ_ext ⟨m, hmem⟩]
    exact hcoeffW_uniq ⟨m, hmem⟩ 0 ⟨m, hm, by simp⟩
  · have hmem : x₀ ∈ W := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    rw [hψ_ext ⟨x₀, hmem⟩]
    have h1 : fCLM ⟨x₀, hmem⟩ = 1 := hcoeffW_uniq ⟨x₀, hmem⟩ 1 ⟨0, M.zero_mem, by simp⟩
    rw [h1]
    exact one_ne_zero

lemma not_dense {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (hnsurj : ¬ Function.Surjective (inclusionInDoubleDual 𝕜 X))
    (hdense :
      Dense (Set.range fun T : X →L[𝕜] X =>
        ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜)
          (StrongDual 𝕜 (StrongDual 𝕜 X)) (StrongDual 𝕜 (StrongDual 𝕜 X)) (Phi T)) ∨
      Dense (Set.range fun T : X →L[𝕜] X =>
        (ContinuousLinearMapWOT.ofCLM (Phi T) :
          StrongDual 𝕜 (StrongDual 𝕜 X) →WOT[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)))) : False := by
  have hnot_sub : ¬ Subsingleton X := by
    intro hsub
    apply hnsurj
    intro z
    refine ⟨0, ?_⟩
    ext f
    have hf0 : f = 0 := by
      ext x
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0, map_zero]
      rfl
    rw [hf0, map_zero, map_zero]
  have hneX : ∃ x₁ : X, x₁ ≠ 0 := by
    by_contra h
    push Not at h
    exact hnot_sub ⟨fun a b => by rw [h a, h b]⟩
  obtain ⟨x₁, hx₁⟩ := hneX
  have hιx₁_norm : ‖inclusionInDoubleDual 𝕜 X x₁‖ ≠ 0 := by
    have hnorm : ‖inclusionInDoubleDual 𝕜 X x₁‖ = ‖x₁‖ :=
      (inclusionInDoubleDualLi (E := X) 𝕜).norm_map x₁
    rw [hnorm]
    exact norm_ne_zero_iff.mpr hx₁
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : StrongDual 𝕜 (StrongDual 𝕜 X),
      x₀ ∉ Set.range (inclusionInDoubleDual 𝕜 X) := by
    by_contra h
    push Not at h
    exact hnsurj h
  let : NormedAddCommGroup (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
    ContinuousLinearMap.toNormedSpace
  obtain ⟨r, hr_pos, hr⟩ :=
    exists_pos_dist (inclusionInDoubleDualLi (E := X) 𝕜) x₀ hx₀
  let M : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
    LinearMap.range (inclusionInDoubleDual 𝕜 X).toLinearMap
  have hx₀M : x₀ ∉ M := by
    rintro ⟨x, hx⟩
    exact hx₀ ⟨x, hx⟩
  obtain ⟨ψ, hψM, hψ_x₀⟩ := exists_annihilator M x₀ hx₀M r hr_pos (by
    rintro _ ⟨x, rfl⟩; exact hr x)
  have hψ_vanish : ∀ x : X, ψ (inclusionInDoubleDual 𝕜 X x) = 0 :=
    fun x => hψM _ ⟨x, rfl⟩
  obtain ⟨g, -, hg⟩ := exists_dual_vector 𝕜 (inclusionInDoubleDual 𝕜 X x₁) hιx₁_norm
  have hg_ne : g (inclusionInDoubleDual 𝕜 X x₁) ≠ 0 := by
    rw [hg]
    exact_mod_cast hιx₁_norm
  let S : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) := g.smulRight x₀
  have hS_ne : ψ (S (inclusionInDoubleDual 𝕜 X x₁)) ≠ 0 := by
    change ψ (g (inclusionInDoubleDual 𝕜 X x₁) • x₀) ≠ 0
    rw [map_smul, smul_eq_mul]
    exact mul_ne_zero hg_ne hψ_x₀
  rcases hdense with hsot | hwot
  · let F : (StrongDual 𝕜 (StrongDual 𝕜 X) →Lₚₜ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)) → 𝕜 :=
      fun A => ψ (A (inclusionInDoubleDual 𝕜 X x₁))
    have hF_cont : Continuous F :=
      ψ.continuous.comp ((continuous_apply (inclusionInDoubleDual 𝕜 X x₁)).comp
        (PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id 𝕜)
          (StrongDual 𝕜 (StrongDual 𝕜 X)) (StrongDual 𝕜 (StrongDual 𝕜 X))).continuous)
    have hcl : IsClosed {A | F A = 0} := isClosed_eq hF_cont continuous_const
    have hsub : Set.range (fun T : X →L[𝕜] X =>
        ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜)
          (StrongDual 𝕜 (StrongDual 𝕜 X)) (StrongDual 𝕜 (StrongDual 𝕜 X)) (Phi T)) ⊆
        {A | F A = 0} := by
      rintro _ ⟨T, rfl⟩
      change ψ (Phi T (inclusionInDoubleDual 𝕜 X x₁)) = 0
      rw [Phi_apply_inclusion, hψ_vanish]
    have hall := hcl.closure_subset_iff.mpr hsub
    rw [hsot.closure_eq] at hall
    exact hS_ne (hall (Set.mem_univ
      (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜)
        (StrongDual 𝕜 (StrongDual 𝕜 X)) (StrongDual 𝕜 (StrongDual 𝕜 X)) S)))
  · let F : (StrongDual 𝕜 (StrongDual 𝕜 X) →WOT[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)) → 𝕜 :=
      fun A => ψ (A (inclusionInDoubleDual 𝕜 X x₁))
    have hF_cont : Continuous F :=
      ContinuousLinearMapWOT.continuous_dual_apply (inclusionInDoubleDual 𝕜 X x₁) ψ
    have hcl : IsClosed {A | F A = 0} := isClosed_eq hF_cont continuous_const
    have hsub : Set.range (fun T : X →L[𝕜] X =>
        (ContinuousLinearMapWOT.ofCLM (Phi T) :
          StrongDual 𝕜 (StrongDual 𝕜 X) →WOT[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X))) ⊆
        {A | F A = 0} := by
      rintro _ ⟨T, rfl⟩
      change ψ (Phi T (inclusionInDoubleDual 𝕜 X x₁)) = 0
      rw [Phi_apply_inclusion, hψ_vanish]
    have hall := hcl.closure_subset_iff.mpr hsub
    rw [hwot.closure_eq] at hall
    exact hS_ne (hall (Set.mem_univ (ContinuousLinearMapWOT.ofCLM S)))

lemma disproof_aux : ¬ (type_of% @OMA.S_mo_111079.main) := by
  rintro ⟨𝕜, X, _, _, _, _, hnsurj, hdense⟩
  exact not_dense hnsurj hdense

end OMA_Proof_111079

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_111079.main) := OMA_Proof_111079.disproof_aux

