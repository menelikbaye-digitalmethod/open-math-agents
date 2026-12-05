import OMAStatements.S_mo_438596
import Mathlib
open Filter Topology OMA.S_mo_438596
private lemma strong {K E : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] {x : ℕ → E} (hx : W (K := K) x) : Tendsto x atTop (𝓝 0) := by
  let e := (Module.finBasis K E).equivFun.toContinuousLinearEquiv
  have h : Tendsto (fun n => e (x n)) atTop (𝓝 (e 0)) := tendsto_pi_nhds.mpr fun i => by simpa using hx ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
  simpa [Function.comp_def] using (e.symm.continuous.tendsto _).comp h
private lemma fd {K E : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] : DP K E := by
  intro x hx g hg
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => (g n).le_opNorm _)
  simpa using (strong hg).norm.mul (strong hx).norm

theorem OMA.solution : type_of% @OMA.S_mo_438596.main := by
  classical
  intro K E _ _ _ _ _ href A hclosed hirr hr hm
  have extend (T : E →L[K] E) : T ∈ A := by
    by_contra hn
    let L := Submodule.span K {T}
    have hL : FiniteDimensional K L := inferInstance
    let B := A ⊔ L
    have hB := A.isClosed_sup_finiteDimensional L hclosed
    obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl T hn
    have rB : RCC B := by
      intro S hS hb x hx g
      obtain ⟨C,hC⟩ := hb
      have decomp (n) : ∃ a ∈ A, ∃ c : K, a + c • T = S n := by
        obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp (hS n)
        obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
        exact ⟨a,ha,c,he⟩
      choose a ha c hc using decomp
      have bound (n) : ‖c n‖ ≤ C / d := by
        rw [le_div_iff₀ hd]
        by_cases hz : c n = 0
        · simpa [hz] using (norm_nonneg (S n)).trans (hC n)
        have hz' := norm_pos_iff.mpr hz
        have hdist : d ≤ dist (-(c n)⁻¹ • a n) T := by
          by_contra! hh
          exact hball hh (A.smul_mem _ (ha n))
        have iden : -(c n)⁻¹ • a n - T = -(c n)⁻¹ • S n := by rw [← hc, smul_add, smul_smul]; simp [hz, neg_mul,sub_eq_add_neg]
        rw [dist_eq_norm, iden, norm_smul,norm_neg,norm_inv] at hdist
        calc ‖c n‖ * d ≤ ‖c n‖ * (‖c n‖⁻¹ * ‖S n‖) := by gcongr
             _ ≤ C := by simpa [← mul_assoc,hz'.ne'] using hC n
      have ba (n) : ‖a n‖ ≤ C + C / d * ‖T‖ := by
        rw [show a n = S n - c n • T by rw [← hc]; abel]
        exact (norm_sub_le _ _).trans (add_le_add (hC n) (by rw [norm_smul]; gcongr; apply bound))
      have H := hr a ha ⟨_,ba⟩ x hx g
      have J := hx (g.comp T)
      have Z : Tendsto (fun n => c n * g (T (x n))) atTop (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        have hbnd (n) : ‖c n * g (T (x n))‖ ≤ C/d * ‖g (T (x n))‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (bound n) (norm_nonneg _)
        apply squeeze_zero (fun _ => norm_nonneg _) hbnd
        simpa using J.norm.const_mul (C/d)
      simpa [← hc, smul_eq_mul] using H.add Z
    have he := hm B hB le_sup_left rB
    apply hn
    rw [he]
    exact (le_sup_right : L ≤ A ⊔ L) (Submodule.subset_span (Set.mem_singleton T))
  have hall : RCC (⊤ : Submodule K (E →L[K] E)) := by simpa [show A = ⊤ from top_unique (fun T _ => extend T)] using hr
  have schur (x : ℕ → E) (hx : W (K := K) x) : Tendsto x atTop (𝓝 0) := by
    choose f hf hv using fun n => exists_dual_vector' K (x n)
    obtain ⟨y,hy⟩ := exists_ne (0 : E)
    obtain ⟨g,hg,hgy⟩ := exists_dual_vector K y (norm_ne_zero_iff.mpr hy)
    have H := hall (fun n => (f n).smulRight y) (by simp) ⟨‖y‖,fun n => by simp [hf]⟩ x hx g
    have hn := H.norm
    simp [ContinuousLinearMap.smulRight_apply,hv,hgy] at hn
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply (Filter.tendsto_mul_iff_of_ne_zero tendsto_const_nhds (norm_ne_zero_iff.mpr hy)).mp
    simpa using hn
  haveI : FiniteDimensional K E := FiniteDimensional.of_isCompact_closedBall K (r := 1) (c := (0:E)) zero_lt_one (by
    apply isCompact_iff_isSeqCompact.mpr
    intro x hx
    obtain ⟨y,s,hs,hw⟩ := href x (fun n => by simpa using hx n)
    have ht : Tendsto (x ∘ s) atTop (𝓝 y) := by simpa [Function.comp_def] using (schur _ hw).add_const y
    exact ⟨y,Metric.isClosed_closedBall.mem_of_tendsto ht (Eventually.of_forall fun n => hx _),s,hs,ht⟩)
  exact fd
