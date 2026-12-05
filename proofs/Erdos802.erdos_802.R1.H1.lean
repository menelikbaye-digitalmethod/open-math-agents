import OMAReductions.R_Erdos802_erdos_802_R1

open Real
open scoped Classical

private lemma sum_deg_eq_two_mul_ordered {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ v : Fin n, G.degree v =
      2 * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).card := by
  let A : Finset (Fin n × Fin n) := Finset.univ.filter fun p => G.Adj p.1 p.2
  let A1 : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2
  let A2 : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.2 < p.1 ∧ G.Adj p.1 p.2
  have hsumA : ∑ v : Fin n, G.degree v = A.card := by
    have hdeg : ∀ v : Fin n, G.degree v = (Finset.univ.filter fun w : Fin n => G.Adj v w).card := by
      intro v
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
      congr 1
      ext w
      simp [SimpleGraph.mem_neighborSet]
    simp_rw [hdeg]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      simp [A, hp]
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rfl
    · intro p hp
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩
  have hdisj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1.1 hp2.1
  have hunion : A = A1 ∪ A2 := by
    ext p
    simp only [A, A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hadj
      rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
      · exact Or.inl ⟨hlt, hadj⟩
      · exact Or.inr ⟨hgt, hadj⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hcard_eq : A2.card = A1.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, G.symm.symm _ _ hp.2⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(p.2, p.1), ⟨hp.1, G.symm.symm _ _ hp.2⟩, rfl⟩
  rw [hsumA, hunion, Finset.card_union_of_disjoint hdisj, hcard_eq, two_mul]

private lemma greedy_indep {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ) :
    ∀ S : Finset (Fin n), (∀ v ∈ S, G.degree v ≤ D) →
      ∃ I : Finset (Fin n), I ⊆ S ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧ S.card ≤ (D + 1) * I.card := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    intro hdeg
    by_cases hS : S = ∅
    · subst hS
      exact ⟨∅, Finset.empty_subset _, by simp, by simp [← hcard]⟩
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      let rem : Finset (Fin n) := insert v (G.neighborFinset v)
      let S' : Finset (Fin n) := S \ rem
      have hS'_sub : S' ⊆ S := Finset.sdiff_subset
      have hv_not : v ∉ S' := by simp [S', rem]
      have hS'_lt : S'.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hS'_sub, fun heq => hv_not (heq ▸ hv)⟩)
      obtain ⟨I', hI'_sub, hI'_ind, hI'_card⟩ :=
        ih S'.card hS'_lt S' rfl (fun w hw => hdeg w (hS'_sub hw))
      have hv_not_I' : v ∉ I' := fun h => hv_not (hI'_sub h)
      refine ⟨insert v I', Finset.insert_subset hv (hI'_sub.trans hS'_sub), ?_, ?_⟩
      · intro u hu w hw
        simp only [Finset.mem_insert] at hu hw
        rcases hu with rfl | hu <;> rcases hw with rfl | hw
        · exact G.loopless.irrefl _
        · have hw' := hI'_sub hw
          simp only [S', rem, Finset.mem_sdiff, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
            not_or] at hw'
          exact hw'.2.2
        · have hu' := hI'_sub hu
          simp only [S', rem, Finset.mem_sdiff, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
            not_or] at hu'
          exact fun hadj => hu'.2.2 (G.symm.symm _ _ hadj)
        · exact hI'_ind u hu w hw
      · have hrem_card : rem.card ≤ D + 1 := by
          calc rem.card ≤ (G.neighborFinset v).card + 1 := Finset.card_insert_le _ _
            _ = G.degree v + 1 := rfl
            _ ≤ D + 1 := Nat.add_le_add_right (hdeg v hv) 1
        have hS_le : S.card ≤ S'.card + rem.card := by
          have hsub : S ⊆ S' ∪ rem := fun x hx => by
            by_cases hxr : x ∈ rem
            · exact Finset.mem_union_right _ hxr
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxr⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [Finset.card_insert_of_notMem hv_not_I']
        nlinarith

private lemma indep_card_le_indepNum {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n))
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) : I.card ≤ G.indepNum := by
  have his : G.IsIndepSet (I : Set (Fin n)) := by
    intro u hu v hv _
    exact hind u hu v hv
  exact his.card_le_indepNum

theorem OMA.solution : OMA.R_Erdos802_erdos_802_R1.H1 := by
  intro h2 r
  by_cases hr3 : 3 ≤ r
  · obtain ⟨C, hC1, hC⟩ := h2 r hr3
    refine ⟨min (1 / 16 : ℝ) (1 / (4 * (C : ℝ))), lt_min (by norm_num) (by positivity), fun n G hcf => ?_⟩
    set c : ℝ := min (1 / 16 : ℝ) (1 / (4 * (C : ℝ)))
    have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      set E : ℕ := (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).card
      have havg : (G.averageDegree : ℝ) = (2 * (E : ℝ)) / (n : ℝ) := by
        rw [SimpleGraph.averageDegree]
        push_cast
        have hsum : (∑ v : Fin n, (G.degree v : ℝ)) = 2 * (E : ℝ) := by
          have hnat := sum_deg_eq_two_mul_ordered G
          exact_mod_cast hnat
        rw [hsum, Fintype.card_fin]
      by_cases hE : 2 * n ≤ E
      · have hcf' : ∀ s : Finset (Fin n), s.card = r → ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ ¬ G.Adj u v := by
          intro s hs
          by_contra hall
          push Not at hall
          have hcl : G.IsNClique r s := by
            refine ⟨?_, hs⟩
            intro u hu v hv huv
            exact hall u hu v hv huv
          exact hcf s hcl
        obtain ⟨I, hI_ind, hI_bound⟩ := hC n G hcf' hn1 hE
        have hI_le : I.card ≤ G.indepNum := indep_card_le_indepNum G I hI_ind
        set k : ℕ := Nat.log 2 (2 * E / n)
        have h4le : 4 ≤ 2 * E / n := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < n)]
          omega
        have hk2 : 2 ≤ k := by
          have hlog4 : Nat.log 2 4 = 2 := by decide
          rw [← hlog4]
          exact Nat.log_mono_right h4le
        have hdiv_lt : 2 * E / n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
        have havg_pos : 0 < (G.averageDegree : ℝ) := by
          rw [havg]
          have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (by omega : 0 < E)
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          positivity
        have havg_lt : (G.averageDegree : ℝ) < (2 : ℝ) ^ (k + 1) := by
          rw [havg]
          have hnat : 2 * E < n * 2 ^ (k + 1) := by
            have h1 : 2 * E / n + 1 ≤ 2 ^ (k + 1) := hdiv_lt
            have h2 : 2 * E < n * (2 * E / n + 1) := by
              have hdm := Nat.div_add_mod (2 * E) n
              have hmod : (2 * E) % n < n := Nat.mod_lt _ (by omega)
              nlinarith
            exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left n h1)
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          rw [div_lt_iff₀ hn_pos]
          have hR : (2 * (E : ℝ)) < (n : ℝ) * (2 : ℝ) ^ (k + 1) := by exact_mod_cast hnat
          linarith
        have hlog_le : Real.log (G.averageDegree : ℝ) ≤ 2 * (k : ℝ) := by
          have h1 : Real.log (G.averageDegree : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 1)) :=
            Real.log_le_log havg_pos havg_lt.le
          rw [Real.log_pow] at h1
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
            push_cast
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            linarith
          nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
        have hlog_nonneg : 0 ≤ Real.log (G.averageDegree : ℝ) := by
          refine Real.log_nonneg ?_
          rw [havg]
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          rw [le_div_iff₀ hn_pos]
          have : (n : ℝ) ≤ 2 * (E : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * E)
          linarith
        have hc_le : c ≤ 1 / (C : ℝ) := by
          have h1 : c ≤ 1 / (4 * (C : ℝ)) := min_le_right _ _
          have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
          have h2 : 1 / (4 * (C : ℝ)) ≤ 1 / (C : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hC_pos]; linarith
          exact h1.trans h2
        have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (by omega : 0 < E)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
        have hboundR : (n : ℝ) ^ 2 * (k : ℝ) ≤ (C : ℝ) * (E : ℝ) * (I.card : ℝ) := by
          exact_mod_cast hI_bound
        calc c * (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ)
            ≤ (1 / (C : ℝ)) * (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ) := by
              have hfac : 0 ≤ (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ) := by
                positivity
              nlinarith
          _ = Real.log (G.averageDegree : ℝ) * (n : ℝ) ^ 2 / (2 * (C : ℝ) * (E : ℝ)) := by
              rw [havg]
              field_simp [ne_of_gt hE_pos, ne_of_gt hn_pos, ne_of_gt hC_pos]
          _ ≤ (2 * (k : ℝ)) * (n : ℝ) ^ 2 / (2 * (C : ℝ) * (E : ℝ)) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              nlinarith [sq_nonneg (n : ℝ)]
          _ = ((n : ℝ) ^ 2 * (k : ℝ)) / ((C : ℝ) * (E : ℝ)) := by
              field_simp [ne_of_gt hE_pos, ne_of_gt hC_pos]
          _ ≤ ((C : ℝ) * (E : ℝ) * (I.card : ℝ)) / ((C : ℝ) * (E : ℝ)) := by
              exact div_le_div_of_nonneg_right hboundR (by positivity)
          _ = (I.card : ℝ) := by field_simp [ne_of_gt hE_pos, ne_of_gt hC_pos]
          _ ≤ (G.indepNum : ℝ) := by exact_mod_cast hI_le
      · -- Sparse case: E < 2 * n
        push Not at hE
        by_cases havg1 : (G.averageDegree : ℝ) ≤ 1
        · have hratio : Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ) ≤ 0 := by
            rcases lt_or_eq_of_le (show (0 : ℝ) ≤ (G.averageDegree : ℝ) by rw [havg]; positivity) with hpos | hzero
            · exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpos.le havg1) hpos.le
            · rw [← hzero, div_zero]
          have hlhs : c * (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ) ≤ 0 := by
            have : c * (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hc_pos.le hratio
            exact mul_nonpos_of_nonpos_of_nonneg this (Nat.cast_nonneg n)
          exact hlhs.trans (Nat.cast_nonneg _)
        · push Not at havg1
          have hratio_le : Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ) ≤ 1 := by
            have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (G.averageDegree : ℝ))
            rw [div_le_one (by linarith : (0 : ℝ) < (G.averageDegree : ℝ))]
            linarith
          let S : Finset (Fin n) := Finset.univ.filter fun v => G.degree v ≤ 7
          let B : Finset (Fin n) := Finset.univ.filter fun v => ¬ (G.degree v ≤ 7)
          have hpart : S.card + B.card = n := by
            have hdisj : Disjoint S B := by
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              simp only [S, B, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
              exact hv2 hv1
            have hun : S ∪ B = Finset.univ := by
              ext v
              simp only [S, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              tauto
            rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
          have hB_bound : 8 * B.card ≤ 2 * E := by
            have h1 : 8 * B.card ≤ ∑ v ∈ B, G.degree v := by
              calc 8 * B.card = ∑ _v ∈ B, 8 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
                _ ≤ ∑ v ∈ B, G.degree v := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hv
                  omega
            have h2 : ∑ v ∈ B, G.degree v ≤ ∑ v : Fin n, G.degree v :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
            rw [sum_deg_eq_two_mul_ordered G] at h2
            exact h1.trans h2
          have hS_big : n ≤ 2 * S.card := by omega
          obtain ⟨I, _, hI_ind, hI_card⟩ := greedy_indep G 7 S (fun v hv => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv; exact hv)
          have hI_le : I.card ≤ G.indepNum := indep_card_le_indepNum G I hI_ind
          have h16 : n ≤ 16 * I.card := by omega
          have h16R : (n : ℝ) ≤ 16 * (I.card : ℝ) := by exact_mod_cast h16
          have hc16 : c ≤ 1 / 16 := min_le_left _ _
          have hI_leR : (I.card : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hI_le
          have hratio_nonneg : 0 ≤ Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ) :=
            div_nonneg (Real.log_nonneg havg1.le) (by linarith)
          have hcr : c * (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) ≤ 1 / 16 := by
            nlinarith
          calc c * (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ)
              ≤ (1 / 16 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hcr (Nat.cast_nonneg n)
            _ ≤ (I.card : ℝ) := by linarith
            _ ≤ (G.indepNum : ℝ) := hI_leR
  · -- r ≤ 2
    refine ⟨1, by norm_num, fun n G hcf => ?_⟩
    interval_cases r
    · exfalso
      exact hcf ∅ (by simp)
    · cases n with
      | zero => simp
      | succ m =>
        exfalso
        exact hcf {⟨0, Nat.succ_pos m⟩} (by simp)
    · have hnoedge : ∀ u v : Fin n, ¬ G.Adj u v := by
        intro u v hadj
        have hne : u ≠ v := G.ne_of_adj hadj
        have hcl : G.IsNClique 2 ({u, v} : Finset (Fin n)) := by
          refine ⟨?_, Finset.card_pair hne⟩
          intro a ha b hb hab
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hadj
          · exact G.symm.symm _ _ hadj
          · exact absurd rfl hab
        exact hcf {u, v} hcl
      have havg0 : G.averageDegree = 0 := by
        rw [SimpleGraph.averageDegree]
        have hdeg0 : ∀ v : Fin n, G.degree v = 0 := by
          intro v
          rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          exact hnoedge v w hw
        simp [hdeg0]
      simp [havg0]

