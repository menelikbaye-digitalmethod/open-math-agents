import OMAStatements.S_arxiv_2112_05094
import Mathlib

namespace OMA.S_arxiv_2112_05094

open Filter Topology

private lemma frequently_exists_strictMono {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∀ s, P (ρ s) := by
  rw [Filter.frequently_atTop] at h
  choose f hf_ge hf_P using h
  let ρ : ℕ → ℕ := Nat.rec (f 0) (fun _ prev => f (prev + 1))
  refine ⟨ρ, strictMono_nat_of_lt_succ fun s => ?_, fun s => ?_⟩
  · have := hf_ge (ρ s + 1)
    change ρ s < f (ρ s + 1)
    omega
  · cases s with
    | zero => exact hf_P 0
    | succ s => exact hf_P (ρ s + 1)

private lemma exists_weak_subseq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (y : ℕ → H) (R : ℝ) (hR : 0 ≤ R) (hbd : ∀ n, ‖y n‖ ≤ R) :
    ∃ (w : H) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ v : H, Tendsto (fun m => inner ℝ (y (φ m)) v) atTop (𝓝 (inner ℝ w v)) := by
  have hstep : ∀ (f : ℕ → ℕ) (k : ℕ),
      ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ L : ℝ,
        Tendsto (fun m => inner ℝ (y (f (g m))) (y k)) atTop (𝓝 L) := by
    intro f k
    have hmem : ∀ m, inner ℝ (y (f m)) (y k) ∈ Set.Icc (-(R * ‖y k‖)) (R * ‖y k‖) := by
      intro m
      have hcs : |inner ℝ (y (f m)) (y k)| ≤ R * ‖y k‖ :=
        le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right (hbd _) (norm_nonneg _))
      exact abs_le.mp hcs
    obtain ⟨L, _, g, hg_mono, hg_tend⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨g, hg_mono, L, hg_tend⟩
  choose nextG nextG_mono nextL nextL_tend using hstep
  let seq : ℕ → (ℕ → ℕ) := Nat.rec id (fun k f => f ∘ nextG f k)
  have hseq_mono : ∀ k, StrictMono (seq k) := by
    intro k
    induction k with
    | zero => exact strictMono_id
    | succ k ih => exact ih.comp (nextG_mono (seq k) k)
  have hseq_comp : ∀ a b, a ≤ b → ∃ h : ℕ → ℕ, StrictMono h ∧ seq b = seq a ∘ h := by
    intro a b hab
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst ha
      exact ⟨id, strictMono_id, rfl⟩
    | succ b ih =>
      by_cases hab' : a = b + 1
      · subst hab'
        exact ⟨id, strictMono_id, rfl⟩
      · obtain ⟨h, hh_mono, hh_eq⟩ := ih (by omega)
        refine ⟨h ∘ nextG (seq b) b, hh_mono.comp (nextG_mono _ _), ?_⟩
        change seq b ∘ nextG (seq b) b = seq a ∘ (h ∘ nextG (seq b) b)
        rw [hh_eq]
        rfl
  let φ : ℕ → ℕ := fun k => seq k k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    change seq k k < seq k (nextG (seq k) k (k + 1))
    apply hseq_mono k
    have hge : k + 1 ≤ nextG (seq k) k (k + 1) := (nextG_mono (seq k) k).id_le (k + 1)
    omega
  have hconv_gen : ∀ k : ℕ, ∃ L : ℝ, Tendsto (fun m => inner ℝ (y (φ m)) (y k)) atTop (𝓝 L) := by
    intro k
    have htail : ∀ m, ∃ r, φ (k + 1 + m) = seq (k + 1) r := by
      intro m
      obtain ⟨h, _, hh⟩ := hseq_comp (k + 1) (k + 1 + m) (by omega)
      refine ⟨h (k + 1 + m), ?_⟩
      change seq (k + 1 + m) (k + 1 + m) = seq (k + 1) (h (k + 1 + m))
      rw [hh]
      rfl
    choose r hr using htail
    have hr_mono : StrictMono r := by
      intro a b hab
      have hlt : φ (k + 1 + a) < φ (k + 1 + b) := hφ_mono (by omega)
      rw [hr a, hr b] at hlt
      exact (hseq_mono (k + 1)).lt_iff_lt.mp hlt
    have htend1 : Tendsto (fun m => inner ℝ (y (seq (k + 1) m)) (y k)) atTop (𝓝 (nextL (seq k) k)) :=
      nextL_tend (seq k) k
    have htend2 : Tendsto (fun m => inner ℝ (y (φ (k + 1 + m))) (y k)) atTop (𝓝 (nextL (seq k) k)) := by
      have hsub := htend1.comp hr_mono.tendsto_atTop
      simpa only [Function.comp_def, hr] using hsub
    refine ⟨nextL (seq k) k, ?_⟩
    rw [← tendsto_add_atTop_iff_nat (k + 1)]
    simpa only [add_comm _ (k + 1)] using htend2
  let M : Submodule ℝ H := (Submodule.span ℝ (Set.range y)).topologicalClosure
  have hM_closed : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have hcauchy_span : ∀ u ∈ Submodule.span ℝ (Set.range y),
      CauchySeq (fun m => inner ℝ (y (φ m)) u) := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨k, rfl⟩
      obtain ⟨L, hL⟩ := hconv_gen k
      exact hL.cauchySeq
    · simp only [inner_zero_right]
      exact tendsto_const_nhds.cauchySeq
    · intro u1 u2 _ _ h1 h2
      simp only [inner_add_right]
      exact h1.add h2
    · intro c u1 _ h1
      simp only [inner_smul_right]
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete h1
      exact (hL.const_mul c).cauchySeq
  have hcauchy_M : ∀ u ∈ M, CauchySeq (fun m => inner ℝ (y (φ m)) u) := by
    intro u hu
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hu_cl : u ∈ closure (Submodule.span ℝ (Set.range y) : Set H) := hu
    rw [Metric.mem_closure_iff] at hu_cl
    obtain ⟨u0, hu0_mem, hu0_dist⟩ := hu_cl (ε / (3 * (R + 1))) (by positivity)
    have hc0 := Metric.cauchySeq_iff.mp (hcauchy_span u0 hu0_mem) (ε / 3) (by linarith)
    obtain ⟨N, hN⟩ := hc0
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdiff := hN m hm n hn
    rw [Real.dist_eq] at hdiff ⊢
    have h1 : |inner ℝ (y (φ m)) (u - u0)| ≤ R * ‖u - u0‖ :=
      le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right (hbd _) (norm_nonneg _))
    have h2 : |inner ℝ (y (φ n)) (u - u0)| ≤ R * ‖u - u0‖ :=
      le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right (hbd _) (norm_nonneg _))
    have hdist : ‖u - u0‖ < ε / (3 * (R + 1)) := by
      simpa [dist_eq_norm] using hu0_dist
    have hRle : R * ‖u - u0‖ < ε / 3 := by
      have h1' : R * ‖u - u0‖ ≤ (R + 1) * ‖u - u0‖ := by nlinarith [norm_nonneg (u - u0)]
      have h2' : (R + 1) * ‖u - u0‖ < (R + 1) * (ε / (3 * (R + 1))) :=
        mul_lt_mul_of_pos_left hdist (by linarith)
      have h3' : (R + 1) * (ε / (3 * (R + 1))) = ε / 3 := by
        field_simp [(show R + 1 ≠ 0 by linarith)]
      linarith
    have hsplit : inner ℝ (y (φ m)) u - inner ℝ (y (φ n)) u =
        (inner ℝ (y (φ m)) u0 - inner ℝ (y (φ n)) u0) +
        inner ℝ (y (φ m)) (u - u0) - inner ℝ (y (φ n)) (u - u0) := by
      rw [inner_sub_right, inner_sub_right]; ring
    rw [hsplit]
    have habs1 := abs_sub (inner ℝ (y (φ m)) u0 - inner ℝ (y (φ n)) u0 + inner ℝ (y (φ m)) (u - u0))
      (inner ℝ (y (φ n)) (u - u0))
    have habs2 := abs_add_le (inner ℝ (y (φ m)) u0 - inner ℝ (y (φ n)) u0) (inner ℝ (y (φ m)) (u - u0))
    linarith
  have hconv_M : ∀ u : M, ∃ L : ℝ, Tendsto (fun m => inner ℝ (y (φ m)) (u : H)) atTop (𝓝 L) :=
    fun u => cauchySeq_tendsto_of_complete (hcauchy_M u.1 u.2)
  choose L_M hL_M using hconv_M
  let Λlin : M →ₗ[ℝ] ℝ :=
    { toFun := L_M
      map_add' := fun u1 u2 => by
        have h1 := (hL_M u1).add (hL_M u2)
        have h2 := hL_M (u1 + u2)
        simp only [Submodule.coe_add, inner_add_right] at h2
        exact tendsto_nhds_unique h2 h1
      map_smul' := fun c u => by
        have h1 := (hL_M u).const_mul c
        have h2 := hL_M (c • u)
        simp only [Submodule.coe_smul, inner_smul_right] at h2
        simpa [smul_eq_mul] using tendsto_nhds_unique h2 h1 }
  let Λ : M →L[ℝ] ℝ := Λlin.mkContinuous R fun u => by
    have hbd_seq : ∀ m, ‖inner ℝ (y (φ m)) (u : H)‖ ≤ R * ‖u‖ := fun m => by
      rw [Real.norm_eq_abs]
      exact le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right (hbd _) (norm_nonneg _))
    exact le_of_tendsto (hL_M u).norm (Filter.Eventually.of_forall hbd_seq)
  let wM : M := (InnerProductSpace.toDual ℝ M).symm Λ
  refine ⟨wM.1, φ, hφ_mono, fun v => ?_⟩
  have : M.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace M
  let u : M := ⟨M.starProjection v, Submodule.starProjection_apply_mem M v⟩
  have hv_orth : v - u.1 ∈ Mᗮ := Submodule.sub_starProjection_mem_orthogonal (K := M) v
  have hy_in_M : ∀ n, y n ∈ M := fun n =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  have hinner_eq : ∀ m, inner ℝ (y (φ m)) v = inner ℝ (y (φ m)) u.1 := by
    intro m
    have h0 : inner ℝ (y (φ m)) (v - u.1) = 0 := hv_orth (y (φ m)) (hy_in_M (φ m))
    rw [inner_sub_right] at h0
    linarith
  have hw_eq : inner ℝ wM.1 v = Λ u := by
    have h0 : inner ℝ wM.1 (v - u.1) = 0 := hv_orth wM.1 wM.2
    rw [inner_sub_right] at h0
    have h1 : inner ℝ wM.1 v = inner ℝ wM.1 u.1 := by linarith
    rw [h1]
    have h2 : inner ℝ wM u = Λ u := by
      have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := M) (x := u) (y := Λ)
      exact this
    exact h2
  simp_rw [hinner_eq, hw_eq]
  exact hL_M u

private lemma proj_inner_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} (hC : Convex ℝ C) {x p y : H} (hp : p ∈ C) (hy : y ∈ C)
    (hmin : ∀ z ∈ C, ‖x - p‖ ≤ ‖x - z‖) :
    inner ℝ (x - p) (y - p) ≤ 0 := by
  by_contra hpos
  push Not at hpos
  let d : H := y - p
  have hd_ne : ‖d‖ ≠ 0 := by
    intro h0
    have hd0 : d = 0 := norm_eq_zero.mp h0
    change 0 < inner ℝ (x - p) d at hpos
    rw [hd0, inner_zero_right] at hpos
    linarith
  have hd2_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_ne_zero hd_ne
  let t : ℝ := min (1 / 2) (inner ℝ (x - p) d / ‖d‖ ^ 2)
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hpos hd2_pos)
  have ht1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hzt : (1 - t) • p + t • y ∈ C := hC hp hy (by linarith) ht0.le (by ring)
  have hle := hmin _ hzt
  have hsq : ‖x - p‖ ^ 2 ≤ ‖x - ((1 - t) • p + t • y)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hvec : x - ((1 - t) • p + t • y) = (x - p) - t • d := by
    dsimp [d]; rw [sub_smul, one_smul, smul_sub]; abel
  rw [hvec] at hsq
  conv_rhs at hsq => rw [norm_sub_sq_real]
  rw [inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow] at hsq
  have ht_le : t ≤ inner ℝ (x - p) d / ‖d‖ ^ 2 := min_le_right _ _
  have hmul : t * ‖d‖ ^ 2 ≤ inner ℝ (x - p) d := (le_div_iff₀ hd2_pos).mp ht_le
  nlinarith

private lemma closed_convex_weak_seq_closed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hCcl : IsClosed C) (hCconv : Convex ℝ C) (hCne : C.Nonempty)
    {u : ℕ → H} {w : H} (hu : ∀ n, u n ∈ C)
    (hw : ∀ v : H, Tendsto (fun n => inner ℝ (u n) v) atTop (𝓝 (inner ℝ w v))) :
    w ∈ C := by
  obtain ⟨p, hp_mem, hp_min⟩ := exists_norm_eq_iInf_of_complete_convex hCne hCcl.isComplete hCconv w
  have hmin : ∀ z ∈ C, ‖w - p‖ ≤ ‖w - z‖ := fun z hz => by
    rw [hp_min]
    exact ciInf_le (f := fun a : C => ‖w - a.1‖) ⟨0, by rintro _ ⟨a, rfl⟩; exact norm_nonneg _⟩ ⟨z, hz⟩
  have hle : ∀ n, inner ℝ (w - p) (u n - p) ≤ 0 := fun n =>
    proj_inner_le hCconv hp_mem (hu n) hmin
  have htend : Tendsto (fun n => inner ℝ (w - p) (u n - p)) atTop (𝓝 (inner ℝ (w - p) (w - p))) := by
    have h1 := hw (w - p)
    have h2 : Tendsto (fun n => inner ℝ (w - p) (u n) - inner ℝ (w - p) p) atTop
        (𝓝 (inner ℝ (w - p) w - inner ℝ (w - p) p)) := by
      have h1' : Tendsto (fun n => inner ℝ (w - p) (u n)) atTop (𝓝 (inner ℝ (w - p) w)) := by
        simpa only [real_inner_comm] using h1
      exact h1'.sub tendsto_const_nhds
    simpa only [inner_sub_right] using h2
  have hnorm0 : inner ℝ (w - p) (w - p) ≤ 0 :=
    le_of_tendsto htend (Filter.Eventually.of_forall hle)
  rw [real_inner_self_eq_norm_sq] at hnorm0
  have hw_eq : w = p := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (w - p)]) (norm_nonneg _)))
  rw [hw_eq]
  exact hp_mem

private lemma main_proof : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : ℕ) (_ : 2 ≤ K) (A : Fin K → Set H)
    (_ : ∀ k, IsClosed (A k)) (_ : ∀ k, Convex ℝ (A k))
    (_ : (⋂ k, A k) = {0})
    (i : ℕ → Fin K) (_ : ∀ (k : Fin K) (N : ℕ), ∃ n ≥ N, i n = k)
    (x : ℕ → H)
    (_ : ∀ n, x (n + 1) ∈ A (i (n + 1)) ∧ ∀ y ∈ A (i (n + 1)), ‖x n - x (n + 1)‖ ≤ ‖x n - y‖),
    ((∀ k, ∀ a ∈ A k, ∃ l : ℝ, 0 < l ∧ (-l) • a ∈ A k) → weakLimits x = {0}) ∧
    ((∀ k, ∃ S : Submodule ℝ H, IsClosed (S : Set H) ∧ A k = S) →
      ∀ v : H, Tendsto (fun n => inner ℝ (x n) v) atTop (𝓝 0)) := by
  intro H _ _ _ K hK A hAcl hAconv hAinter i hinf x hx
  have h0_in : ∀ k : Fin K, (0 : H) ∈ A k := by
    intro k
    have h0 : (0 : H) ∈ ⋂ j, A j := by rw [hAinter]; exact Set.mem_singleton 0
    exact Set.mem_iInter.mp h0 k
  have hproj : ∀ n, ∀ y ∈ A (i (n + 1)), inner ℝ (x n - x (n + 1)) (y - x (n + 1)) ≤ 0 :=
    fun n y hy => proj_inner_le (hAconv (i (n + 1))) (hx n).1 hy (hx n).2
  have hstep_sq : ∀ n, ‖x (n + 1)‖ ^ 2 + ‖x n - x (n + 1)‖ ^ 2 ≤ ‖x n‖ ^ 2 := by
    intro n
    have h0 := hproj n 0 (h0_in (i (n + 1)))
    rw [zero_sub, inner_neg_right] at h0
    have hexp : ‖x n‖ ^ 2 = ‖x n - x (n + 1)‖ ^ 2 + ‖x (n + 1)‖ ^ 2 +
        2 * inner ℝ (x n - x (n + 1)) (x (n + 1)) := by
      have h1 : x n = (x n - x (n + 1)) + x (n + 1) := by abel
      conv_lhs => rw [h1]
      rw [norm_add_sq_real]
      ring
    linarith
  have hnorm_anti : Antitone (fun n => ‖x n‖) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have := hstep_sq n
    nlinarith [norm_nonneg (x n), norm_nonneg (x (n + 1)), norm_nonneg (x n - x (n + 1))]
  have hnorm_bd : ∀ n, ‖x n‖ ≤ ‖x 0‖ := fun n => hnorm_anti (Nat.zero_le n)
  have hnorm_sq_conv : ∃ L : ℝ, Tendsto (fun n => ‖x n‖ ^ 2) atTop (𝓝 L) := by
    have hanti : Antitone (fun n => ‖x n‖ ^ 2) := fun a b hab =>
      pow_le_pow_left₀ (norm_nonneg _) (hnorm_anti hab) 2
    have hbdd : BddBelow (Set.range fun n => ‖x n‖ ^ 2) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
    exact ⟨_, tendsto_atTop_ciInf hanti hbdd⟩
  obtain ⟨Lnorm, hLnorm⟩ := hnorm_sq_conv
  have hstep_zero : Tendsto (fun n => ‖x n - x (n + 1)‖) atTop (𝓝 0) := by
    have hsq_tend : Tendsto (fun n => ‖x n - x (n + 1)‖ ^ 2) atTop (𝓝 0) := by
      have hdiff_tend : Tendsto (fun n => ‖x n‖ ^ 2 - ‖x (n + 1)‖ ^ 2) atTop (𝓝 0) := by
        have hshift : Tendsto (fun n => ‖x (n + 1)‖ ^ 2) atTop (𝓝 Lnorm) :=
          hLnorm.comp (tendsto_add_atTop_nat 1)
        simpa [sub_self] using hLnorm.sub hshift
      refine squeeze_zero (fun n => sq_nonneg _) (fun n => by linarith [hstep_sq n]) hdiff_tend
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have htel : ∀ {n m : ℕ} (hnm : n ≤ m) (a : H),
      (∀ j, n < j → j ≤ m → a ∈ A (i j)) →
      2 * inner ℝ (x n - x m) a ≤ ‖x n‖ ^ 2 - ‖x m‖ ^ 2 := by
    intro n m hnm a ha
    induction m with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0
      simp
    | succ m ih =>
      by_cases hnm' : n = m + 1
      · subst hnm'; simp
      · have hle : n ≤ m := by omega
        have hih := ih hle (fun j h1 h2 => ha j h1 (by omega))
        have hstep_a : 2 * inner ℝ (x m - x (m + 1)) a ≤ ‖x m‖ ^ 2 - ‖x (m + 1)‖ ^ 2 := by
          have ha_mem : a ∈ A (i (m + 1)) := ha (m + 1) (by omega) le_rfl
          have hpa := hproj m a ha_mem
          rw [inner_sub_right] at hpa
          have hexp : ‖x m‖ ^ 2 - ‖x (m + 1)‖ ^ 2 =
              ‖x m - x (m + 1)‖ ^ 2 + 2 * inner ℝ (x m - x (m + 1)) (x (m + 1)) := by
            have h1 : x m = (x m - x (m + 1)) + x (m + 1) := by abel
            conv_lhs => rw [h1]
            rw [norm_add_sq_real]
            ring
          nlinarith [sq_nonneg ‖x m - x (m + 1)‖]
        have hadd : x n - x (m + 1) = (x n - x m) + (x m - x (m + 1)) := by abel
        rw [hadd, inner_add_left]
        linarith
  have hpart1 : (∀ k, ∀ a ∈ A k, ∃ l : ℝ, 0 < l ∧ (-l) • a ∈ A k) → weakLimits x = {0} := by
    intro hwip
    have hW_ne : (weakLimits x).Nonempty := by
      obtain ⟨w, φ, hφ, hw⟩ := exists_weak_subseq x ‖x 0‖ (norm_nonneg _) hnorm_bd
      exact ⟨w, φ, hφ, hw⟩
    suffices hW_zero : ∀ w ∈ weakLimits x, w = 0 by
      ext w
      simp only [Set.mem_singleton_iff]
      constructor
      · exact hW_zero w
      · rintro rfl
        obtain ⟨w0, hw0⟩ := hW_ne
        rwa [← hW_zero w0 hw0]
    let Good : Finset (Fin K) → Prop := fun S =>
      ∃ (w w' : H) (n m : ℕ → ℕ),
        w ≠ w' ∧ StrictMono n ∧ StrictMono m ∧
        (∀ r, n r < m r) ∧
        (∀ v : H, Tendsto (fun r => inner ℝ (x (n r)) v) atTop (𝓝 (inner ℝ w v))) ∧
        (∀ v : H, Tendsto (fun r => inner ℝ (x (m r)) v) atTop (𝓝 (inner ℝ w' v))) ∧
        (∀ r j, n r < j → j ≤ m r → i j ∈ S)
    have hno_good : ∀ S : Finset (Fin K), ¬ Good S := by
      intro S
      induction hcard : S.card using Nat.strong_induction_on generalizing S with
      | _ c ih =>
        intro hG
        obtain ⟨w, w', n, m, hww', hn_mono, hm_mono, hnm, hwn, hwm, hS_in⟩ := hG
        have hmem_S : ∀ k ∈ S, w ∈ A k ∧ w' ∈ A k := by
          intro k hkS
          constructor
          · by_contra hw_not
            by_cases hinf_k : ∃ N, ∀ r ≥ N, ∀ j, n r < j → j ≤ m r → i j ≠ k
            · obtain ⟨N, hN⟩ := hinf_k
              have hadd_mono : StrictMono (fun r => r + N) := fun _ _ hab => Nat.add_lt_add_right hab N
              have hG' : Good (S.erase k) := by
                refine ⟨w, w', fun r => n (r + N), fun r => m (r + N), hww',
                  hn_mono.comp hadd_mono, hm_mono.comp hadd_mono,
                  fun r => hnm (r + N),
                  fun v => (hwn v).comp (tendsto_add_atTop_nat N),
                  fun v => (hwm v).comp (tendsto_add_atTop_nat N), ?_⟩
                intro r j h1 h2
                exact Finset.mem_erase.mpr ⟨hN (r + N) (by omega) j h1 h2, hS_in (r + N) j h1 h2⟩
              have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨k, hkS⟩
              exact ih (S.erase k).card (by rw [Finset.card_erase_of_mem hkS]; omega) (S.erase k) rfl hG'
            · push Not at hinf_k
              have hex_r : ∀ R : ℕ, ∃ r ≥ R, ∃ j, n r < j ∧ j ≤ m r ∧ i j = k := hinf_k
              choose r0 hr0_ge j0 hj0_gt hj0_le hj0_eq using hex_r
              let idx : ℕ → ℕ := Nat.rec (r0 0) (fun _ prev => r0 (prev + 1))
              have hidx_mono : StrictMono idx := by
                refine strictMono_nat_of_lt_succ fun t => ?_
                have := hr0_ge (idx t + 1)
                change idx t < r0 (idx t + 1)
                omega
              have hex_first : ∀ t, ∃ p, n (idx t) < p ∧ p ≤ m (idx t) ∧ i p = k ∧
                  ∀ j, n (idx t) < j → j < p → i j ≠ k := by
                intro t
                let P : ℕ → Prop := fun p => n (idx t) < p ∧ p ≤ m (idx t) ∧ i p = k
                have hPex : ∃ p, P p := by
                  cases t with
                  | zero => exact ⟨j0 0, hj0_gt 0, hj0_le 0, hj0_eq 0⟩
                  | succ s => exact ⟨j0 (idx s + 1), hj0_gt _, hj0_le _, hj0_eq _⟩
                classical
                refine ⟨Nat.find hPex, (Nat.find_spec hPex).1, (Nat.find_spec hPex).2.1,
                  (Nat.find_spec hPex).2.2, fun j h1 h2 hjk => ?_⟩
                exact Nat.find_min hPex h2 ⟨h1, le_trans (le_of_lt h2) (Nat.find_spec hPex).2.1, hjk⟩
              choose p hp_gt hp_le hp_eq hp_min using hex_first
              obtain ⟨u, ψ, hψ_mono, hu_tend⟩ :=
                exists_weak_subseq (fun t => x (p t)) ‖x 0‖ (norm_nonneg _) (fun t => hnorm_bd _)
              have hu_in_Ak : u ∈ A k := by
                refine closed_convex_weak_seq_closed (hAcl k) (hAconv k) ⟨0, h0_in k⟩
                  (u := fun t => x (p (ψ t))) ?_ hu_tend
                intro t
                have hgt := hp_gt (ψ t)
                have hmem := (hx (p (ψ t) - 1)).1
                have hsub : p (ψ t) - 1 + 1 = p (ψ t) := by omega
                rw [hsub, hp_eq (ψ t)] at hmem
                exact hmem
              have hwu : w ≠ u := fun h => hw_not (h ▸ hu_in_Ak)
              have hp_tend_inf : Tendsto (fun t => p (ψ t)) atTop atTop :=
                tendsto_atTop_mono (fun t => le_of_lt (hp_gt (ψ t)))
                  ((hn_mono.comp (hidx_mono.comp hψ_mono)).tendsto_atTop)
              have hu_prev_tend : ∀ v : H,
                  Tendsto (fun t => inner ℝ (x (p (ψ t) - 1)) v) atTop (𝓝 (inner ℝ u v)) := by
                intro v
                have hdiff0 : Tendsto (fun t => inner ℝ (x (p (ψ t) - 1) - x (p (ψ t))) v) atTop (𝓝 0) := by
                  have hnorm0 : Tendsto (fun t => ‖x (p (ψ t) - 1) - x (p (ψ t))‖ * ‖v‖) atTop (𝓝 0) := by
                    have hpm1_inf : Tendsto (fun t => p (ψ t) - 1) atTop atTop :=
                      (tendsto_sub_atTop_nat 1).comp hp_tend_inf
                    have h1 := hstep_zero.comp hpm1_inf
                    have h1' : Tendsto (fun t => ‖x (p (ψ t) - 1) - x (p (ψ t))‖) atTop (𝓝 0) := by
                      refine h1.congr' ?_
                      filter_upwards [Filter.eventually_ge_atTop 1] with t _
                      have hgt := hp_gt (ψ t)
                      simp only [Function.comp_def, show p (ψ t) - 1 + 1 = p (ψ t) by omega]
                    simpa using h1'.mul_const ‖v‖
                  refine squeeze_zero_norm (fun t => ?_) hnorm0
                  rw [Real.norm_eq_abs]
                  exact abs_real_inner_le_norm _ _
                have hadd := hdiff0.add (hu_tend v)
                simpa only [zero_add, ← inner_add_left, sub_add_cancel] using hadd
              have hstrict_ev : ∀ᶠ t in atTop, n (idx (ψ t)) < p (ψ t) - 1 := by
                by_contra hnot
                rw [Filter.not_eventually] at hnot
                have hfreq : ∃ᶠ t in atTop, p (ψ t) = n (idx (ψ t)) + 1 := by
                  refine hnot.mono fun t ht => ?_
                  have := hp_gt (ψ t)
                  omega
                obtain ⟨ρ, hρ_mono, hρ_eq⟩ := frequently_exists_strictMono hfreq
                have hw_eq_u : ∀ v : H, inner ℝ w v = inner ℝ u v := by
                  intro v
                  have h1 : Tendsto (fun s => inner ℝ (x (n (idx (ψ (ρ s))))) v) atTop (𝓝 (inner ℝ w v)) :=
                    (hwn v).comp (hidx_mono.comp (hψ_mono.comp hρ_mono)).tendsto_atTop
                  have h2 : Tendsto (fun s => inner ℝ (x (p (ψ (ρ s)) - 1)) v) atTop (𝓝 (inner ℝ u v)) :=
                    (hu_prev_tend v).comp hρ_mono.tendsto_atTop
                  have heq_fn : (fun s => inner ℝ (x (p (ψ (ρ s)) - 1)) v) =
                      (fun s => inner ℝ (x (n (idx (ψ (ρ s))))) v) := by
                    ext s; rw [hρ_eq s, Nat.add_sub_cancel]
                  rw [heq_fn] at h2
                  exact tendsto_nhds_unique h1 h2
                apply hwu
                apply ext_inner_right ℝ
                exact hw_eq_u
              obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp hstrict_ev
              have hpm1_sub : ∃ τ : ℕ → ℕ, StrictMono τ ∧
                  (∀ s, T0 ≤ τ s) ∧ StrictMono (fun s => p (ψ (τ s)) - 1) := by
                have hstep_tau : ∀ prev : ℕ, ∃ t ≥ max T0 (prev + 1),
                    p (ψ prev) - 1 < p (ψ t) - 1 := by
                  intro prev
                  have hpm1_inf : Tendsto (fun t => p (ψ t) - 1) atTop atTop :=
                    (tendsto_sub_atTop_nat 1).comp hp_tend_inf
                  obtain ⟨M1, hM1⟩ := tendsto_atTop_atTop.mp hpm1_inf (p (ψ prev))
                  refine ⟨max (max T0 (prev + 1)) M1, le_max_left _ _, ?_⟩
                  have := hM1 (max (max T0 (prev + 1)) M1) (le_max_right _ _)
                  have hgt := hp_gt (ψ prev)
                  omega
                choose nextT hnextT_ge hnextT_lt using hstep_tau
                let τ : ℕ → ℕ := Nat.rec T0 (fun _ prev => nextT prev)
                have hτ_mono : StrictMono τ := by
                  refine strictMono_nat_of_lt_succ fun s => ?_
                  have := hnextT_ge (τ s)
                  change τ s < nextT (τ s)
                  omega
                have hτ_ge : ∀ s, T0 ≤ τ s := by
                  intro s
                  cases s with
                  | zero => exact le_rfl
                  | succ s => exact le_trans (le_max_left _ _) (hnextT_ge (τ s))
                have hpm1_mono : StrictMono (fun s => p (ψ (τ s)) - 1) :=
                  strictMono_nat_of_lt_succ fun s => hnextT_lt (τ s)
                exact ⟨τ, hτ_mono, hτ_ge, hpm1_mono⟩
              obtain ⟨τ, hτ_mono, hτ_ge, hpm1_mono⟩ := hpm1_sub
              have hG' : Good (S.erase k) := by
                refine ⟨w, u, fun s => n (idx (ψ (τ s))), fun s => p (ψ (τ s)) - 1, hwu,
                  hn_mono.comp (hidx_mono.comp (hψ_mono.comp hτ_mono)), hpm1_mono,
                  fun s => hT0 (τ s) (hτ_ge s),
                  fun v => (hwn v).comp (hidx_mono.comp (hψ_mono.comp hτ_mono)).tendsto_atTop,
                  fun v => (hu_prev_tend v).comp hτ_mono.tendsto_atTop, ?_⟩
                intro s j h1 h2
                dsimp only at h1 h2
                have hjlt : j < p (ψ (τ s)) := by
                  have := hp_gt (ψ (τ s)); omega
                have hjle : j ≤ m (idx (ψ (τ s))) := le_trans (le_of_lt hjlt) (hp_le (ψ (τ s)))
                exact Finset.mem_erase.mpr ⟨hp_min (ψ (τ s)) j h1 hjlt, hS_in _ j h1 hjle⟩
              have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨k, hkS⟩
              exact ih (S.erase k).card (by rw [Finset.card_erase_of_mem hkS]; omega) (S.erase k) rfl hG'
          · by_contra hw'_not
            by_cases hinf_k : ∃ N, ∀ r ≥ N, ∀ j, n r < j → j ≤ m r → i j ≠ k
            · obtain ⟨N, hN⟩ := hinf_k
              have hadd_mono : StrictMono (fun r => r + N) := fun _ _ hab => Nat.add_lt_add_right hab N
              have hG' : Good (S.erase k) := by
                refine ⟨w, w', fun r => n (r + N), fun r => m (r + N), hww',
                  hn_mono.comp hadd_mono, hm_mono.comp hadd_mono,
                  fun r => hnm (r + N),
                  fun v => (hwn v).comp (tendsto_add_atTop_nat N),
                  fun v => (hwm v).comp (tendsto_add_atTop_nat N), ?_⟩
                intro r j h1 h2
                exact Finset.mem_erase.mpr ⟨hN (r + N) (by omega) j h1 h2, hS_in (r + N) j h1 h2⟩
              have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨k, hkS⟩
              exact ih (S.erase k).card (by rw [Finset.card_erase_of_mem hkS]; omega) (S.erase k) rfl hG'
            · push Not at hinf_k
              choose r0 hr0_ge j0 hj0_gt hj0_le hj0_eq using hinf_k
              let idx : ℕ → ℕ := Nat.rec (r0 0) (fun _ prev => r0 (prev + 1))
              have hidx_mono : StrictMono idx := by
                refine strictMono_nat_of_lt_succ fun t => ?_
                have := hr0_ge (idx t + 1)
                change idx t < r0 (idx t + 1)
                omega
              have hex_last : ∀ t, ∃ q, n (idx t) < q ∧ q ≤ m (idx t) ∧ i q = k ∧
                  ∀ j, q < j → j ≤ m (idx t) → i j ≠ k := by
                intro t
                classical
                let F : Finset ℕ := (Finset.Ioc (n (idx t)) (m (idx t))).filter (fun j => i j = k)
                have hFne : F.Nonempty := by
                  cases t with
                  | zero => exact ⟨j0 0, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hj0_gt 0, hj0_le 0⟩, hj0_eq 0⟩⟩
                  | succ s => exact ⟨j0 (idx s + 1), Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hj0_gt _, hj0_le _⟩, hj0_eq _⟩⟩
                let q := F.max' hFne
                have hqF := Finset.max'_mem F hFne
                obtain ⟨hq_ioc, hq_eq⟩ := Finset.mem_filter.mp hqF
                obtain ⟨hq_gt, hq_le⟩ := Finset.mem_Ioc.mp hq_ioc
                refine ⟨q, hq_gt, hq_le, hq_eq, fun j h1 h2 hjk => ?_⟩
                have hjF : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_trans hq_gt h1, h2⟩, hjk⟩
                have := Finset.le_max' F j hjF
                omega
              choose q hq_gt hq_le hq_eq hq_max using hex_last
              obtain ⟨u, ψ, hψ_mono, hu_tend⟩ :=
                exists_weak_subseq (fun t => x (q t)) ‖x 0‖ (norm_nonneg _) (fun t => hnorm_bd _)
              have hu_in_Ak : u ∈ A k := by
                refine closed_convex_weak_seq_closed (hAcl k) (hAconv k) ⟨0, h0_in k⟩
                  (u := fun t => x (q (ψ t))) ?_ hu_tend
                intro t
                have hgt := hq_gt (ψ t)
                have hmem := (hx (q (ψ t) - 1)).1
                have hsub : q (ψ t) - 1 + 1 = q (ψ t) := by omega
                rw [hsub, hq_eq (ψ t)] at hmem
                exact hmem
              have huw' : u ≠ w' := fun h => hw'_not (h ▸ hu_in_Ak)
              have hq_tend_inf : Tendsto (fun t => q (ψ t)) atTop atTop :=
                tendsto_atTop_mono (fun t => le_of_lt (hq_gt (ψ t)))
                  ((hn_mono.comp (hidx_mono.comp hψ_mono)).tendsto_atTop)
              have hstrict_ev : ∀ᶠ t in atTop, q (ψ t) < m (idx (ψ t)) := by
                by_contra hnot
                rw [Filter.not_eventually] at hnot
                have hfreq : ∃ᶠ t in atTop, q (ψ t) = m (idx (ψ t)) := by
                  refine hnot.mono fun t ht => ?_
                  have := hq_le (ψ t)
                  omega
                obtain ⟨ρ, hρ_mono, hρ_eq⟩ := frequently_exists_strictMono hfreq
                have hu_eq_w' : ∀ v : H, inner ℝ u v = inner ℝ w' v := by
                  intro v
                  have h1 : Tendsto (fun s => inner ℝ (x (q (ψ (ρ s)))) v) atTop (𝓝 (inner ℝ u v)) :=
                    (hu_tend v).comp hρ_mono.tendsto_atTop
                  have h2 : Tendsto (fun s => inner ℝ (x (m (idx (ψ (ρ s))))) v) atTop (𝓝 (inner ℝ w' v)) :=
                    (hwm v).comp (hidx_mono.comp (hψ_mono.comp hρ_mono)).tendsto_atTop
                  have heq_fn : (fun s => inner ℝ (x (q (ψ (ρ s)))) v) =
                      (fun s => inner ℝ (x (m (idx (ψ (ρ s))))) v) := by
                    ext s; rw [hρ_eq s]
                  rw [heq_fn] at h1
                  exact tendsto_nhds_unique h1 h2
                apply huw'
                apply ext_inner_right ℝ
                exact hu_eq_w'
              obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp hstrict_ev
              have hq_sub : ∃ τ : ℕ → ℕ, StrictMono τ ∧
                  (∀ s, T0 ≤ τ s) ∧ StrictMono (fun s => q (ψ (τ s))) := by
                have hstep_tau : ∀ prev : ℕ, ∃ t ≥ max T0 (prev + 1), q (ψ prev) < q (ψ t) := by
                  intro prev
                  obtain ⟨M1, hM1⟩ := tendsto_atTop_atTop.mp hq_tend_inf (q (ψ prev) + 1)
                  refine ⟨max (max T0 (prev + 1)) M1, le_max_left _ _, ?_⟩
                  have := hM1 (max (max T0 (prev + 1)) M1) (le_max_right _ _)
                  omega
                choose nextT hnextT_ge hnextT_lt using hstep_tau
                let τ : ℕ → ℕ := Nat.rec T0 (fun _ prev => nextT prev)
                have hτ_mono : StrictMono τ := by
                  refine strictMono_nat_of_lt_succ fun s => ?_
                  have := hnextT_ge (τ s)
                  change τ s < nextT (τ s)
                  omega
                have hτ_ge : ∀ s, T0 ≤ τ s := by
                  intro s
                  cases s with
                  | zero => exact le_rfl
                  | succ s => exact le_trans (le_max_left _ _) (hnextT_ge (τ s))
                have hq_mono : StrictMono (fun s => q (ψ (τ s))) :=
                  strictMono_nat_of_lt_succ fun s => hnextT_lt (τ s)
                exact ⟨τ, hτ_mono, hτ_ge, hq_mono⟩
              obtain ⟨τ, hτ_mono, hτ_ge, hq_mono⟩ := hq_sub
              have hG' : Good (S.erase k) := by
                refine ⟨u, w', fun s => q (ψ (τ s)), fun s => m (idx (ψ (τ s))), huw',
                  hq_mono, hm_mono.comp (hidx_mono.comp (hψ_mono.comp hτ_mono)),
                  fun s => hT0 (τ s) (hτ_ge s),
                  fun v => (hu_tend v).comp hτ_mono.tendsto_atTop,
                  fun v => (hwm v).comp (hidx_mono.comp (hψ_mono.comp hτ_mono)).tendsto_atTop, ?_⟩
                intro s j h1 h2
                dsimp only at h1 h2
                have hjgt : n (idx (ψ (τ s))) < j := lt_trans (hq_gt (ψ (τ s))) h1
                exact Finset.mem_erase.mpr ⟨hq_max (ψ (τ s)) j h1 h2, hS_in _ j hjgt h2⟩
              have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨k, hkS⟩
              exact ih (S.erase k).card (by rw [Finset.card_erase_of_mem hkS]; omega) (S.erase k) rfl hG'
        have hinner_le_all : ∀ a : H, (∀ k ∈ S, a ∈ A k) → inner ℝ (w - w') a ≤ 0 := by
          intro a ha
          have hle_r : ∀ r, 2 * inner ℝ (x (n r) - x (m r)) a ≤ ‖x (n r)‖ ^ 2 - ‖x (m r)‖ ^ 2 :=
            fun r => htel (le_of_lt (hnm r)) a (fun j h1 h2 => ha (i j) (hS_in r j h1 h2))
          have htL : Tendsto (fun r => 2 * inner ℝ (x (n r) - x (m r)) a) atTop
              (𝓝 (2 * inner ℝ (w - w') a)) := by
            have h1 := ((hwn a).sub (hwm a)).const_mul 2
            simpa only [inner_sub_left] using h1
          have htR : Tendsto (fun r => ‖x (n r)‖ ^ 2 - ‖x (m r)‖ ^ 2) atTop (𝓝 0) := by
            have h1 := (hLnorm.comp hn_mono.tendsto_atTop).sub (hLnorm.comp hm_mono.tendsto_atTop)
            simpa [sub_self] using h1
          have h2le : 2 * inner ℝ (w - w') a ≤ 0 :=
            le_of_tendsto_of_tendsto htL htR (Filter.Eventually.of_forall hle_r)
          linarith
        have hinner_eq0 : ∀ a : H, (∀ k ∈ S, a ∈ A k) → inner ℝ (w - w') a = 0 := by
          intro a ha
          have hle1 := hinner_le_all a ha
          have hneg : ∃ l : ℝ, 0 < l ∧ ∀ k ∈ S, (-l) • a ∈ A k := by
            by_cases hSe : S.Nonempty
            · have hex : ∀ k ∈ S, ∃ l : ℝ, 0 < l ∧ (-l) • a ∈ A k := fun k hk => hwip k a (ha k hk)
              choose l hl_pos hl_mem using hex
              let S' := S.attach
              have hS'ne : S'.Nonempty := by
                obtain ⟨k, hk⟩ := hSe; exact ⟨⟨k, hk⟩, Finset.mem_attach _ _⟩
              obtain ⟨⟨k0, hk0⟩, _, hmin⟩ := S'.exists_min_image (fun j => l j.1 j.2) hS'ne
              let lmin := l k0 hk0
              refine ⟨lmin, hl_pos k0 hk0, fun k hk => ?_⟩
              have hl_le : lmin ≤ l k hk := hmin ⟨k, hk⟩ (Finset.mem_attach _ _)
              have hpos_k : 0 < l k hk := hl_pos k hk
              have ht_nn : 0 ≤ lmin / l k hk := div_nonneg (hl_pos k0 hk0).le hpos_k.le
              have ht_le1 : lmin / l k hk ≤ 1 := (div_le_one hpos_k).mpr hl_le
              have ht_sub : 0 ≤ 1 - lmin / l k hk := by linarith
              have hconv := hAconv k (hl_mem k hk) (h0_in k) ht_nn ht_sub (by ring)
              have heq : (lmin / l k hk) • (-l k hk) • a + (1 - lmin / l k hk) • (0 : H) = (-lmin) • a := by
                rw [smul_zero, add_zero, smul_smul]
                congr 1
                field_simp [hpos_k.ne']
              rw [← heq]
              exact hconv
            · rw [Finset.not_nonempty_iff_eq_empty] at hSe
              subst hSe
              exact ⟨1, zero_lt_one, fun _ hk => by simp at hk⟩
          obtain ⟨l, hl_pos, hl_mem⟩ := hneg
          have hle2 := hinner_le_all ((-l) • a) hl_mem
          rw [inner_smul_right] at hle2
          nlinarith
        have h1 := hinner_eq0 w (fun k hk => (hmem_S k hk).1)
        have h2 := hinner_eq0 w' (fun k hk => (hmem_S k hk).2)
        have hsq0 : ‖w - w'‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, inner_sub_right, h1, h2, sub_self]
        exact hww' (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)))
    intro w ⟨φ, hφ_mono, hw⟩
    by_contra hw0
    have hnot_all : ∃ k : Fin K, w ∉ A k := by
      by_contra hall
      push Not at hall
      have hmem : w ∈ ⋂ k, A k := Set.mem_iInter.mpr hall
      rw [hAinter, Set.mem_singleton_iff] at hmem
      exact hw0 hmem
    obtain ⟨k0, hk0⟩ := hnot_all
    have hex_m : ∀ r : ℕ, ∃ m > φ r, i m = k0 := fun r => by
      obtain ⟨m, hm_ge, hm_eq⟩ := hinf k0 (φ r + 1)
      exact ⟨m, by omega, hm_eq⟩
    choose m hm_gt hm_eq using hex_m
    obtain ⟨w', ψ, hψ_mono, hw'⟩ :=
      exists_weak_subseq (fun r => x (m r)) ‖x 0‖ (norm_nonneg _) (fun r => hnorm_bd _)
    have hw'_in : w' ∈ A k0 := by
      refine closed_convex_weak_seq_closed (hAcl k0) (hAconv k0) ⟨0, h0_in k0⟩
        (u := fun r => x (m (ψ r))) ?_ hw'
      intro r
      have hpos : 1 ≤ m (ψ r) := by have := hm_gt (ψ r); omega
      have hmem := (hx (m (ψ r) - 1)).1
      have hsub : m (ψ r) - 1 + 1 = m (ψ r) := by omega
      rw [hsub, hm_eq (ψ r)] at hmem
      exact hmem
    have hww' : w ≠ w' := fun h => hk0 (h ▸ hw'_in)
    have hm_tend_inf : Tendsto (fun r => m (ψ r)) atTop atTop :=
      tendsto_atTop_mono (fun r => le_of_lt (hm_gt (ψ r)))
        ((hφ_mono.comp hψ_mono).tendsto_atTop)
    have hm_sub : ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (fun s => m (ψ (τ s))) := by
      have hstep_tau : ∀ prev : ℕ, ∃ t ≥ prev + 1, m (ψ prev) < m (ψ t) := by
        intro prev
        obtain ⟨M1, hM1⟩ := tendsto_atTop_atTop.mp hm_tend_inf (m (ψ prev) + 1)
        refine ⟨max (prev + 1) M1, le_max_left _ _, ?_⟩
        have := hM1 (max (prev + 1) M1) (le_max_right _ _)
        omega
      choose nextT hnextT_ge hnextT_lt using hstep_tau
      let τ : ℕ → ℕ := Nat.rec 0 (fun _ prev => nextT prev)
      have hτ_mono : StrictMono τ := by
        refine strictMono_nat_of_lt_succ fun s => ?_
        have := hnextT_ge (τ s)
        change τ s < nextT (τ s)
        omega
      have hm_mono : StrictMono (fun s => m (ψ (τ s))) :=
        strictMono_nat_of_lt_succ fun s => hnextT_lt (τ s)
      exact ⟨τ, hτ_mono, hm_mono⟩
    obtain ⟨τ, hτ_mono, hm_mono⟩ := hm_sub
    have hG_univ : Good Finset.univ :=
      ⟨w, w', fun s => φ (ψ (τ s)), fun s => m (ψ (τ s)), hww',
        hφ_mono.comp (hψ_mono.comp hτ_mono), hm_mono,
        fun s => hm_gt (ψ (τ s)),
        fun v => (hw v).comp (hψ_mono.comp hτ_mono).tendsto_atTop,
        fun v => (hw' v).comp hτ_mono.tendsto_atTop,
        fun _ _ _ _ => Finset.mem_univ _⟩
    exact hno_good Finset.univ hG_univ
  refine ⟨hpart1, ?_⟩
  intro hsub v
  have hwip : ∀ k, ∀ a ∈ A k, ∃ l : ℝ, 0 < l ∧ (-l) • a ∈ A k := by
    intro k a ha
    obtain ⟨S, _, hS⟩ := hsub k
    rw [hS] at ha ⊢
    refine ⟨1, zero_lt_one, ?_⟩
    simpa using S.neg_mem ha
  have hW0 : weakLimits x = {0} := hpart1 hwip
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose n hn_ge hn_dist using hfreq
  let φ : ℕ → ℕ := Nat.rec (n 0) (fun _ prev => n (prev + 1))
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have := hn_ge (φ k + 1)
    change φ k < n (φ k + 1)
    omega
  have hφ_dist : ∀ k, ε ≤ |inner ℝ (x (φ k)) v| := by
    intro k
    cases k with
    | zero =>
      change ε ≤ |inner ℝ (x (n 0)) v|
      simpa [Real.dist_eq] using hn_dist 0
    | succ k =>
      change ε ≤ |inner ℝ (x (n (φ k + 1))) v|
      simpa [Real.dist_eq] using hn_dist (φ k + 1)
  obtain ⟨w, ψ, hψ_mono, hw⟩ :=
    exists_weak_subseq (fun k => x (φ k)) ‖x 0‖ (norm_nonneg _) (fun k => hnorm_bd _)
  have hw_mem : w ∈ weakLimits x := ⟨φ ∘ ψ, hφ_mono.comp hψ_mono, hw⟩
  rw [hW0, Set.mem_singleton_iff] at hw_mem
  subst hw_mem
  have hv0 : Tendsto (fun k => inner ℝ (x (φ (ψ k))) v) atTop (𝓝 0) := by
    simpa using hw v
  have habs0 : Tendsto (fun k => |inner ℝ (x (φ (ψ k))) v|) atTop (𝓝 0) := by
    simpa using hv0.abs
  have hge0 : ε ≤ 0 := ge_of_tendsto' habs0 (fun k => hφ_dist (ψ k))
  linarith

end OMA.S_arxiv_2112_05094

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_05094.main := OMA.S_arxiv_2112_05094.main_proof
