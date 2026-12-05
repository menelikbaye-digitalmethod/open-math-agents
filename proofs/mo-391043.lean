import OMAStatements.S_mo_391043

/-!
Proof of density of weak*-support points (`mo-391043`).
-/

namespace OMA.P_mo_391043

open Metric Topology

private lemma ekeland_min
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {A : Set X} (hA_closed : IsClosed A)
    {φ : X → ℝ} (hφ_cont : ContinuousOn φ A)
    {M : ℝ} (hφ_bdd : ∀ x ∈ A, M ≤ φ x)
    {δ : ℝ} (hδ : 0 < δ)
    {x₁ : X} (hx₁ : x₁ ∈ A) :
    ∃ x₀ ∈ A, φ x₀ ≤ φ x₁ ∧ ∀ x ∈ A, φ x₀ ≤ φ x + δ * ‖x - x₀‖ := by
  classical
  let S : X → Set X := fun y => { x ∈ A | φ x + δ * ‖x - y‖ ≤ φ y }
  have hS_sub_A : ∀ y, S y ⊆ A := fun _ _ hx => hx.1
  have hself : ∀ y ∈ A, y ∈ S y := fun y hy => ⟨hy, by simp⟩
  have hS_bdd : ∀ y ∈ A, BddBelow (φ '' S y) := by
    intro y _
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hφ_bdd z hz.1
  have hstep : ∀ y ∈ A, ∃ y' ∈ S y, φ y' < sInf (φ '' S y) + (1 / 2 : ℝ) ^ 0 := by
    intro y hy
    have hne : (φ '' S y).Nonempty := ⟨φ y, y, hself y hy, rfl⟩
    obtain ⟨v, hv, hvlt⟩ := exists_lt_of_csInf_lt hne (by linarith : sInf (φ '' S y) < sInf (φ '' S y) + 1)
    rcases hv with ⟨y', hy', rfl⟩
    exact ⟨y', hy', hvlt⟩
  have hstep_n : ∀ (n : ℕ) (y : X), y ∈ A → ∃ y' ∈ S y, φ y' < sInf (φ '' S y) + (1 / 2 : ℝ) ^ n := by
    intro n y hy
    have hne : (φ '' S y).Nonempty := ⟨φ y, y, hself y hy, rfl⟩
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    obtain ⟨v, ⟨y', hy', rfl⟩, hvlt⟩ :=
      exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hpos)
    exact ⟨y', hy', hvlt⟩
  choose nxt hnxt_mem hnxt_lt using hstep_n
  let seq : ℕ → X := Nat.rec x₁ (fun n y => if hy : y ∈ A then nxt n y hy else x₁)
  have hseq_A : ∀ n, seq n ∈ A := by
    intro n
    induction n with
    | zero => exact hx₁
    | succ n ih =>
      change (if hy : seq n ∈ A then nxt n (seq n) hy else x₁) ∈ A
      rw [dif_pos ih]
      exact (hnxt_mem n (seq n) ih).1
  have hseq_S_succ : ∀ n, seq (n + 1) ∈ S (seq n) := by
    intro n
    change (if hy : seq n ∈ A then nxt n (seq n) hy else x₁) ∈ S (seq n)
    rw [dif_pos (hseq_A n)]
    exact hnxt_mem n (seq n) (hseq_A n)
  have hseq_lt_succ : ∀ n, φ (seq (n + 1)) < sInf (φ '' S (seq n)) + (1 / 2 : ℝ) ^ n := by
    intro n
    change φ (if hy : seq n ∈ A then nxt n (seq n) hy else x₁) < _
    rw [dif_pos (hseq_A n)]
    exact hnxt_lt n (seq n) (hseq_A n)
  have hS_mono : ∀ {y z : X}, z ∈ S y → S z ⊆ S y := by
    intro y z hz w hw
    refine ⟨hw.1, ?_⟩
    have htri : ‖w - y‖ ≤ ‖w - z‖ + ‖z - y‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (w - z) (z - y)
    nlinarith [hz.2, hw.2]
  have hseq_S_le : ∀ {n k : ℕ}, n ≤ k → seq k ∈ S (seq n) := by
    intro n k hnk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
    induction d with
    | zero => exact hself _ (hseq_A n)
    | succ d ih =>
      rw [← add_assoc]
      exact hS_mono (ih (Nat.le_add_right n d)) (hseq_S_succ (n + d))
  have hm_mono : ∀ n, sInf (φ '' S (seq n)) ≤ sInf (φ '' S (seq (n + 1))) := by
    intro n
    refine csInf_le_csInf (hS_bdd _ (hseq_A n))
      ⟨φ (seq (n + 1)), seq (n + 1), hself _ (hseq_A (n + 1)), rfl⟩ ?_
    exact Set.image_mono (hS_mono (hseq_S_succ n))
  have hdist_le : ∀ n k, n + 1 ≤ k → ‖seq k - seq (n + 1)‖ ≤ (1 / 2 : ℝ) ^ n / δ := by
    intro n k hk
    have hmem : seq k ∈ S (seq (n + 1)) := hseq_S_le hk
    have hm_le : sInf (φ '' S (seq n)) ≤ φ (seq k) := by
      refine csInf_le (hS_bdd _ (hseq_A n)) ?_
      exact ⟨seq k, hseq_S_le (by omega), rfl⟩
    have h1 : δ * ‖seq k - seq (n + 1)‖ ≤ φ (seq (n + 1)) - φ (seq k) := by linarith [hmem.2]
    have h2 : φ (seq (n + 1)) - φ (seq k) ≤ (1 / 2 : ℝ) ^ n := by
      linarith [hseq_lt_succ n, hm_le]
    rw [le_div_iff₀ hδ]
    linarith
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro r hr
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < r * δ / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N + 1, fun m hm n hn => ?_⟩
    have hm1 : ‖seq m - seq (N + 1)‖ ≤ (1 / 2 : ℝ) ^ N / δ := hdist_le N m hm
    have hn1 : ‖seq n - seq (N + 1)‖ ≤ (1 / 2 : ℝ) ^ N / δ := hdist_le N n hn
    have hlt : (1 / 2 : ℝ) ^ N / δ < r / 2 := by
      rw [div_lt_iff₀ hδ]
      linarith
    rw [dist_eq_norm]
    calc
      ‖seq m - seq n‖ = ‖(seq m - seq (N + 1)) - (seq n - seq (N + 1))‖ := by abel_nf
      _ ≤ ‖seq m - seq (N + 1)‖ + ‖seq n - seq (N + 1)‖ := norm_sub_le _ _
      _ ≤ (1 / 2 : ℝ) ^ N / δ + (1 / 2 : ℝ) ^ N / δ := add_le_add hm1 hn1
      _ < r / 2 + r / 2 := add_lt_add hlt hlt
      _ = r := by ring
  obtain ⟨x₀, hx₀_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx₀_A : x₀ ∈ A := hA_closed.mem_of_tendsto hx₀_lim (Filter.Eventually.of_forall hseq_A)
  have hφ_lim : Filter.Tendsto (fun k => φ (seq k)) Filter.atTop (𝓝 (φ x₀)) :=
    (hφ_cont x₀ hx₀_A).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx₀_lim
      (Filter.Eventually.of_forall hseq_A))
  have hx₀_in_S : ∀ n, x₀ ∈ S (seq n) := by
    intro n
    refine ⟨hx₀_A, ?_⟩
    have hlim_lhs : Filter.Tendsto (fun k => φ (seq k) + δ * ‖seq k - seq n‖) Filter.atTop
        (𝓝 (φ x₀ + δ * ‖x₀ - seq n‖)) :=
      hφ_lim.add ((tendsto_const_nhds.mul ((hx₀_lim.sub tendsto_const_nhds).norm)))
    refine le_of_tendsto hlim_lhs ?_
    filter_upwards [Filter.eventually_ge_atTop n] with k hk
    exact (hseq_S_le hk).2
  refine ⟨x₀, hx₀_A, ?_, ?_⟩
  · have h0 := (hx₀_in_S 0).2
    have hseq0 : seq 0 = x₁ := rfl
    rw [hseq0] at h0
    linarith [show (0 : ℝ) ≤ δ * ‖x₀ - x₁‖ by positivity]
  · intro x hx
    by_contra hlt
    push Not at hlt
    have hx_in_S : ∀ n, x ∈ S (seq n) := by
      intro n
      refine ⟨hx, ?_⟩
      have htri : ‖x - seq n‖ ≤ ‖x - x₀‖ + ‖x₀ - seq n‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - x₀) (x₀ - seq n)
      nlinarith [(hx₀_in_S n).2]
    have hinf_le : ∀ n, sInf (φ '' S (seq n)) ≤ φ x := fun n =>
      csInf_le (hS_bdd _ (hseq_A n)) ⟨x, hx_in_S n, rfl⟩
    have hφ_le_all : ∀ n, φ x₀ ≤ φ x + (1 / 2 : ℝ) ^ n := by
      intro n
      have h0 : φ x₀ ≤ φ (seq (n + 1)) := by
        linarith [(hx₀_in_S (n + 1)).2, show (0 : ℝ) ≤ δ * ‖x₀ - seq (n + 1)‖ by positivity]
      linarith [hseq_lt_succ n, hinf_le n]
    have hpow_lim : Filter.Tendsto (fun n : ℕ => φ x + (1 / 2 : ℝ) ^ n) Filter.atTop (𝓝 (φ x)) := by
      simpa using tendsto_const_nhds.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    have hle : φ x₀ ≤ φ x := ge_of_tendsto hpow_lim (Filter.Eventually.of_forall hφ_le_all)
    linarith [show (0 : ℝ) ≤ δ * ‖x - x₀‖ by positivity]

private lemma support_point_near_zero_int
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {D : Set (StrongDual ℝ X)}
    (hD_closed : IsClosed (WeakDual.toStrongDual ⁻¹' D : Set (WeakDual ℝ X)))
    (hD_conv : Convex ℝ D)
    {r : ℝ} (hr_pos : 0 < r) (hr_sub : closedBall (0 : StrongDual ℝ X) r ⊆ D)
    {f₀ : StrongDual ℝ X} (hf₀ : f₀ ∈ frontier D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ D, dist f f₀ < ε ∧
      ∃ x₀ : X, x₀ ≠ 0 ∧ ∀ g ∈ D, g x₀ ≤ f x₀ := by
  have hD_norm_closed : IsClosed D :=
    hD_closed.preimage NormedSpace.Dual.toWeakDual_continuous
  have hf₀_mem : f₀ ∈ D := by
    have : f₀ ∈ closure D := hf₀.1
    rwa [hD_norm_closed.closure_eq] at this
  have hf₀_not_int : f₀ ∉ interior D := hf₀.2
  have hf₀_ne : f₀ ≠ 0 := by
    intro hzero
    subst hzero
    exact hf₀_not_int
      (interior_maximal (ball_subset_closedBall.trans hr_sub) isOpen_ball (mem_ball_self hr_pos))
  let R : ℝ := ‖f₀‖ + 1
  have hR_pos : 0 < R := by positivity
  let r' : ℝ := min r (1 / 2)
  have hr'_pos : 0 < r' := lt_min hr_pos (by norm_num)
  have hr'_le_r : r' ≤ r := min_le_left _ _
  have hr'_le_R : r' ≤ R := (min_le_right _ _).trans (by linarith [norm_nonneg f₀])
  let K : Set (StrongDual ℝ X) := D ∩ closedBall 0 R
  have hK_sub_D : K ⊆ D := Set.inter_subset_left
  have hr'_sub_K : closedBall (0 : StrongDual ℝ X) r' ⊆ K := by
    intro g hg
    exact ⟨hr_sub (closedBall_subset_closedBall hr'_le_r hg),
      closedBall_subset_closedBall hr'_le_R hg⟩
  have hK_conv : Convex ℝ K := hD_conv.inter (convex_closedBall 0 R)
  have hK_weak_cpt : IsCompact (WeakDual.toStrongDual ⁻¹' K : Set (WeakDual ℝ X)) := by
    rw [Set.preimage_inter]
    exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) R).inter_left hD_closed
  have hK_weak_conv : Convex ℝ (WeakDual.toStrongDual ⁻¹' K : Set (WeakDual ℝ X)) := by
    exact hK_conv.linear_preimage WeakDual.toStrongDual.toLinearMap
  have hK_ne : K.Nonempty := ⟨0, hr'_sub_K (mem_closedBall_self hr'_pos.le)⟩
  let p : X → ℝ := fun x => sSup ((fun g : StrongDual ℝ X => g x) '' K)
  have hp_bdd_above : ∀ x : X, BddAbove ((fun g : StrongDual ℝ X => g x) '' K) := by
    intro x
    refine ⟨R * ‖x‖, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    calc
      g x ≤ ‖g x‖ := Real.le_norm_self _
      _ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
      _ ≤ R * ‖x‖ := by
        gcongr
        simpa [dist_zero_right] using hg.2
  have hp_upper : ∀ x : X, p x ≤ R * ‖x‖ := by
    intro x
    refine csSup_le (hK_ne.image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    calc
      g x ≤ ‖g x‖ := Real.le_norm_self _
      _ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
      _ ≤ R * ‖x‖ := by
        gcongr
        simpa [dist_zero_right] using hg.2
  have hp_lower : ∀ x : X, r' * ‖x‖ ≤ p x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have h0 : (0 : ℝ) ∈ (fun g : StrongDual ℝ X => g 0) '' K := by
        refine ⟨0, hr'_sub_K (mem_closedBall_self hr'_pos.le), by simp⟩
      have hle : (0 : ℝ) ≤ p 0 := le_csSup (hp_bdd_above 0) h0
      simpa using hle
    · obtain ⟨u, hu_norm, hu_eval⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
      let g : StrongDual ℝ X := r' • u
      have hg_mem : g ∈ K := by
        refine hr'_sub_K ?_
        simp [g, dist_zero_right, norm_smul, hu_norm, abs_of_pos hr'_pos]
      have hle : g x ≤ p x := le_csSup (hp_bdd_above x) ⟨g, hg_mem, rfl⟩
      simpa [g, hu_eval] using hle
  have hp_nonneg : ∀ x : X, 0 ≤ p x := fun x =>
    le_trans (by positivity) (hp_lower x)
  have hp_zero : p 0 = 0 := by
    have h1 := hp_upper 0
    have h2 := hp_lower 0
    simp at h1 h2
    linarith
  have hp_smul : ∀ (c : ℝ), 0 ≤ c → ∀ x : X, p (c • x) = c * p x := by
    intro c hc x
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp [hp_zero]
    · apply le_antisymm
      · refine csSup_le (hK_ne.image _) ?_
        rintro _ ⟨g, hg, rfl⟩
        dsimp only
        rw [map_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (le_csSup (hp_bdd_above x) ⟨g, hg, rfl⟩) hc
      · rw [← le_div_iff₀' hc_pos]
        refine csSup_le (hK_ne.image _) ?_
        rintro _ ⟨g, hg, rfl⟩
        dsimp only
        rw [le_div_iff₀' hc_pos, ← smul_eq_mul, ← map_smul]
        exact le_csSup (hp_bdd_above (c • x)) ⟨g, hg, rfl⟩
  have hp_add : ∀ x y : X, p (x + y) ≤ p x + p y := by
    intro x y
    refine csSup_le (hK_ne.image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    dsimp only
    rw [map_add]
    exact add_le_add (le_csSup (hp_bdd_above x) ⟨g, hg, rfl⟩)
      (le_csSup (hp_bdd_above y) ⟨g, hg, rfl⟩)
  have hp_cont : Continuous p := by
    refine Metric.continuous_iff.mpr fun x δ hδ => ⟨δ / R, div_pos hδ hR_pos, fun y hy => ?_⟩
    have h1 : p y ≤ p x + p (y - x) := by
      simpa [add_sub_cancel] using hp_add x (y - x)
    have h2 : p x ≤ p y + p (x - y) := by
      simpa [add_sub_cancel] using hp_add y (x - y)
    have hyx : p (y - x) ≤ R * ‖y - x‖ := hp_upper (y - x)
    have hxy : p (x - y) ≤ R * ‖x - y‖ := hp_upper (x - y)
    have hnorm : ‖y - x‖ < δ / R := by simpa [dist_eq_norm] using hy
    have hRnorm : R * ‖y - x‖ < δ := by rwa [← lt_div_iff₀' hR_pos]
    have hRnorm' : R * ‖x - y‖ < δ := by
      rw [norm_sub_rev]
      exact hRnorm
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hbipolar : ∀ g : StrongDual ℝ X, (∀ x : X, g x ≤ p x) → g ∈ K := by
    intro g hg_le
    by_contra hg_not
    have hg_weak_not : g.toWeakDual ∉ (WeakDual.toStrongDual ⁻¹' K : Set (WeakDual ℝ X)) :=
      fun h => hg_not h
    have hweak_closed : IsClosed (WeakDual.toStrongDual ⁻¹' K : Set (WeakDual ℝ X)) :=
      hK_weak_cpt.isClosed
    let : LocallyConvexSpace ℝ (WeakDual ℝ X) :=
      (WeakDual.withSeminorms ℝ X).toLocallyConvexSpace
    obtain ⟨L, u, hL_lt, hu_lt⟩ :=
      geometric_hahn_banach_closed_point hK_weak_conv hweak_closed hg_weak_not
    obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ X) L
    have hx_lt : ∀ a ∈ K, a x < u := by
      intro a ha
      have ha_weak : a.toWeakDual ∈ (WeakDual.toStrongDual ⁻¹' K : Set (WeakDual ℝ X)) := ha
      have := hL_lt a.toWeakDual ha_weak
      rw [← hx] at this
      exact this
    have hu_lt_g : u < g x := by
      have := hu_lt
      rw [← hx] at this
      exact this
    have hp_le_u : p x ≤ u := by
      refine csSup_le (hK_ne.image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      exact (hx_lt a ha).le
    linarith [hg_le x]
  have hgap_zero : ∀ η : ℝ, 0 < η → ∃ u : X, ‖u‖ = 1 ∧ p u - f₀ u < η := by
    intro η hη
    by_contra hno
    push Not at hno
    have hball_sub : closedBall f₀ η ⊆ D := by
      intro h hh
      have hdist : ‖h - f₀‖ ≤ η := by simpa [dist_eq_norm] using hh
      have h_le_p : ∀ x : X, h x ≤ p x := by
        intro x
        by_cases hx0 : x = 0
        · simp [hx0, hp_zero]
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          let u : X := ‖x‖⁻¹ • x
          have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
          have hu_gap := hno u hu_norm
          have hx_gap : η * ‖x‖ ≤ p x - f₀ x := by
            have := mul_le_mul_of_nonneg_right hu_gap hx_pos.le
            have hpu : p (‖x‖ • u) = ‖x‖ * p u := hp_smul ‖x‖ hx_pos.le u
            have hxu : ‖x‖ • u = x := by simp [u, smul_smul, mul_inv_cancel₀ hx_pos.ne']
            rw [hxu] at hpu
            have hfu : f₀ x = ‖x‖ * f₀ u := by
              conv_lhs => rw [← hxu]
              simp [smul_eq_mul]
            linarith
          have hhx : h x - f₀ x ≤ ‖h - f₀‖ * ‖x‖ := by
            calc
              h x - f₀ x = (h - f₀) x := rfl
              _ ≤ ‖(h - f₀) x‖ := Real.le_norm_self _
              _ ≤ ‖h - f₀‖ * ‖x‖ := (h - f₀).le_opNorm x
          have hdist_mul : ‖h - f₀‖ * ‖x‖ ≤ η * ‖x‖ :=
            mul_le_mul_of_nonneg_right hdist (norm_nonneg x)
          linarith
      exact hK_sub_D (hbipolar h h_le_p)
    exact hf₀_not_int (interior_maximal (ball_subset_closedBall.trans hball_sub)
      isOpen_ball (mem_ball_self hη))
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_eps : ε' ≤ ε := min_le_left _ _
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
  let C : ℝ := ‖f₀‖ + 1 + 2 * ‖f₀‖ / r'
  have hC_pos : 0 < C := by positivity
  let δ₁ : ℝ := ε' / (4 * C)
  have hδ₁_pos : 0 < δ₁ := by positivity
  let η : ℝ := min (r' / 4) (ε' * r' / (8 * (‖f₀‖ + 1)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le_r4 : η ≤ r' / 4 := min_le_left _ _
  obtain ⟨u, hu_norm, hu_gap⟩ := hgap_zero η hη_pos
  have hpu_ge : r' ≤ p u := by simpa [hu_norm] using hp_lower u
  have hf₀u_pos : r' / 2 < f₀ u := by linarith
  let x₁ : X := (f₀ u)⁻¹ • u
  let A : Set X := { x : X | f₀ x = 1 }
  have hA_closed : IsClosed A := isClosed_eq f₀.continuous continuous_const
  have hx₁_A : x₁ ∈ A := by
    simp [A, x₁, map_smul, smul_eq_mul, inv_mul_cancel₀ (by linarith : f₀ u ≠ 0)]
  have hpx₁_lt : p x₁ < 1 + 2 * η / r' := by
    have hp_eq : p x₁ = (f₀ u)⁻¹ * p u := hp_smul (f₀ u)⁻¹ (inv_nonneg.mpr (by linarith)) u
    rw [hp_eq]
    have hdiff : (f₀ u)⁻¹ * p u - 1 = (p u - f₀ u) / f₀ u := by
      field_simp [(by linarith : f₀ u ≠ 0)]
    have hdiv : (p u - f₀ u) / f₀ u < η / (r' / 2) := by
      calc
        (p u - f₀ u) / f₀ u < η / f₀ u := div_lt_div_of_pos_right hu_gap (by linarith)
        _ ≤ η / (r' / 2) := div_le_div_of_nonneg_left hη_pos.le (by positivity) hf₀u_pos.le
    linarith [show η / (r' / 2) = 2 * η / r' by ring]
  have hA_bdd : ∀ x ∈ A, (1 : ℝ) ≤ p x := by
    intro x hx
    have hfx : f₀ x = 1 := hx
    have hf₀_K : f₀ ∈ K := ⟨hf₀_mem, mem_closedBall_zero_iff.mpr (by linarith [norm_nonneg f₀])⟩
    have hle : f₀ x ≤ p x := le_csSup (hp_bdd_above x) ⟨f₀, hf₀_K, rfl⟩
    linarith
  obtain ⟨x₀, hx₀_A, hpx₀_le, hekeland⟩ :=
    ekeland_min hA_closed hp_cont.continuousOn hA_bdd hδ₁_pos hx₁_A
  have hf₀x₀ : f₀ x₀ = 1 := hx₀_A
  have hx₀_ne : x₀ ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hf₀x₀
    norm_num at hf₀x₀
  have hpx₀_ge1 : 1 ≤ p x₀ := hA_bdd x₀ hx₀_A
  have hpx₀_lt : p x₀ < 1 + 2 * η / r' := lt_of_le_of_lt hpx₀_le hpx₁_lt
  have hpx₀_lt2 : p x₀ < 2 := by
    have : 2 * η / r' ≤ 1 / 2 := by
      rw [div_le_iff₀ hr'_pos]
      linarith
    linarith
  have hx₀_norm_le : ‖x₀‖ ≤ 2 / r' := by
    rw [le_div_iff₀ hr'_pos, mul_comm]
    exact (hp_lower x₀).trans hpx₀_lt2.le
  let q : X → ℝ := fun x => δ₁ * ‖x - f₀ x • x₀‖
  have hq_nonneg : ∀ x : X, 0 ≤ q x := fun x => by positivity
  have hq_zero : q 0 = 0 := by simp [q]
  have hq_x₀ : q x₀ = 0 := by simp [q, hf₀x₀]
  have hq_smul : ∀ (c : ℝ), 0 ≤ c → ∀ x : X, q (c • x) = c * q x := by
    intro c hc x
    dsimp [q]
    have heq : c • x - f₀ (c • x) • x₀ = c • (x - f₀ x • x₀) := by
      rw [map_smul, smul_eq_mul, smul_sub, smul_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg hc]
    ring
  have hq_add : ∀ x y : X, q (x + y) ≤ q x + q y := by
    intro x y
    dsimp [q]
    have heq : (x + y) - f₀ (x + y) • x₀ = (x - f₀ x • x₀) + (y - f₀ y • x₀) := by
      rw [map_add, add_smul]
      abel
    rw [heq]
    calc
      δ₁ * ‖(x - f₀ x • x₀) + (y - f₀ y • x₀)‖
          ≤ δ₁ * (‖x - f₀ x • x₀‖ + ‖y - f₀ y • x₀‖) := by gcongr; exact norm_add_le _ _
      _ = δ₁ * ‖x - f₀ x • x₀‖ + δ₁ * ‖y - f₀ y • x₀‖ := by ring
  have hq_bound : ∀ x : X, q x ≤ δ₁ * (1 + ‖f₀‖ * ‖x₀‖) * ‖x‖ := by
    intro x
    dsimp [q]
    have hsub : ‖x - f₀ x • x₀‖ ≤ ‖x‖ + ‖f₀‖ * ‖x‖ * ‖x₀‖ := by
      calc
        ‖x - f₀ x • x₀‖ ≤ ‖x‖ + ‖f₀ x • x₀‖ := norm_sub_le _ _
        _ = ‖x‖ + |f₀ x| * ‖x₀‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖x‖ + (‖f₀‖ * ‖x‖) * ‖x₀‖ := by gcongr; exact f₀.le_opNorm x
        _ = ‖x‖ + ‖f₀‖ * ‖x‖ * ‖x₀‖ := by ring
    have hmul : δ₁ * ‖x - f₀ x • x₀‖ ≤ δ₁ * (‖x‖ + ‖f₀‖ * ‖x‖ * ‖x₀‖) :=
      mul_le_mul_of_nonneg_left hsub hδ₁_pos.le
    linarith
  have hdom_all : ∀ x : X, p x₀ * f₀ x ≤ p x + q x := by
    intro x
    rcases le_or_gt (f₀ x) 0 with hx_le | hx_pos
    · have h1 : p x₀ * f₀ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp_nonneg x₀) hx_le
      linarith [hp_nonneg x, hq_nonneg x]
    · let y : X := (f₀ x)⁻¹ • x
      have hy_A : y ∈ A := by
        simp [A, y, map_smul, smul_eq_mul, inv_mul_cancel₀ hx_pos.ne']
      have hek := hekeland y hy_A
      have hmul := mul_le_mul_of_nonneg_left hek hx_pos.le
      have hpy : f₀ x * p y = p x := by
        rw [← hp_smul (f₀ x) hx_pos.le y, show f₀ x • y = x by simp [y, smul_smul, mul_inv_cancel₀ hx_pos.ne']]
      have hny : f₀ x * ‖y - x₀‖ = ‖x - f₀ x • x₀‖ := by
        calc
          f₀ x * ‖y - x₀‖ = ‖f₀ x • (y - x₀)‖ := by rw [norm_smul, Real.norm_of_nonneg hx_pos.le]
          _ = ‖x - f₀ x • x₀‖ := by simp [y, smul_sub, smul_smul, mul_inv_cancel₀ hx_pos.ne']
      dsimp [q]
      have hmul_q : f₀ x * (δ₁ * ‖y - x₀‖) = δ₁ * (f₀ x * ‖y - x₀‖) := by ring
      rw [hny] at hmul_q
      linarith
  let Δ : Submodule ℝ (X × X) :=
    { carrier := { z : X × X | z.1 = z.2 }
      zero_mem' := rfl
      add_mem' := fun hx hy => by simp_all
      smul_mem' := fun c _ hx => by simp_all }
  let LΔ : (X × X) →ₗ.[ℝ] ℝ :=
    { domain := Δ
      toFun :=
        { toFun := fun z => p x₀ * f₀ z.1.1
          map_add' := fun a b => by simp [mul_add]
          map_smul' := fun c a => by simp [smul_eq_mul]; ring } }
  let N : X × X → ℝ := fun z => p z.1 + q z.2
  have hN_hom : ∀ c : ℝ, 0 < c → ∀ z : X × X, N (c • z) = c * N z := by
    intro c hc z
    dsimp [N]
    rw [hp_smul c hc.le z.1, hq_smul c hc.le z.2]
    ring
  have hN_add : ∀ z₁ z₂ : X × X, N (z₁ + z₂) ≤ N z₁ + N z₂ := by
    intro z₁ z₂
    dsimp [N]
    linarith [hp_add z₁.1 z₂.1, hq_add z₁.2 z₂.2]
  have hLΔ_le : ∀ z : LΔ.domain, LΔ z ≤ N z := by
    intro z
    have hEq : (z : X × X).1 = (z : X × X).2 := z.2
    change p x₀ * f₀ (z : X × X).1 ≤ p (z : X × X).1 + q (z : X × X).2
    rw [← hEq]
    exact hdom_all (z : X × X).1
  obtain ⟨F, hF_ext, hF_le⟩ := exists_extension_of_le_sublinear LΔ N hN_hom hN_add hLΔ_le
  let f₁_lin : X →ₗ[ℝ] ℝ := F.comp (LinearMap.inl ℝ X X)
  let f₂_lin : X →ₗ[ℝ] ℝ := F.comp (LinearMap.inr ℝ X X)
  have hf₁_le_p : ∀ x : X, f₁_lin x ≤ p x := by
    intro x
    simpa [f₁_lin, N, hq_zero] using hF_le (x, 0)
  have hf₂_le_q : ∀ x : X, f₂_lin x ≤ q x := by
    intro x
    simpa [f₂_lin, N, hp_zero] using hF_le (0, x)
  let f₁ : StrongDual ℝ X := f₁_lin.mkContinuous R fun x => by
    have h1 : f₁_lin x ≤ R * ‖x‖ := (hf₁_le_p x).trans (hp_upper x)
    have h2 : -f₁_lin x ≤ R * ‖x‖ := by
      have := (hf₁_le_p (-x)).trans (hp_upper (-x))
      simpa [map_neg, norm_neg] using this
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, h1⟩
  let M₂ : ℝ := δ₁ * (1 + ‖f₀‖ * ‖x₀‖)
  have hM₂_nonneg : 0 ≤ M₂ := by positivity
  let f₂ : StrongDual ℝ X := f₂_lin.mkContinuous M₂ fun x => by
    have h1 : f₂_lin x ≤ M₂ * ‖x‖ := (hf₂_le_q x).trans (hq_bound x)
    have h2 : -f₂_lin x ≤ M₂ * ‖x‖ := by
      have := (hf₂_le_q (-x)).trans (hq_bound (-x))
      simpa [map_neg, norm_neg] using this
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, h1⟩
  have hf_sum : ∀ x : X, f₁ x + f₂ x = p x₀ * f₀ x := by
    intro x
    have hmem : (x, x) ∈ Δ := rfl
    have hext : F (x, x) = p x₀ * f₀ x := hF_ext ⟨(x, x), hmem⟩
    have hsplit : (x, x) = (x, (0 : X)) + ((0 : X), x) := by ext <;> simp
    change f₁_lin x + f₂_lin x = p x₀ * f₀ x
    dsimp [f₁_lin, f₂_lin]
    rw [← map_add, ← hsplit, hext]
  have hf₁_mem_K : f₁ ∈ K := hbipolar f₁ hf₁_le_p
  have hf₂_x₀ : f₂ x₀ = 0 := by
    have h1 : f₂ x₀ ≤ 0 := by
      change f₂_lin x₀ ≤ 0
      simpa [hq_x₀] using hf₂_le_q x₀
    have h2 : -f₂ x₀ ≤ 0 := by
      have hqm : q (-x₀) = 0 := by
        dsimp [q]
        simp [map_neg, hf₀x₀]
      have hle := hf₂_le_q (-x₀)
      rw [hqm, map_neg] at hle
      exact hle
    linarith
  have hf₁_x₀ : f₁ x₀ = p x₀ := by
    have := hf_sum x₀
    rw [hf₀x₀, mul_one, hf₂_x₀, add_zero] at this
    exact this
  have hf₁_supp_K : ∀ g ∈ K, g x₀ ≤ f₁ x₀ := by
    intro g hg
    rw [hf₁_x₀]
    exact le_csSup (hp_bdd_above x₀) ⟨g, hg, rfl⟩
  have hf₂_norm : ‖f₂‖ ≤ M₂ := LinearMap.mkContinuous_norm_le _ hM₂_nonneg _
  have hM₂_lt : M₂ ≤ ε' / 4 := by
    have hC1 : 1 + ‖f₀‖ * ‖x₀‖ ≤ C := by
      have : ‖f₀‖ * ‖x₀‖ ≤ ‖f₀‖ * (2 / r') := by gcongr
      dsimp [C]
      linarith [show ‖f₀‖ * (2 / r') = 2 * ‖f₀‖ / r' by ring, norm_nonneg f₀]
    calc
      M₂ = δ₁ * (1 + ‖f₀‖ * ‖x₀‖) := rfl
      _ ≤ δ₁ * C := by gcongr
      _ = ε' / 4 := by
        dsimp [δ₁]
        field_simp [hC_pos.ne']
  have hf₁_dist : dist f₁ f₀ < ε' := by
    have hdiff_eq : f₁ - f₀ = (p x₀ - 1) • f₀ - f₂ := by
      ext x
      have := hf_sum x
      simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hpx_bound : |p x₀ - 1| * ‖f₀‖ < ε' / 2 := by
      have hnonneg : 0 ≤ p x₀ - 1 := by linarith
      rw [abs_of_nonneg hnonneg]
      have h1 : p x₀ - 1 < 2 * η / r' := by linarith
      have h2 : 2 * η / r' * ‖f₀‖ ≤ ε' / 4 := by
        have hη_le : η ≤ ε' * r' / (8 * (‖f₀‖ + 1)) := min_le_right _ _
        calc
          2 * η / r' * ‖f₀‖ ≤ 2 * (ε' * r' / (8 * (‖f₀‖ + 1))) / r' * ‖f₀‖ := by gcongr
          _ = (ε' / 4) * (‖f₀‖ / (‖f₀‖ + 1)) := by
            field_simp [hr'_pos.ne', (by positivity : ‖f₀‖ + 1 ≠ 0)]
            ring
          _ ≤ (ε' / 4) * 1 := by
            gcongr
            rw [div_le_one (by positivity)]
            linarith
          _ = ε' / 4 := by ring
      calc
        (p x₀ - 1) * ‖f₀‖ ≤ (2 * η / r') * ‖f₀‖ := by gcongr
        _ ≤ ε' / 4 := h2
        _ < ε' / 2 := by linarith
    rw [dist_eq_norm, hdiff_eq]
    calc
      ‖(p x₀ - 1) • f₀ - f₂‖ ≤ ‖(p x₀ - 1) • f₀‖ + ‖f₂‖ := norm_sub_le _ _
      _ = |p x₀ - 1| * ‖f₀‖ + ‖f₂‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ < ε' / 2 + ε' / 4 := add_lt_add_of_lt_of_le hpx_bound (hf₂_norm.trans hM₂_lt)
      _ < ε' := by linarith
  have hf₁_norm_lt_R : ‖f₁‖ < R := by
    have htri : ‖f₁‖ ≤ ‖f₀‖ + ‖f₁ - f₀‖ := by
      simpa [add_sub_cancel] using norm_add_le f₀ (f₁ - f₀)
    have hhalf : ‖f₁ - f₀‖ < 1 / 2 := by
      rw [← dist_eq_norm]
      exact hf₁_dist.trans_le hε'_le_half
    dsimp [R]
    linarith
  have hf₁_supp_D : ∀ g ∈ D, g x₀ ≤ f₁ x₀ := by
    intro g hg
    let t : ℝ := min 1 ((R - ‖f₁‖) / (‖g - f₁‖ + 1))
    have ht_pos : 0 < t := lt_min one_pos (div_pos (by linarith) (by positivity))
    have ht_le_1 : t ≤ 1 := min_le_left _ _
    have ht_le_rad : t ≤ (R - ‖f₁‖) / (‖g - f₁‖ + 1) := min_le_right _ _
    let g_t : StrongDual ℝ X := (1 - t) • f₁ + t • g
    have hg_t_D : g_t ∈ D := hD_conv (hK_sub_D hf₁_mem_K) hg (by linarith) ht_pos.le (by ring)
    have hg_t_ball : g_t ∈ closedBall 0 R := by
      rw [mem_closedBall_zero_iff]
      have hgt_eq : g_t = f₁ + t • (g - f₁) := by
        ext x
        simp [g_t]
        ring
      rw [hgt_eq]
      calc
        ‖f₁ + t • (g - f₁)‖ ≤ ‖f₁‖ + ‖t • (g - f₁)‖ := norm_add_le _ _
        _ = ‖f₁‖ + t * ‖g - f₁‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ ≤ ‖f₁‖ + t * (‖g - f₁‖ + 1) := by gcongr; linarith
        _ ≤ ‖f₁‖ + (R - ‖f₁‖) := by
          gcongr
          rwa [← le_div_iff₀ (by positivity)]
        _ = R := by ring
    have hg_t_K : g_t ∈ K := ⟨hg_t_D, hg_t_ball⟩
    have hgt_le : g_t x₀ ≤ f₁ x₀ := hf₁_supp_K g_t hg_t_K
    have hgt_eval : g_t x₀ = (1 - t) * f₁ x₀ + t * g x₀ := by
      simp [g_t, smul_eq_mul]
    rw [hgt_eval] at hgt_le
    have hmul_le : t * g x₀ ≤ t * f₁ x₀ := by linarith [hgt_le]
    exact le_of_mul_le_mul_left hmul_le ht_pos
  exact ⟨f₁, hK_sub_D hf₁_mem_K, hf₁_dist.trans_le hε'_le_eps, x₀, hx₀_ne, hf₁_supp_D⟩

private lemma density_frontier
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (D : Set (StrongDual ℝ X))
    (hD_closed : IsClosed (WeakDual.toStrongDual ⁻¹' D : Set (WeakDual ℝ X)))
    (hD_conv : Convex ℝ D)
    (hD_int : (interior D).Nonempty)
    {f₀ : StrongDual ℝ X} (hf₀ : f₀ ∈ frontier D) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ D, dist f f₀ < ε ∧
      ∃ x₀ : X, x₀ ≠ 0 ∧ ∀ g ∈ D, g x₀ ≤ f x₀ := by
  obtain ⟨g₀, hg₀_int⟩ := hD_int
  let D' : Set (StrongDual ℝ X) := (fun g => g - g₀) '' D
  have hD'_closed : IsClosed (WeakDual.toStrongDual ⁻¹' D' : Set (WeakDual ℝ X)) := by
    have hcont : Continuous (fun g : WeakDual ℝ X => g + g₀.toWeakDual) :=
      continuous_id.add continuous_const
    have hpre : (WeakDual.toStrongDual ⁻¹' D' : Set (WeakDual ℝ X)) =
        (fun g : WeakDual ℝ X => g + g₀.toWeakDual) ⁻¹' (WeakDual.toStrongDual ⁻¹' D) := by
      ext g
      simp only [Set.mem_preimage, D', Set.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        convert ha using 1
        ext x
        change (a - g₀) x + g₀ x = a x
        simp
      · intro ha
        refine ⟨g.toStrongDual + g₀, ha, ?_⟩
        ext x
        change (g.toStrongDual + g₀ - g₀) x = g x
        simp
    rw [hpre]
    exact hD_closed.preimage hcont
  have hD'_conv : Convex ℝ D' := by
    have hlin : (fun g : StrongDual ℝ X => g - g₀) = (fun g => (-g₀) + g) := by
      ext g x; simp; ring
    dsimp [D']
    rw [hlin]
    exact hD_conv.translate (-g₀)
  have h0_int : (0 : StrongDual ℝ X) ∈ interior D' := by
    have hD'_eq : D' = (Homeomorph.subRight g₀) '' D := by
      ext y
      simp [D']
    rw [hD'_eq, ← (Homeomorph.subRight g₀).image_interior]
    exact ⟨g₀, hg₀_int, sub_self g₀⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  let r' : ℝ := r / 2
  have hr'_pos : 0 < r' := by positivity
  have hr'_sub : closedBall (0 : StrongDual ℝ X) r' ⊆ D' :=
    (closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hf₀'_front : f₀ - g₀ ∈ frontier D' := by
    have hD'_eq : D' = (Homeomorph.subRight g₀) '' D := by
      ext y
      simp [D']
    rw [hD'_eq, ← (Homeomorph.subRight g₀).image_frontier]
    exact ⟨f₀, hf₀, rfl⟩
  obtain ⟨f', hf'_mem, hf'_dist, x₀, hx₀_ne, hf'_supp⟩ :=
    support_point_near_zero_int hD'_closed hD'_conv hr'_pos hr'_sub hf₀'_front hε
  obtain ⟨f, hf_mem, hff'⟩ := hf'_mem
  refine ⟨f, hf_mem, ?_, x₀, hx₀_ne, ?_⟩
  · simpa [← hff', dist_eq_norm, sub_sub_sub_cancel_right] using hf'_dist
  · intro g hg
    have hg' : g - g₀ ∈ D' := ⟨g, hg, rfl⟩
    have hle := hf'_supp (g - g₀) hg'
    rw [← hff'] at hle
    simpa using hle

end OMA.P_mo_391043

open OMA.S_mo_391043 OMA.P_mo_391043 Metric Topology in
theorem OMA.solution : type_of% @OMA.S_mo_391043.main := by
  intro X _ _ _ D hD_closed hD_conv hD_int
  let S : Set (X →L[ℝ] ℝ) :=
    { f : X →L[ℝ] ℝ | f ∈ D ∧ ∃ x : X, x ≠ 0 ∧ ∀ g ∈ D, g x ≤ f x }
  have hD_closed' : IsClosed (WeakDual.toStrongDual ⁻¹' D : Set (WeakDual ℝ X)) := by
    have hpre : (WeakDual.toStrongDual ⁻¹' D : Set (WeakDual ℝ X)) =
        (fun f : WeakDual ℝ X => (show X →L[ℝ] ℝ from f)) ⁻¹' D := by
      ext f
      rfl
    rw [hpre]
    exact hD_closed
  have hS_sub : S ⊆ frontier D := by
    rintro f ⟨hfD, x, hx, hsupp⟩
    refine ⟨subset_closure hfD, ?_⟩
    intro hf_int
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hf_int)
    obtain ⟨u, hu_norm, hu_eval⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
    let g : X →L[ℝ] ℝ := f + (r / 2) • u
    have hg_ball : g ∈ ball f r := by
      rw [mem_ball_iff_norm]
      have : g - f = (r / 2) • u := by ext y; simp [g]
      rw [this, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    have hg_D : g ∈ D := hr_ball hg_ball
    have hle := hsupp g hg_D
    have hgx : g x = f x + (r / 2) * ‖x‖ := by
      simp [g, hu_eval, smul_eq_mul]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    linarith [mul_pos (by positivity : 0 < r / 2) hx_pos]
  have hfront_sub : frontier D ⊆ closure S := by
    intro f₀ hf₀
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨f, hfD, hdist, x₀, hx₀, hsupp⟩ :=
      density_frontier X D hD_closed' hD_conv hD_int hf₀ hε
    exact ⟨f, ⟨hfD, x₀, hx₀, hsupp⟩, by simpa [dist_comm] using hdist⟩
  exact le_antisymm (closure_minimal hS_sub isClosed_frontier) hfront_sub
