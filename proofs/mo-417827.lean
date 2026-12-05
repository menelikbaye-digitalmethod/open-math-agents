import OMAStatements.S_mo_417827

namespace MO417827Proof

open OMA.S_mo_417827
open scoped BigOperators

universe u

section PowerSums

private lemma hasDerivAt_rpow_div {q x : ℝ} (hq : q ≠ 0) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ q / q) (x ^ (q - 1)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ q) (q * x ^ (q - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 := h1.div_const q
  rwa [mul_div_cancel_left₀ _ hq] at h2

private lemma rpow_antitone_mvt {p a : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1) (ha : 0 < a) :
    (a + 1) ^ (-p) ≤ ((a + 1) ^ (1 - p) - a ^ (1 - p)) / (1 - p) ∧
    ((a + 1) ^ (1 - p) - a ^ (1 - p)) / (1 - p) ≤ a ^ (-p) := by
  have hq : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  have hab : a < a + 1 := by linarith
  have hcont : ContinuousOn (fun t : ℝ => t ^ (1 - p) / (1 - p)) (Set.Icc a (a + 1)) := by
    refine ContinuousOn.div_const ?_ _
    refine fun t ht => (Real.continuousAt_rpow_const t (1 - p) (Or.inl ?_)).continuousWithinAt
    linarith [ht.1]
  have hderiv : ∀ t ∈ Set.Ioo a (a + 1),
      HasDerivAt (fun x : ℝ => x ^ (1 - p) / (1 - p)) (t ^ (-p)) t := by
    intro t ht
    have htpos : 0 < t := lt_trans ha ht.1
    have h := hasDerivAt_rpow_div hq htpos
    have hexp : 1 - p - 1 = -p := by ring
    rwa [hexp] at h
  rcases exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - p) / (1 - p))
      (fun t => t ^ (-p)) hab hcont hderiv with ⟨c, hc, hslope⟩
  have hslope' : ((a + 1) ^ (1 - p) - a ^ (1 - p)) / (1 - p) = c ^ (-p) := by
    have h1 : a + 1 - a = 1 := by ring
    rw [h1, div_one, ← sub_div] at hslope
    exact hslope.symm
  rw [hslope']
  have hcpos : 0 < c := lt_trans ha hc.1
  constructor
  · exact Real.rpow_le_rpow_of_nonpos hcpos hc.2.le (by linarith)
  · exact Real.rpow_le_rpow_of_nonpos ha hc.1.le (by linarith)

private lemma p_series_sum_le {p : ℝ} (hp : 1 < p) (k : ℕ) :
    ∑ j ∈ Finset.range k, ((j : ℝ) + 1) ^ (-p) ≤ 1 + 1 / (p - 1) := by
  cases k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have hpos : 0 < p - 1 := sub_pos.mpr hp
    positivity
  | succ m =>
    have haux : ∀ n : ℕ,
        ∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) ^ (-p) ≤
          1 + (1 - ((n : ℝ) + 1) ^ (1 - p)) / (p - 1) := by
      intro n
      induction n with
      | zero =>
        simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hmvt := (rpow_antitone_mvt (by linarith) (ne_of_gt hp) ha).1
        have hcast : ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) + 1 := by push_cast; ring
        have hrew : ((((n : ℝ) + 1) + 1) ^ (1 - p) - ((n : ℝ) + 1) ^ (1 - p)) / (1 - p) =
            (((n : ℝ) + 1) ^ (1 - p) - (((n : ℝ) + 1) + 1) ^ (1 - p)) / (p - 1) := by
          have hne1 : 1 - p ≠ 0 := by linarith
          have hne2 : p - 1 ≠ 0 := by linarith
          field_simp [hne1, hne2]
          ring
        rw [hcast]
        have hstep : (((n : ℝ) + 1) + 1) ^ (-p) ≤
            (((n : ℝ) + 1) ^ (1 - p) - (((n : ℝ) + 1) + 1) ^ (1 - p)) / (p - 1) := by
          linarith [hmvt, hrew]
        have hadd : (1 + (1 - ((n : ℝ) + 1) ^ (1 - p)) / (p - 1)) +
            (((n : ℝ) + 1) ^ (1 - p) - (((n : ℝ) + 1) + 1) ^ (1 - p)) / (p - 1) =
            1 + (1 - (((n : ℝ) + 1) + 1) ^ (1 - p)) / (p - 1) := by
          ring
        linarith
    have h := haux m
    have hpow_nn : 0 ≤ ((m : ℝ) + 1) ^ (1 - p) := Real.rpow_nonneg (by positivity) _
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hdrop : (1 - ((m : ℝ) + 1) ^ (1 - p)) / (p - 1) ≤ 1 / (p - 1) := by
      exact div_le_div_of_nonneg_right (by linarith) hp1.le
    linarith

private lemma sum_rpow_ge {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (k : ℕ) :
    (((k : ℝ) + 1) ^ (1 - β) - 1) / (1 - β) ≤ ∑ j ∈ Finset.range k, ((j : ℝ) + 1) ^ (-β) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmvt := (rpow_antitone_mvt hβ0 (ne_of_lt hβ1) ha).2
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast]
    have hadd : ((((k : ℝ) + 1) ^ (1 - β) - 1) / (1 - β)) +
        ((((k : ℝ) + 1) + 1) ^ (1 - β) - ((k : ℝ) + 1) ^ (1 - β)) / (1 - β) =
        ((((k : ℝ) + 1) + 1) ^ (1 - β) - 1) / (1 - β) := by
      ring
    linarith

private lemma sum_rpow_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k, ((j : ℝ) + 1) ^ (-β) ≤ 1 + ((k : ℝ) ^ (1 - β) - 1) / (1 - β) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hih := ih (Nat.succ_pos m)
    rw [Finset.sum_range_succ]
    have ha : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hmvt := (rpow_antitone_mvt hβ0 (ne_of_lt hβ1) ha).1
    have hcast2 : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast2]
    have hadd : (1 + (((m + 1 : ℕ) : ℝ) ^ (1 - β) - 1) / (1 - β)) +
        ((((m + 1 : ℕ) : ℝ) + 1) ^ (1 - β) - ((m + 1 : ℕ) : ℝ) ^ (1 - β)) / (1 - β) =
        1 + ((((m + 1 : ℕ) : ℝ) + 1) ^ (1 - β) - 1) / (1 - β) := by
      ring
    linarith

private lemma harmonic_ge_log (k : ℕ) :
    Real.log ((k : ℝ) + 1) ≤ ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpos1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    have hdiv_pos : 0 < ((k : ℝ) + 2) / ((k : ℝ) + 1) := div_pos (by linarith) hpos1
    have hlog := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div (by linarith) (ne_of_gt hpos1)] at hlog
    have hsub : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = ((k : ℝ) + 1)⁻¹ := by
      field_simp [ne_of_gt hpos1]
      ring
    rw [hcast]
    linarith

end PowerSums

section StepSizeHelpers

private lemma stepSize_pos {α β : ℝ} (hα : 0 < α) (k : ℕ) : 0 < stepSize α β k := by
  unfold stepSize
  exact div_pos hα (Real.rpow_pos_of_pos (by positivity) β)

private lemma stepSize_le_alpha {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (k : ℕ) :
    stepSize α β k ≤ α := by
  unfold stepSize
  have hge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ β :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) hβ
  exact div_le_self hα.le hge1

private lemma cumTime_nonneg {α β : ℝ} (hα : 0 < α) (k : ℕ) : 0 ≤ cumTime α β k :=
  Finset.sum_nonneg fun j _ => (stepSize_pos hα j).le

private lemma cumTime_mono {α β : ℝ} (hα : 0 < α) {j k : ℕ} (hjk : j ≤ k) :
    cumTime α β j ≤ cumTime α β k := by
  unfold cumTime
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk)
    (fun i _ _ => (stepSize_pos hα i).le)

private lemma cumTime_succ (α β : ℝ) (k : ℕ) :
    cumTime α β (k + 1) = cumTime α β k + stepSize α β k :=
  Finset.sum_range_succ _ k

private lemma cumTime_eq_alpha_mul (α β : ℝ) (k : ℕ) :
    cumTime α β k = α * ∑ j ∈ Finset.range k, ((j : ℝ) + 1) ^ (-β) := by
  unfold cumTime stepSize
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.rpow_neg (by positivity), div_eq_mul_inv]

private lemma phi_timeGrid {α β : ℝ} (hα : 0 < α) (hβ1 : β < 1) (k : ℕ) :
    phi β (timeGrid α β k) = α * ((k : ℝ) ^ (1 - β) / (1 - β)) := by
  unfold phi timeGrid
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hαr : 0 ≤ α ^ (1 / (1 - β)) := Real.rpow_nonneg hα.le _
  rw [Real.mul_rpow hαr (Nat.cast_nonneg k), ← Real.rpow_mul hα.le,
    one_div_mul_cancel (ne_of_gt h1β), Real.rpow_one, mul_div_assoc]

end StepSizeHelpers

section Theorem1

theorem limiting_ode_equiv {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E) (x₀ : E) (Y : ℝ → E) (β : ℝ)
    (_hβ0 : 0 < β) (hβ1 : β < 1) (hY0 : Y 0 = x₀)
    (hY : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt Y (-g (Y τ)) τ) :
    Y (phi β 0) = x₀ ∧
    ∀ s : ℝ, 0 < s →
      HasDerivAt (fun t => Y (phi β t)) (-(s ^ (-β) • g (Y (phi β s)))) s := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  refine ⟨?_, ?_⟩
  · unfold phi
    rw [Real.zero_rpow (ne_of_gt h1β), zero_div, hY0]
  · intro s hs
    have hphi_nn : 0 ≤ phi β s := div_nonneg (Real.rpow_nonneg hs.le _) h1β.le
    have hphi_deriv : HasDerivAt (phi β) (s ^ (-β)) s := by
      have h := hasDerivAt_rpow_div (ne_of_gt h1β) hs
      have hexp : 1 - β - 1 = -β := by ring
      rw [hexp] at h
      exact h
    have hcomp := (hY (phi β s) hphi_nn).scomp s hphi_deriv
    rw [smul_neg] at hcomp
    exact hcomp

end Theorem1

section Theorem2And3

private lemma ode_lipschitz_on_Icc {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {Y : ℝ → E} {M T a b : ℝ}
    (hY : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt Y (-g (Y τ)) τ)
    (hYbd : ∀ τ : ℝ, 0 ≤ τ → τ ≤ T → ‖g (Y τ)‖ ≤ M)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ‖Y b - Y a‖ ≤ M * (b - a) := by
  have hcont : ContinuousOn Y (Set.Icc a b) := fun t ht =>
    (hY t (le_trans ha ht.1)).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ico a b, HasDerivWithinAt Y (-g (Y t)) (Set.Ici t) t :=
    fun t ht => (hY t (le_trans ha ht.1)).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico a b, ‖-g (Y t)‖ ≤ M := by
    intro t ht
    rw [norm_neg]
    exact hYbd t (le_trans ha ht.1) (le_trans ht.2.le hb)
  exact norm_image_sub_le_of_norm_deriv_right_le_segment hcont hderiv hbound b ⟨hab, le_refl b⟩

private lemma local_truncation_error {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {Y : ℝ → E} {L M T a b : ℝ}
    (hL : 0 ≤ L) (_hM : 0 ≤ M)
    (hg : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hY : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt Y (-g (Y τ)) τ)
    (hYbd : ∀ τ : ℝ, 0 ≤ τ → τ ≤ T → ‖g (Y τ)‖ ≤ M)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ‖Y b - (Y a - (b - a) • g (Y a))‖ ≤ (L * M / 2) * (b - a) ^ 2 := by
  let f : ℝ → E := fun t => Y t - Y a + (t - a) • g (Y a)
  let f' : ℝ → E := fun t => -g (Y t) + g (Y a)
  let B : ℝ → ℝ := fun t => (L * M / 2) * (t - a) ^ 2
  let B' : ℝ → ℝ := fun t => L * M * (t - a)
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    have hYc : ContinuousOn Y (Set.Icc a b) := fun t ht =>
      (hY t (le_trans ha ht.1)).continuousAt.continuousWithinAt
    exact (hYc.sub continuousOn_const).add
      ((continuousOn_id.sub continuousOn_const).smul continuousOn_const)
  have hf' : ∀ t ∈ Set.Ico a b, HasDerivWithinAt f (f' t) (Set.Ici t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => Y s - Y a) (-g (Y t)) t :=
      (hY t (le_trans ha ht.1)).sub_const (Y a)
    have h2 : HasDerivAt (fun s : ℝ => (s - a) • g (Y a)) ((1 : ℝ) • g (Y a)) t :=
      ((hasDerivAt_id t).sub_const a).smul_const (g (Y a))
    rw [one_smul] at h2
    exact (h1.add h2).hasDerivWithinAt
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (s - a) ^ 2) (2 * (t - a) ^ (2 - 1) * 1) t :=
      ((hasDerivAt_id t).sub_const a).pow 2
    have h2 := h1.const_mul (L * M / 2)
    have heq : L * M / 2 * (2 * (t - a) ^ (2 - 1) * 1) = B' t := by
      dsimp [B']; ring
    rwa [heq] at h2
  have hfa : ‖f a‖ ≤ B a := by
    simp [f, B]
  have hbound : ∀ t ∈ Set.Ico a b, ‖f' t‖ ≤ B' t := by
    intro t ht
    have h1 : ‖f' t‖ = ‖g (Y a) - g (Y t)‖ := by
      dsimp [f']
      rw [neg_add_eq_sub]
    rw [h1]
    have h2 : ‖Y a - Y t‖ = ‖Y t - Y a‖ := norm_sub_rev _ _
    have h3 : ‖Y t - Y a‖ ≤ M * (t - a) :=
      ode_lipschitz_on_Icc hY hYbd ha ht.1 (le_trans ht.2.le hb)
    calc ‖g (Y a) - g (Y t)‖
        ≤ L * ‖Y a - Y t‖ := hg (Y a) (Y t)
      _ = L * ‖Y t - Y a‖ := by rw [h2]
      _ ≤ L * (M * (t - a)) := mul_le_mul_of_nonneg_left h3 hL
      _ = B' t := by dsimp [B']; ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary hf_cont hf' hfa hB hbound
    ⟨hab, le_refl b⟩
  have hfb : f b = Y b - (Y a - (b - a) • g (Y a)) := by
    dsimp [f]; abel
  rwa [hfb] at hres

private lemma gronwall_sum_sq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E) (x₀ : E) (Y : ℝ → E) (α β L M T : ℝ)
    (hα : 0 < α) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hg : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hY0 : Y 0 = x₀)
    (hY : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt Y (-g (Y τ)) τ)
    (hYbd : ∀ τ : ℝ, 0 ≤ τ → τ ≤ T → ‖g (Y τ)‖ ≤ M)
    (k : ℕ) (hkT : cumTime α β k ≤ T) :
    ‖gdIter g α β x₀ k - Y (cumTime α β k)‖ ≤
      (L * M / 2) * Real.exp (L * T) * ∑ j ∈ Finset.range k, (stepSize α β j) ^ 2 := by
  have hind : ∀ m : ℕ, m ≤ k →
      ‖gdIter g α β x₀ m - Y (cumTime α β m)‖ ≤
        Real.exp (L * cumTime α β m) *
          ((L * M / 2) * ∑ j ∈ Finset.range m, (stepSize α β j) ^ 2) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [gdIter, cumTime, hY0]
    | succ m ih =>
      intro hm
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      have hih := ih hm_le
      have hτm_nn : 0 ≤ cumTime α β m := cumTime_nonneg hα m
      have hαm_pos : 0 < stepSize α β m := stepSize_pos hα m
      have hτ_succ : cumTime α β (m + 1) = cumTime α β m + stepSize α β m := cumTime_succ α β m
      have hτ_le : cumTime α β (m + 1) ≤ T := le_trans (cumTime_mono hα hm) hkT
      have hdecomp :
          gdIter g α β x₀ (m + 1) - Y (cumTime α β (m + 1)) =
            (gdIter g α β x₀ m - Y (cumTime α β m)) -
            stepSize α β m • (g (gdIter g α β x₀ m) - g (Y (cumTime α β m))) -
            (Y (cumTime α β (m + 1)) -
              (Y (cumTime α β m) - stepSize α β m • g (Y (cumTime α β m)))) := by
        simp only [gdIter, smul_sub]
        abel
      have htrunc :
          ‖Y (cumTime α β (m + 1)) -
            (Y (cumTime α β m) - stepSize α β m • g (Y (cumTime α β m)))‖ ≤
            (L * M / 2) * (stepSize α β m) ^ 2 := by
        have h := local_truncation_error hL hM hg hY hYbd hτm_nn (by linarith : cumTime α β m ≤ cumTime α β (m + 1)) hτ_le
        have hdiff : cumTime α β (m + 1) - cumTime α β m = stepSize α β m := by linarith
        rwa [hdiff] at h
      have hlip :
          ‖stepSize α β m • (g (gdIter g α β x₀ m) - g (Y (cumTime α β m)))‖ ≤
            (L * stepSize α β m) * ‖gdIter g α β x₀ m - Y (cumTime α β m)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hαm_pos.le]
        have h := hg (gdIter g α β x₀ m) (Y (cumTime α β m))
        calc stepSize α β m * ‖g (gdIter g α β x₀ m) - g (Y (cumTime α β m))‖
            ≤ stepSize α β m * (L * ‖gdIter g α β x₀ m - Y (cumTime α β m)‖) :=
                mul_le_mul_of_nonneg_left h hαm_pos.le
          _ = L * stepSize α β m * ‖gdIter g α β x₀ m - Y (cumTime α β m)‖ := by ring
      have hstep :
          ‖gdIter g α β x₀ (m + 1) - Y (cumTime α β (m + 1))‖ ≤
            (1 + L * stepSize α β m) * ‖gdIter g α β x₀ m - Y (cumTime α β m)‖ +
              (L * M / 2) * (stepSize α β m) ^ 2 := by
        rw [hdecomp]
        calc ‖(gdIter g α β x₀ m - Y (cumTime α β m)) -
                stepSize α β m • (g (gdIter g α β x₀ m) - g (Y (cumTime α β m))) -
                (Y (cumTime α β (m + 1)) -
                  (Y (cumTime α β m) - stepSize α β m • g (Y (cumTime α β m))))‖
            ≤ ‖(gdIter g α β x₀ m - Y (cumTime α β m)) -
                stepSize α β m • (g (gdIter g α β x₀ m) - g (Y (cumTime α β m)))‖ +
              ‖Y (cumTime α β (m + 1)) -
                (Y (cumTime α β m) - stepSize α β m • g (Y (cumTime α β m)))‖ := norm_sub_le _ _
          _ ≤ (‖gdIter g α β x₀ m - Y (cumTime α β m)‖ +
                ‖stepSize α β m • (g (gdIter g α β x₀ m) - g (Y (cumTime α β m)))‖) +
              (L * M / 2) * (stepSize α β m) ^ 2 := by
                linarith [norm_sub_le (gdIter g α β x₀ m - Y (cumTime α β m))
                  (stepSize α β m • (g (gdIter g α β x₀ m) - g (Y (cumTime α β m))))]
          _ ≤ (1 + L * stepSize α β m) * ‖gdIter g α β x₀ m - Y (cumTime α β m)‖ +
              (L * M / 2) * (stepSize α β m) ^ 2 := by
                linarith [hlip]
      have hexp1 : 1 + L * stepSize α β m ≤ Real.exp (L * stepSize α β m) := by
        linarith [Real.add_one_le_exp (L * stepSize α β m)]
      have h1_le_exp : 1 ≤ Real.exp (L * cumTime α β (m + 1)) :=
        Real.one_le_exp (mul_nonneg hL (cumTime_nonneg hα (m + 1)))
      have hexp_mul : Real.exp (L * stepSize α β m) * Real.exp (L * cumTime α β m) =
          Real.exp (L * cumTime α β (m + 1)) := by
        rw [← Real.exp_add, hτ_succ]; ring_nf
      have hLM2_nn : 0 ≤ L * M / 2 := by positivity
      have hsum_nn : 0 ≤ (L * M / 2) * ∑ j ∈ Finset.range m, (stepSize α β j) ^ 2 :=
        mul_nonneg hLM2_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hterm1 : (1 + L * stepSize α β m) * ‖gdIter g α β x₀ m - Y (cumTime α β m)‖ ≤
          Real.exp (L * cumTime α β (m + 1)) *
            ((L * M / 2) * ∑ j ∈ Finset.range m, (stepSize α β j) ^ 2) := by
        calc (1 + L * stepSize α β m) * ‖gdIter g α β x₀ m - Y (cumTime α β m)‖
            ≤ Real.exp (L * stepSize α β m) *
                (Real.exp (L * cumTime α β m) *
                  ((L * M / 2) * ∑ j ∈ Finset.range m, (stepSize α β j) ^ 2)) :=
                mul_le_mul hexp1 hih (norm_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (L * cumTime α β (m + 1)) *
                ((L * M / 2) * ∑ j ∈ Finset.range m, (stepSize α β j) ^ 2) := by
                rw [← mul_assoc, hexp_mul]
      have hterm2 : (L * M / 2) * (stepSize α β m) ^ 2 ≤
          Real.exp (L * cumTime α β (m + 1)) * ((L * M / 2) * (stepSize α β m) ^ 2) :=
        le_mul_of_one_le_left (mul_nonneg hLM2_nn (sq_nonneg _)) h1_le_exp
      rw [Finset.sum_range_succ, mul_add, mul_add]
      linarith
  have hfinal := hind k (le_refl k)
  have hexp_le : Real.exp (L * cumTime α β k) ≤ Real.exp (L * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkT hL)
  have hsum_nn : 0 ≤ (L * M / 2) * ∑ j ∈ Finset.range k, (stepSize α β j) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc ‖gdIter g α β x₀ k - Y (cumTime α β k)‖
      ≤ Real.exp (L * cumTime α β k) *
          ((L * M / 2) * ∑ j ∈ Finset.range k, (stepSize α β j) ^ 2) := hfinal
    _ ≤ Real.exp (L * T) *
          ((L * M / 2) * ∑ j ∈ Finset.range k, (stepSize α β j) ^ 2) :=
          mul_le_mul_of_nonneg_right hexp_le hsum_nn
    _ = (L * M / 2) * Real.exp (L * T) * ∑ j ∈ Finset.range k, (stepSize α β j) ^ 2 := by ring

theorem gd_convergence_to_flow {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E) (x₀ : E) (Y : ℝ → E) (α β L M T : ℝ)
    (hβ0 : 0 < β) (_hβ1 : β < 1) (hα : 0 < α) (hL : 0 ≤ L) (hM : 0 ≤ M) (_hT : 0 ≤ T)
    (hg : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hY0 : Y 0 = x₀)
    (hY : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt Y (-g (Y τ)) τ)
    (hYbd : ∀ τ : ℝ, 0 ≤ τ → τ ≤ T → ‖g (Y τ)‖ ≤ M)
    (k : ℕ) (hkT : cumTime α β k ≤ T) :
    ‖gdIter g α β x₀ k - Y (cumTime α β k)‖ ≤
      (L * M / 2) * Real.exp (L * T) * T * α ∧
    (1 / 2 < β →
      ‖gdIter g α β x₀ k - Y (cumTime α β k)‖ ≤
        (L * M / 2) * Real.exp (L * T) * (1 + 1 / (2 * β - 1)) * α ^ 2) := by
  have hbase := gronwall_sum_sq g x₀ Y α β L M T hα hL hM hg hY0 hY hYbd k hkT
  have hfac_nn : 0 ≤ (L * M / 2) * Real.exp (L * T) := by positivity
  constructor
  · have hsum_le : ∑ j ∈ Finset.range k, (stepSize α β j) ^ 2 ≤ T * α := by
      calc ∑ j ∈ Finset.range k, (stepSize α β j) ^ 2
          ≤ ∑ j ∈ Finset.range k, stepSize α β j * α := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [sq]
              exact mul_le_mul_of_nonneg_left (stepSize_le_alpha hα hβ0.le j)
                (stepSize_pos hα j).le
        _ = cumTime α β k * α := by rw [← Finset.sum_mul]; rfl
        _ ≤ T * α := mul_le_mul_of_nonneg_right hkT hα.le
    calc ‖gdIter g α β x₀ k - Y (cumTime α β k)‖
        ≤ (L * M / 2) * Real.exp (L * T) * ∑ j ∈ Finset.range k, (stepSize α β j) ^ 2 := hbase
      _ ≤ (L * M / 2) * Real.exp (L * T) * (T * α) :=
            mul_le_mul_of_nonneg_left hsum_le hfac_nn
      _ = (L * M / 2) * Real.exp (L * T) * T * α := by ring
  · intro hβhalf
    have hp : 1 < 2 * β := by linarith
    have hsum_eq : ∑ j ∈ Finset.range k, (stepSize α β j) ^ 2 =
        α ^ 2 * ∑ j ∈ Finset.range k, ((j : ℝ) + 1) ^ (-(2 * β)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold stepSize
      rw [div_pow, Real.rpow_neg (by positivity), div_eq_mul_inv]
      congr 2
      rw [← Real.rpow_natCast (((j : ℝ) + 1) ^ β) 2, ← Real.rpow_mul (by positivity)]
      ring_nf
    have hsum_le : ∑ j ∈ Finset.range k, (stepSize α β j) ^ 2 ≤
        (1 + 1 / (2 * β - 1)) * α ^ 2 := by
      rw [hsum_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right (p_series_sum_le hp k) (sq_nonneg α)
    calc ‖gdIter g α β x₀ k - Y (cumTime α β k)‖
        ≤ (L * M / 2) * Real.exp (L * T) * ∑ j ∈ Finset.range k, (stepSize α β j) ^ 2 := hbase
      _ ≤ (L * M / 2) * Real.exp (L * T) * ((1 + 1 / (2 * β - 1)) * α ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le hfac_nn
      _ = (L * M / 2) * Real.exp (L * T) * (1 + 1 / (2 * β - 1)) * α ^ 2 := by ring

theorem time_discrepancy (α β : ℝ) (k : ℕ) (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 0 < α) :
    |cumTime α β k - phi β (timeGrid α β k)| ≤ α / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  cases k with
  | zero =>
    simp [cumTime, timeGrid, phi, Real.zero_rpow (ne_of_gt h1β)]
    exact div_nonneg hα.le h1β.le
  | succ m =>
    rw [cumTime_eq_alpha_mul, phi_timeGrid hα hβ1]
    have hge : (((m + 1 : ℕ) : ℝ) ^ (1 - β) - 1) / (1 - β) ≤
        ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 1) ^ (-β) := by
      have h1 := sum_rpow_ge hβ0 hβ1 (m + 1)
      have hmono : ((m + 1 : ℕ) : ℝ) ^ (1 - β) ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ (1 - β) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) h1β.le
      have h2 : (((m + 1 : ℕ) : ℝ) ^ (1 - β) - 1) / (1 - β) ≤
          ((((m + 1 : ℕ) : ℝ) + 1) ^ (1 - β) - 1) / (1 - β) :=
        div_le_div_of_nonneg_right (by linarith) h1β.le
      exact le_trans h2 h1
    have hle : ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 1) ^ (-β) ≤
        ((m + 1 : ℕ) : ℝ) ^ (1 - β) / (1 - β) := by
      have h1 := sum_rpow_le hβ0 hβ1 (Nat.succ_pos m)
      have hlt : (1 : ℝ) ≤ 1 / (1 - β) := (one_le_div h1β).mpr (by linarith)
      have heq : 1 + (((m + 1 : ℕ) : ℝ) ^ (1 - β) - 1) / (1 - β) =
          ((m + 1 : ℕ) : ℝ) ^ (1 - β) / (1 - β) + (1 - 1 / (1 - β)) := by ring
      linarith
    rw [abs_le]
    constructor
    · have hmul := mul_le_mul_of_nonneg_left hge hα.le
      have hrew : α * ((((m + 1 : ℕ) : ℝ) ^ (1 - β) - 1) / (1 - β)) =
          α * (((m + 1 : ℕ) : ℝ) ^ (1 - β) / (1 - β)) - α / (1 - β) := by ring
      linarith
    · have hmul := mul_le_mul_of_nonneg_left hle hα.le
      have hpos : 0 ≤ α / (1 - β) := div_nonneg hα.le h1β.le
      linarith

theorem gd_convergence_to_nonautonomous {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E) (x₀ : E) (Y : ℝ → E) (α β L M T : ℝ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 0 < α) (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hg : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hY0 : Y 0 = x₀)
    (hY : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt Y (-g (Y τ)) τ)
    (hYbd : ∀ τ : ℝ, 0 ≤ τ → τ ≤ T → ‖g (Y τ)‖ ≤ M)
    (k : ℕ) (hkT : cumTime α β k ≤ T) (hphiT : phi β (timeGrid α β k) ≤ T) :
    ‖gdIter g α β x₀ k - Y (phi β (timeGrid α β k))‖ ≤
      ((L * M / 2) * Real.exp (L * T) * T + M / (1 - β)) * α := by
  have h1 := (gd_convergence_to_flow g x₀ Y α β L M T hβ0 hβ1 hα hL hM hT hg hY0 hY hYbd k hkT).1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hτ_nn : 0 ≤ cumTime α β k := cumTime_nonneg hα k
  have hphi_nn : 0 ≤ phi β (timeGrid α β k) := by
    rw [phi_timeGrid hα hβ1]
    exact mul_nonneg hα.le (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) h1β.le)
  have hYdiff : ‖Y (cumTime α β k) - Y (phi β (timeGrid α β k))‖ ≤
      M * |cumTime α β k - phi β (timeGrid α β k)| := by
    rcases le_total (cumTime α β k) (phi β (timeGrid α β k)) with hle | hle
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hle)]
      have h := ode_lipschitz_on_Icc hY hYbd hτ_nn hle hphiT
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact ode_lipschitz_on_Icc hY hYbd hphi_nn hle hkT
  have hdisc := time_discrepancy α β k hβ0 hβ1 hα
  have h2 : ‖Y (cumTime α β k) - Y (phi β (timeGrid α β k))‖ ≤ M * (α / (1 - β)) :=
    le_trans hYdiff (mul_le_mul_of_nonneg_left hdisc hM)
  have htri : ‖gdIter g α β x₀ k - Y (phi β (timeGrid α β k))‖ ≤
      ‖gdIter g α β x₀ k - Y (cumTime α β k)‖ +
      ‖Y (cumTime α β k) - Y (phi β (timeGrid α β k))‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hrhs : (L * M / 2) * Real.exp (L * T) * T * α + M * (α / (1 - β)) =
      ((L * M / 2) * Real.exp (L * T) * T + M / (1 - β)) * α := by ring
  linarith

end Theorem2And3

section QuadraticAndPhaseTransition

private lemma gdIter_linear (μ α β x₀ : ℝ) (k : ℕ) :
    gdIter (fun x : ℝ => μ * x) α β x₀ k =
      x₀ * ∏ j ∈ Finset.range k, (1 - μ * stepSize α β j) := by
  induction k with
  | zero =>
    simp [gdIter]
  | succ k ih =>
    rw [gdIter, ih, Finset.prod_range_succ, smul_eq_mul]
    ring

private lemma abs_gdIter_linear_le_exp {μ α β x₀ : ℝ}
    (hβ : 0 ≤ β) (hα : 0 < α) (hμ : 0 < μ) (hμα : μ * α ≤ 1) (k : ℕ) :
    |gdIter (fun x : ℝ => μ * x) α β x₀ k| ≤ |x₀| * Real.exp (-μ * cumTime α β k) := by
  rw [gdIter_linear, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg x₀)
  have hprod_nonneg : ∀ j ∈ Finset.range k, 0 ≤ 1 - μ * stepSize α β j := by
    intro j _
    have hle : μ * stepSize α β j ≤ μ * α :=
      mul_le_mul_of_nonneg_left (stepSize_le_alpha hα hβ j) hμ.le
    linarith
  have hprod_abs : |∏ j ∈ Finset.range k, (1 - μ * stepSize α β j)| =
      ∏ j ∈ Finset.range k, (1 - μ * stepSize α β j) :=
    abs_of_nonneg (Finset.prod_nonneg hprod_nonneg)
  rw [hprod_abs]
  calc ∏ j ∈ Finset.range k, (1 - μ * stepSize α β j)
      ≤ ∏ j ∈ Finset.range k, Real.exp (-(μ * stepSize α β j)) := by
          refine Finset.prod_le_prod hprod_nonneg fun j _ => ?_
          linarith [Real.add_one_le_exp (-(μ * stepSize α β j))]
    _ = Real.exp (∑ j ∈ Finset.range k, -(μ * stepSize α β j)) := (Real.exp_sum _ _).symm
    _ = Real.exp (-μ * cumTime α β k) := by
          congr 1
          unfold cumTime
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring

theorem quadratic_benchmark (μ α β x₀ : ℝ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 0 < α) (hμ : 0 < μ) (hμα : μ * α ≤ 1) :
    (∀ s : ℝ, 0 < s →
      HasDerivAt (fun t => x₀ * Real.exp (-(μ / (1 - β)) * t ^ (1 - β)))
        (-(s ^ (-β) * (μ * (x₀ * Real.exp (-(μ / (1 - β)) * s ^ (1 - β)))))) s) ∧
    (∀ k : ℕ,
      gdIter (fun x : ℝ => μ * x) α β x₀ k =
        x₀ * ∏ j ∈ Finset.range k, (1 - μ * stepSize α β j)) ∧
    (∀ k : ℕ,
      |gdIter (fun x : ℝ => μ * x) α β x₀ k| ≤
        |x₀| * Real.exp (-(μ * α / (1 - β)) * (((k : ℝ) + 1) ^ (1 - β) - 1))) ∧
    Filter.Tendsto (gdIter (fun x : ℝ => μ * x) α β x₀) Filter.atTop (nhds 0) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hode : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun t => x₀ * Real.exp (-(μ / (1 - β)) * t ^ (1 - β)))
        (-(s ^ (-β) * (μ * (x₀ * Real.exp (-(μ / (1 - β)) * s ^ (1 - β)))))) s := by
    intro s hs
    let Y : ℝ → ℝ := fun τ => x₀ * Real.exp (-μ * τ)
    have hY : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt Y (-(μ * Y τ)) τ := by
      intro τ _
      have h1 : HasDerivAt (fun t : ℝ => -μ * t) (-μ * 1) τ :=
        (hasDerivAt_id τ).const_mul (-μ)
      have h2 := (h1.exp).const_mul x₀
      have heq : x₀ * (Real.exp (-μ * τ) * (-μ * 1)) = -(μ * Y τ) := by
        dsimp [Y]; ring
      rwa [heq] at h2
    have h := (limiting_ode_equiv (fun x : ℝ => μ * x) x₀ Y β hβ0 hβ1 (by simp [Y]) hY).2 s hs
    have hfun : (fun t : ℝ => Y (phi β t)) =
        fun t : ℝ => x₀ * Real.exp (-(μ / (1 - β)) * t ^ (1 - β)) := by
      ext t; dsimp [Y, phi]; congr 2; ring
    have hval : -(s ^ (-β) • (μ * Y (phi β s))) =
        -(s ^ (-β) * (μ * (x₀ * Real.exp (-(μ / (1 - β)) * s ^ (1 - β))))) := by
      rw [smul_eq_mul]; dsimp [Y, phi]; congr 3; congr 2; ring
    rwa [hfun, hval] at h
  have hdecay : ∀ k : ℕ,
      |gdIter (fun x : ℝ => μ * x) α β x₀ k| ≤
        |x₀| * Real.exp (-(μ * α / (1 - β)) * (((k : ℝ) + 1) ^ (1 - β) - 1)) := by
    intro k
    have h1 := abs_gdIter_linear_le_exp (x₀ := x₀) hβ0.le hα hμ hμα k
    have h2 : α * ((((k : ℝ) + 1) ^ (1 - β) - 1) / (1 - β)) ≤ cumTime α β k := by
      rw [cumTime_eq_alpha_mul]
      exact mul_le_mul_of_nonneg_left (sum_rpow_ge hβ0 hβ1 k) hα.le
    have h3 : -μ * cumTime α β k ≤
        -(μ * α / (1 - β)) * (((k : ℝ) + 1) ^ (1 - β) - 1) := by
      have hmul := mul_le_mul_of_nonpos_left h2 (by linarith : -μ ≤ 0)
      have hrew : -μ * (α * ((((k : ℝ) + 1) ^ (1 - β) - 1) / (1 - β))) =
          -(μ * α / (1 - β)) * (((k : ℝ) + 1) ^ (1 - β) - 1) := by ring
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (abs_nonneg x₀))
  have htend : Filter.Tendsto (gdIter (fun x : ℝ => μ * x) α β x₀) Filter.atTop (nhds 0) := by
    have hnat : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 1) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hrpow : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ (1 - β)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop h1β).comp hnat
    have hsub : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ (1 - β) - 1)
        Filter.atTop Filter.atTop :=
      hrpow.atTop_add tendsto_const_nhds
    have hneg : Filter.Tendsto
        (fun k : ℕ => -(μ * α / (1 - β)) * (((k : ℝ) + 1) ^ (1 - β) - 1))
        Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.mpr (div_pos (mul_pos hμ hα) h1β)) hsub
    have hexp : Filter.Tendsto
        (fun k : ℕ => |x₀| * Real.exp (-(μ * α / (1 - β)) * (((k : ℝ) + 1) ^ (1 - β) - 1)))
        Filter.atTop (nhds 0) := by
      have h := (Real.tendsto_exp_atBot.comp hneg).const_mul |x₀|
      simpa using h
    exact squeeze_zero_norm (fun k => by simpa [Real.norm_eq_abs] using hdecay k) hexp
  exact ⟨hode, gdIter_linear μ α β x₀, hdecay, htend⟩

theorem phase_transition_one (μ α x₀ : ℝ) (hα : 0 < α) (hμ : 0 < μ) (hμα : μ * α ≤ 1) :
    (∀ k : ℕ, |gdIter (fun x : ℝ => μ * x) α 1 x₀ k| ≤ |x₀| * ((k : ℝ) + 1) ^ (-(μ * α))) ∧
    Filter.Tendsto (gdIter (fun x : ℝ => μ * x) α 1 x₀) Filter.atTop (nhds 0) := by
  have hdecay : ∀ k : ℕ,
      |gdIter (fun x : ℝ => μ * x) α 1 x₀ k| ≤ |x₀| * ((k : ℝ) + 1) ^ (-(μ * α)) := by
    intro k
    have h1 := abs_gdIter_linear_le_exp (x₀ := x₀) (β := 1) zero_le_one hα hμ hμα k
    have hharm : α * Real.log ((k : ℝ) + 1) ≤ cumTime α 1 k := by
      rw [cumTime_eq_alpha_mul]
      refine mul_le_mul_of_nonneg_left ?_ hα.le
      have heq : ∑ j ∈ Finset.range k, ((j : ℝ) + 1) ^ (-(1 : ℝ)) =
          ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ := by
        refine Finset.sum_congr rfl fun j _ => by simp [Real.rpow_neg_one]
      rw [heq]
      exact harmonic_ge_log k
    have h2 : -μ * cumTime α 1 k ≤ -(μ * α) * Real.log ((k : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonpos_left hharm (by linarith : -μ ≤ 0)
      linarith
    have hrpow : Real.exp (-(μ * α) * Real.log ((k : ℝ) + 1)) = ((k : ℝ) + 1) ^ (-(μ * α)) := by
      rw [Real.rpow_def_of_pos (by positivity), mul_comm]
    calc |gdIter (fun x : ℝ => μ * x) α 1 x₀ k|
        ≤ |x₀| * Real.exp (-μ * cumTime α 1 k) := h1
      _ ≤ |x₀| * Real.exp (-(μ * α) * Real.log ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (abs_nonneg x₀)
      _ = |x₀| * ((k : ℝ) + 1) ^ (-(μ * α)) := by rw [hrpow]
  have htend : Filter.Tendsto (gdIter (fun x : ℝ => μ * x) α 1 x₀) Filter.atTop (nhds 0) := by
    have hnat : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 1) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hrpow : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ (-(μ * α))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (mul_pos hμ hα)).comp hnat
    have hmul : Filter.Tendsto (fun k : ℕ => |x₀| * ((k : ℝ) + 1) ^ (-(μ * α)))
        Filter.atTop (nhds 0) := by
      simpa using hrpow.const_mul |x₀|
    exact squeeze_zero_norm (fun k => by simpa [Real.norm_eq_abs] using hdecay k) hmul
  exact ⟨hdecay, htend⟩

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1u : 0 < 1 - u := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hlog
  have hdiv : (1 - u)⁻¹ - 1 ≤ 2 * u := by
    have hsub : (1 - u)⁻¹ - 1 = u / (1 - u) := by
      field_simp [ne_of_gt h1u]
      ring
    rw [hsub, div_le_iff₀ h1u]
    nlinarith
  have hlog2 : -2 * u ≤ Real.log (1 - u) := by linarith
  calc Real.exp (-2 * u)
      ≤ Real.exp (Real.log (1 - u)) := Real.exp_le_exp.mpr hlog2
    _ = 1 - u := Real.exp_log h1u

theorem phase_transition_gt_one (μ α β x₀ : ℝ)
    (hβ : 1 < β) (hα : 0 < α) (hμ : 0 < μ) (hμα : μ * α ≤ 1 / 2) (hx₀ : 0 < x₀) :
    (∀ k : ℕ,
      x₀ * Real.exp (-2 * μ * α * (1 + 1 / (β - 1))) ≤
        gdIter (fun x : ℝ => μ * x) α β x₀ k) ∧
    ¬ Filter.Tendsto (gdIter (fun x : ℝ => μ * x) α β x₀) Filter.atTop (nhds 0) := by
  have hlb : ∀ k : ℕ,
      x₀ * Real.exp (-2 * μ * α * (1 + 1 / (β - 1))) ≤
        gdIter (fun x : ℝ => μ * x) α β x₀ k := by
    intro k
    rw [gdIter_linear]
    refine mul_le_mul_of_nonneg_left ?_ hx₀.le
    have hcum : cumTime α β k ≤ α * (1 + 1 / (β - 1)) := by
      rw [cumTime_eq_alpha_mul]
      exact mul_le_mul_of_nonneg_left (p_series_sum_le hβ k) hα.le
    have hexp_le : Real.exp (-2 * μ * α * (1 + 1 / (β - 1))) ≤
        Real.exp (-2 * μ * cumTime α β k) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonpos_left hcum (by linarith : -2 * μ ≤ 0)
      linarith
    have hprod_ge : Real.exp (-2 * μ * cumTime α β k) ≤
        ∏ j ∈ Finset.range k, (1 - μ * stepSize α β j) := by
      have hexp_eq : Real.exp (-2 * μ * cumTime α β k) =
          ∏ j ∈ Finset.range k, Real.exp (-2 * (μ * stepSize α β j)) := by
        rw [← Real.exp_sum]
        congr 1
        unfold cumTime
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hexp_eq]
      refine Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le) fun j _ => ?_
      refine exp_neg_two_mul_le_one_sub (mul_nonneg hμ.le (stepSize_pos hα j).le) ?_
      have hle : μ * stepSize α β j ≤ μ * α :=
        mul_le_mul_of_nonneg_left (stepSize_le_alpha hα (by linarith) j) hμ.le
      linarith
    exact le_trans hexp_le hprod_ge
  have hnot : ¬ Filter.Tendsto (gdIter (fun x : ℝ => μ * x) α β x₀) Filter.atTop (nhds 0) := by
    intro htend
    have hle0 : x₀ * Real.exp (-2 * μ * α * (1 + 1 / (β - 1))) ≤ 0 :=
      ge_of_tendsto' htend hlb
    have hpos : 0 < x₀ * Real.exp (-2 * μ * α * (1 + 1 / (β - 1))) :=
      mul_pos hx₀ (Real.exp_pos _)
    linarith
  exact ⟨hlb, hnot⟩

end QuadraticAndPhaseTransition

theorem main :
    (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : E → E) (x₀ : E) (Y : ℝ → E) (β : ℝ),
      0 < β → β < 1 → Y 0 = x₀ →
      (∀ τ : ℝ, 0 ≤ τ → HasDerivAt Y (-g (Y τ)) τ) →
      Y (phi β 0) = x₀ ∧
      ∀ s : ℝ, 0 < s →
        HasDerivAt (fun t => Y (phi β t)) (-(s ^ (-β) • g (Y (phi β s)))) s) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : E → E) (x₀ : E) (Y : ℝ → E) (α β L M T : ℝ),
      0 < β → β < 1 → 0 < α → 0 ≤ L → 0 ≤ M → 0 ≤ T →
      (∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖) →
      Y 0 = x₀ →
      (∀ τ : ℝ, 0 ≤ τ → HasDerivAt Y (-g (Y τ)) τ) →
      (∀ τ : ℝ, 0 ≤ τ → τ ≤ T → ‖g (Y τ)‖ ≤ M) →
      ∀ k : ℕ, cumTime α β k ≤ T →
        ‖gdIter g α β x₀ k - Y (cumTime α β k)‖ ≤
          (L * M / 2) * Real.exp (L * T) * T * α ∧
        (1 / 2 < β →
          ‖gdIter g α β x₀ k - Y (cumTime α β k)‖ ≤
            (L * M / 2) * Real.exp (L * T) * (1 + 1 / (2 * β - 1)) * α ^ 2)) ∧
    (∀ (α β : ℝ) (k : ℕ), 0 < β → β < 1 → 0 < α →
      |cumTime α β k - phi β (timeGrid α β k)| ≤ α / (1 - β)) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : E → E) (x₀ : E) (Y : ℝ → E) (α β L M T : ℝ),
      0 < β → β < 1 → 0 < α → 0 ≤ L → 0 ≤ M → 0 ≤ T →
      (∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖) →
      Y 0 = x₀ →
      (∀ τ : ℝ, 0 ≤ τ → HasDerivAt Y (-g (Y τ)) τ) →
      (∀ τ : ℝ, 0 ≤ τ → τ ≤ T → ‖g (Y τ)‖ ≤ M) →
      ∀ k : ℕ, cumTime α β k ≤ T → phi β (timeGrid α β k) ≤ T →
        ‖gdIter g α β x₀ k - Y (phi β (timeGrid α β k))‖ ≤
          ((L * M / 2) * Real.exp (L * T) * T + M / (1 - β)) * α) ∧
    (∀ (μ α β x₀ : ℝ), 0 < β → β < 1 → 0 < α → 0 < μ → μ * α ≤ 1 →
      (∀ s : ℝ, 0 < s →
        HasDerivAt (fun t => x₀ * Real.exp (-(μ / (1 - β)) * t ^ (1 - β)))
          (-(s ^ (-β) * (μ * (x₀ * Real.exp (-(μ / (1 - β)) * s ^ (1 - β)))))) s) ∧
      (∀ k : ℕ,
        gdIter (fun x : ℝ => μ * x) α β x₀ k =
          x₀ * ∏ j ∈ Finset.range k, (1 - μ * stepSize α β j)) ∧
      (∀ k : ℕ,
        |gdIter (fun x : ℝ => μ * x) α β x₀ k| ≤
          |x₀| * Real.exp (-(μ * α / (1 - β)) * (((k : ℝ) + 1) ^ (1 - β) - 1))) ∧
      Filter.Tendsto (gdIter (fun x : ℝ => μ * x) α β x₀) Filter.atTop (nhds 0)) ∧
    (∀ (μ α x₀ : ℝ), 0 < α → 0 < μ → μ * α ≤ 1 →
      (∀ k : ℕ,
        |gdIter (fun x : ℝ => μ * x) α 1 x₀ k| ≤ |x₀| * ((k : ℝ) + 1) ^ (-(μ * α))) ∧
      Filter.Tendsto (gdIter (fun x : ℝ => μ * x) α 1 x₀) Filter.atTop (nhds 0)) ∧
    (∀ (μ α β x₀ : ℝ), 1 < β → 0 < α → 0 < μ → μ * α ≤ 1 / 2 → 0 < x₀ →
      (∀ k : ℕ,
        x₀ * Real.exp (-2 * μ * α * (1 + 1 / (β - 1))) ≤
          gdIter (fun x : ℝ => μ * x) α β x₀ k) ∧
      ¬ Filter.Tendsto (gdIter (fun x : ℝ => μ * x) α β x₀) Filter.atTop (nhds 0)) :=
  ⟨fun g x₀ Y β hβ0 hβ1 hY0 hY => limiting_ode_equiv g x₀ Y β hβ0 hβ1 hY0 hY,
   fun g x₀ Y α β L M T hβ0 hβ1 hα hL hM hT hg hY0 hY hYbd k hkT =>
     gd_convergence_to_flow g x₀ Y α β L M T hβ0 hβ1 hα hL hM hT hg hY0 hY hYbd k hkT,
   time_discrepancy,
   fun g x₀ Y α β L M T hβ0 hβ1 hα hL hM hT hg hY0 hY hYbd k hkT hphiT =>
     gd_convergence_to_nonautonomous g x₀ Y α β L M T hβ0 hβ1 hα hL hM hT hg hY0 hY hYbd k hkT hphiT,
   quadratic_benchmark,
   phase_transition_one,
   phase_transition_gt_one⟩

end MO417827Proof

theorem OMA.solution : type_of% @OMA.S_mo_417827.main := @MO417827Proof.main
