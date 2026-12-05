import OMAStatements.S_mo_504430

/-!
Disproof of MathOverflow 504430:
There is no polynomial `P(x, y) ∈ ℤ[x, y]` such that `m ≠ 0 ↔ ∃ z : ℤ, P(m, z) = 0`.
-/

namespace OMA.Disproof504430

open Polynomial
open scoped Polynomial.Bivariate Topology

section CalculusHelpers

lemma iteratedDeriv_eval_poly (k : ℕ) (P : ℝ[X]) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ => P.eval y) x = (derivative^[k] P).eval x := by
  induction k generalizing P x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hderiv : deriv (fun y : ℝ => P.eval y) = fun y : ℝ => (derivative P).eval y := by
      ext y
      exact (P.hasDerivAt y).deriv
    rw [hderiv, ih]

lemma iterate_derivative_eval_of_degree_lt {k : ℕ} {P : ℝ[X]} (hP : P.degree < (k + 1 : ℕ)) (x : ℝ) :
    (derivative^[k] P).eval x = (k.factorial : ℝ) * P.coeff k := by
  have hdeg : (derivative^[k] P).natDegree ≤ 0 := by
    have h1 : P.natDegree ≤ k := by
      by_cases h0 : P = 0
      · simp [h0]
      · rw [degree_eq_natDegree h0] at hP
        exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hP)
    have h2 : ∀ (j : ℕ) (Q : ℝ[X]), (derivative^[j] Q).natDegree ≤ Q.natDegree - j := by
      intro j Q
      induction j generalizing Q with
      | zero => simp
      | succ j ihj =>
        rw [Function.iterate_succ_apply']
        calc (derivative (derivative^[j] Q)).natDegree
            ≤ (derivative^[j] Q).natDegree - 1 := natDegree_derivative_le (derivative^[j] Q)
          _ ≤ (Q.natDegree - j) - 1 := Nat.sub_le_sub_right (ihj Q) 1
          _ = Q.natDegree - (j + 1) := Nat.sub_sub Q.natDegree j 1
    exact le_trans (h2 k P) (Nat.sub_eq_zero_of_le h1).le
  rw [eq_C_of_natDegree_le_zero hdeg, eval_C]
  simp [coeff_iterate_derivative, Nat.descFactorial_self]

lemma rolle_iteratedDeriv {k : ℕ} (hk : 1 ≤ k) {s : Set ℝ} (hs : IsOpen s) :
    ∀ {f : ℝ → ℝ}, ContDiffOn ℝ k f s →
    ∀ {t : Fin (k + 1) → ℝ}, StrictMono t → Set.Icc (t 0) (t (Fin.last k)) ⊆ s →
      (∀ i, f (t i) = 0) →
      ∃ ξ ∈ Set.Ioo (t 0) (t (Fin.last k)), iteratedDeriv k f ξ = 0 := by
  induction k with
  | zero => omega
  | succ m ih =>
    intro f hf t ht_mono hIcc ht_zero
    have hderiv_step : ∀ i : Fin (m + 1),
        ∃ u ∈ Set.Ioo (t i.castSucc) (t i.succ), deriv f u = 0 := by
      intro i
      have hlt : t i.castSucc < t i.succ := ht_mono (Fin.castSucc_lt_succ (i := i))
      have hsub : Set.Icc (t i.castSucc) (t i.succ) ⊆ s := by
        intro x hx
        apply hIcc
        exact ⟨le_trans (ht_mono.monotone (Fin.zero_le _)) hx.1,
          le_trans hx.2 (ht_mono.monotone (Fin.le_last _))⟩
      have hcont : ContinuousOn f (Set.Icc (t i.castSucc) (t i.succ)) :=
        hf.continuousOn.mono hsub
      have heq : f (t i.castSucc) = f (t i.succ) := by rw [ht_zero, ht_zero]
      have hdiff : DifferentiableOn ℝ f s :=
        hf.differentiableOn (by norm_cast)
      have hhas : ∀ x ∈ Set.Ioo (t i.castSucc) (t i.succ), HasDerivAt f (deriv f x) x := by
        intro x hx
        have hxs : x ∈ s := hsub ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        exact (hdiff.differentiableAt (hs.mem_nhds hxs)).hasDerivAt
      exact exists_hasDerivAt_eq_zero hlt hcont heq hhas
    choose u hu_mem hu_deriv using hderiv_step
    by_cases hm : m = 0
    · subst hm
      refine ⟨u 0, ?_, ?_⟩
      · exact hu_mem 0
      · rw [iteratedDeriv_one]; exact hu_deriv 0
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hu_mono : StrictMono u := by
        intro i j hij
        have h1 : t i.succ ≤ t j.castSucc := by
          apply ht_mono.monotone
          change i.val + 1 ≤ j.val
          exact hij
        exact lt_of_lt_of_le (hu_mem i).2 (le_trans h1 (le_of_lt (hu_mem j).1))
      have hu_Icc : Set.Icc (u 0) (u (Fin.last m)) ⊆ s := by
        intro x hx
        apply hIcc
        have h0 : t 0 < u 0 := (hu_mem 0).1
        have hlast : u (Fin.last m) < t (Fin.last (m + 1)) := (hu_mem (Fin.last m)).2
        exact ⟨le_trans (le_of_lt h0) hx.1, le_trans hx.2 (le_of_lt hlast)⟩
      have hf_deriv : ContDiffOn ℝ m (deriv f) s :=
        hf.deriv_of_isOpen hs (by norm_cast)
      obtain ⟨ξ, hξ_mem, hξ_zero⟩ := ih hm1 hf_deriv hu_mono hu_Icc hu_deriv
      refine ⟨ξ, ?_, ?_⟩
      · exact ⟨lt_trans (hu_mem 0).1 hξ_mem.1, lt_trans hξ_mem.2 (hu_mem (Fin.last m)).2⟩
      · rw [iteratedDeriv_succ']; exact hξ_zero

lemma exists_iteratedDeriv_eq_lagrange {k : ℕ} (hk : 1 ≤ k) {s : Set ℝ} (hs : IsOpen s)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f s) {t : Fin (k + 1) → ℝ} (ht_mono : StrictMono t)
    (hIcc : Set.Icc (t 0) (t (Fin.last k)) ⊆ s) :
    ∃ ξ ∈ Set.Ioo (t 0) (t (Fin.last k)),
      iteratedDeriv k f ξ =
        (k.factorial : ℝ) * ∑ i : Fin (k + 1),
          f (t i) / ∏ j ∈ Finset.univ.erase i, (t i - t j) := by
  let P : ℝ[X] := Lagrange.interpolate Finset.univ t (f ∘ t)
  have hP_deg : P.degree < ((Finset.univ : Finset (Fin (k + 1))).card : WithBot ℕ) :=
    Lagrange.degree_interpolate_lt _ (ht_mono.injective.injOn)
  have hcard : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := Finset.card_fin (k + 1)
  rw [hcard] at hP_deg
  let g : ℝ → ℝ := fun x => f x - P.eval x
  have hP_cont : ContDiff ℝ k (fun x : ℝ => P.eval x) := by
    simpa [Polynomial.aeval_def] using P.contDiff_aeval (R := ℝ) (𝕜 := ℝ) (k : WithTop ℕ∞)
  have hg_cont : ContDiffOn ℝ k g s := hf.sub hP_cont.contDiffOn
  have hg_zero : ∀ i, g (t i) = 0 := by
    intro i
    simp only [g, P]
    rw [Lagrange.eval_interpolate_at_node (f ∘ t) (ht_mono.injective.injOn) (Finset.mem_univ i)]
    simp
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ := rolle_iteratedDeriv hk hs hg_cont ht_mono hIcc hg_zero
  refine ⟨ξ, hξ_mem, ?_⟩
  have hξs : ξ ∈ s := hIcc ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩
  have h_eq : iteratedDeriv k g ξ = iteratedDeriv k f ξ - iteratedDeriv k (fun x => P.eval x) ξ := by
    have hf_at : ContDiffAt ℝ k f ξ := hf.contDiffAt (hs.mem_nhds hξs)
    have hP_at : ContDiffAt ℝ k (fun x => P.eval x) ξ := hP_cont.contDiffAt
    change iteratedDeriv k (f - fun x => P.eval x) ξ = _
    exact iteratedDeriv_sub hf_at hP_at
  rw [h_eq, sub_eq_zero] at hξ_zero
  rw [hξ_zero, iteratedDeriv_eval_poly, iterate_derivative_eval_of_degree_lt]
  · have hcoeff : P.coeff k = ∑ i : Fin (k + 1), f (t i) / ∏ j ∈ Finset.univ.erase i, (t i - t j) := by
      have h1 := Lagrange.coeff_eq_sum (s := Finset.univ) (ht_mono.injective.injOn)
        (P := P) (by rwa [hcard])
      simp only [hcard, Nat.add_sub_cancel] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Lagrange.eval_interpolate_at_node (f ∘ t) (ht_mono.injective.injOn) (Finset.mem_univ i)]
      rfl
    rw [hcoeff]
  · exact hP_deg

lemma contDiffOn_iteratedDeriv_of_isOpen {k m : ℕ} {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((k + m : ℕ) : WithTop ℕ∞) f s) :
    ContDiffOn ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) s := by
  induction k generalizing f with
  | zero => simpa using hf
  | succ k ih =>
    have hf' : ContDiffOn ℝ ((k + m : ℕ) : WithTop ℕ∞) (deriv f) s := by
      refine hf.deriv_of_isOpen hs (m := ((k + m : ℕ) : WithTop ℕ∞)) ?_
      exact_mod_cast (by omega : k + m + 1 ≤ k + 1 + m)
    have heq : Set.EqOn (iteratedDeriv (k + 1) f) (iteratedDeriv k (deriv f)) s := by
      intro x _
      exact congrFun iteratedDeriv_succ' x
    exact (ih hf').congr heq

lemma sign_const_of_continuousOn_ne_zero {T : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioi T)) (hne : ∀ t > T, g t ≠ 0) :
    (∀ t > T, 0 < g t) ∨ (∀ t > T, g t < 0) := by
  by_contra h
  push Not at h
  obtain ⟨⟨a, ha, ha_le⟩, ⟨b, hb, hb_ge⟩⟩ := h
  have ha_lt : g a < 0 := lt_of_le_of_ne ha_le (hne a ha)
  have hb_gt : 0 < g b := lt_of_le_of_ne hb_ge (hne b hb).symm
  have hsub : Set.uIcc a b ⊆ Set.Ioi T := by
    intro x hx
    exact lt_of_lt_of_le (lt_min ha hb) hx.1
  have h0 : (0 : ℝ) ∈ Set.Icc (g a) (g b) := ⟨le_of_lt ha_lt, le_of_lt hb_gt⟩
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    intermediate_value_uIcc (hg.mono hsub) (Set.Icc_subset_uIcc h0)
  exact hne c (hsub hc_mem) hc_eq

lemma taylor_growth_contradiction {T₀ Tstar : ℝ} {M : ℕ} {f : ℝ → ℝ}
    (hT₀ : 0 ≤ T₀) (hTstar : T₀ ≤ Tstar)
    (hf : ContDiffOn ℝ ((M + 2 : ℕ) : WithTop ℕ∞) f (Set.Ioi T₀))
    (hne1 : ∀ t > Tstar, iteratedDeriv (M + 1) f t ≠ 0)
    (hne2 : ∀ t > Tstar, iteratedDeriv (M + 2) f t ≠ 0)
    {C : ℝ} (hC : 0 < C) (hbound : ∀ t > Tstar, |f t| ≤ C * t ^ M) :
    Filter.Tendsto (iteratedDeriv (M + 1) f) Filter.atTop (nhds 0) := by
  let g : ℝ → ℝ := iteratedDeriv (M + 1) f
  have hg_cont1 : ContDiffOn ℝ (1 : WithTop ℕ∞) g (Set.Ioi T₀) :=
    contDiffOn_iteratedDeriv_of_isOpen (k := M + 1) (m := 1) isOpen_Ioi hf
  have hg_deriv : ∀ t > T₀, deriv g t = iteratedDeriv (M + 2) f t := by
    intro t _
    rw [show M + 2 = (M + 1) + 1 by rfl, iteratedDeriv_succ]
  have hdg_cont : ContinuousOn (deriv g) (Set.Ioi T₀) := by
    have hf2 : ContDiffOn ℝ (((M + 2) + 0 : ℕ) : WithTop ℕ∞) f (Set.Ioi T₀) := hf
    have h2 : ContDiffOn ℝ (0 : WithTop ℕ∞) (iteratedDeriv (M + 2) f) (Set.Ioi T₀) :=
      contDiffOn_iteratedDeriv_of_isOpen (k := M + 2) (m := 0) isOpen_Ioi hf2
    exact h2.continuousOn.congr fun t ht => hg_deriv t ht
  have hIoi_sub : Set.Ioi Tstar ⊆ Set.Ioi T₀ := fun _ ht => lt_of_le_of_lt hTstar ht
  have hg_sign := sign_const_of_continuousOn_ne_zero (hg_cont1.continuousOn.mono hIoi_sub) hne1
  have hdg_sign := sign_const_of_continuousOn_ne_zero (hdg_cont.mono hIoi_sub)
    (fun t ht => by rw [hg_deriv t (hIoi_sub ht)]; exact hne2 t ht)
  by_contra hnot
  have hex_c : ∃ c > 0, ∃ T₁ > Tstar, ∀ t ≥ T₁, c ≤ |g t| := by
    have hdiff_Ioi : ∀ x ∈ Set.Ioi Tstar, DifferentiableAt ℝ g x := fun x hx =>
      (hg_cont1.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds (hIoi_sub hx))
    rcases hdg_sign with hdg_pos | hdg_neg
    · have hmono : MonotoneOn g (Set.Ioi Tstar) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioi Tstar)
        · exact hg_cont1.continuousOn.mono hIoi_sub
        · exact fun x hx => (hdiff_Ioi x (interior_subset hx)).differentiableWithinAt
        · exact fun x hx => le_of_lt (hdg_pos x (interior_subset hx))
      rcases hg_sign with hg_pos | hg_neg
      · refine ⟨g (Tstar + 1), hg_pos _ (by linarith), Tstar + 1, by linarith, fun t ht => ?_⟩
        have ht1 : Tstar + 1 ∈ Set.Ioi Tstar := show Tstar < Tstar + 1 by linarith
        have ht2 : t ∈ Set.Ioi Tstar := show Tstar < t by linarith
        have hle := hmono ht1 ht2 ht
        rw [abs_of_pos (hg_pos t ht2)]
        exact hle
      · have hex : ∃ c > 0, ∀ t > Tstar, g t ≤ -c := by
          by_contra hc
          push Not at hc
          apply hnot
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨t₀, ht₀, ht₀_gt⟩ := hc ε hε
          refine ⟨t₀, fun t ht => ?_⟩
          have ht_gt : Tstar < t := lt_of_lt_of_le ht₀ ht
          have hle := hmono ht₀ ht_gt ht
          rw [Real.dist_eq, sub_zero, abs_of_neg (hg_neg t ht_gt)]
          linarith [hg_neg t ht_gt]
        obtain ⟨c, hc, hle⟩ := hex
        refine ⟨c, hc, Tstar + 1, by linarith, fun t ht => ?_⟩
        have ht_gt : Tstar < t := by linarith
        rw [abs_of_neg (hg_neg t ht_gt)]
        linarith [hle t ht_gt]
    · have hanti : AntitoneOn g (Set.Ioi Tstar) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ioi Tstar)
        · exact hg_cont1.continuousOn.mono hIoi_sub
        · exact fun x hx => (hdiff_Ioi x (interior_subset hx)).differentiableWithinAt
        · exact fun x hx => le_of_lt (hdg_neg x (interior_subset hx))
      rcases hg_sign with hg_pos | hg_neg
      · have hex : ∃ c > 0, ∀ t > Tstar, c ≤ g t := by
          by_contra hc
          push Not at hc
          apply hnot
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨t₀, ht₀, ht₀_lt⟩ := hc ε hε
          refine ⟨t₀, fun t ht => ?_⟩
          have ht_gt : Tstar < t := lt_of_lt_of_le ht₀ ht
          have hle := hanti ht₀ ht_gt ht
          rw [Real.dist_eq, sub_zero, abs_of_pos (hg_pos t ht_gt)]
          linarith
        obtain ⟨c, hc, hle⟩ := hex
        refine ⟨c, hc, Tstar + 1, by linarith, fun t ht => ?_⟩
        have ht_gt : Tstar < t := by linarith
        rw [abs_of_pos (hg_pos t ht_gt)]
        exact hle t ht_gt
      · refine ⟨-g (Tstar + 1), by linarith [hg_neg (Tstar + 1) (by linarith)], Tstar + 1,
          by linarith, fun t ht => ?_⟩
        have ht1 : Tstar + 1 ∈ Set.Ioi Tstar := show Tstar < Tstar + 1 by linarith
        have ht_gt : Tstar < t := by linarith
        have hle := hanti ht1 ht_gt ht
        rw [abs_of_neg (hg_neg t ht_gt)]
        linarith
  obtain ⟨c, hc, T₁, hT₁, hc_bound⟩ := hex_c
  have hT₁_pos : 0 < T₁ := by linarith
  have hT₁_mem : T₁ ∈ Set.Ioi T₀ := lt_of_le_of_lt hTstar hT₁
  let A : ℝ := ∑ k ∈ Finset.range (M + 1), (k.factorial : ℝ)⁻¹ * |iteratedDeriv k f T₁|
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun k _ => by positivity
  let t : ℝ := max (max (2 * T₁) 1) (2 ^ (M + 1) * ((M + 1).factorial : ℝ) * (C + A + 1) / c)
  have ht_ge_2T1 : 2 * T₁ ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
  have ht_ge_1 : 1 ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  have ht_gt_T1 : T₁ < t := by linarith
  have h_uIcc : Set.uIcc T₁ t ⊆ Set.Ioi T₀ := by
    intro x hx
    rw [Set.uIcc_of_le (le_of_lt ht_gt_T1)] at hx
    exact lt_of_lt_of_le hT₁_mem hx.1
  have hf_tay : ContDiffOn ℝ (M + 1) f (Set.uIcc T₁ t) :=
    (hf.of_le (by norm_cast; omega)).mono h_uIcc
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (ne_of_lt ht_gt_T1) hf_tay
  rw [Set.uIoo_of_le (le_of_lt ht_gt_T1)] at hξ_mem
  have hξ_ge : T₁ ≤ ξ := le_of_lt hξ_mem.1
  have h_rem_lower : c * (t - T₁) ^ (M + 1) / ((M + 1).factorial : ℝ) ≤
      |f t - taylorWithinEval f M (Set.uIcc T₁ t) T₁ t| := by
    rw [hξ_eq, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((M + 1).factorial : ℝ)),
      abs_pow, abs_of_pos (sub_pos.mpr ht_gt_T1)]
    have h1 : c ≤ |g ξ| := hc_bound ξ hξ_ge
    change c ≤ |iteratedDeriv (M + 1) f ξ| at h1
    gcongr
  have h_tay_bound : |taylorWithinEval f M (Set.uIcc T₁ t) T₁ t| ≤ A * t ^ M := by
    rw [taylor_within_apply]
    calc |∑ k ∈ Finset.range (M + 1),
            ((k.factorial : ℝ)⁻¹ * (t - T₁) ^ k) • iteratedDerivWithin k f (Set.uIcc T₁ t) T₁|
        ≤ ∑ k ∈ Finset.range (M + 1),
            |((k.factorial : ℝ)⁻¹ * (t - T₁) ^ k) * iteratedDerivWithin k f (Set.uIcc T₁ t) T₁| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (M + 1),
            ((k.factorial : ℝ)⁻¹ * |iteratedDeriv k f T₁|) * t ^ M := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have h_eq_deriv : iteratedDerivWithin k f (Set.uIcc T₁ t) T₁ = iteratedDeriv k f T₁ := by
            apply iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (ne_of_lt ht_gt_T1))
            · exact (hf.of_le (by norm_cast; omega)).contDiffAt (isOpen_Ioi.mem_nhds hT₁_mem)
            · exact Set.left_mem_uIcc
          rw [h_eq_deriv, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ)⁻¹),
            abs_pow, abs_of_nonneg (sub_nonneg.mpr (le_of_lt ht_gt_T1))]
          have hpow : (t - T₁) ^ k ≤ t ^ M := by
            calc (t - T₁) ^ k ≤ t ^ k := pow_le_pow_left₀ (sub_nonneg.mpr (le_of_lt ht_gt_T1)) (by linarith) k
              _ ≤ t ^ M := pow_le_pow_right₀ ht_ge_1 hk_le
          calc (k.factorial : ℝ)⁻¹ * (t - T₁) ^ k * |iteratedDeriv k f T₁|
              = ((k.factorial : ℝ)⁻¹ * |iteratedDeriv k f T₁|) * (t - T₁) ^ k := by ring
            _ ≤ ((k.factorial : ℝ)⁻¹ * |iteratedDeriv k f T₁|) * t ^ M := by gcongr
      _ = A * t ^ M := by rw [← Finset.sum_mul]
  have h_ft_bound : |f t| ≤ C * t ^ M := hbound t (lt_trans hT₁ ht_gt_T1)
  have h_upper : |f t - taylorWithinEval f M (Set.uIcc T₁ t) T₁ t| ≤ (C + A) * t ^ M := by
    calc |f t - taylorWithinEval f M (Set.uIcc T₁ t) T₁ t|
        ≤ |f t| + |taylorWithinEval f M (Set.uIcc T₁ t) T₁ t| := abs_sub _ _
      _ ≤ C * t ^ M + A * t ^ M := add_le_add h_ft_bound h_tay_bound
      _ = (C + A) * t ^ M := by ring
  have h_half : t / 2 ≤ t - T₁ := by linarith
  have h_pow_half : t ^ (M + 1) / 2 ^ (M + 1) ≤ (t - T₁) ^ (M + 1) := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (by linarith) h_half (M + 1)
  have h_t_ge_ratio : 2 ^ (M + 1) * ((M + 1).factorial : ℝ) * (C + A + 1) / c ≤ t := le_max_right _ _
  have h_big : (C + A + 1) * t ^ M ≤ c * (t ^ (M + 1) / 2 ^ (M + 1)) / ((M + 1).factorial : ℝ) := by
    have h1 : 2 ^ (M + 1) * ((M + 1).factorial : ℝ) * (C + A + 1) ≤ c * t := by
      linarith [(div_le_iff₀ hc).mp h_t_ge_ratio]
    have h2 : (C + A + 1) ≤ c * t / (2 ^ (M + 1) * ((M + 1).factorial : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    calc (C + A + 1) * t ^ M
        ≤ (c * t / (2 ^ (M + 1) * ((M + 1).factorial : ℝ))) * t ^ M := by gcongr
      _ = c * (t ^ (M + 1) / 2 ^ (M + 1)) / ((M + 1).factorial : ℝ) := by
          rw [pow_succ]; ring
  have h_chain : c * (t ^ (M + 1) / 2 ^ (M + 1)) / ((M + 1).factorial : ℝ) ≤ (C + A) * t ^ M := by
    calc c * (t ^ (M + 1) / 2 ^ (M + 1)) / ((M + 1).factorial : ℝ)
        ≤ c * (t - T₁) ^ (M + 1) / ((M + 1).factorial : ℝ) := by gcongr
      _ ≤ |f t - taylorWithinEval f M (Set.uIcc T₁ t) T₁ t| := h_rem_lower
      _ ≤ (C + A) * t ^ M := h_upper
  have htM_pos : 0 < t ^ M := pow_pos (by linarith) M
  linarith [le_trans h_big h_chain]

end CalculusHelpers

section BivariateAlgebra

noncomputable def dX {R : Type*} [CommRing R] (p : R[X][Y]) : R[X][Y] :=
  p.sum fun n a => monomial n (Polynomial.derivative a)

lemma dX_add {R : Type*} [CommRing R] (p q : R[X][Y]) : dX (p + q) = dX p + dX q := by
  dsimp [dX]
  refine Polynomial.sum_add_index p q _ (fun _ => by simp) (fun _ _ _ => ?_)
  simp [derivative_add, ← C_mul_X_pow_eq_monomial, add_mul]

lemma dX_monomial {R : Type*} [CommRing R] (n : ℕ) (a : R[X]) :
    dX (monomial n a) = monomial n (Polynomial.derivative a) := by
  simp [dX, Polynomial.sum_monomial_index]

lemma dX_evalEval_eq {R : Type*} [CommRing R] (p : R[X][Y]) (x y : R) :
    (dX p).evalEval x y = ∑ n ∈ p.support, (Polynomial.derivative (p.coeff n)).eval x * y ^ n := by
  simp only [dX, Polynomial.sum, evalEval_finsetSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [evalEval, eval_monomial]

lemma evalEval_eq_sum_support {R : Type*} [CommRing R] (p : R[X][Y]) (x y : R) :
    p.evalEval x y = ∑ n ∈ p.support, (p.coeff n).eval x * y ^ n := by
  conv_lhs => rw [p.as_sum_support]
  simp only [evalEval_finsetSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [evalEval, eval_monomial]

lemma hasDerivAt_evalEval_fst (p : ℝ[X][Y]) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => p.evalEval t y) ((dX p).evalEval x y) x := by
  have heq : (fun t : ℝ => p.evalEval t y) =
      fun t : ℝ => ∑ n ∈ p.support, (p.coeff n).eval t * y ^ n := by
    ext t; exact evalEval_eq_sum_support p t y
  rw [heq, dX_evalEval_eq]
  exact HasDerivAt.fun_sum fun n _ => ((p.coeff n).hasDerivAt x).mul_const (y ^ n)

lemma hasDerivAt_evalEval_snd (p : ℝ[X][Y]) (x y : ℝ) :
    HasDerivAt (fun u : ℝ => p.evalEval x u) ((derivative p).evalEval x y) y := by
  have heq : (fun u : ℝ => p.evalEval x u) = fun u : ℝ => (p.map (evalRingHom x)).eval u := by
    ext u; exact (map_evalRingHom_eval x u p).symm
  rw [heq, ← map_evalRingHom_eval x y (derivative p), ← derivative_map]
  exact (p.map (evalRingHom x)).hasDerivAt y

lemma hasDerivAt_evalEval_comp (p : ℝ[X][Y]) {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => p.evalEval t (f t))
      ((dX p).evalEval x (f x) + (derivative p).evalEval x (f x) * f') x := by
  have heq : (fun t : ℝ => p.evalEval t (f t)) =
      fun t : ℝ => ∑ n ∈ p.support, (p.coeff n).eval t * (f t) ^ n := by
    ext t; exact evalEval_eq_sum_support p t (f t)
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ => ∑ n ∈ p.support, (p.coeff n).eval t * (f t) ^ n)
      (∑ n ∈ p.support,
        ((derivative (p.coeff n)).eval x * (f x) ^ n +
          (p.coeff n).eval x * (↑n * (f x) ^ (n - 1) * f'))) x :=
    HasDerivAt.fun_sum fun n _ => ((p.coeff n).hasDerivAt x).mul (hf.pow n)
  refine hd.congr_deriv ?_
  rw [Finset.sum_add_distrib, ← dX_evalEval_eq]
  congr 1
  have h_der : (derivative p).evalEval x (f x) =
      ∑ n ∈ p.support, (p.coeff n).eval x * (↑n * (f x) ^ (n - 1)) := by
    conv_lhs => rw [p.as_sum_support]
    simp only [derivative_sum, evalEval_finsetSum, derivative_monomial]
    refine Finset.sum_congr rfl fun n _ => ?_
    cases n with
    | zero => simp
    | succ m =>
      simp only [evalEval, eval_monomial, eval_C, eval_mul, eval_natCast, eval_pow,
        Nat.add_sub_cancel]
      ring
  rw [h_der, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => by ring

noncomputable def N_seq (Q : ℚ[X][Y]) : ℕ → ℚ[X][Y]
  | 0 => Y
  | n + 1 =>
    (dX (N_seq Q n) * derivative Q - derivative (N_seq Q n) * dX Q) * derivative Q -
      C (C (2 * (n : ℚ))) * N_seq Q n *
        (dX (derivative Q) * derivative Q - derivative (derivative Q) * dX Q)

lemma map_evalEval_Q_R (p : ℚ[X][Y]) (x y : ℚ) :
    (p.map (mapRingHom (algebraMap ℚ ℝ))).evalEval (x : ℝ) (y : ℝ) =
      ((Polynomial.evalEval x y p : ℚ) : ℝ) := by
  have h := map_mapRingHom_evalEval (algebraMap ℚ ℝ) p x y
  have h1 : algebraMap ℚ ℝ x = (x : ℝ) := eq_ratCast _ _
  have h2 : algebraMap ℚ ℝ y = (y : ℝ) := eq_ratCast _ _
  have h3 : algebraMap ℚ ℝ (Polynomial.evalEval x y p) = ((Polynomial.evalEval x y p : ℚ) : ℝ) :=
    eq_ratCast _ _
  rwa [h1, h2, h3] at h

lemma map_dX {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X][Y]) :
    dX (p.map (mapRingHom f)) = (dX p).map (mapRingHom f) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, dX_add, hp, hq, dX_add, Polynomial.map_add]
  | monomial n a => simp [dX_monomial, Polynomial.map_monomial, derivative_map]

lemma abs_le_of_monic_eval_eq_zero {p : ℝ[X]} (hp : p.Monic) {y : ℝ} (hy : p.eval y = 0) :
    |y| ≤ 1 + ∑ i ∈ Finset.range p.natDegree, |p.coeff i| := by
  by_cases hy1 : |y| ≤ 1
  · have hnonneg : 0 ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · push Not at hy1
    have hy0 : 0 < |y| := by linarith
    have hd : p.natDegree ≠ 0 := by
      intro hd0
      have hlc : p.coeff 0 = 1 := by simpa [hd0] using hp.coeff_natDegree
      have h1 : p = 1 := by
        rw [eq_C_of_natDegree_eq_zero hd0, hlc, map_one]
      rw [h1, eval_one] at hy
      exact one_ne_zero hy
    have hpow : y ^ p.natDegree = - ∑ i ∈ Finset.range p.natDegree, p.coeff i * y ^ i := by
      have hev : p.eval y = y ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, p.coeff i * y ^ i := by
        rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, add_comm]
      linarith
    have hle : |y| ^ p.natDegree ≤ (∑ i ∈ Finset.range p.natDegree, |p.coeff i|) * |y| ^ (p.natDegree - 1) := by
      calc |y| ^ p.natDegree = |y ^ p.natDegree| := (abs_pow y p.natDegree).symm
        _ = |∑ i ∈ Finset.range p.natDegree, p.coeff i * y ^ i| := by rw [hpow, abs_neg]
        _ ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i * y ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * |y| ^ (p.natDegree - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ p.natDegree - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
            rw [abs_mul, abs_pow]
            gcongr
            exact le_of_lt hy1
        _ = (∑ i ∈ Finset.range p.natDegree, |p.coeff i|) * |y| ^ (p.natDegree - 1) :=
            (Finset.sum_mul _ _ _).symm
    have hpow_pos : 0 < |y| ^ (p.natDegree - 1) := pow_pos hy0 _
    have hmul : |y| * |y| ^ (p.natDegree - 1) = |y| ^ p.natDegree := by
      conv_rhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hd), pow_succ']
    rw [← hmul] at hle
    have hle' : |y| ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i| :=
      le_of_mul_le_mul_right hle hpow_pos
    linarith

end BivariateAlgebra

section RootBranches

lemma evalEval_sub_near (p : ℝ[X][Y]) (t₀ B : ℝ) (hB : 0 ≤ B) (η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, ∀ t, |t - t₀| < δ → ∀ y ∈ Set.Icc (-B) B,
      |p.evalEval t y - p.evalEval t₀ y| < η := by
  have hterm : ∀ n ∈ p.support, ∃ δ_n > 0, ∀ t, |t - t₀| < δ_n →
      |(p.coeff n).eval t - (p.coeff n).eval t₀| * B ^ n < η / (p.support.card + 1) := by
    intro n _
    have hcont : ContinuousAt (fun t => (p.coeff n).eval t) t₀ := (p.coeff n).continuous.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    have hBn_pos : 0 < B ^ n + 1 := by positivity
    obtain ⟨δ_n, hδn_pos, hδn⟩ := hcont (η / ((p.support.card + 1) * (B ^ n + 1))) (by positivity)
    refine ⟨δ_n, hδn_pos, fun t ht => ?_⟩
    have h1 := hδn (by simpa [Real.dist_eq] using ht)
    rw [Real.dist_eq] at h1
    calc |(p.coeff n).eval t - (p.coeff n).eval t₀| * B ^ n
        ≤ |(p.coeff n).eval t - (p.coeff n).eval t₀| * (B ^ n + 1) := by gcongr; linarith
      _ < (η / ((p.support.card + 1) * (B ^ n + 1))) * (B ^ n + 1) := by gcongr
      _ = η / (p.support.card + 1) := by field_simp
  by_cases hs : p.support.Nonempty
  · choose δf hδf_pos hδf using fun n (hn : n ∈ p.support) => hterm n hn
    let δ : ℝ := Finset.univ.inf' (by
      obtain ⟨n, hn⟩ := hs
      exact ⟨⟨n, hn⟩, Finset.mem_univ _⟩) (fun x : p.support => δf x.1 x.2)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro x _
      exact hδf_pos x.1 x.2
    refine ⟨δ, hδ_pos, fun t ht y hy => ?_⟩
    rw [evalEval_eq_sum_support, evalEval_eq_sum_support, ← Finset.sum_sub_distrib]
    calc |∑ n ∈ p.support, ((p.coeff n).eval t * y ^ n - (p.coeff n).eval t₀ * y ^ n)|
        ≤ ∑ n ∈ p.support, |(p.coeff n).eval t * y ^ n - (p.coeff n).eval t₀ * y ^ n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ p.support, |(p.coeff n).eval t - (p.coeff n).eval t₀| * |y| ^ n := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← sub_mul, abs_mul, abs_pow]
      _ ≤ ∑ n ∈ p.support, |(p.coeff n).eval t - (p.coeff n).eval t₀| * B ^ n := by
          refine Finset.sum_le_sum fun n _ => ?_
          gcongr
          exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
      _ < ∑ _n ∈ p.support, (η / (p.support.card + 1)) := by
          refine Finset.sum_lt_sum_of_nonempty hs fun n hn => ?_
          have hδ_le : δ ≤ δf n hn := Finset.inf'_le _ (Finset.mem_univ (⟨n, hn⟩ : p.support))
          exact hδf n hn t (lt_of_lt_of_le ht hδ_le)
      _ = (p.support.card : ℝ) * (η / (p.support.card + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ < η := by
          have hpos : (0 : ℝ) < p.support.card + 1 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    refine ⟨1, one_pos, fun t _ y _ => ?_⟩
    rw [evalEval_eq_sum_support, evalEval_eq_sum_support, hs]
    simpa using hη

lemma root_neighborhood_of_sep (Q : ℝ[X][Y]) (hQ : Q.Monic) (t₀ : ℝ)
    (hsep : ∀ y : ℝ, Q.evalEval t₀ y = 0 → (derivative Q).evalEval t₀ y ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, |t - t₀| < δ →
      (Q.map (evalRingHom t)).roots.toFinset.card = (Q.map (evalRingHom t₀)).roots.toFinset.card ∧
      ∀ hcard : (Q.map (evalRingHom t)).roots.toFinset.card = (Q.map (evalRingHom t₀)).roots.toFinset.card,
      ∀ i : Fin (Q.map (evalRingHom t₀)).roots.toFinset.card,
        |(Q.map (evalRingHom t)).roots.toFinset.orderEmbOfFin hcard i -
         (Q.map (evalRingHom t₀)).roots.toFinset.orderEmbOfFin rfl i| < ε := by
  let Qat : ℝ → ℝ[X] := fun t => Q.map (evalRingHom t)
  have hQat_monic : ∀ t, (Qat t).Monic := fun t => hQ.map _
  have hQat_ne : ∀ t, Qat t ≠ 0 := fun t => (hQat_monic t).ne_zero
  have hQat_deg : ∀ t, (Qat t).natDegree = Q.natDegree := fun t => hQ.natDegree_map _
  have heval_Qat : ∀ t y, (Qat t).eval y = Q.evalEval t y := fun t y => map_evalRingHom_eval t y Q
  have hd_Qat : ∀ t y, (derivative (Qat t)).eval y = (derivative Q).evalEval t y := by
    intro t y
    rw [← map_evalRingHom_eval t y (derivative Q), ← derivative_map]
  have hex_B : ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1), ∀ y, Q.evalEval t y = 0 → |y| ≤ B := by
    have hcont_sum : ContinuousOn (fun t => 1 + ∑ i ∈ Finset.range Q.natDegree, |(Q.coeff i).eval t|)
        (Set.Icc (t₀ - 1) (t₀ + 1)) := by
      refine continuousOn_const.add (continuousOn_finset_sum _ fun i _ => ?_)
      exact (Q.coeff i).continuous.abs.continuousOn
    obtain ⟨t_m, _, ht_m⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (by linarith : t₀ - 1 ≤ t₀ + 1)) hcont_sum
    refine ⟨1 + ∑ i ∈ Finset.range Q.natDegree, |(Q.coeff i).eval t_m|, ?_, ?_⟩
    · have : 0 ≤ ∑ i ∈ Finset.range Q.natDegree, |(Q.coeff i).eval t_m| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    · intro t ht y hy
      rw [← heval_Qat] at hy
      have h1 := abs_le_of_monic_eval_eq_zero (hQat_monic t) hy
      rw [hQat_deg] at h1
      have h2 : 1 + ∑ i ∈ Finset.range Q.natDegree, |(Qat t).coeff i| =
          1 + ∑ i ∈ Finset.range Q.natDegree, |(Q.coeff i).eval t| := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Qat]
      rw [h2] at h1
      exact le_trans h1 (ht_m ht)
  obtain ⟨B, hB1, hB_bound⟩ := hex_B
  let S₀ := (Qat t₀).roots.toFinset
  let r := S₀.card
  let ys := S₀.orderEmbOfFin rfl
  have hys_root : ∀ i : Fin r, Q.evalEval t₀ (ys i) = 0 := by
    intro i
    rw [← heval_Qat]
    have hmem : ys i ∈ S₀ := Finset.orderEmbOfFin_mem S₀ rfl i
    rw [Multiset.mem_toFinset, mem_roots (hQat_ne t₀)] at hmem
    exact hmem
  have hys_B : ∀ i : Fin r, |ys i| ≤ B :=
    fun i => hB_bound t₀ ⟨by linarith, by linarith⟩ (ys i) (hys_root i)
  have hys_sep : ∀ i : Fin r, (derivative Q).evalEval t₀ (ys i) ≠ 0 :=
    fun i => hsep (ys i) (hys_root i)
  have hex_eps1 : ∃ ε₁ > 0, ε₁ ≤ ε ∧ ε₁ ≤ 1 ∧
      (∀ i j : Fin r, i ≠ j → 2 * ε₁ < |ys i - ys j|) ∧
      (∃ c₀ > 0, ∀ i : Fin r, ∀ y ∈ Set.Icc (ys i - ε₁) (ys i + ε₁),
        c₀ ≤ |(derivative Q).evalEval t₀ y|) ∧
      (∀ i : Fin r, Q.evalEval t₀ (ys i - ε₁) * Q.evalEval t₀ (ys i + ε₁) < 0) := by
    by_cases hr : r = 0
    · refine ⟨min ε 1, by positivity, min_le_left _ _, min_le_right _ _,
        fun i => (hr ▸ i).elim0, ⟨1, one_pos, fun i => (hr ▸ i).elim0⟩,
        fun i => (hr ▸ i).elim0⟩
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
      have h_each : ∀ i : Fin r, ∃ ε_i > 0, ∃ c_i > 0,
          (∀ y ∈ Set.Icc (ys i - ε_i) (ys i + ε_i), c_i ≤ |(derivative Q).evalEval t₀ y|) ∧
          (∀ e ∈ Set.Ioo 0 ε_i, Q.evalEval t₀ (ys i - e) * Q.evalEval t₀ (ys i + e) < 0) := by
        intro i
        let d_i := (derivative Q).evalEval t₀ (ys i)
        have hd_ne : d_i ≠ 0 := hys_sep i
        have hcont_d : Continuous (fun y => |(derivative Q).evalEval t₀ y|) := by
          have : (fun y => |(derivative Q).evalEval t₀ y|) = fun y => |(derivative (Qat t₀)).eval y| := by
            ext y; rw [hd_Qat]
          rw [this]
          exact (derivative (Qat t₀)).continuous.abs
        have htend_d := hcont_d.continuousAt (x := ys i)
        rw [Metric.continuousAt_iff] at htend_d
        obtain ⟨δ_d, hδd_pos, hδd⟩ := htend_d (|d_i| / 2) (by positivity)
        have hhas := hasDerivAt_evalEval_snd Q t₀ (ys i)
        rw [hasDerivAt_iff_tendsto_slope_zero] at hhas
        rw [Metric.tendsto_nhdsWithin_nhds] at hhas
        obtain ⟨δ_s, hδs_pos, hδs⟩ := hhas (|d_i| / 2) (by positivity)
        refine ⟨(min δ_d δ_s) / 2, by positivity, |d_i| / 2, by positivity, ?_, ?_⟩
        · intro y hy
          have hdist : dist y (ys i) < δ_d := by
            rw [Real.dist_eq, abs_lt]
            have hmin_d : min δ_d δ_s ≤ δ_d := min_le_left δ_d δ_s
            have hmin_pos : 0 < min δ_d δ_s := lt_min hδd_pos hδs_pos
            constructor <;> linarith [hy.1, hy.2, hmin_d, hmin_pos]
          have h1 := hδd hdist
          rw [Real.dist_eq] at h1
          have h1' : -(|d_i| / 2) < |(derivative Q).evalEval t₀ y| - |d_i| := by
            simpa only [d_i] using (abs_lt.mp h1).1
          linarith
        · intro e he
          have he_pos : 0 < e := he.1
          have he_lt : e < δ_s :=
            lt_of_lt_of_le he.2 (le_trans (half_le_self (by positivity)) (min_le_right δ_d δ_s))
          have hpos_mem : e ∈ ({0}ᶜ : Set ℝ) := ne_of_gt he_pos
          have hneg_mem : (-e) ∈ ({0}ᶜ : Set ℝ) := ne_of_lt (neg_lt_zero.mpr he_pos)
          have hpos_dist : dist e 0 < δ_s := by simpa [Real.dist_eq, abs_of_pos he_pos] using he_lt
          have hneg_dist : dist (-e) 0 < δ_s := by simpa [Real.dist_eq, abs_of_pos he_pos] using he_lt
          have hp := hδs hpos_mem hpos_dist
          have hn := hδs hneg_mem hneg_dist
          simp only [slope, vsub_eq_sub, smul_eq_mul, hys_root i, sub_zero, zero_add] at hp hn
          rw [Real.dist_eq] at hp hn
          have hp_lt := abs_lt.mp hp
          have hn_lt := abs_lt.mp hn
          rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
          · have habs : |d_i| = -d_i := abs_of_neg hd_neg
            have h1 : e⁻¹ * Q.evalEval t₀ (ys i + e) < d_i / 2 := by linarith
            have h2 : (-e)⁻¹ * Q.evalEval t₀ (ys i + -e) < d_i / 2 := by linarith
            have hq1 : Q.evalEval t₀ (ys i + e) < 0 := by nlinarith [inv_pos.mpr he_pos]
            have hq2 : 0 < Q.evalEval t₀ (ys i - e) := by
              have : (-e)⁻¹ = - e⁻¹ := by ring
              rw [this] at h2
              rw [sub_eq_add_neg]
              nlinarith [inv_pos.mpr he_pos]
            exact mul_neg_of_pos_of_neg hq2 hq1
          · have habs : |d_i| = d_i := abs_of_pos hd_pos
            have h1 : d_i / 2 < e⁻¹ * Q.evalEval t₀ (ys i + e) := by linarith
            have h2 : d_i / 2 < (-e)⁻¹ * Q.evalEval t₀ (ys i + -e) := by linarith
            have hq1 : 0 < Q.evalEval t₀ (ys i + e) := by nlinarith [inv_pos.mpr he_pos]
            have hq2 : Q.evalEval t₀ (ys i - e) < 0 := by
              have : (-e)⁻¹ = - e⁻¹ := by ring
              rw [this] at h2
              rw [sub_eq_add_neg]
              nlinarith [inv_pos.mpr he_pos]
            exact mul_neg_of_neg_of_pos hq2 hq1
      choose εf hεf_pos cf hcf_pos hcf_bound hεf_sign using h_each
      let i₀ : Fin r := ⟨0, hr_pos⟩
      let pair_dist : ℝ := if h : ∃ i j : Fin r, i ≠ j then
        ((Finset.univ.filter (fun p : Fin r × Fin r => p.1 ≠ p.2)).inf'
          (by obtain ⟨i, j, hij⟩ := h; exact ⟨⟨i, j⟩, by simp [hij]⟩)
          (fun p => |ys p.1 - ys p.2|)) / 3 else 1
      have hpd_pos : 0 < pair_dist := by
        dsimp [pair_dist]
        split_ifs with h
        · apply div_pos _ (by norm_num)
          rw [Finset.lt_inf'_iff]
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact abs_pos.mpr (sub_ne_zero.mpr (ys.injective.ne hp))
        · norm_num
      let ε_min : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ εf
      have hεmin_pos : 0 < ε_min := (Finset.lt_inf'_iff _).mpr fun i _ => hεf_pos i
      let c₀ : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ cf
      have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff _).mpr fun i _ => hcf_pos i
      let ε₁ : ℝ := min (min ε 1) (min pair_dist (ε_min / 2))
      have hε₁_pos : 0 < ε₁ := by positivity
      refine ⟨ε₁, hε₁_pos, le_trans (min_le_left _ _) (min_le_left _ _),
        le_trans (min_le_left _ _) (min_le_right _ _), ?_, ?_, ?_⟩
      · intro i j hij
        have h1 : ε₁ ≤ pair_dist := le_trans (min_le_right _ _) (min_le_left _ _)
        have hpd : pair_dist ≤ |ys i - ys j| / 3 := by
          dsimp [pair_dist]
          rw [dif_pos ⟨i, j, hij⟩]
          gcongr
          exact Finset.inf'_le (fun p : Fin r × Fin r => |ys p.1 - ys p.2|)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
        have hpos : 0 < |ys i - ys j| := abs_pos.mpr (sub_ne_zero.mpr (ys.injective.ne hij))
        linarith
      · refine ⟨c₀, hc₀_pos, fun i y hy => ?_⟩
        have hε₁_le : ε₁ ≤ εf i := by
          have h1 : ε₁ ≤ ε_min / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
          have h2 : ε_min ≤ εf i := Finset.inf'_le _ (Finset.mem_univ i)
          linarith
        have hc₀_le : c₀ ≤ cf i := Finset.inf'_le _ (Finset.mem_univ i)
        exact le_trans hc₀_le (hcf_bound i y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      · intro i
        have hε₁_lt : ε₁ < εf i := by
          have h1 : ε₁ ≤ ε_min / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
          have h2 : ε_min ≤ εf i := Finset.inf'_le _ (Finset.mem_univ i)
          linarith [hεf_pos i]
        exact hεf_sign i ε₁ ⟨hε₁_pos, hε₁_lt⟩
  obtain ⟨ε₁, hε₁_pos, hε₁_le, hε₁_le1, hε₁_sep, ⟨c₀, hc₀_pos, hc₀_bound⟩, hε₁_sign⟩ := hex_eps1
  let K : Set ℝ := Set.Icc (-B) B ∩ (⋃ i : Fin r, Set.Ioo (ys i - ε₁) (ys i + ε₁))ᶜ
  have hK_compact : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_compl_iff.mpr (isOpen_iUnion fun _ => isOpen_Ioo))
  have hex_m₀ : ∃ m₀ > 0, ∀ y ∈ K, m₀ ≤ |Q.evalEval t₀ y| := by
    by_cases hK : K.Nonempty
    · have hcontK : ContinuousOn (fun y => |Q.evalEval t₀ y|) K := by
        have : (fun y => |Q.evalEval t₀ y|) = fun y => |(Qat t₀).eval y| := by
          ext y; rw [heval_Qat]
        rw [this]
        exact (Qat t₀).continuous.abs.continuousOn
      obtain ⟨y_m, hy_m_mem, hy_m⟩ := hK_compact.exists_isMinOn hK hcontK
      have hm_ne : Q.evalEval t₀ y_m ≠ 0 := by
        intro hzero
        rw [← heval_Qat] at hzero
        have hmem_S₀ : y_m ∈ S₀ := by
          rw [Multiset.mem_toFinset, mem_roots (hQat_ne t₀)]
          exact hzero
        have hrange := Finset.range_orderEmbOfFin S₀ rfl
        have hmem_rng : y_m ∈ Set.range ys := by
          rw [hrange]; exact hmem_S₀
        obtain ⟨i, hi⟩ := hmem_rng
        have hy_not : y_m ∈ (⋃ j : Fin r, Set.Ioo (ys j - ε₁) (ys j + ε₁))ᶜ := hy_m_mem.2
        apply hy_not
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        rw [← hi]
        exact ⟨by linarith, by linarith⟩
      exact ⟨|Q.evalEval t₀ y_m|, abs_pos.mpr hm_ne, fun y hy => hy_m hy⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hK
      refine ⟨1, one_pos, fun y hy => ?_⟩
      rw [hK] at hy
      exact absurd hy (Set.notMem_empty y)
  obtain ⟨m₀, hm₀_pos, hm₀_bound⟩ := hex_m₀
  have hex_eta : ∃ η > 0, η ≤ m₀ / 2 ∧
      ∀ i : Fin r, η ≤ |Q.evalEval t₀ (ys i - ε₁)| ∧ η ≤ |Q.evalEval t₀ (ys i + ε₁)| := by
    by_cases hr : r = 0
    · refine ⟨m₀ / 2, by positivity, le_rfl, fun i => (hr ▸ i).elim0⟩
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
      let i₀ : Fin r := ⟨0, hr_pos⟩
      let s_left := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ (fun i => |Q.evalEval t₀ (ys i - ε₁)|)
      let s_right := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ (fun i => |Q.evalEval t₀ (ys i + ε₁)|)
      have hsl_pos : 0 < s_left := by
        dsimp only [s_left]
        refine (Finset.lt_inf'_iff _).mpr fun i _ => ?_
        exact abs_pos.mpr (left_ne_zero_of_mul (ne_of_lt (hε₁_sign i)))
      have hsr_pos : 0 < s_right := by
        dsimp only [s_right]
        refine (Finset.lt_inf'_iff _).mpr fun i _ => ?_
        exact abs_pos.mpr (right_ne_zero_of_mul (ne_of_lt (hε₁_sign i)))
      refine ⟨min (m₀ / 2) (min s_left s_right) / 2, by positivity, ?_, fun i => ?_⟩
      · exact le_trans (half_le_self (by positivity)) (min_le_left _ _)
      · have hl : min (m₀ / 2) (min s_left s_right) / 2 ≤ s_left :=
          le_trans (half_le_self (by positivity)) (le_trans (min_le_right _ _) (min_le_left _ _))
        have hr_le : min (m₀ / 2) (min s_left s_right) / 2 ≤ s_right :=
          le_trans (half_le_self (by positivity)) (le_trans (min_le_right _ _) (min_le_right _ _))
        exact ⟨le_trans hl (Finset.inf'_le _ (Finset.mem_univ i)),
          le_trans hr_le (Finset.inf'_le _ (Finset.mem_univ i))⟩
  obtain ⟨η, hη_pos, hη_m₀, hη_sign⟩ := hex_eta
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := evalEval_sub_near Q t₀ (B + 1) (by linarith) η hη_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := evalEval_sub_near (derivative Q) t₀ (B + 1) (by linarith) (c₀ / 2) (by positivity)
  refine ⟨min 1 (min δ₁ δ₂), by positivity, fun t ht => ?_⟩
  have ht_1 : |t - t₀| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_d1 : |t - t₀| < δ₁ := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_d2 : |t - t₀| < δ₂ := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_right _ _))
  have ht_Icc : t ∈ Set.Icc (t₀ - 1) (t₀ + 1) := by
    have := abs_lt.mp ht_1
    exact ⟨by linarith, by linarith⟩
  have h_uniq : ∀ i : Fin r, ∃! z ∈ Set.Ioo (ys i - ε₁) (ys i + ε₁), Q.evalEval t z = 0 := by
    intro i
    have hy_sub : Set.Icc (ys i - ε₁) (ys i + ε₁) ⊆ Set.Icc (-(B + 1)) (B + 1) := by
      intro y hy
      have hb := abs_le.mp (hys_B i)
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hl_mem : ys i - ε₁ ∈ Set.Icc (-(B + 1)) (B + 1) := hy_sub ⟨le_rfl, by linarith⟩
    have hr_mem : ys i + ε₁ ∈ Set.Icc (-(B + 1)) (B + 1) := hy_sub ⟨by linarith, le_rfl⟩
    have hdl := hδ₁ t ht_d1 (ys i - ε₁) hl_mem
    have hdr := hδ₁ t ht_d1 (ys i + ε₁) hr_mem
    have hsign_t : Q.evalEval t (ys i - ε₁) * Q.evalEval t (ys i + ε₁) < 0 := by
      have h0 := hε₁_sign i
      have hsl := (hη_sign i).1
      have hsr := (hη_sign i).2
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt h0)) with hl0 | hl0
      · have hr0 : 0 < Q.evalEval t₀ (ys i + ε₁) := by nlinarith
        rw [abs_of_neg hl0] at hsl
        rw [abs_of_pos hr0] at hsr
        have hlt1 : Q.evalEval t (ys i - ε₁) < 0 := by linarith [(abs_lt.mp hdl).2]
        have hgt1 : 0 < Q.evalEval t (ys i + ε₁) := by linarith [(abs_lt.mp hdr).1]
        exact mul_neg_of_neg_of_pos hlt1 hgt1
      · have hr0 : Q.evalEval t₀ (ys i + ε₁) < 0 := by nlinarith
        rw [abs_of_pos hl0] at hsl
        rw [abs_of_neg hr0] at hsr
        have hgt1 : 0 < Q.evalEval t (ys i - ε₁) := by linarith [(abs_lt.mp hdl).1]
        have hlt1 : Q.evalEval t (ys i + ε₁) < 0 := by linarith [(abs_lt.mp hdr).2]
        exact mul_neg_of_pos_of_neg hgt1 hlt1
    have hcont_t : ContinuousOn (fun y => Q.evalEval t y) (Set.Icc (ys i - ε₁) (ys i + ε₁)) := by
      have : (fun y => Q.evalEval t y) = fun y => (Qat t).eval y := by
        ext y; exact (heval_Qat t y).symm
      rw [this]
      exact (Qat t).continuous.continuousOn
    have hex_z : ∃ z ∈ Set.Ioo (ys i - ε₁) (ys i + ε₁), Q.evalEval t z = 0 := by
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt hsign_t)) with hl | hl
      · have hr : 0 < Q.evalEval t (ys i + ε₁) := by nlinarith
        obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc (by linarith : ys i - ε₁ ≤ ys i + ε₁)
          hcont_t ⟨le_of_lt hl, le_of_lt hr⟩
        refine ⟨z, ⟨lt_of_le_of_ne hz_mem.1 ?_, lt_of_le_of_ne hz_mem.2 ?_⟩, hz_eq⟩
        · intro heq; rw [← heq] at hz_eq; linarith
        · intro heq; rw [heq] at hz_eq; linarith
      · have hr : Q.evalEval t (ys i + ε₁) < 0 := by nlinarith
        obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' (by linarith : ys i - ε₁ ≤ ys i + ε₁)
          hcont_t ⟨le_of_lt hr, le_of_lt hl⟩
        refine ⟨z, ⟨lt_of_le_of_ne hz_mem.1 ?_, lt_of_le_of_ne hz_mem.2 ?_⟩, hz_eq⟩
        · intro heq; rw [← heq] at hz_eq; linarith
        · intro heq; rw [heq] at hz_eq; linarith
    obtain ⟨z, hz_mem, hz_eq⟩ := hex_z
    refine ⟨z, ⟨hz_mem, hz_eq⟩, fun w ⟨hw_mem, hw_eq⟩ => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hwz | hzw
    · have hsub : Set.Icc w z ⊆ Set.Icc (ys i - ε₁) (ys i + ε₁) :=
        fun x hx => ⟨le_trans (le_of_lt hw_mem.1) hx.1, le_trans hx.2 (le_of_lt hz_mem.2)⟩
      obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := exists_hasDerivAt_eq_zero hwz (hcont_t.mono hsub)
        (by rw [hw_eq, hz_eq]) (fun x _ => hasDerivAt_evalEval_snd Q t x)
      have hξ_in : ξ ∈ Set.Icc (ys i - ε₁) (ys i + ε₁) := hsub ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩
      have hd_diff := hδ₂ t ht_d2 ξ (hy_sub hξ_in)
      have hc0 := hc₀_bound i ξ hξ_in
      rw [hξ_deriv, zero_sub, abs_neg] at hd_diff
      linarith
    · have hsub : Set.Icc z w ⊆ Set.Icc (ys i - ε₁) (ys i + ε₁) :=
        fun x hx => ⟨le_trans (le_of_lt hz_mem.1) hx.1, le_trans hx.2 (le_of_lt hw_mem.2)⟩
      obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := exists_hasDerivAt_eq_zero hzw (hcont_t.mono hsub)
        (by rw [hz_eq, hw_eq]) (fun x _ => hasDerivAt_evalEval_snd Q t x)
      have hξ_in : ξ ∈ Set.Icc (ys i - ε₁) (ys i + ε₁) := hsub ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩
      have hd_diff := hδ₂ t ht_d2 ξ (hy_sub hξ_in)
      have hc0 := hc₀_bound i ξ hξ_in
      rw [hξ_deriv, zero_sub, abs_neg] at hd_diff
      linarith
  choose zs hzs_spec hzs_uniq using h_uniq
  have hzs_cover : ∀ y, y ∈ (Qat t).roots.toFinset ↔ ∃ i : Fin r, zs i = y := by
    intro y
    rw [Multiset.mem_toFinset, mem_roots (hQat_ne t), IsRoot.def, heval_Qat]
    constructor
    · intro hy
      have hyB : |y| ≤ B := hB_bound t ht_Icc y hy
      have hy_notK : y ∉ K := by
        intro hyK
        have hm := hm₀_bound y hyK
        have hd := hδ₁ t ht_d1 y ⟨by linarith [(abs_le.mp hyB).1], by linarith [(abs_le.mp hyB).2]⟩
        rw [hy, zero_sub, abs_neg] at hd
        linarith
      have hy_in_U : y ∈ ⋃ i : Fin r, Set.Ioo (ys i - ε₁) (ys i + ε₁) := by
        by_contra hnot
        exact hy_notK ⟨abs_le.mp hyB, hnot⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy_in_U
      exact ⟨i, (hzs_uniq i y ⟨hi, hy⟩).symm⟩
    · rintro ⟨i, rfl⟩
      exact (hzs_spec i).2
  have hzs_mono : StrictMono zs := by
    intro i j hij
    have hlt_ys : ys i < ys j := ys.strictMono hij
    have hsep_ij : 2 * ε₁ < |ys i - ys j| := hε₁_sep i j (ne_of_lt hij)
    have hdiff : 2 * ε₁ < ys j - ys i := by
      rwa [abs_of_neg (sub_neg.mpr hlt_ys), neg_sub] at hsep_ij
    calc zs i < ys i + ε₁ := (hzs_spec i).1.2
      _ < ys j - ε₁ := by linarith
      _ < zs j := (hzs_spec j).1.1
  have hset_eq : (Qat t).roots.toFinset = Finset.univ.image zs := by
    ext y
    rw [hzs_cover, Finset.mem_image]
    simp
  have hcard_eq : (Qat t).roots.toFinset.card = r := by
    rw [hset_eq, Finset.card_image_of_injective _ hzs_mono.injective, Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard_eq, fun hcard i => ?_⟩
  have hzs_eq : zs = (Qat t).roots.toFinset.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard (fun j => (hzs_cover (zs j)).mpr ⟨j, rfl⟩) hzs_mono
  rw [← hzs_eq]
  have hmem := (hzs_spec i).1
  rw [abs_lt]
  exact ⟨by linarith [hmem.1, hε₁_le], by linarith [hmem.2, hε₁_le]⟩

lemma card_roots_const_on_Ioi (Q : ℝ[X][Y]) (hQ : Q.Monic) (T₀ : ℝ)
    (hsep : ∀ t > T₀, ∀ y : ℝ, Q.evalEval t y = 0 → (derivative Q).evalEval t y ≠ 0) :
    ∀ t > T₀, (Q.map (evalRingHom t)).roots.toFinset.card =
      (Q.map (evalRingHom (T₀ + 1))).roots.toFinset.card := by
  let f : Set.Ioi T₀ → ℕ := fun x => (Q.map (evalRingHom x.1)).roots.toFinset.card
  have hloc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨t₀, ht₀⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := root_neighborhood_of_sep Q hQ t₀ (hsep t₀ ht₀) 1 one_pos
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨Subtype.val ⁻¹' Metric.ball t₀ δ, ?_, ?_⟩
    · exact continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds t₀ hδ_pos)
    · rintro ⟨t, ht⟩ hmem
      have hdist : |t - t₀| < δ := by simpa [Real.dist_eq] using hmem
      exact (hδ t hdist).1
  have : PreconnectedSpace (Set.Ioi T₀) := Subtype.preconnectedSpace (convex_Ioi T₀).isPreconnected
  intro t ht
  exact hloc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ ⟨t, ht⟩)
    (Set.mem_univ ⟨T₀ + 1, show T₀ < T₀ + 1 by linarith⟩)

noncomputable def rootBranch (Q : ℝ[X][Y]) (T₀ : ℝ)
    (i : Fin (Q.map (evalRingHom (T₀ + 1))).roots.toFinset.card) (t : ℝ) : ℝ :=
  if h : (Q.map (evalRingHom t)).roots.toFinset.card =
      (Q.map (evalRingHom (T₀ + 1))).roots.toFinset.card
  then (Q.map (evalRingHom t)).roots.toFinset.orderEmbOfFin h i
  else 0

lemma rootBranch_eval (Q : ℝ[X][Y]) (hQ : Q.Monic) (T₀ : ℝ)
    (hsep : ∀ t > T₀, ∀ y : ℝ, Q.evalEval t y = 0 → (derivative Q).evalEval t y ≠ 0)
    (i : Fin (Q.map (evalRingHom (T₀ + 1))).roots.toFinset.card) {t : ℝ} (ht : T₀ < t) :
    Q.evalEval t (rootBranch Q T₀ i t) = 0 := by
  have hcard := card_roots_const_on_Ioi Q hQ T₀ hsep t ht
  dsimp [rootBranch]
  rw [dif_pos hcard, ← map_evalRingHom_eval]
  have hmem := Finset.orderEmbOfFin_mem (Q.map (evalRingHom t)).roots.toFinset hcard i
  rw [Multiset.mem_toFinset, mem_roots (hQ.map _).ne_zero] at hmem
  exact hmem

lemma exists_rootBranch_eq (Q : ℝ[X][Y]) (hQ : Q.Monic) (T₀ : ℝ)
    (hsep : ∀ t > T₀, ∀ y : ℝ, Q.evalEval t y = 0 → (derivative Q).evalEval t y ≠ 0)
    {t y : ℝ} (ht : T₀ < t) (hy : Q.evalEval t y = 0) :
    ∃ i : Fin (Q.map (evalRingHom (T₀ + 1))).roots.toFinset.card, rootBranch Q T₀ i t = y := by
  have hcard := card_roots_const_on_Ioi Q hQ T₀ hsep t ht
  have hmem : y ∈ (Q.map (evalRingHom t)).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (hQ.map _).ne_zero, IsRoot.def, map_evalRingHom_eval]
    exact hy
  have hrange := Finset.range_orderEmbOfFin (Q.map (evalRingHom t)).roots.toFinset hcard
  have hy_rng : y ∈ Set.range ((Q.map (evalRingHom t)).roots.toFinset.orderEmbOfFin hcard) := by
    rw [hrange]; exact hmem
  obtain ⟨i, hi⟩ := hy_rng
  refine ⟨i, ?_⟩
  dsimp [rootBranch]
  rw [dif_pos hcard]
  exact hi

lemma continuousOn_rootBranch (Q : ℝ[X][Y]) (hQ : Q.Monic) (T₀ : ℝ)
    (hsep : ∀ t > T₀, ∀ y : ℝ, Q.evalEval t y = 0 → (derivative Q).evalEval t y ≠ 0)
    (i : Fin (Q.map (evalRingHom (T₀ + 1))).roots.toFinset.card) :
    ContinuousOn (rootBranch Q T₀ i) (Set.Ioi T₀) := by
  intro t₀ ht₀
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := root_neighborhood_of_sep Q hQ t₀ (hsep t₀ ht₀) ε hε
  refine ⟨δ, hδ_pos, fun {t} ht => ?_⟩
  have hdist : |t - t₀| < δ := by simpa [Real.dist_eq] using ht
  have hcard₀ := card_roots_const_on_Ioi Q hQ T₀ hsep t₀ ht₀
  have h_t := hδ t hdist
  have hcard_t : (Q.map (evalRingHom t)).roots.toFinset.card =
      (Q.map (evalRingHom (T₀ + 1))).roots.toFinset.card := h_t.1.trans hcard₀
  dsimp [rootBranch]
  rw [dif_pos hcard_t, dif_pos hcard₀, Real.dist_eq]
  let i₀ : Fin (Q.map (evalRingHom t₀)).roots.toFinset.card := i.cast hcard₀.symm
  have h1 := h_t.2 h_t.1 i₀
  have hcast : ∀ {s : Finset ℝ} {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h1 : s.card = k₁) (h2 : s.card = k₂)
      (j : Fin k₂), s.orderEmbOfFin h2 j = s.orderEmbOfFin h1 (j.cast hk.symm) := by
    intro s k₁ k₂ hk h1 h2 j
    subst hk
    rfl
  rw [hcast hcard₀ h_t.1 hcard_t i, hcast hcard₀ rfl hcard₀ i]
  exact h1

lemma continuous_evalEval (p : ℝ[X][Y]) : Continuous (fun q : ℝ × ℝ => p.evalEval q.1 q.2) := by
  have heq : (fun q : ℝ × ℝ => p.evalEval q.1 q.2) =
      fun q : ℝ × ℝ => ∑ n ∈ p.support, (p.coeff n).eval q.1 * q.2 ^ n := by
    ext q; exact evalEval_eq_sum_support p q.1 q.2
  rw [heq]
  refine continuous_finsetSum _ fun n _ => ?_
  exact ((p.coeff n).continuous.comp continuous_fst).mul (continuous_snd.pow n)

lemma hasDerivAt_rootBranch (Q : ℝ[X][Y]) (hQ : Q.Monic) (T₀ : ℝ)
    (hsep : ∀ t > T₀, ∀ y : ℝ, Q.evalEval t y = 0 → (derivative Q).evalEval t y ≠ 0)
    (i : Fin (Q.map (evalRingHom (T₀ + 1))).roots.toFinset.card) {t₀ : ℝ} (ht₀ : T₀ < t₀) :
    HasDerivAt (rootBranch Q T₀ i)
      (-(dX Q).evalEval t₀ (rootBranch Q T₀ i t₀) /
        (derivative Q).evalEval t₀ (rootBranch Q T₀ i t₀)) t₀ := by
  let f := rootBranch Q T₀ i
  have hf_cont : ContinuousAt f t₀ :=
    (continuousOn_rootBranch Q hQ T₀ hsep i).continuousAt (isOpen_Ioi.mem_nhds ht₀)
  have hf_eval : ∀ t > T₀, Q.evalEval t (f t) = 0 := fun t ht => rootBranch_eval Q hQ T₀ hsep i ht
  have hd_ne : (derivative Q).evalEval t₀ (f t₀) ≠ 0 := hsep t₀ ht₀ (f t₀) (hf_eval t₀ ht₀)
  have hex_mvt : ∀ t > T₀, ∃ ξ ∈ Set.uIcc t₀ t, ∃ η ∈ Set.uIcc (f t₀) (f t),
      (derivative Q).evalEval t η * (f t - f t₀) = -(dX Q).evalEval ξ (f t₀) * (t - t₀) := by
    intro t ht
    have h_dx : ∃ ξ ∈ Set.uIcc t₀ t,
        Q.evalEval t (f t₀) - Q.evalEval t₀ (f t₀) = (dX Q).evalEval ξ (f t₀) * (t - t₀) := by
      rcases lt_trichotomy t₀ t with hlt | rfl | hgt
      · have hcont : ContinuousOn (fun u => Q.evalEval u (f t₀)) (Set.Icc t₀ t) :=
          ((continuous_evalEval Q).comp (continuous_id.prodMk continuous_const)).continuousOn
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u => Q.evalEval u (f t₀))
          (fun u => (dX Q).evalEval u (f t₀)) hlt hcont (fun u _ => hasDerivAt_evalEval_fst Q u (f t₀))
        refine ⟨ξ, Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hξ_mem), ?_⟩
        rw [hξ_eq]
        have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
        field_simp
      · exact ⟨t₀, Set.left_mem_uIcc, by simp⟩
      · have hcont : ContinuousOn (fun u => Q.evalEval u (f t₀)) (Set.Icc t t₀) :=
          ((continuous_evalEval Q).comp (continuous_id.prodMk continuous_const)).continuousOn
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u => Q.evalEval u (f t₀))
          (fun u => (dX Q).evalEval u (f t₀)) hgt hcont (fun u _ => hasDerivAt_evalEval_fst Q u (f t₀))
        refine ⟨ξ, ?_, ?_⟩
        · rw [Set.uIcc_comm]
          exact Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hξ_mem)
        · have hne : t₀ - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
          have hmul := congrArg (· * (t₀ - t)) hξ_eq
          rw [div_mul_cancel₀ _ hne] at hmul
          linarith
    have h_dy : ∃ η ∈ Set.uIcc (f t₀) (f t),
        Q.evalEval t (f t) - Q.evalEval t (f t₀) = (derivative Q).evalEval t η * (f t - f t₀) := by
      rcases lt_trichotomy (f t₀) (f t) with hlt | heq | hgt
      · have hcont : ContinuousOn (fun y => Q.evalEval t y) (Set.Icc (f t₀) (f t)) :=
          ((continuous_evalEval Q).comp (continuous_const.prodMk continuous_id)).continuousOn
        obtain ⟨η, hη_mem, hη_eq⟩ := exists_hasDerivAt_eq_slope (fun y => Q.evalEval t y)
          (fun y => (derivative Q).evalEval t y) hlt hcont (fun y _ => hasDerivAt_evalEval_snd Q t y)
        refine ⟨η, Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hη_mem), ?_⟩
        have hne : f t - f t₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
        rw [hη_eq]; field_simp
      · exact ⟨f t₀, Set.left_mem_uIcc, by simp [heq]⟩
      · have hcont : ContinuousOn (fun y => Q.evalEval t y) (Set.Icc (f t) (f t₀)) :=
          ((continuous_evalEval Q).comp (continuous_const.prodMk continuous_id)).continuousOn
        obtain ⟨η, hη_mem, hη_eq⟩ := exists_hasDerivAt_eq_slope (fun y => Q.evalEval t y)
          (fun y => (derivative Q).evalEval t y) hgt hcont (fun y _ => hasDerivAt_evalEval_snd Q t y)
        refine ⟨η, ?_, ?_⟩
        · rw [Set.uIcc_comm]
          exact Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hη_mem)
        · have hne : f t₀ - f t ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
          have hmul := congrArg (· * (f t₀ - f t)) hη_eq
          rw [div_mul_cancel₀ _ hne] at hmul
          linarith
    obtain ⟨ξ, hξ, h_eq1⟩ := h_dx
    obtain ⟨η, hη, h_eq2⟩ := h_dy
    refine ⟨ξ, hξ, η, hη, ?_⟩
    have h0 : Q.evalEval t (f t) = 0 := hf_eval t ht
    have h1 : Q.evalEval t₀ (f t₀) = 0 := hf_eval t₀ ht₀
    linarith
  choose ξf hξf ηf hηf hmvt using hex_mvt
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ht_Ioi : ∀ᶠ h in 𝓝[≠] (0 : ℝ), T₀ < t₀ + h := by
    have hmem : Set.Ioi (T₀ - t₀) ∈ 𝓝 (0 : ℝ) := isOpen_Ioi.mem_nhds (show T₀ - t₀ < 0 by linarith)
    filter_upwards [nhdsWithin_le_nhds hmem] with h hh
    have hh' : T₀ - t₀ < h := Set.mem_Ioi.mp hh
    linarith
  have hξ_tend : Filter.Tendsto (fun h : ℝ => if ht : T₀ < t₀ + h then ξf (t₀ + h) ht else t₀)
      (𝓝[≠] 0) (nhds t₀) := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · have hmem : Set.Ioi (a - t₀) ∈ 𝓝 (0 : ℝ) := isOpen_Ioi.mem_nhds (show a - t₀ < 0 by linarith)
      have hmem2 : Set.Ioi (T₀ - t₀) ∈ 𝓝 (0 : ℝ) := isOpen_Ioi.mem_nhds (show T₀ - t₀ < 0 by linarith)
      filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem hmem hmem2)] with h ⟨ha_h, hT_h⟩
      have ha_h' : a - t₀ < h := Set.mem_Ioi.mp ha_h
      have hT_h' : T₀ - t₀ < h := Set.mem_Ioi.mp hT_h
      have ht : T₀ < t₀ + h := by linarith
      rw [dif_pos ht]
      have h1 := (hξf (t₀ + h) ht).1
      exact lt_of_lt_of_le (lt_min ha (by linarith)) h1
    · have hmem : Set.Iio (b - t₀) ∈ 𝓝 (0 : ℝ) := isOpen_Iio.mem_nhds (show 0 < b - t₀ by linarith)
      have hmem2 : Set.Ioi (T₀ - t₀) ∈ 𝓝 (0 : ℝ) := isOpen_Ioi.mem_nhds (show T₀ - t₀ < 0 by linarith)
      filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem hmem hmem2)] with h ⟨hb_h, hT_h⟩
      have hb_h' : h < b - t₀ := Set.mem_Iio.mp hb_h
      have hT_h' : T₀ - t₀ < h := Set.mem_Ioi.mp hT_h
      have ht : T₀ < t₀ + h := by linarith
      rw [dif_pos ht]
      have h2 := (hξf (t₀ + h) ht).2
      exact lt_of_le_of_lt h2 (max_lt hb (by linarith))
  have hη_tend : Filter.Tendsto (fun h : ℝ => if ht : T₀ < t₀ + h then ηf (t₀ + h) ht else f t₀)
      (𝓝[≠] 0) (nhds (f t₀)) := by
    have hf_shift : Filter.Tendsto (fun h : ℝ => f (t₀ + h)) (𝓝[≠] 0) (nhds (f t₀)) := by
      refine (hf_cont.tendsto.comp ?_).mono_left nhdsWithin_le_nhds
      simpa using ((continuous_const_add t₀).continuousAt (x := (0 : ℝ))).tendsto
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · have hfa : ∀ᶠ h in 𝓝[≠] (0 : ℝ), a < f (t₀ + h) := hf_shift.eventually (Ioi_mem_nhds ha)
      filter_upwards [hfa, ht_Ioi] with h hfa_h ht
      rw [dif_pos ht]
      exact lt_of_lt_of_le (lt_min ha hfa_h) (hηf (t₀ + h) ht).1
    · have hfb : ∀ᶠ h in 𝓝[≠] (0 : ℝ), f (t₀ + h) < b := hf_shift.eventually (Iio_mem_nhds hb)
      filter_upwards [hfb, ht_Ioi] with h hfb_h ht
      rw [dif_pos ht]
      exact lt_of_le_of_lt (hηf (t₀ + h) ht).2 (max_lt hb hfb_h)
  have hnum_tend : Filter.Tendsto
      (fun h : ℝ => -(dX Q).evalEval (if ht : T₀ < t₀ + h then ξf (t₀ + h) ht else t₀) (f t₀))
      (𝓝[≠] 0) (nhds (-(dX Q).evalEval t₀ (f t₀))) :=
    ((continuous_evalEval (dX Q)).continuousAt.tendsto.comp (hξ_tend.prodMk_nhds tendsto_const_nhds)).neg
  have hden_tend : Filter.Tendsto
      (fun h : ℝ => (derivative Q).evalEval (t₀ + h)
        (if ht : T₀ < t₀ + h then ηf (t₀ + h) ht else f t₀))
      (𝓝[≠] 0) (nhds ((derivative Q).evalEval t₀ (f t₀))) := by
    have h_add : Filter.Tendsto (fun h : ℝ => t₀ + h) (𝓝 (0 : ℝ)) (nhds t₀) := by
      simpa using ((continuous_const_add t₀).continuousAt (x := (0 : ℝ))).tendsto
    exact ((continuous_evalEval (derivative Q)).continuousAt (x := (t₀, f t₀))).tendsto.comp
      ((h_add.mono_left nhdsWithin_le_nhds).prodMk_nhds hη_tend)
  have hdiv_tend : Filter.Tendsto
      (fun h : ℝ =>
        (-(dX Q).evalEval (if ht : T₀ < t₀ + h then ξf (t₀ + h) ht else t₀) (f t₀)) /
        ((derivative Q).evalEval (t₀ + h)
          (if ht : T₀ < t₀ + h then ηf (t₀ + h) ht else f t₀)))
      (𝓝[≠] 0) (nhds (-(dX Q).evalEval t₀ (f t₀) / (derivative Q).evalEval t₀ (f t₀))) :=
    hnum_tend.div hden_tend hd_ne
  refine hdiv_tend.congr' ?_
  have hden_ne : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      (derivative Q).evalEval (t₀ + h) (if ht : T₀ < t₀ + h then ηf (t₀ + h) ht else f t₀) ≠ 0 :=
    hden_tend.eventually_ne hd_ne
  filter_upwards [ht_Ioi, hden_ne, self_mem_nhdsWithin] with h ht hden hne0
  simp only [dif_pos ht] at hden ⊢
  have heq := hmvt (t₀ + h) ht
  simp only [add_sub_cancel_left] at heq
  simp only [slope, vsub_eq_sub, smul_eq_mul]
  rw [div_eq_iff hden]
  calc (-(dX Q).evalEval (ξf (t₀ + h) ht) (f t₀))
      = ((-(dX Q).evalEval (ξf (t₀ + h) ht) (f t₀)) * h) * h⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hne0, mul_one]
    _ = ((derivative Q).evalEval (t₀ + h) (ηf (t₀ + h) ht) * (f (t₀ + h) - f t₀)) * h⁻¹ := by
          rw [← heq]
    _ = h⁻¹ * (f (t₀ + h) - f t₀) * (derivative Q).evalEval (t₀ + h) (ηf (t₀ + h) ht) := by ring

lemma contDiffOn_evalEval_comp {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f s)
    (p : ℝ[X][Y]) :
    ContDiffOn ℝ n (fun t => p.evalEval t (f t)) s := by
  have heq : (fun t => p.evalEval t (f t)) =
      fun t => ∑ k ∈ p.support, (p.coeff k).eval t * (f t) ^ k := by
    ext t; exact evalEval_eq_sum_support p t (f t)
  rw [heq]
  refine ContDiffOn.sum fun k _ => ?_
  have hp : ContDiff ℝ n (fun t => (p.coeff k).eval t) := by
    simpa [Polynomial.aeval_def] using (p.coeff k).contDiff_aeval (R := ℝ) (𝕜 := ℝ) (n : WithTop ℕ∞)
  exact hp.contDiffOn.mul (hf.pow k)

lemma contDiffOn_rootBranch (Q : ℝ[X][Y]) (hQ : Q.Monic) (T₀ : ℝ)
    (hsep : ∀ t > T₀, ∀ y : ℝ, Q.evalEval t y = 0 → (derivative Q).evalEval t y ≠ 0)
    (i : Fin (Q.map (evalRingHom (T₀ + 1))).roots.toFinset.card) (n : ℕ) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (rootBranch Q T₀ i) (Set.Ioi T₀) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_rootBranch Q hQ T₀ hsep i
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast]
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨?_, by simp, ?_⟩
    · intro t ht
      exact (hasDerivAt_rootBranch Q hQ T₀ hsep i ht).differentiableAt.differentiableWithinAt
    · have hcongr : Set.EqOn (deriv (rootBranch Q T₀ i))
          (fun t => -(dX Q).evalEval t (rootBranch Q T₀ i t) /
            (derivative Q).evalEval t (rootBranch Q T₀ i t)) (Set.Ioi T₀) := by
        intro t ht
        exact (hasDerivAt_rootBranch Q hQ T₀ hsep i ht).deriv
      refine ContDiffOn.congr ?_ hcongr
      refine ContDiffOn.div (contDiffOn_evalEval_comp ih (dX Q)).neg
        (contDiffOn_evalEval_comp ih (derivative Q)) ?_
      intro t ht
      exact hsep t ht _ (rootBranch_eval Q hQ T₀ hsep i ht)

private lemma deriv_div_pow_helper {a da_x da_y dq_x d dd_x dd_y : ℝ} {m : ℕ} (hd : d ≠ 0) :
    ((da_x + da_y * (-dq_x / d)) * d ^ m -
        a * (↑m * d ^ (m - 1) * (dd_x + dd_y * (-dq_x / d)))) / (d ^ m) ^ 2 =
      ((da_x * d - da_y * dq_x) * d - ↑m * a * (dd_x * d - dd_y * dq_x)) / d ^ (m + 2) := by
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one, one_pow, div_one, zero_add]
    field_simp [hd]
    ring
  | succ k =>
    have h1 : d ^ (k + 1) = d ^ k * d := pow_succ d k
    have h2 : d ^ (k + 1 + 2) = d ^ k * d ^ 3 := by rw [← pow_add]
    simp only [Nat.add_sub_cancel]
    rw [h1, h2]
    field_simp [hd]
    ring

lemma iteratedDeriv_rootBranch (Q_ℚ : ℚ[X][Y])
    (hQ : (Q_ℚ.map (mapRingHom (algebraMap ℚ ℝ))).Monic) (T₀ : ℝ)
    (hsep : ∀ t > T₀, ∀ y : ℝ,
      (Q_ℚ.map (mapRingHom (algebraMap ℚ ℝ))).evalEval t y = 0 →
      (derivative (Q_ℚ.map (mapRingHom (algebraMap ℚ ℝ)))).evalEval t y ≠ 0)
    (i : Fin ((Q_ℚ.map (mapRingHom (algebraMap ℚ ℝ))).map (evalRingHom (T₀ + 1))).roots.toFinset.card)
    (n : ℕ) :
    ∀ t > T₀, iteratedDeriv n (rootBranch (Q_ℚ.map (mapRingHom (algebraMap ℚ ℝ))) T₀ i) t =
      ((N_seq Q_ℚ n).map (mapRingHom (algebraMap ℚ ℝ))).evalEval t
        (rootBranch (Q_ℚ.map (mapRingHom (algebraMap ℚ ℝ))) T₀ i t) /
      ((derivative (Q_ℚ.map (mapRingHom (algebraMap ℚ ℝ)))).evalEval t
        (rootBranch (Q_ℚ.map (mapRingHom (algebraMap ℚ ℝ))) T₀ i t)) ^ (2 * n) := by
  let Q := Q_ℚ.map (mapRingHom (algebraMap ℚ ℝ))
  let f := rootBranch Q T₀ i
  have hbranch : ∀ t > T₀, Q.evalEval t (f t) = 0 := fun t ht => rootBranch_eval Q hQ T₀ hsep i ht
  have hderiv : ∀ t > T₀, HasDerivAt f
      (-(dX Q).evalEval t (f t) / (derivative Q).evalEval t (f t)) t :=
    fun t ht => hasDerivAt_rootBranch Q hQ T₀ hsep i ht
  induction n with
  | zero =>
    intro t _
    simp [N_seq]
  | succ n ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have h_eq_nhds : iteratedDeriv n f =ᶠ[𝓝 t]
        fun s => ((N_seq Q_ℚ n).map (mapRingHom (algebraMap ℚ ℝ))).evalEval s (f s) /
          ((derivative Q).evalEval s (f s)) ^ (2 * n) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact ih s hs
    rw [Filter.EventuallyEq.deriv_eq h_eq_nhds]
    let A := (N_seq Q_ℚ n).map (mapRingHom (algebraMap ℚ ℝ))
    let D := derivative Q
    have hD_ne : D.evalEval t (f t) ≠ 0 := hsep t ht (f t) (hbranch t ht)
    have hf_t : HasDerivAt f (-(dX Q).evalEval t (f t) / D.evalEval t (f t)) t := hderiv t ht
    have hA_d := hasDerivAt_evalEval_comp A hf_t
    have hD_d := hasDerivAt_evalEval_comp D hf_t
    have hDpow_d := hD_d.pow (2 * n)
    have hquot := hA_d.div hDpow_d (pow_ne_zero (2 * n) hD_ne)
    rw [show (fun s => ((N_seq Q_ℚ n).map (mapRingHom (algebraMap ℚ ℝ))).evalEval s (f s) /
          ((derivative Q).evalEval s (f s)) ^ (2 * n)) =
        (fun s => A.evalEval s (f s)) / (fun s => D.evalEval s (f s)) ^ (2 * n) from rfl,
      hquot.deriv]
    dsimp only [Pi.pow_apply, Pi.div_apply]
    have hhelp := deriv_div_pow_helper (m := 2 * n) hD_ne
      (a := A.evalEval t (f t))
      (da_x := (dX A).evalEval t (f t))
      (da_y := (derivative A).evalEval t (f t))
      (dq_x := (dX Q).evalEval t (f t))
      (dd_x := (dX D).evalEval t (f t))
      (dd_y := (derivative D).evalEval t (f t))
    rw [hhelp]
    have hC2 : (C (C (2 * (n : ℚ)))).map (mapRingHom (algebraMap ℚ ℝ)) = C (C (2 * (n : ℝ))) := by
      rw [Polynomial.map_C, coe_mapRingHom, Polynomial.map_C, eq_ratCast, Rat.cast_mul,
        Rat.cast_ofNat, Rat.cast_natCast]
    have hN_map : (N_seq Q_ℚ (n + 1)).map (mapRingHom (algebraMap ℚ ℝ)) =
        (dX A * D - derivative A * dX Q) * D -
          C (C (2 * (n : ℝ))) * A * (dX D * D - derivative D * dX Q) := by
      dsimp only [A, D, Q]
      simp only [N_seq, Polynomial.map_sub, Polynomial.map_mul, map_dX, derivative_map, hC2]
    rw [hN_map, show 2 * (n + 1) = 2 * n + 2 by ring]
    simp only [evalEval_sub, evalEval_mul, evalEval_C, eval_C, Nat.cast_mul, Nat.cast_ofNat]
    rfl

end RootBranches

section PositiveDensityContradiction

lemma clearDenomRatFunc (p : Polynomial (RatFunc ℚ)) :
    ∃ D : ℚ[X], D ≠ 0 ∧ ∃ q : ℚ[X][Y],
      q.map (algebraMap ℚ[X] (RatFunc ℚ)) = C (algebraMap ℚ[X] (RatFunc ℚ) D) * p := by
  let D : ℚ[X] := ∏ n ∈ p.support, (p.coeff n).denom
  have hD_ne : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun n _ => RatFunc.denom_ne_zero (p.coeff n)
  let q : ℚ[X][Y] :=
    ∑ n ∈ p.support, monomial n ((p.coeff n).num * ∏ k ∈ p.support.erase n, (p.coeff k).denom)
  refine ⟨D, hD_ne, q, ?_⟩
  simp only [q, Polynomial.map_sum, Polynomial.map_monomial]
  conv_rhs => rw [p.as_sum_support, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [C_mul_monomial]
  congr 1
  have hmul : (p.coeff n).denom * ∏ k ∈ p.support.erase n, (p.coeff k).denom = D :=
    Finset.mul_prod_erase p.support (fun k => (p.coeff k).denom) hn
  have hdenom_ne : algebraMap ℚ[X] (RatFunc ℚ) (p.coeff n).denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (p.coeff n))
  have hnum : algebraMap ℚ[X] (RatFunc ℚ) (p.coeff n).num =
      p.coeff n * algebraMap ℚ[X] (RatFunc ℚ) (p.coeff n).denom := by
    conv_rhs => lhs; rw [← RatFunc.num_div_denom (p.coeff n)]
    rw [div_mul_cancel₀ _ hdenom_ne]
  rw [map_mul, hnum, mul_assoc, ← map_mul, hmul, mul_comm]

lemma exists_coprime_poly_relation (Q R : ℚ[X][Y])
    (hQ : Irreducible (Q.map (algebraMap ℚ[X] (RatFunc ℚ))))
    (hndvd : ¬ Q.map (algebraMap ℚ[X] (RatFunc ℚ)) ∣
      R.map (algebraMap ℚ[X] (RatFunc ℚ))) :
    ∃ (A B : ℚ[X][Y]) (D : ℚ[X]), D ≠ 0 ∧ A * Q + B * R = C D := by
  let φ := algebraMap ℚ[X] (RatFunc ℚ)
  have hcop : IsCoprime (Q.map φ) (R.map φ) :=
    hQ.coprime_iff_not_dvd.mpr hndvd
  obtain ⟨AK, BK, hAB⟩ := hcop
  obtain ⟨DA, hDA_ne, A', hA'⟩ := clearDenomRatFunc AK
  obtain ⟨DB, hDB_ne, B', hB'⟩ := clearDenomRatFunc BK
  refine ⟨C DB * A', C DA * B', DA * DB, mul_ne_zero hDA_ne hDB_ne, ?_⟩
  apply Polynomial.map_injective φ (RatFunc.algebraMap_injective ℚ)
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C]
  change (C (algebraMap ℚ[X] (RatFunc ℚ) DB) * A'.map φ) * Q.map φ +
      (C (algebraMap ℚ[X] (RatFunc ℚ) DA) * B'.map φ) * R.map φ =
    C (algebraMap ℚ[X] (RatFunc ℚ) (DA * DB))
  rw [hA', hB', map_mul]
  calc (C (algebraMap ℚ[X] (RatFunc ℚ) DB) * (C (algebraMap ℚ[X] (RatFunc ℚ) DA) * AK)) * Q.map φ +
        (C (algebraMap ℚ[X] (RatFunc ℚ) DA) * (C (algebraMap ℚ[X] (RatFunc ℚ) DB) * BK)) * R.map φ
      = C (algebraMap ℚ[X] (RatFunc ℚ) DA * algebraMap ℚ[X] (RatFunc ℚ) DB) *
          (AK * Q.map φ + BK * R.map φ) := by simp only [map_mul]; ring
    _ = C (algebraMap ℚ[X] (RatFunc ℚ) DA * algebraMap ℚ[X] (RatFunc ℚ) DB) := by
        rw [hAB, mul_one]

lemma exists_T_eval_ne_zero (D : ℚ[X]) (hD : D ≠ 0) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t > T, (D.map (algebraMap ℚ ℝ)).eval t ≠ 0 := by
  let D_R : ℝ[X] := D.map (algebraMap ℚ ℝ)
  have hD_R : D_R ≠ 0 := by
    intro h0
    apply hD
    exact Polynomial.map_injective (algebraMap ℚ ℝ) (RingHom.injective _) (by simpa [D_R] using h0)
  by_cases hne : D_R.roots.toFinset.Nonempty
  · refine ⟨max 1 (D_R.roots.toFinset.max' hne), le_max_left _ _, fun t ht hzero => ?_⟩
    have hmem : t ∈ D_R.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hD_R, IsRoot.def]
      exact hzero
    have hle := Finset.le_max' D_R.roots.toFinset t hmem
    linarith [le_max_right (1 : ℝ) (D_R.roots.toFinset.max' hne)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, le_rfl, fun t _ hzero => ?_⟩
    have hmem : t ∈ D_R.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hD_R, IsRoot.def]
      exact hzero
    rw [hne] at hmem
    exact Finset.notMem_empty t hmem

lemma branch_not_dvd_N_seq (Q_ℚ : ℚ[X][Y])
    (hQ_monic : Q_ℚ.Monic) (hQ_deg : 2 ≤ Q_ℚ.natDegree)
    (hQ_irr : Irreducible (Q_ℚ.map (algebraMap ℚ[X] (RatFunc ℚ))))
    (T₀ : ℝ) (hT₀ : 0 ≤ T₀)
    (hsep : ∀ t > T₀, ∀ y : ℝ,
      (Q_ℚ.map (mapRingHom (algebraMap ℚ ℝ))).evalEval t y = 0 →
      (derivative (Q_ℚ.map (mapRingHom (algebraMap ℚ ℝ)))).evalEval t y ≠ 0)
    (i : Fin ((Q_ℚ.map (mapRingHom (algebraMap ℚ ℝ))).map (evalRingHom (T₀ + 1))).roots.toFinset.card)
    (h_inf : ∀ M : ℕ, ∃ t : ℕ, M ≤ t ∧ T₀ < (t : ℝ) ∧
      ∃ z : ℤ, rootBranch (Q_ℚ.map (mapRingHom (algebraMap ℚ ℝ))) T₀ i (t : ℝ) = (z : ℝ))
    (n : ℕ) :
    ¬ Q_ℚ.map (algebraMap ℚ[X] (RatFunc ℚ)) ∣
      (N_seq Q_ℚ n).map (algebraMap ℚ[X] (RatFunc ℚ)) := by
  let φ := algebraMap ℚ[X] (RatFunc ℚ)
  let Q_K := Q_ℚ.map φ
  let Q_R := Q_ℚ.map (mapRingHom (algebraMap ℚ ℝ))
  let f := rootBranch Q_R T₀ i
  have hQ_R_monic : Q_R.Monic := hQ_monic.map _
  intro hdvd
  by_cases hn0 : n = 0
  · subst hn0
    simp only [N_seq, Polynomial.map_X] at hdvd
    have hdeg_K : Q_K.natDegree = Q_ℚ.natDegree := hQ_monic.natDegree_map φ
    have hle : Q_K.natDegree ≤ (X : Polynomial (RatFunc ℚ)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd X_ne_zero
    rw [natDegree_X, hdeg_K] at hle
    omega
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    haveI : NeZero n := ⟨hn0⟩
    obtain ⟨H_K, hH_K⟩ := hdvd
    obtain ⟨D, hD_ne, H, hH⟩ := clearDenomRatFunc H_K
    have h_eq_Q : C D * N_seq Q_ℚ n = Q_ℚ * H := by
      apply Polynomial.map_injective φ (RatFunc.algebraMap_injective ℚ)
      simp only [Polynomial.map_mul, map_C]
      change C (algebraMap ℚ[X] (RatFunc ℚ) D) * (N_seq Q_ℚ n).map φ = Q_K * H.map φ
      rw [hH, hH_K]
      ring
    obtain ⟨T_D, hTD1, hTD⟩ := exists_T_eval_ne_zero D hD_ne
    let T_cut := max T₀ T_D
    -- Pick n distinct integer hits of f strictly above T_cut
    have hex_hits : ∃ (ts : Fin n → ℕ) (zs : Fin n → ℤ),
        StrictMono ts ∧ ∀ j, T_cut < (ts j : ℝ) ∧ f (ts j : ℝ) = (zs j : ℝ) := by
      have hseq : ∀ m : ℕ, ∃ (ts : Fin m → ℕ) (zs : Fin m → ℤ),
          StrictMono ts ∧ ∀ j, T_cut < (ts j : ℝ) ∧ f (ts j : ℝ) = (zs j : ℝ) := by
        intro m
        induction m with
        | zero => exact ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
        | succ m ihm =>
          obtain ⟨ts, zs, hmono, hspec⟩ := ihm
          let M_prev : ℕ := if hm : m = 0 then Nat.floor T_cut + 1 else ts ⟨m - 1, by omega⟩ + 1
          obtain ⟨t_new, ht_ge, _, z_new, hz_new⟩ := h_inf (max M_prev (Nat.floor T_cut + 1))
          have ht_gt_Tcut : T_cut < (t_new : ℝ) := by
            have h1 : Nat.floor T_cut + 1 ≤ t_new := le_trans (le_max_right _ _) ht_ge
            have h2 : (Nat.floor T_cut : ℝ) + 1 ≤ (t_new : ℝ) := by exact_mod_cast h1
            linarith [Nat.lt_floor_add_one T_cut]
          refine ⟨Fin.snoc ts t_new, Fin.snoc zs z_new, ?_, ?_⟩
          · intro a b hab
            have ha_lt : a.val < m := lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.isLt)
            let a' : Fin m := ⟨a.val, ha_lt⟩
            have ha_eq : a = a'.castSucc := Fin.ext rfl
            rw [ha_eq, Fin.snoc_castSucc]
            by_cases hb : b.val = m
            · have hb_eq : b = Fin.last m := Fin.ext hb
              rw [hb_eq, Fin.snoc_last]
              have ha_le : ts a' ≤ ts ⟨m - 1, by omega⟩ :=
                hmono.monotone (Nat.le_pred_of_lt a'.isLt)
              have hM : M_prev ≤ t_new := le_trans (le_max_left _ _) ht_ge
              dsimp [M_prev] at hM
              rw [dif_neg (by omega)] at hM
              omega
            · have hb_lt : b.val < m := by omega
              let b' : Fin m := ⟨b.val, hb_lt⟩
              have hb_eq : b = b'.castSucc := Fin.ext rfl
              rw [hb_eq, Fin.snoc_castSucc]
              exact hmono (Fin.mk_lt_mk.mpr hab)
          · intro j
            by_cases hj : j.val = m
            · have hj_eq : j = Fin.last m := Fin.ext hj
              simp only [hj_eq, Fin.snoc_last]
              refine ⟨ht_gt_Tcut, ?_⟩
              simpa [f, Q_R] using hz_new
            · have hj_lt : j.val < m := by omega
              let j' : Fin m := ⟨j.val, hj_lt⟩
              have hj_eq : j = j'.castSucc := Fin.ext rfl
              simp only [hj_eq, Fin.snoc_castSucc]
              exact hspec j'
      exact hseq n
    obtain ⟨ts, zs, hts_mono, hts_spec⟩ := hex_hits
    -- On Set.Ioi T_cut, iteratedDeriv n f = 0
    have h_iter_zero : ∀ t > T_cut, iteratedDeriv n f t = 0 := by
      intro t ht
      have ht0 : T₀ < t := lt_of_le_of_lt (le_max_left _ _) ht
      have htD : T_D < t := lt_of_le_of_lt (le_max_right _ _) ht
      rw [iteratedDeriv_rootBranch Q_ℚ hQ_R_monic T₀ hsep i n t ht0]
      have h_map_R : ((C D * N_seq Q_ℚ n).map (mapRingHom (algebraMap ℚ ℝ))).evalEval t (f t) =
          ((Q_ℚ * H).map (mapRingHom (algebraMap ℚ ℝ))).evalEval t (f t) := by
        rw [h_eq_Q]
      simp only [Polynomial.map_mul, map_C, evalEval_mul, evalEval_C] at h_map_R
      have hQt : Q_R.evalEval t (f t) = 0 := rootBranch_eval Q_R hQ_R_monic T₀ hsep i ht0
      change (D.map (algebraMap ℚ ℝ)).eval t *
          ((N_seq Q_ℚ n).map (mapRingHom (algebraMap ℚ ℝ))).evalEval t (f t) =
        Q_R.evalEval t (f t) * (H.map (mapRingHom (algebraMap ℚ ℝ))).evalEval t (f t) at h_map_R
      rw [hQt, zero_mul] at h_map_R
      rcases mul_eq_zero.mp h_map_R with hD0 | hN0
      · exact absurd hD0 (hTD t htD)
      · rw [hN0, zero_div]
    -- Thus f agrees with a polynomial of degree < n on (ts 0, ∞)
    let x₀ : ℝ := (ts ⟨0, hn_pos⟩ : ℝ)
    have hx₀_mem : T_cut < x₀ := (hts_spec ⟨0, hn_pos⟩).1
    have hx₀_Ioi : T₀ < x₀ := lt_of_le_of_lt (le_max_left _ _) hx₀_mem
    let T_poly : ℝ[X] := ∑ k ∈ Finset.range n,
      C ((k.factorial : ℝ)⁻¹ * iteratedDeriv k f x₀) * (X - C x₀) ^ k
    have hT_deg : T_poly.degree < (n : WithBot ℕ) := by
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk => ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hdeg1 : (C ((k.factorial : ℝ)⁻¹ * iteratedDeriv k f x₀) * (X - C x₀) ^ k).degree ≤ (k : WithBot ℕ) := by
        calc (C _ * (X - C x₀) ^ k).degree
            ≤ (C ((k.factorial : ℝ)⁻¹ * iteratedDeriv k f x₀)).degree + ((X - C x₀) ^ k).degree :=
              degree_mul_le _ _
          _ ≤ (0 : WithBot ℕ) + (k : WithBot ℕ) := by
              gcongr
              · exact degree_C_le
              · exact le_trans (degree_pow_le _ _) (by simp [degree_X_sub_C])
          _ = (k : WithBot ℕ) := zero_add _
      exact lt_of_le_of_lt hdeg1 (WithBot.coe_lt_coe.mpr hk_lt)
    have hf_eq_Tpoly : ∀ t ≥ x₀, f t = T_poly.eval t := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · dsimp only [T_poly]
        rw [eval_finsetSum, Finset.sum_eq_single 0]
        · simp
        · intro k _ hk0
          simp [zero_pow hk0]
        · intro h0
          exact absurd (Finset.mem_range.mpr hn_pos) h0
      · have huIcc : Set.uIcc x₀ t ⊆ Set.Ioi T₀ := by
          intro x hx
          rw [Set.uIcc_of_le (le_of_lt hlt)] at hx
          exact lt_of_lt_of_le hx₀_Ioi hx.1
        have hf_tay : ContDiffOn ℝ ((n - 1 + 1 : ℕ) : WithTop ℕ∞) f (Set.uIcc x₀ t) := by
          rw [show n - 1 + 1 = n by omega]
          exact (contDiffOn_rootBranch Q_R hQ_R_monic T₀ hsep i n).mono huIcc
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
          taylor_mean_remainder_lagrange_iteratedDeriv (ne_of_lt hlt) hf_tay
        rw [Set.uIoo_of_le (le_of_lt hlt)] at hξ_mem
        have hξ_cut : T_cut < ξ := lt_trans hx₀_mem hξ_mem.1
        have hξ_zero : iteratedDeriv (n - 1 + 1) f ξ = 0 := by
          rw [show n - 1 + 1 = n by omega]
          exact h_iter_zero ξ hξ_cut
        rw [hξ_zero, zero_mul, zero_div, sub_eq_zero] at hξ_eq
        rw [hξ_eq, taylor_within_apply, show n - 1 + 1 = n by omega]
        simp only [T_poly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X, smul_eq_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have h_eq_d : iteratedDerivWithin k f (Set.uIcc x₀ t) x₀ = iteratedDeriv k f x₀ := by
          apply iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (ne_of_lt hlt))
          · exact (contDiffOn_rootBranch Q_R hQ_R_monic T₀ hsep i k).contDiffAt
              (isOpen_Ioi.mem_nhds hx₀_Ioi)
          · exact Set.left_mem_uIcc
        rw [h_eq_d]
        ring
    -- Lagrange interpolate over ℚ
    let P_ℚ : ℚ[X] := Lagrange.interpolate Finset.univ (fun j : Fin n => (ts j : ℚ))
      (fun j : Fin n => (zs j : ℚ))
    have hts_Q_inj : Set.InjOn (fun j : Fin n => (ts j : ℚ)) (Finset.univ : Finset (Fin n)) := by
      intro a _ b _ hab
      have hnat : ts a = ts b := Nat.cast_injective (R := ℚ) hab
      exact hts_mono.injective hnat
    have hP_deg : P_ℚ.degree < (n : WithBot ℕ) := by
      dsimp only [P_ℚ]
      simpa using Lagrange.degree_interpolate_lt (fun j : Fin n => (zs j : ℚ)) hts_Q_inj
    let P_R : ℝ[X] := P_ℚ.map (algebraMap ℚ ℝ)
    have hPR_deg : P_R.degree < (n : WithBot ℕ) :=
      lt_of_le_of_lt (Polynomial.degree_map_le) hP_deg
    have hPR_eq_Tpoly : P_R = T_poly := by
      have hts_R_inj : Set.InjOn (fun j : Fin n => (ts j : ℝ)) (Finset.univ : Finset (Fin n)) := by
        intro a _ b _ hab
        have hnat : ts a = ts b := Nat.cast_injective (R := ℝ) hab
        exact hts_mono.injective hnat
      apply eq_of_degrees_lt_of_eval_index_eq (s := Finset.univ) hts_R_inj
      · simpa using hPR_deg
      · simpa using hT_deg
      · intro j _
        have h1 : P_R.eval (ts j : ℝ) = ((P_ℚ.eval (ts j : ℚ) : ℚ) : ℝ) := by
          have hcast : (ts j : ℝ) = algebraMap ℚ ℝ (ts j : ℚ) := by simp
          dsimp only [P_R]
          rw [hcast, eval_map, eval₂_hom]
          simp [eq_ratCast]
        have h2 : P_ℚ.eval (ts j : ℚ) = (zs j : ℚ) :=
          Lagrange.eval_interpolate_at_node _ hts_Q_inj (Finset.mem_univ j)
        have h3 : x₀ ≤ (ts j : ℝ) :=
          Nat.cast_le.mpr (hts_mono.monotone (Fin.zero_le j))
        rw [h1, h2, Rat.cast_intCast, ← (hts_spec j).2, hf_eq_Tpoly (ts j : ℝ) h3]
    -- Hence Q_ℚ.eval P_ℚ = 0, contradicting irreducibility of Q_K
    have hQP_zero : Q_ℚ.eval P_ℚ = 0 := by
      apply Polynomial.map_injective (algebraMap ℚ ℝ) (RingHom.injective _)
      rw [Polynomial.map_zero]
      by_contra hne
      let E : ℝ[X] := (Q_ℚ.eval P_ℚ).map (algebraMap ℚ ℝ)
      have hE_ne : E ≠ 0 := hne
      let M_root : ℕ := Nat.floor (max x₀ 0) + 1 + E.natDegree + 1
      have hE_inf : ∀ k : ℕ, x₀ ≤ (k : ℝ) → E.eval (k : ℝ) = 0 := by
        intro k hk
        have heq_E : E = Q_R.eval P_R := by
          simp only [E, Q_R, P_R]
          have h := map_mapRingHom_eval_map (algebraMap ℚ ℝ) Q_ℚ P_ℚ
          simpa using h.symm
        have heval_PR : (Q_R.eval P_R).eval (k : ℝ) = Q_R.evalEval (k : ℝ) (P_R.eval (k : ℝ)) := by
          conv_lhs => rw [Q_R.as_sum_support]
          simp only [eval_finsetSum, eval_monomial, eval_mul, eval_pow]
          rw [evalEval_eq_sum_support]
        rw [heq_E, heval_PR, hPR_eq_Tpoly, ← hf_eq_Tpoly (k : ℝ) hk]
        exact rootBranch_eval Q_R hQ_R_monic T₀ hsep i (lt_of_lt_of_le hx₀_Ioi hk)
      have hcard_roots : (E.roots.toFinset).card ≤ E.natDegree := by
        calc E.roots.toFinset.card ≤ E.roots.card := Multiset.toFinset_card_le _
          _ ≤ E.natDegree := Polynomial.card_roots' E
      let S_int : Finset ℕ := (Finset.Icc (Nat.floor x₀ + 1) (Nat.floor x₀ + 1 + E.natDegree))
      have hS_sub : S_int.image (Nat.cast : ℕ → ℝ) ⊆ E.roots.toFinset := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨k, hk, rfl⟩ := hx
        rw [Multiset.mem_toFinset, mem_roots hE_ne, IsRoot.def]
        apply hE_inf k
        have h1 : Nat.floor x₀ + 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have h2 : (Nat.floor x₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
        linarith [Nat.lt_floor_add_one x₀]
      have hS_card : E.natDegree + 1 ≤ (S_int.image (Nat.cast : ℕ → ℝ)).card := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
        omega
      have h_absurd := le_trans hS_card (Finset.card_le_card hS_sub)
      omega
    have hQK_root : Q_K.IsRoot (algebraMap ℚ[X] (RatFunc ℚ) P_ℚ) := by
      rw [IsRoot.def, eval_map, eval₂_hom, hQP_zero, map_zero]
    have hlin_dvd : X - C (algebraMap ℚ[X] (RatFunc ℚ) P_ℚ) ∣ Q_K :=
      dvd_iff_isRoot.mpr hQK_root
    have hdeg_K : Q_K.natDegree = Q_ℚ.natDegree := hQ_monic.natDegree_map φ
    obtain ⟨U, hU⟩ := hlin_dvd
    rcases hQ_irr.isUnit_or_isUnit hU with hu | hu
    · have h1 : (X - C (algebraMap ℚ[X] (RatFunc ℚ) P_ℚ)).natDegree = 0 :=
        natDegree_eq_zero_of_isUnit hu
      rw [natDegree_X_sub_C] at h1
      omega
    · have hU_deg : U.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      have hdeg_prod : Q_K.natDegree =
          (X - C (algebraMap ℚ[X] (RatFunc ℚ) P_ℚ)).natDegree + U.natDegree := by
        rw [hU, natDegree_mul (X_sub_C_ne_zero _) (by intro h0; simp [h0] at hu)]
      rw [natDegree_X_sub_C, hU_deg, hdeg_K] at hdeg_prod
      omega

end PositiveDensityContradiction

section FamilyContradiction

lemma exists_sep_threshold (Q_ℚ : ℚ[X][Y]) (hQ_monic : Q_ℚ.Monic) (hQ_deg : 2 ≤ Q_ℚ.natDegree)
    (hQ_irr : Irreducible (Q_ℚ.map (algebraMap ℚ[X] (RatFunc ℚ)))) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t > T, ∀ y : ℝ,
      (Q_ℚ.map (mapRingHom (algebraMap ℚ ℝ))).evalEval t y = 0 →
      (derivative (Q_ℚ.map (mapRingHom (algebraMap ℚ ℝ)))).evalEval t y ≠ 0 := by
  let φ := algebraMap ℚ[X] (RatFunc ℚ)
  let Q_K := Q_ℚ.map φ
  have hQ_K_monic : Q_K.Monic := hQ_monic.map φ
  have hdeg_K : Q_K.natDegree = Q_ℚ.natDegree := hQ_monic.natDegree_map φ
  have hndvd : ¬ Q_K ∣ (derivative Q_ℚ).map φ := by
    intro hdvd
    rw [← derivative_map] at hdvd
    have hd_ne : derivative Q_K ≠ 0 := by
      intro h0
      have hcoeff : (derivative Q_K).coeff (Q_K.natDegree - 1) = 0 := by rw [h0, coeff_zero]
      rw [coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ Q_K.natDegree),
        ← leadingCoeff, hQ_K_monic.leadingCoeff, one_mul, ← Nat.cast_add_one,
        Nat.sub_add_cancel (by omega : 1 ≤ Q_K.natDegree)] at hcoeff
      have h0' : Q_K.natDegree = 0 := Nat.cast_eq_zero.mp hcoeff
      omega
    have hle : Q_K.natDegree ≤ (derivative Q_K).natDegree := natDegree_le_of_dvd hdvd hd_ne
    have hlt : (derivative Q_K).natDegree < Q_K.natDegree :=
      natDegree_derivative_lt (by intro h0; rw [h0] at hdeg_K; omega)
    omega
  obtain ⟨A, B, D, hD_ne, hAB⟩ := exists_coprime_poly_relation Q_ℚ (derivative Q_ℚ) hQ_irr hndvd
  obtain ⟨T, hT1, hT⟩ := exists_T_eval_ne_zero D hD_ne
  refine ⟨T, hT1, fun t ht y hy hdy => ?_⟩
  have h_map_R : ((A * Q_ℚ + B * derivative Q_ℚ).map (mapRingHom (algebraMap ℚ ℝ))).evalEval t y =
      ((C D).map (mapRingHom (algebraMap ℚ ℝ))).evalEval t y := by
    rw [hAB]
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    evalEval_add, evalEval_mul, evalEval_mul, evalEval_C, coe_mapRingHom] at h_map_R
  rw [derivative_map] at hdy
  rw [hy, hdy, mul_zero, mul_zero, add_zero] at h_map_R
  exact hT t ht h_map_R.symm

lemma monic_irreducible_family_contradiction (Qs : List ℚ[X][Y])
    (hQs_monic : ∀ Q ∈ Qs, Q.Monic)
    (hQs_deg : ∀ Q ∈ Qs, 2 ≤ Q.natDegree)
    (hQs_irr : ∀ Q ∈ Qs, Irreducible (Q.map (algebraMap ℚ[X] (RatFunc ℚ))))
    (T₀ : ℝ) (hT₀ : 1 ≤ T₀)
    (h_cover : ∀ t : ℕ, T₀ < (t : ℝ) → ∃ Q ∈ Qs, ∃ z : ℤ, Q.evalEval (t : ℚ) (z : ℚ) = 0) :
    False := by
  classical
  by_cases hlen : Qs.length = 0
  · rw [List.length_eq_zero_iff] at hlen
    obtain ⟨Q, hQ, _⟩ := h_cover (Nat.floor T₀ + 1) (by
      have := Nat.lt_floor_add_one T₀
      push_cast; linarith)
    rw [hlen] at hQ
    simp at hQ
  have hlen_pos : 0 < Qs.length := Nat.pos_of_ne_zero hlen
  let Q_R : Fin Qs.length → ℝ[X][Y] := fun idx =>
    (Qs[idx]).map (mapRingHom (algebraMap ℚ ℝ))
  have hsep_each : ∀ idx : Fin Qs.length, ∃ T : ℝ, 1 ≤ T ∧ ∀ t > T, ∀ y : ℝ,
      (Q_R idx).evalEval t y = 0 → (derivative (Q_R idx)).evalEval t y ≠ 0 := by
    intro idx
    have hmem := List.getElem_mem idx.isLt
    exact exists_sep_threshold (Qs[idx]) (hQs_monic _ hmem) (hQs_deg _ hmem) (hQs_irr _ hmem)
  choose Tf hTf1 hTf using hsep_each
  let T_sep : ℝ := max T₀ (Finset.univ.sup' ⟨⟨0, hlen_pos⟩, Finset.mem_univ _⟩ Tf)
  have hTsep_ge_T0 : T₀ ≤ T_sep := le_max_left _ _
  have hTsep_ge_1 : 1 ≤ T_sep := le_trans hT₀ hTsep_ge_T0
  have hsep_all : ∀ idx : Fin Qs.length, ∀ t > T_sep, ∀ y : ℝ,
      (Q_R idx).evalEval t y = 0 → (derivative (Q_R idx)).evalEval t y ≠ 0 := by
    intro idx t ht y hy
    have hle : Tf idx ≤ T_sep :=
      le_trans (Finset.le_sup' Tf (Finset.mem_univ idx)) (le_max_right _ _)
    exact hTf idx t (lt_of_le_of_lt hle ht) y hy
  have hQR_monic : ∀ idx : Fin Qs.length, (Q_R idx).Monic :=
    fun idx => (hQs_monic _ (List.getElem_mem idx.isLt)).map _
  let m_idx : Fin Qs.length → ℕ :=
    fun idx => ((Q_R idx).map (evalRingHom (T_sep + 1))).roots.toFinset.card
  let ι := Σ idx : Fin Qs.length, Fin (m_idx idx)
  let branch : ι → ℝ → ℝ := fun p t => rootBranch (Q_R p.1) T_sep p.2 t
  have h_cover_branch : ∀ t : ℕ, T_sep < (t : ℝ) →
      ∃ p : ι, ∃ z : ℤ, branch p (t : ℝ) = (z : ℝ) := by
    intro t ht
    obtain ⟨Q, hQ_mem, z, hz⟩ := h_cover t (lt_of_le_of_lt hTsep_ge_T0 ht)
    obtain ⟨idx, hlt, hidx⟩ := List.mem_iff_getElem.mp hQ_mem
    have hQR_eq : (Q_R ⟨idx, hlt⟩).evalEval (t : ℝ) (z : ℝ) = 0 := by
      have h1 : Polynomial.evalEval (t : ℚ) (z : ℚ) Q = 0 := hz
      have h2 := map_evalEval_Q_R Q (t : ℚ) z
      rw [h1, Rat.cast_zero] at h2
      dsimp [Q_R]
      rw [hidx]
      simpa using h2
    obtain ⟨i, hi⟩ := exists_rootBranch_eq (Q_R ⟨idx, hlt⟩) (hQR_monic ⟨idx, hlt⟩) T_sep (hsep_all ⟨idx, hlt⟩) ht hQR_eq
    exact ⟨⟨⟨idx, hlt⟩, i⟩, z, hi⟩
  let n₀ : ℕ := Nat.floor T_sep + 1
  have hn₀_gt : T_sep < (n₀ : ℝ) := by
    have := Nat.lt_floor_add_one T_sep
    push_cast [n₀]; linarith
  have hι_nonempty : Nonempty ι := by
    obtain ⟨p, _⟩ := h_cover_branch n₀ hn₀_gt
    exact ⟨p⟩
  let B : ℕ := Fintype.card ι
  have hB_pos : 0 < B := Fintype.card_pos
  -- Pigeonhole over ι: some branch p₀ hits integers on positive density ≥ 1/B
  have hex_p0 : ∃ p₀ : ι, ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ n₀ < N ∧
      N - n₀ ≤ B * ((Finset.Ico n₀ N).filter (fun n : ℕ => ∃ z : ℤ, branch p₀ (n : ℝ) = (z : ℝ))).card := by
    by_contra hnot
    push Not at hnot
    choose Mf hMf using hnot
    let N : ℕ := Finset.univ.sup Mf + n₀ + 1
    have hN_gt : n₀ < N := by omega
    have h_each : ∀ p : ι, B * ((Finset.Ico n₀ N).filter
        (fun n : ℕ => ∃ z : ℤ, branch p (n : ℝ) = (z : ℝ))).card < N - n₀ := by
      intro p
      exact hMf p N (le_trans (Finset.le_sup (Finset.mem_univ p)) (by omega)) hN_gt
    have hcov : Finset.Ico n₀ N ⊆ Finset.univ.biUnion (fun p : ι =>
        (Finset.Ico n₀ N).filter (fun n : ℕ => ∃ z : ℤ, branch p (n : ℝ) = (z : ℝ))) := by
      intro n hn
      rw [Finset.mem_biUnion]
      have hnt : T_sep < (n : ℝ) := by
        have h1 : n₀ ≤ n := (Finset.mem_Ico.mp hn).1
        have h2 : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
        linarith
      obtain ⟨p, z, hz⟩ := h_cover_branch n hnt
      exact ⟨p, Finset.mem_univ p, Finset.mem_filter.mpr ⟨hn, z, hz⟩⟩
    have hcard_le : N - n₀ ≤ ∑ p : ι, ((Finset.Ico n₀ N).filter
        (fun n : ℕ => ∃ z : ℤ, branch p (n : ℝ) = (z : ℝ))).card := by
      calc N - n₀ = (Finset.Ico n₀ N).card := (Nat.card_Ico n₀ N).symm
        _ ≤ (Finset.univ.biUnion _).card := Finset.card_le_card hcov
        _ ≤ ∑ p : ι, _ := Finset.card_biUnion_le
    have hsum_lt : B * (N - n₀) < B * (N - n₀) := by
      calc B * (N - n₀) ≤ B * ∑ p : ι, ((Finset.Ico n₀ N).filter
              (fun n : ℕ => ∃ z : ℤ, branch p (n : ℝ) = (z : ℝ))).card := Nat.mul_le_mul_left B hcard_le
        _ = ∑ p : ι, B * ((Finset.Ico n₀ N).filter
              (fun n : ℕ => ∃ z : ℤ, branch p (n : ℝ) = (z : ℝ))).card := Finset.mul_sum _ _ _
        _ < ∑ _p : ι, (N - n₀) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ => h_each p)
        _ = B * (N - n₀) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact lt_irrefl _ hsum_lt
  obtain ⟨p₀, hp₀_dens⟩ := hex_p0
  let Q_ℚ : ℚ[X][Y] := Qs[p₀.1]
  have hQ_mem : Q_ℚ ∈ Qs := List.getElem_mem p₀.1.isLt
  have hQ_monic : Q_ℚ.Monic := hQs_monic _ hQ_mem
  have hQ_deg : 2 ≤ Q_ℚ.natDegree := hQs_deg _ hQ_mem
  have hQ_irr : Irreducible (Q_ℚ.map (algebraMap ℚ[X] (RatFunc ℚ))) := hQs_irr _ hQ_mem
  let QR : ℝ[X][Y] := Q_R p₀.1
  let f : ℝ → ℝ := branch p₀
  have h_inf : ∀ M : ℕ, ∃ t : ℕ, M ≤ t ∧ T_sep < (t : ℝ) ∧ ∃ z : ℤ, f (t : ℝ) = (z : ℝ) := by
    intro M
    let M' : ℕ := max M n₀
    obtain ⟨N, hN_ge, hN_gt, hN_dens⟩ := hp₀_dens (M' + B * (M' - n₀) + B + 1)
    let S := (Finset.Ico n₀ N).filter (fun n : ℕ => ∃ z : ℤ, f (n : ℝ) = (z : ℝ))
    have hS_hi : (S.filter (fun n => M' ≤ n)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : S ⊆ Finset.Ico n₀ M' := by
        intro n hn
        have hn1 := Finset.mem_filter.mp hn
        have hn_lt : n < M' := by
          by_contra hge
          have hmem : n ∈ S.filter (fun n => M' ≤ n) := Finset.mem_filter.mpr ⟨hn, by omega⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty n hmem
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hn1.1).1, hn_lt⟩
      have hcard_le : S.card ≤ M' - n₀ := by
        calc S.card ≤ (Finset.Ico n₀ M').card := Finset.card_le_card hsub
          _ = M' - n₀ := Nat.card_Ico n₀ M'
      have h1 : N - n₀ ≤ B * (M' - n₀) := le_trans hN_dens (Nat.mul_le_mul_left B hcard_le)
      omega
    obtain ⟨t, ht⟩ := hS_hi
    have ht1 := Finset.mem_filter.mp ht
    have ht2 := Finset.mem_filter.mp ht1.1
    have ht_ge_n0 : n₀ ≤ t := (Finset.mem_Ico.mp ht2.1).1
    have ht_gt_Tsep : T_sep < (t : ℝ) := by
      have : (n₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge_n0
      linarith
    exact ⟨t, by omega, ht_gt_Tsep, ht2.2⟩
  let M_deg : ℕ := Finset.univ.sup (fun j : Fin Q_ℚ.natDegree => (Q_ℚ.coeff j.1).natDegree)
  let k : ℕ := M_deg + 1
  have hk_pos : 1 ≤ k := by omega
  have hndvd1 := branch_not_dvd_N_seq Q_ℚ hQ_monic hQ_deg hQ_irr T_sep (by linarith)
    (hsep_all p₀.1) p₀.2 h_inf k
  have hndvd2 := branch_not_dvd_N_seq Q_ℚ hQ_monic hQ_deg hQ_irr T_sep (by linarith)
    (hsep_all p₀.1) p₀.2 h_inf (k + 1)
  obtain ⟨A1, B1, D1, hD1_ne, hAB1⟩ := exists_coprime_poly_relation Q_ℚ (N_seq Q_ℚ k) hQ_irr hndvd1
  obtain ⟨A2, B2, D2, hD2_ne, hAB2⟩ := exists_coprime_poly_relation Q_ℚ (N_seq Q_ℚ (k + 1)) hQ_irr hndvd2
  obtain ⟨T₁_d, hT1d_1, hT1d⟩ := exists_T_eval_ne_zero D1 hD1_ne
  obtain ⟨T₂_d, hT2d_1, hT2d⟩ := exists_T_eval_ne_zero D2 hD2_ne
  let Tstar : ℝ := max T_sep (max T₁_d T₂_d)
  have hTstar_sep : T_sep ≤ Tstar := le_max_left _ _
  have hne1 : ∀ t > Tstar, iteratedDeriv (M_deg + 1) f t ≠ 0 := by
    intro t ht
    have ht_sep : T_sep < t := lt_of_le_of_lt hTstar_sep ht
    have ht1 : T₁_d < t := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) ht
    rw [iteratedDeriv_rootBranch Q_ℚ (hQR_monic p₀.1) T_sep (hsep_all p₀.1) p₀.2 k t ht_sep]
    have hD_ne : (derivative QR).evalEval t (f t) ≠ 0 :=
      hsep_all p₀.1 t ht_sep (f t) (rootBranch_eval QR (hQR_monic p₀.1) T_sep (hsep_all p₀.1) p₀.2 ht_sep)
    refine div_ne_zero ?_ (pow_ne_zero _ hD_ne)
    intro hN0
    have h_map_R : ((A1 * Q_ℚ + B1 * N_seq Q_ℚ k).map (mapRingHom (algebraMap ℚ ℝ))).evalEval t (f t) =
        ((C D1).map (mapRingHom (algebraMap ℚ ℝ))).evalEval t (f t) := by
      rw [hAB1]
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, evalEval_add, evalEval_mul, evalEval_C] at h_map_R
    have hQt : QR.evalEval t (f t) = 0 :=
      rootBranch_eval QR (hQR_monic p₀.1) T_sep (hsep_all p₀.1) p₀.2 ht_sep
    change _ * QR.evalEval t (f t) + _ * ((N_seq Q_ℚ k).map (mapRingHom (algebraMap ℚ ℝ))).evalEval t (f t) =
      (D1.map (algebraMap ℚ ℝ)).eval t at h_map_R
    rw [hQt, hN0, mul_zero, mul_zero, add_zero] at h_map_R
    exact hT1d t ht1 h_map_R.symm
  have hne2 : ∀ t > Tstar, iteratedDeriv (M_deg + 2) f t ≠ 0 := by
    intro t ht
    have ht_sep : T_sep < t := lt_of_le_of_lt hTstar_sep ht
    have ht2 : T₂_d < t := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) ht
    rw [show M_deg + 2 = k + 1 by rfl]
    rw [iteratedDeriv_rootBranch Q_ℚ (hQR_monic p₀.1) T_sep (hsep_all p₀.1) p₀.2 (k + 1) t ht_sep]
    have hD_ne : (derivative QR).evalEval t (f t) ≠ 0 :=
      hsep_all p₀.1 t ht_sep (f t) (rootBranch_eval QR (hQR_monic p₀.1) T_sep (hsep_all p₀.1) p₀.2 ht_sep)
    refine div_ne_zero ?_ (pow_ne_zero _ hD_ne)
    intro hN0
    have h_map_R : ((A2 * Q_ℚ + B2 * N_seq Q_ℚ (k + 1)).map (mapRingHom (algebraMap ℚ ℝ))).evalEval t (f t) =
        ((C D2).map (mapRingHom (algebraMap ℚ ℝ))).evalEval t (f t) := by
      rw [hAB2]
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, evalEval_add, evalEval_mul, evalEval_C] at h_map_R
    have hQt : QR.evalEval t (f t) = 0 :=
      rootBranch_eval QR (hQR_monic p₀.1) T_sep (hsep_all p₀.1) p₀.2 ht_sep
    change _ * QR.evalEval t (f t) +
        _ * ((N_seq Q_ℚ (k + 1)).map (mapRingHom (algebraMap ℚ ℝ))).evalEval t (f t) =
      (D2.map (algebraMap ℚ ℝ)).eval t at h_map_R
    rw [hQt, hN0, mul_zero, mul_zero, add_zero] at h_map_R
    exact hT2d t ht2 h_map_R.symm
  -- Polynomial growth bound for |f t|
  let C_poly : ℝ := 1 + ∑ j ∈ Finset.range QR.natDegree,
    ∑ m ∈ (QR.coeff j).support, |(QR.coeff j).coeff m|
  have hC_pos : 0 < C_poly := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range QR.natDegree,
        ∑ m ∈ (QR.coeff j).support, |(QR.coeff j).coeff m| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hbound : ∀ t > Tstar, |f t| ≤ C_poly * t ^ M_deg := by
    intro t ht
    have ht_sep : T_sep < t := lt_of_le_of_lt hTstar_sep ht
    have ht1 : 1 ≤ t := by linarith [hTsep_ge_1]
    have hQt : (QR.map (evalRingHom t)).eval (f t) = 0 := by
      rw [map_evalRingHom_eval]
      exact rootBranch_eval QR (hQR_monic p₀.1) T_sep (hsep_all p₀.1) p₀.2 ht_sep
    have h1 := abs_le_of_monic_eval_eq_zero ((hQR_monic p₀.1).map _) hQt
    rw [show (QR.map (evalRingHom t)).natDegree = QR.natDegree from
      (hQR_monic p₀.1).natDegree_map (evalRingHom t)] at h1
    have h_coeff : ∀ j ∈ Finset.range QR.natDegree,
        |(QR.map (evalRingHom t)).coeff j| ≤
          (∑ m ∈ (QR.coeff j).support, |(QR.coeff j).coeff m|) * t ^ M_deg := by
      intro j hj
      simp only [coeff_map, coe_evalRingHom]
      rw [eval_eq_sum]
      calc |(QR.coeff j).sum fun m a => a * t ^ m|
          ≤ ∑ m ∈ (QR.coeff j).support, |(QR.coeff j).coeff m * t ^ m| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ (QR.coeff j).support, |(QR.coeff j).coeff m| * t ^ M_deg := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [abs_mul, abs_pow, abs_of_nonneg (by linarith [ht1] : 0 ≤ t)]
            have hm_le : m ≤ M_deg := by
              have hdeg_QR : QR.natDegree = Q_ℚ.natDegree :=
                hQ_monic.natDegree_map (mapRingHom (algebraMap ℚ ℝ))
              have hj_lt : j < Q_ℚ.natDegree := hdeg_QR ▸ Finset.mem_range.mp hj
              have hdeg_coeff : ((QR.coeff j).natDegree) ≤ ((Q_ℚ.coeff j).natDegree) := by
                dsimp [QR, Q_R]
                rw [Polynomial.coeff_map, coe_mapRingHom]
                exact Polynomial.natDegree_map_le
              have hm_le_deg : m ≤ (QR.coeff j).natDegree := le_natDegree_of_mem_supp m hm
              exact le_trans (le_trans hm_le_deg hdeg_coeff)
                (Finset.le_sup (f := fun x : Fin Q_ℚ.natDegree => (Q_ℚ.coeff x.1).natDegree)
                  (Finset.mem_univ ⟨j, hj_lt⟩))
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hm_le) (abs_nonneg _)
        _ = (∑ m ∈ (QR.coeff j).support, |(QR.coeff j).coeff m|) * t ^ M_deg :=
            (Finset.sum_mul _ _ _).symm
    calc |f t| ≤ 1 + ∑ j ∈ Finset.range QR.natDegree, |(QR.map (evalRingHom t)).coeff j| := h1
      _ ≤ 1 * t ^ M_deg + ∑ j ∈ Finset.range QR.natDegree,
            (∑ m ∈ (QR.coeff j).support, |(QR.coeff j).coeff m|) * t ^ M_deg := by
          gcongr
          · simpa using one_le_pow₀ ht1
          · exact h_coeff _ ‹_›
      _ = C_poly * t ^ M_deg := by
          rw [← Finset.sum_mul]
          ring
  have hf_cont : ContDiffOn ℝ ((M_deg + 2 : ℕ) : WithTop ℕ∞) f (Set.Ioi T_sep) :=
    contDiffOn_rootBranch QR (hQR_monic p₀.1) T_sep (hsep_all p₀.1) p₀.2 (M_deg + 2)
  have htend : Filter.Tendsto (iteratedDeriv k f) Filter.atTop (nhds 0) :=
    taylor_growth_contradiction (by linarith) hTstar_sep hf_cont hne1 hne2 hC_pos hbound
  -- Choose K = 4 * (k + 1) * B and threshold where |f^(k)| < k! / (K^(k*(k+1)) + 1)
  let K : ℕ := 4 * (k + 1) * B
  have hK_pos : 0 < K := by positivity
  let eps : ℝ := (k.factorial : ℝ) / ((K : ℝ) ^ (k * (k + 1)) + 1)
  have heps_pos : 0 < eps := by positivity
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨T_eps, hT_eps⟩ := htend eps heps_pos
  let T₁ : ℕ := max (Nat.floor (max Tstar T_eps) + 1) n₀
  have hT1_gt_Tstar : Tstar < (T₁ : ℝ) := by
    have h1 : Nat.floor (max Tstar T_eps) + 1 ≤ T₁ := le_max_left _ _
    have h2 : (Nat.floor (max Tstar T_eps) : ℝ) + 1 ≤ (T₁ : ℝ) := by exact_mod_cast h1
    linarith [Nat.lt_floor_add_one (max Tstar T_eps), le_max_left Tstar T_eps]
  have hT1_gt_Teps : T_eps ≤ (T₁ : ℝ) := by
    have h1 : Nat.floor (max Tstar T_eps) + 1 ≤ T₁ := le_max_left _ _
    have h2 : (Nat.floor (max Tstar T_eps) : ℝ) + 1 ≤ (T₁ : ℝ) := by exact_mod_cast h1
    linarith [Nat.lt_floor_add_one (max Tstar T_eps), le_max_right Tstar T_eps]
  have hT1_ge_n0 : n₀ ≤ T₁ := le_max_right _ _
  -- Use hp₀_dens to find k + 1 integer hits in a block of length K above T₁
  let N_req : ℕ := T₁ + K + 4 * B * (T₁ - n₀ + K + 1) + 1
  obtain ⟨N, hN_ge, hN_gt, hN_dens⟩ := hp₀_dens N_req
  let S := (Finset.Ico n₀ N).filter (fun n : ℕ => ∃ z : ℤ, f (n : ℝ) = (z : ℝ))
  let S_hi := S.filter (fun n => T₁ ≤ n)
  have hS_hi_card : N - n₀ ≤ B * S_hi.card + B * (T₁ - n₀) := by
    have hsub : S ⊆ S_hi ∪ Finset.Ico n₀ T₁ := by
      intro n hn
      rw [Finset.mem_union]
      by_cases h : T₁ ≤ n
      · exact Or.inl (Finset.mem_filter.mpr ⟨hn, h⟩)
      · exact Or.inr (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1, by omega⟩)
    have hcard : S.card ≤ S_hi.card + (T₁ - n₀) := by
      calc S.card ≤ (S_hi ∪ Finset.Ico n₀ T₁).card := Finset.card_le_card hsub
        _ ≤ S_hi.card + (Finset.Ico n₀ T₁).card := Finset.card_union_le _ _
        _ = S_hi.card + (T₁ - n₀) := by rw [Nat.card_Ico]
    calc N - n₀ ≤ B * S.card := hN_dens
      _ ≤ B * (S_hi.card + (T₁ - n₀)) := Nat.mul_le_mul_left B hcard
      _ = B * S_hi.card + B * (T₁ - n₀) := mul_add _ _ _
  let q : ℕ := (N - T₁) / K + 1
  have hblocks : S_hi ⊆ (Finset.range q).biUnion (fun j => Finset.Ico (T₁ + j * K) (T₁ + (j + 1) * K)) := by
    intro n hn
    have hn1 := Finset.mem_filter.mp hn
    have hn_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hn1.1).1
    have hn_ge_T1 : T₁ ≤ n := hn1.2
    have hn_lt_N : n < N := hn_Ico.2
    rw [Finset.mem_biUnion]
    let j : ℕ := (n - T₁) / K
    have hj_lt : j < q := by
      have hdiv : (n - T₁) / K ≤ (N - T₁) / K := Nat.div_le_div_right (by omega)
      exact Nat.lt_succ_of_le hdiv
    refine ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
    · have hle := Nat.div_mul_le_self (n - T₁) K
      have hj_def : j = (n - T₁) / K := rfl
      rw [hj_def]
      omega
    · have hdm := Nat.div_add_mod (n - T₁) K
      have hmlt := Nat.mod_lt (n - T₁) hK_pos
      have hj_def : j = (n - T₁) / K := rfl
      rw [mul_comm K _] at hdm
      rw [hj_def, add_mul, one_mul]
      omega
  have hex_block : ∃ j ∈ Finset.range q, k + 1 ≤ (S_hi ∩ Finset.Ico (T₁ + j * K) (T₁ + (j + 1) * K)).card := by
    by_contra hnot
    push Not at hnot
    have hsum_le : S_hi.card ≤ ∑ j ∈ Finset.range q, k := by
      calc S_hi.card ≤ (Finset.range q |>.biUnion (fun j => S_hi ∩ Finset.Ico (T₁ + j * K) (T₁ + (j + 1) * K))).card := by
            apply Finset.card_le_card
            intro n hn
            obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp (hblocks hn)
            exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_inter.mpr ⟨hn, hnj⟩⟩
        _ ≤ ∑ j ∈ Finset.range q, (S_hi ∩ Finset.Ico (T₁ + j * K) (T₁ + (j + 1) * K)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.range q, k := by
            refine Finset.sum_le_sum fun j hj => Nat.lt_succ_iff.mp (hnot j hj)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_le
    have hq_mul : q * K ≤ N - T₁ + K := by
      have h1 : (N - T₁) / K * K ≤ N - T₁ := Nat.div_mul_le_self (N - T₁) K
      dsimp [q]
      rw [add_mul, one_mul]
      omega
    have h_absurd : B * (q * k) + B * (T₁ - n₀) < N - n₀ := by
      have hBk : B * (q * k) ≤ B * (q * (k + 1)) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        omega
      have hK_eq : 4 * B * (k + 1) = K := by dsimp [K]; ring
      have h4 : 4 * (B * (q * (k + 1))) = q * K := by
        calc 4 * (B * (q * (k + 1))) = q * (4 * B * (k + 1)) := by ring
          _ = q * K := by rw [hK_eq]
      have h_4qk : 4 * (B * (q * k)) ≤ N - T₁ + K :=
        le_trans (Nat.mul_le_mul_left 4 hBk) (le_trans h4.le hq_mul)
      have hB_exp : 4 * (B * (T₁ - n₀)) ≤ 4 * B * (T₁ - n₀ + K + 1) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_left (4 * B) (by omega)
      dsimp only [N_req] at hN_ge
      have hT1_le_N : T₁ ≤ N := by omega
      have h_4_lhs : 4 * (B * (q * k) + B * (T₁ - n₀)) < 4 * (N - n₀) := by omega
      omega
    have h2 : N - n₀ ≤ B * (q * k) + B * (T₁ - n₀) :=
      le_trans hS_hi_card (Nat.add_le_add_right (Nat.mul_le_mul_left B hsum_le) _)
    omega
  obtain ⟨j₀, _, hj₀_card⟩ := hex_block
  let B_set := S_hi ∩ Finset.Ico (T₁ + j₀ * K) (T₁ + (j₀ + 1) * K)
  let t_nat : Fin (k + 1) → ℕ := B_set.orderEmbOfCardLe hj₀_card
  have ht_mem : ∀ a : Fin (k + 1), t_nat a ∈ B_set := fun a => Finset.orderEmbOfCardLe_mem B_set hj₀_card a
  have ht_mono : StrictMono t_nat := (B_set.orderEmbOfCardLe hj₀_card).strictMono
  have ht_hit : ∀ a : Fin (k + 1), ∃ z : ℤ, f (t_nat a : ℝ) = (z : ℝ) := by
    intro a
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (ht_mem a)).1).1).2
  choose z_int hz_int using ht_hit
  let t_real : Fin (k + 1) → ℝ := fun a => (t_nat a : ℝ)
  have ht_real_mono : StrictMono t_real := fun a b hab => by
    dsimp only [t_real]; exact_mod_cast ht_mono hab
  have hIcc_sub : Set.Icc (t_real 0) (t_real (Fin.last k)) ⊆ Set.Ioi T_sep := by
    intro x hx
    have h0_ge : T₁ ≤ t_nat 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp (ht_mem 0)).1).2
    have hT1_gt : T_sep < (T₁ : ℝ) := lt_of_le_of_lt hTstar_sep hT1_gt_Tstar
    have h0_real : (T₁ : ℝ) ≤ t_real 0 := by dsimp only [t_real]; exact_mod_cast h0_ge
    exact lt_of_lt_of_le (lt_of_lt_of_le hT1_gt h0_real) hx.1
  have hf_cont_k : ContDiffOn ℝ (k : WithTop ℕ∞) f (Set.Ioi T_sep) :=
    hf_cont.of_le (by exact_mod_cast (by omega : k ≤ M_deg + 2))
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    exists_iteratedDeriv_eq_lagrange hk_pos isOpen_Ioi hf_cont_k ht_real_mono hIcc_sub
  have hξ_ge_Teps : T_eps ≤ ξ := by
    have h0_ge : T₁ ≤ t_nat 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp (ht_mem 0)).1).2
    have h0_real : (T₁ : ℝ) ≤ t_real 0 := by dsimp only [t_real]; exact_mod_cast h0_ge
    exact le_trans hT1_gt_Teps (le_trans h0_real (le_of_lt hξ_mem.1))
  have hξ_gt_Tstar : Tstar < ξ := by
    have h0_ge : T₁ ≤ t_nat 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp (ht_mem 0)).1).2
    have h0_real : (T₁ : ℝ) ≤ t_real 0 := by dsimp only [t_real]; exact_mod_cast h0_ge
    exact lt_of_lt_of_le hT1_gt_Tstar (le_trans h0_real (le_of_lt hξ_mem.1))
  have hξ_ne : iteratedDeriv k f ξ ≠ 0 := hne1 ξ hξ_gt_Tstar
  have hξ_small : |iteratedDeriv k f ξ| < eps := by
    have := hT_eps ξ hξ_ge_Teps
    simpa [Real.dist_eq] using this
  -- Integrality lower bound on the Lagrange divided difference
  let D_all : ℤ := ∏ a : Fin (k + 1), ∏ b ∈ Finset.univ.erase a, ((t_nat a : ℤ) - (t_nat b : ℤ))
  have hD_ne : D_all ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro a _
    rw [Finset.prod_ne_zero_iff]
    intro b hb
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hne : t_nat a ≠ t_nat b := ht_mono.injective.ne hab
    omega
  have hD_bound : |(D_all : ℝ)| ≤ (K : ℝ) ^ (k * (k + 1)) := by
    have h_factor_le : ∀ a : Fin (k + 1), ∀ b ∈ Finset.univ.erase a,
        |((t_nat a : ℤ) - (t_nat b : ℤ) : ℝ)| ≤ (K : ℝ) := by
      intro a b _
      have ha_Ico := Finset.mem_Ico.mp (Finset.mem_inter.mp (ht_mem a)).2
      have hb_Ico := Finset.mem_Ico.mp (Finset.mem_inter.mp (ht_mem b)).2
      rw [add_mul, one_mul] at ha_Ico hb_Ico
      push_cast
      rw [abs_le]
      constructor
      · have hba : t_nat b ≤ t_nat a + K := by omega
        have : (t_nat b : ℝ) ≤ (t_nat a : ℝ) + (K : ℝ) := by exact_mod_cast hba
        linarith
      · have hab : t_nat a ≤ t_nat b + K := by omega
        have : (t_nat a : ℝ) ≤ (t_nat b : ℝ) + (K : ℝ) := by exact_mod_cast hab
        linarith
    push_cast [D_all]
    rw [Finset.abs_prod]
    calc ∏ a : Fin (k + 1), |∏ b ∈ Finset.univ.erase a, ((t_nat a : ℝ) - (t_nat b : ℝ))|
        = ∏ a : Fin (k + 1), ∏ b ∈ Finset.univ.erase a, |((t_nat a : ℝ) - (t_nat b : ℝ))| := by
          refine Finset.prod_congr rfl fun a _ => Finset.abs_prod _ _
      _ ≤ ∏ a : Fin (k + 1), ∏ _b ∈ Finset.univ.erase a, (K : ℝ) := by
          refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _) fun a _ => ?_
          exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun b hb => h_factor_le a b hb)
      _ = ∏ _a : Fin (k + 1), (K : ℝ) ^ k := by
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
      _ = ((K : ℝ) ^ k) ^ (k + 1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (K : ℝ) ^ (k * (k + 1)) := by rw [← pow_mul]
  let A_int : ℤ := ∑ a : Fin (k + 1), z_int a *
    ((∏ a' ∈ Finset.univ.erase a, ∏ b ∈ Finset.univ.erase a', ((t_nat a' : ℤ) - (t_nat b : ℤ))))
  have hA_eq : (A_int : ℝ) = (D_all : ℝ) * ∑ a : Fin (k + 1),
      f (t_real a) / ∏ b ∈ Finset.univ.erase a, (t_real a - t_real b) := by
    rw [Finset.mul_sum]
    push_cast [A_int]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hz_int a]
    have hD_split : (D_all : ℝ) = (∏ b ∈ Finset.univ.erase a, (t_real a - t_real b)) *
        (∏ a' ∈ Finset.univ.erase a, ∏ b ∈ Finset.univ.erase a', (t_real a' - t_real b)) := by
      dsimp [D_all, t_real]
      push_cast
      exact (Finset.mul_prod_erase Finset.univ
        (fun x => ∏ b ∈ Finset.univ.erase x, ((t_nat x : ℝ) - (t_nat b : ℝ)))
        (Finset.mem_univ a)).symm
    have hden_ne : (∏ b ∈ Finset.univ.erase a, (t_real a - t_real b)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro b hb
      exact sub_ne_zero.mpr (ht_real_mono.injective.ne (Finset.mem_erase.mp hb).1.symm)
    rw [hD_split]
    dsimp only [t_real]
    push_cast
    have hden_ne' : (∏ b ∈ Finset.univ.erase a, ((t_nat a : ℝ) - (t_nat b : ℝ))) ≠ 0 := hden_ne
    field_simp [hden_ne']
  have hA_ne : A_int ≠ 0 := by
    intro h0
    have hA0 : (A_int : ℝ) = 0 := by rw [h0, Int.cast_zero]
    rw [hA_eq] at hA0
    rcases mul_eq_zero.mp hA0 with hD0 | hsum0
    · exact hD_ne (Int.cast_eq_zero.mp hD0)
    · rw [hsum0, mul_zero] at hξ_eq
      exact hξ_ne hξ_eq
  have hA_ge1 : (1 : ℝ) ≤ |(A_int : ℝ)| := by
    have : 1 ≤ |A_int| := Int.one_le_abs hA_ne
    exact_mod_cast this
  have h_lower : (k.factorial : ℝ) / (K : ℝ) ^ (k * (k + 1)) ≤ |iteratedDeriv k f ξ| := by
    have hD_pos : 0 < |(D_all : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hD_ne)
    have h1 : (k.factorial : ℝ) ≤ |(D_all : ℝ)| * |iteratedDeriv k f ξ| := by
      calc (k.factorial : ℝ) ≤ (k.factorial : ℝ) * |(A_int : ℝ)| := by
            conv_lhs => rw [← mul_one (k.factorial : ℝ)]
            gcongr
        _ = |(k.factorial : ℝ) * (A_int : ℝ)| := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ))]
        _ = |(D_all : ℝ) * ((k.factorial : ℝ) * ∑ a : Fin (k + 1),
              f (t_real a) / ∏ b ∈ Finset.univ.erase a, (t_real a - t_real b))| := by
            rw [hA_eq, ← mul_assoc, mul_comm (k.factorial : ℝ) (D_all : ℝ), mul_assoc]
        _ = |(D_all : ℝ)| * |iteratedDeriv k f ξ| := by rw [← hξ_eq, abs_mul]
    have h_div : (k.factorial : ℝ) / (K : ℝ) ^ (k * (k + 1)) ≤ (k.factorial : ℝ) / |(D_all : ℝ)| :=
      div_le_div_of_nonneg_left (by positivity) hD_pos hD_bound
    exact le_trans h_div ((div_le_iff₀ hD_pos).mpr (by rw [mul_comm]; exact h1))
  have h_lt : (k.factorial : ℝ) / ((K : ℝ) ^ (k * (k + 1)) + 1) <
      (k.factorial : ℝ) / (K : ℝ) ^ (k * (k + 1)) := by
    gcongr
    linarith
  linarith

end FamilyContradiction

section MainDisproof

lemma evalEval_eq_eval_equivMvPolynomial (q : ℤ[X][Y]) (m z : ℤ) :
    q.evalEval m z = MvPolynomial.eval ![m, z] (Polynomial.Bivariate.equivMvPolynomial ℤ q) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [map_add, evalEval_add, MvPolynomial.eval_add, ha₁, ha₂]
    | monomial k c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.Bivariate.equivMvPolynomial_C_C, Polynomial.Bivariate.equivMvPolynomial_C_X,
        Polynomial.Bivariate.equivMvPolynomial_X, evalEval_mul, evalEval_pow,
        evalEval_X, evalEval_C, eval_C, eval_X, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]

lemma evalEval_equivMvPolynomial_symm (P : MvPolynomial (Fin 2) ℤ) (m z : ℤ) :
    ((Polynomial.Bivariate.equivMvPolynomial ℤ).symm P).evalEval m z = MvPolynomial.eval ![m, z] P := by
  have h := evalEval_eq_eval_equivMvPolynomial ((Polynomial.Bivariate.equivMvPolynomial ℤ).symm P) m z
  simpa using h

lemma clearRatPolyDenom (p : ℚ[X]) :
    ∃ D : ℕ, 0 < D ∧ ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = C (D : ℚ) * p := by
  let D : ℕ := ∏ n ∈ p.support, (p.coeff n).den
  have hD_pos : 0 < D := Finset.prod_pos fun n _ => (p.coeff n).pos
  let q : ℤ[X] := ∑ n ∈ p.support, monomial n ((p.coeff n).num * ∏ k ∈ p.support.erase n, ((p.coeff k).den : ℤ))
  refine ⟨D, hD_pos, q, ?_⟩
  simp only [q, Polynomial.map_sum, Polynomial.map_monomial, eq_intCast]
  conv_rhs => rw [p.as_sum_support, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [C_mul_monomial]
  congr 1
  push_cast
  have hnum : ((p.coeff n).num : ℚ) = p.coeff n * ((p.coeff n).den : ℚ) :=
    (Rat.mul_den_eq_num (p.coeff n)).symm
  have hmul : (p.coeff n).den * ∏ k ∈ p.support.erase n, (p.coeff k).den = D :=
    Finset.mul_prod_erase p.support (fun k => (p.coeff k).den) hn
  rw [hnum, mul_assoc, show ((p.coeff n).den : ℚ) * ∏ k ∈ p.support.erase n, ((p.coeff k).den : ℚ) = (D : ℚ) from by exact_mod_cast hmul]
  ring

lemma clearRatBivarDenom (p : ℚ[X][Y]) :
    ∃ D : ℕ, 0 < D ∧ ∃ q : ℤ[X][Y],
      q.map (mapRingHom (Int.castRingHom ℚ)) = C (C (D : ℚ)) * p := by
  have h_each : ∀ n ∈ p.support, ∃ D_n : ℕ, 0 < D_n ∧
      ∃ q_n : ℤ[X], q_n.map (Int.castRingHom ℚ) = C (D_n : ℚ) * p.coeff n :=
    fun n _ => clearRatPolyDenom (p.coeff n)
  by_cases hs : p.support.Nonempty
  · choose Df hDf_pos qf hqf using fun n (hn : n ∈ p.support) => h_each n hn
    let D' : ℕ := ∏ x ∈ p.support.attach, Df x.1 x.2
    have hD'_pos : 0 < D' := Finset.prod_pos fun x _ => hDf_pos x.1 x.2
    let q' : ℤ[X][Y] := ∑ x ∈ p.support.attach,
      monomial x.1 (C (∏ y ∈ p.support.attach.erase x, (Df y.1 y.2 : ℤ)) * qf x.1 x.2)
    refine ⟨D', hD'_pos, q', ?_⟩
    simp only [q', Polynomial.map_sum, Polynomial.map_monomial, eq_intCast]
    conv_rhs => rw [p.as_sum_support, Finset.mul_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [C_mul_monomial]
    congr 1
    rw [map_mul, coe_mapRingHom, hqf x.1 x.2]
    have hmul : Df x.1 x.2 * ∏ y ∈ p.support.attach.erase x, Df y.1 y.2 = D' :=
      Finset.mul_prod_erase p.support.attach (fun y => Df y.1 y.2) (Finset.mem_attach _ x)
    rw [← mul_assoc]
    congr 1
    simp only [coe_mapRingHom, Polynomial.map_intCast, eq_intCast]
    push_cast
    simp only [← C_eq_natCast]
    rw [← map_prod C, ← C.map_mul]
    congr 1
    rw [mul_comm] at hmul
    exact_mod_cast hmul
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    have hp0 : p = 0 := Polynomial.support_eq_empty.mp hs
    subst hp0
    exact ⟨1, one_pos, 0, by simp⟩

lemma isPrimitive_of_irreducible_gt_zero {p : ℚ[X][Y]} (hirr : Irreducible p) (hdeg : 1 ≤ p.natDegree) :
    p.IsPrimitive := by
  rw [Polynomial.IsPrimitive]
  intro r hdvd
  obtain ⟨h, hh⟩ := hdvd
  rcases hirr.isUnit_or_isUnit hh with hu | hu
  · exact isUnit_C.mp hu
  · have hdeg_h : h.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have hdeg_Cr : (C r).natDegree = 0 := natDegree_C r
    have hp0 : p ≠ 0 := hirr.ne_zero
    have hr0 : C r ≠ 0 := by intro h0; rw [h0, zero_mul] at hh; exact hp0 hh
    have hh0 : h ≠ 0 := hu.ne_zero
    have hmul : p.natDegree = (C r).natDegree + h.natDegree := by
      rw [hh, natDegree_mul hr0 hh0]
    rw [hdeg_Cr, hdeg_h] at hmul
    omega

noncomputable def substXRingHom (c : ℚ) : ℚ[X] →+* ℚ[X] :=
  eval₂RingHom C (C c * X)

lemma substXRingHom_comp_inv (c : ℚ) (hc : c ≠ 0) :
    (substXRingHom c).comp (substXRingHom c⁻¹) = RingHom.id ℚ[X] := by
  apply Polynomial.ringHom_ext
  · intro q; simp [substXRingHom]
  · simp [substXRingHom, C_mul', smul_smul, mul_inv_cancel₀ hc]

noncomputable def substXRingEquiv (c : ℚ) (hc : c ≠ 0) : ℚ[X] ≃+* ℚ[X] where
  toFun := substXRingHom c
  invFun := substXRingHom c⁻¹
  left_inv x := by
    simpa [inv_inv] using RingHom.congr_fun (substXRingHom_comp_inv c⁻¹ (inv_ne_zero hc)) x
  right_inv x := RingHom.congr_fun (substXRingHom_comp_inv c hc) x
  map_mul' x y := (substXRingHom c).map_mul x y
  map_add' x y := (substXRingHom c).map_add x y

lemma eval_substXRingHom (c : ℚ) (p : ℚ[X]) (t : ℚ) :
    (substXRingHom c p).eval t = p.eval (c * t) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
  | monomial n a => simp [substXRingHom, ← C_mul_X_pow_eq_monomial]

lemma evalEval_map_substX (c : ℚ) (g : ℚ[X][Y]) (t z : ℚ) :
    (g.map (substXRingHom c)).evalEval t z = g.evalEval (c * t) z := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ hg₁ hg₂ => simp [hg₁, hg₂]
  | monomial n a => simp [evalEval, Polynomial.map_monomial, eval_substXRingHom]

noncomputable def monicizeY (g : ℚ[X][Y]) : ℚ[X][Y] :=
  Y ^ g.natDegree + ∑ i ∈ Finset.range g.natDegree,
    C (g.coeff i * g.leadingCoeff ^ (g.natDegree - 1 - i)) * Y ^ i

lemma monicizeY_monic (g : ℚ[X][Y]) (_hg : 2 ≤ g.natDegree) : (monicizeY g).Monic := by
  have hsum_deg : (∑ i ∈ Finset.range g.natDegree,
      C (g.coeff i * g.leadingCoeff ^ (g.natDegree - 1 - i)) * Y ^ i).degree < (g.natDegree : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe g.natDegree)).mpr fun i hi => ?_
    have hi_lt : i < g.natDegree := Finset.mem_range.mp hi
    calc (C (g.coeff i * g.leadingCoeff ^ (g.natDegree - 1 - i)) * Y ^ i).degree
        ≤ (C (g.coeff i * g.leadingCoeff ^ (g.natDegree - 1 - i))).degree + (Y ^ i).degree :=
          degree_mul_le _ _
      _ ≤ 0 + (i : WithBot ℕ) := by
          gcongr
          · exact degree_C_le
          · exact (degree_X_pow i).le
      _ < (g.natDegree : WithBot ℕ) := by rw [zero_add]; exact WithBot.coe_lt_coe.mpr hi_lt
  exact monic_X_pow_add hsum_deg

lemma monicizeY_natDegree (g : ℚ[X][Y]) (_hg : 2 ≤ g.natDegree) :
    (monicizeY g).natDegree = g.natDegree := by
  have hsum_deg : (∑ i ∈ Finset.range g.natDegree,
      C (g.coeff i * g.leadingCoeff ^ (g.natDegree - 1 - i)) * Y ^ i).degree < (g.natDegree : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe g.natDegree)).mpr fun i hi => ?_
    have hi_lt : i < g.natDegree := Finset.mem_range.mp hi
    calc (C (g.coeff i * g.leadingCoeff ^ (g.natDegree - 1 - i)) * Y ^ i).degree
        ≤ (C (g.coeff i * g.leadingCoeff ^ (g.natDegree - 1 - i))).degree + (Y ^ i).degree :=
          degree_mul_le _ _
      _ ≤ 0 + (i : WithBot ℕ) := by
          gcongr
          · exact degree_C_le
          · exact (degree_X_pow i).le
      _ < (g.natDegree : WithBot ℕ) := by rw [zero_add]; exact WithBot.coe_lt_coe.mpr hi_lt
  dsimp [monicizeY]
  rw [natDegree_add_eq_left_of_degree_lt (by simpa [degree_X_pow] using hsum_deg), natDegree_X_pow]

lemma monicizeY_evalEval (g : ℚ[X][Y]) (hg : 2 ≤ g.natDegree) (t z : ℚ) :
    (monicizeY g).evalEval t (g.leadingCoeff.eval t * z) =
      (g.leadingCoeff.eval t) ^ (g.natDegree - 1) * g.evalEval t z := by
  let L : ℚ := g.leadingCoeff.eval t
  dsimp [monicizeY]
  simp only [evalEval_add, evalEval_pow, evalEval_X, evalEval_finsetSum, evalEval_mul, evalEval_C]
  have h_sum_g : g.evalEval t z =
      L * z ^ g.natDegree + ∑ i ∈ Finset.range g.natDegree, (g.coeff i).eval t * z ^ i := by
    conv_lhs => rw [g.as_sum_range]
    rw [Finset.sum_range_succ, evalEval_add, evalEval_finsetSum, add_comm]
    congr 1
    · dsimp [L]; rw [Polynomial.leadingCoeff]
      simp [evalEval, eval_monomial]
    · refine Finset.sum_congr rfl fun i _ => by simp [evalEval, eval_monomial]
  rw [h_sum_g, mul_add]
  have h_lead : (L * z) ^ g.natDegree = L ^ (g.natDegree - 1) * (L * z ^ g.natDegree) := by
    have hpow : L ^ g.natDegree = L ^ (g.natDegree - 1) * L := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ g.natDegree), pow_succ]
    rw [mul_pow, hpow]
    ring
  rw [h_lead, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_lt : i < g.natDegree := Finset.mem_range.mp hi
  have hpow : L ^ (g.natDegree - 1 - i) * L ^ i = L ^ (g.natDegree - 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  simp only [eval_mul, eval_pow]
  calc (g.coeff i).eval t * L ^ (g.natDegree - 1 - i) * (L * z) ^ i
      = (g.coeff i).eval t * (L ^ (g.natDegree - 1 - i) * L ^ i) * z ^ i := by rw [mul_pow]; ring
    _ = L ^ (g.natDegree - 1) * ((g.coeff i).eval t * z ^ i) := by rw [hpow]; ring

lemma monicizeY_irreducible (g : ℚ[X][Y]) (hg : 2 ≤ g.natDegree)
    (hirr : Irreducible (g.map (algebraMap ℚ[X] (RatFunc ℚ)))) :
    Irreducible ((monicizeY g).map (algebraMap ℚ[X] (RatFunc ℚ))) := by
  let K := RatFunc ℚ
  let φ := algebraMap ℚ[X] K
  let l : K := algebraMap ℚ[X] K g.leadingCoeff
  have hl_ne : l ≠ 0 := RatFunc.algebraMap_ne_zero (leadingCoeff_ne_zero.mpr (by
    intro h0; rw [h0, natDegree_zero] at hg; omega))
  let e_fwd : Polynomial K →+* Polynomial K := eval₂RingHom C (C l⁻¹ * X)
  let e_inv : Polynomial K →+* Polynomial K := eval₂RingHom C (C l * X)
  have h_comp1 : e_fwd.comp e_inv = RingHom.id (Polynomial K) := by
    apply Polynomial.ringHom_ext
    · intro c; simp [e_fwd, e_inv]
    · simp [e_fwd, e_inv, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hl_ne]
  have h_comp2 : e_inv.comp e_fwd = RingHom.id (Polynomial K) := by
    apply Polynomial.ringHom_ext
    · intro c; simp [e_fwd, e_inv]
    · simp [e_fwd, e_inv, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hl_ne]
  let e : Polynomial K ≃+* Polynomial K :=
    { toFun := e_fwd
      invFun := e_inv
      left_inv := fun x => RingHom.congr_fun h_comp2 x
      right_inv := fun x => RingHom.congr_fun h_comp1 x
      map_mul' := e_fwd.map_mul
      map_add' := e_fwd.map_add }
  have hirr_e : Irreducible (e (g.map φ)) :=
    (MulEquiv.irreducible_iff (f := e.toMulEquiv) (x := g.map φ)).mpr hirr
  have h_eq : C (l ^ (g.natDegree - 1)) * e (g.map φ) = (monicizeY g).map φ := by
    have h_g_sum : g = C g.leadingCoeff * Y ^ g.natDegree +
        ∑ i ∈ Finset.range g.natDegree, C (g.coeff i) * Y ^ i := by
      conv_lhs => rw [g.as_sum_range]
      rw [Finset.sum_range_succ, leadingCoeff, add_comm]
      congr 1
      · simp [C_mul_X_pow_eq_monomial]
      · refine Finset.sum_congr rfl fun i _ => by simp [C_mul_X_pow_eq_monomial]
    have hg_map : g.map φ = C l * X ^ g.natDegree +
        ∑ i ∈ Finset.range g.natDegree, C (φ (g.coeff i)) * X ^ i := by
      conv_lhs => rw [h_g_sum]
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sum,
        Polynomial.map_C, Polynomial.map_X]
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow]
      rfl
    rw [hg_map]
    have h_e : e (C l * X ^ g.natDegree +
          ∑ i ∈ Finset.range g.natDegree, C (φ (g.coeff i)) * X ^ i) =
        e_fwd (C l * X ^ g.natDegree) +
          ∑ i ∈ Finset.range g.natDegree, e_fwd (C (φ (g.coeff i)) * X ^ i) := by
      simp [e]
    rw [h_e]
    simp only [e_fwd, coe_eval₂RingHom, map_add, map_mul, map_pow, eval₂_C, eval₂_X]
    rw [mul_add, Finset.mul_sum]
    dsimp [monicizeY]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow]
    congr 1
    · simp only [mul_pow, ← Polynomial.C.map_pow, ← mul_assoc, ← Polynomial.C.map_mul]
      have h1 : l ^ (g.natDegree - 1) * l * (l⁻¹) ^ g.natDegree = 1 := by
        have hpow : l ^ g.natDegree = l ^ (g.natDegree - 1) * l := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ g.natDegree), pow_succ]
        rw [inv_pow, ← hpow]
        exact mul_inv_cancel₀ (pow_ne_zero _ hl_ne)
      rw [h1, map_one, one_mul]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < g.natDegree := Finset.mem_range.mp hi
      simp only [mul_pow, ← Polynomial.C.map_pow, ← mul_assoc, ← Polynomial.C.map_mul]
      apply congrArg (· * X ^ i)
      apply congrArg C
      have hpow : l ^ (g.natDegree - 1 - i) * l ^ i = l ^ (g.natDegree - 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [map_mul, map_pow, inv_pow, ← hpow, mul_assoc, mul_comm (φ (g.coeff i)) (l ^ i)⁻¹,
        mul_assoc (l ^ (g.natDegree - 1 - i)) (l ^ i), ← mul_assoc (l ^ i) (l ^ i)⁻¹,
        mul_inv_cancel₀ (pow_ne_zero i hl_ne), one_mul, mul_comm]
  rw [← h_eq]
  have hu : IsUnit (C (l ^ (g.natDegree - 1))) := IsUnit.map C (IsUnit.mk0 _ (pow_ne_zero _ hl_ne))
  exact (associated_unit_mul_left (e (g.map φ)) _ hu).irreducible_iff.mpr hirr_e

end MainDisproof

end OMA.Disproof504430

open Polynomial
open scoped Polynomial.Bivariate

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504430.main) := by
  intro ⟨P, hP⟩
  let P_XY : ℤ[X][Y] := (Polynomial.Bivariate.equivMvPolynomial ℤ).symm P
  have hP_eval : ∀ m z : ℤ, m ≠ 0 ↔ ∃ z0 : ℤ, P_XY.evalEval m z0 = 0 := by
    intro m _
    simpa [P_XY, OMA.Disproof504430.evalEval_equivMvPolynomial_symm] using hP m
  have hP_zero : ∀ z : ℤ, P_XY.evalEval 0 z ≠ 0 := by
    intro z hz
    have h0 := (hP 0).mpr ⟨z, by rwa [← OMA.Disproof504430.evalEval_equivMvPolynomial_symm]⟩
    exact h0 rfl
  let P_Q : ℚ[X][Y] := P_XY.map (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hPQ_ne : P_Q ≠ 0 := by
    intro h0
    have h1 : P_Q.evalEval 0 0 = 0 := by rw [h0, Polynomial.evalEval_zero]
    have h2 : P_Q.evalEval ((0 : ℤ) : ℚ) ((0 : ℤ) : ℚ) = ((P_XY.evalEval 0 0 : ℤ) : ℚ) := by
      simpa using Polynomial.map_mapRingHom_evalEval (Int.castRingHom ℚ) P_XY 0 0
    rw [Int.cast_zero] at h2
    rw [h1] at h2
    have h3 : P_XY.evalEval 0 0 = 0 := Int.cast_eq_zero.mp h2.symm
    exact hP_zero 0 h3
  obtain ⟨u_unit, hu_eq⟩ := UniqueFactorizationMonoid.factors_prod hPQ_ne
  let F : Multiset ℚ[X][Y] := UniqueFactorizationMonoid.factors P_Q
  have hF_irr : ∀ g ∈ F, Irreducible g := fun g hg =>
    UniqueFactorizationMonoid.irreducible_of_factor g hg
  have hPQ_fac : ∀ m z : ℤ, P_XY.evalEval m z = 0 ↔ ∃ g ∈ F.toList, g.evalEval (m : ℚ) (z : ℚ) = 0 := by
    intro m z
    have h_int : P_XY.evalEval m z = 0 ↔ P_Q.evalEval (m : ℚ) (z : ℚ) = 0 := by
      have h2 := Polynomial.map_mapRingHom_evalEval (Int.castRingHom ℚ) P_XY m z
      change P_Q.evalEval (m : ℚ) (z : ℚ) = ((P_XY.evalEval m z : ℤ) : ℚ) at h2
      rw [h2, Int.cast_eq_zero]
    rw [h_int, ← hu_eq, Polynomial.evalEval_mul]
    have hu_ne : (u_unit : ℚ[X][Y]).evalEval (m : ℚ) (z : ℚ) ≠ 0 := by
      have hu_deg : (u_unit : ℚ[X][Y]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u_unit.isUnit
      have hu_C := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
      have hu_c0 : IsUnit ((u_unit : ℚ[X][Y]).coeff 0) := by
        have h1 : IsUnit (Polynomial.C ((u_unit : ℚ[X][Y]).coeff 0)) := by
          rw [← hu_C]; exact u_unit.isUnit
        exact Polynomial.isUnit_C.mp h1
      have hc0_deg : ((u_unit : ℚ[X][Y]).coeff 0).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_c0
      have hc0_C := Polynomial.eq_C_of_natDegree_eq_zero hc0_deg
      have hne0 : ((u_unit : ℚ[X][Y]).coeff 0).coeff 0 ≠ 0 := by
        intro hz
        rw [hz, map_zero] at hc0_C
        rw [hc0_C] at hu_c0
        exact not_isUnit_zero hu_c0
      rw [hu_C, hc0_C, Polynomial.evalEval_CC]
      exact hne0
    rw [mul_eq_zero, or_iff_left hu_ne, Polynomial.evalEval_multiset_prod, Multiset.prod_eq_zero_iff]
    simp only [Multiset.mem_map, Multiset.mem_toList]
    rfl
  let L := F.toList
  have hL_irr : ∀ g ∈ L, Irreducible g := fun g hg => hF_irr g (Multiset.mem_toList.mp hg)
  -- Classify factors g ∈ L:
  -- 1. g.natDegree = 0: finitely many roots m : ℤ
  -- 2. g.natDegree = 1 ∧ 1 ≤ (g.coeff 1).natDegree: finitely many roots m : ℤ
  -- 3. g.natDegree = 1 ∧ (g.coeff 1).natDegree = 0: gives nonzero c_g : ℤ, and c_g ∣ m → no root z : ℤ!
  -- 4. 2 ≤ g.natDegree: kept!
  have h_deg0 : ∀ g ∈ L, g.natDegree = 0 →
      ∃ B : ℕ, ∀ m : ℤ, B < m.natAbs → ∀ z : ℤ, g.evalEval (m : ℚ) (z : ℚ) ≠ 0 := by
    intro g hg hdeg0
    have hg_C := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have h0_ne : g.coeff 0 ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hg_C
      exact (hL_irr g hg).ne_zero hg_C
    let S := (g.coeff 0).roots.toFinset
    let B : ℕ := S.sup (fun r : ℚ => Nat.ceil |r|)
    refine ⟨B, fun m hm z hz => ?_⟩
    rw [hg_C, Polynomial.evalEval_C] at hz
    have hr_mem : (m : ℚ) ∈ S := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots h0_ne, Polynomial.IsRoot.def]
      exact hz
    have hle : Nat.ceil |(m : ℚ)| ≤ B := Finset.le_sup (f := fun r : ℚ => Nat.ceil |r|) hr_mem
    have h1 : (m.natAbs : ℚ) = |(m : ℚ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    have h2 : m.natAbs ≤ Nat.ceil |(m : ℚ)| := by
      have h_q : (m.natAbs : ℚ) ≤ (Nat.ceil |(m : ℚ)| : ℚ) := by
        rw [h1]; exact Nat.le_ceil _
      exact_mod_cast h_q
    omega
  have h_deg1_nc : ∀ g ∈ L, g.natDegree = 1 → 1 ≤ (g.coeff 1).natDegree →
      ∃ B : ℕ, ∀ m : ℤ, B < m.natAbs → ∀ z : ℤ, g.evalEval (m : ℚ) (z : ℚ) ≠ 0 := by
    intro g hg hdeg1 ha_deg
    let a := g.coeff 1
    let b := g.coeff 0
    have hg_eq : g = Polynomial.C a * Polynomial.X + Polynomial.C b := by
      rw [Polynomial.eq_X_add_C_of_degree_le_one (p := g)
        (by rw [Polynomial.degree_eq_natDegree (hL_irr g hg).ne_zero, hdeg1]; exact le_rfl)]
    have ha_ne : a ≠ 0 := by
      intro h0
      dsimp only [a] at h0
      rw [h0, Polynomial.natDegree_zero] at ha_deg
      omega
    have hndvd : ¬ a ∣ b := by
      intro ⟨q, hq⟩
      have hfac : g = Polynomial.C a * (Polynomial.X + Polynomial.C q) := by
        rw [hg_eq, hq, mul_add, ← map_mul]
      rcases (hL_irr g hg).isUnit_or_isUnit hfac with hu | hu
      · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (Polynomial.isUnit_C.mp hu)
        dsimp only [a] at hdeg
        omega
      · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h1 : (Polynomial.X + Polynomial.C q : ℚ[X][Y]).natDegree = 1 :=
          Polynomial.natDegree_X_add_C q
        omega
    let q := b / a
    let r := b % a
    have h_div_eq : b = a * q + r := (EuclideanDomain.div_add_mod b a).symm
    have hr_ne : r ≠ 0 := by
      intro hr0
      apply hndvd
      rw [hr0, add_zero] at h_div_eq
      exact ⟨q, h_div_eq⟩
    have hr_deg : r.natDegree < a.natDegree := by
      have hdeg := Polynomial.degree_mod_lt b ha_ne
      change r.degree < a.degree at hdeg
      rw [Polynomial.degree_eq_natDegree hr_ne, Polynomial.degree_eq_natDegree ha_ne] at hdeg
      exact WithBot.coe_lt_coe.mp hdeg
    obtain ⟨Da, hDa_pos, a', ha'⟩ := OMA.Disproof504430.clearRatPolyDenom a
    obtain ⟨Db, hDb_pos, b', hb'⟩ := OMA.Disproof504430.clearRatPolyDenom b
    obtain ⟨Dq, hDq_pos, q', hq'⟩ := OMA.Disproof504430.clearRatPolyDenom q
    obtain ⟨Dr, hDr_pos, r', hr'⟩ := OMA.Disproof504430.clearRatPolyDenom r
    let D : ℕ := Da * Db * Dq * Dr
    have hD_pos : 0 < D := by positivity
    let a_int : ℤ[X] := Polynomial.C ((Db * Dq * Dr : ℕ) : ℤ) * a'
    let b_int : ℤ[X] := Polynomial.C ((Da * Dq * Dr : ℕ) : ℤ) * b'
    let q_int : ℤ[X] := Polynomial.C ((Da * Db * Dr : ℕ) : ℤ) * q'
    let r_int : ℤ[X] := Polynomial.C ((Da * Db * Dq : ℕ) : ℤ) * r'
    have ha_map : a_int.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * a := by
      dsimp only [a_int]
      rw [Polynomial.map_mul, Polynomial.map_C, ha', ← mul_assoc]
      have h_c : Polynomial.C ((Int.castRingHom ℚ) ((Db * Dq * Dr : ℕ) : ℤ)) * Polynomial.C (Da : ℚ) =
          Polynomial.C (D : ℚ) := by
        rw [← Polynomial.C.map_mul]
        exact congrArg Polynomial.C (by simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, D]; ring)
      rw [h_c]
    have hb_map : b_int.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * b := by
      dsimp only [b_int]
      rw [Polynomial.map_mul, Polynomial.map_C, hb', ← mul_assoc]
      have h_c : Polynomial.C ((Int.castRingHom ℚ) ((Da * Dq * Dr : ℕ) : ℤ)) * Polynomial.C (Db : ℚ) =
          Polynomial.C (D : ℚ) := by
        rw [← Polynomial.C.map_mul]
        exact congrArg Polynomial.C (by simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, D]; ring)
      rw [h_c]
    have hq_map : q_int.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * q := by
      dsimp only [q_int]
      rw [Polynomial.map_mul, Polynomial.map_C, hq', ← mul_assoc]
      have h_c : Polynomial.C ((Int.castRingHom ℚ) ((Da * Db * Dr : ℕ) : ℤ)) * Polynomial.C (Dq : ℚ) =
          Polynomial.C (D : ℚ) := by
        rw [← Polynomial.C.map_mul]
        exact congrArg Polynomial.C (by simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, D]; ring)
      rw [h_c]
    have hr_map : r_int.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * r := by
      dsimp only [r_int]
      rw [Polynomial.map_mul, Polynomial.map_C, hr', ← mul_assoc]
      have h_c : Polynomial.C ((Int.castRingHom ℚ) ((Da * Db * Dq : ℕ) : ℤ)) * Polynomial.C (Dr : ℚ) =
          Polynomial.C (D : ℚ) := by
        rw [← Polynomial.C.map_mul]
        exact congrArg Polynomial.C (by simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, D])
      rw [h_c]
    have h_int_rel : Polynomial.C ((D : ℕ) : ℤ) * b_int = a_int * q_int + Polynomial.C ((D : ℕ) : ℤ) * r_int := by
      apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
      have hL : (Polynomial.C ((D : ℕ) : ℤ) * b_int).map (Int.castRingHom ℚ) =
          Polynomial.C (D : ℚ) * (Polynomial.C (D : ℚ) * b) := by
        rw [Polynomial.map_mul, hb_map, Polynomial.map_C, eq_intCast, Int.cast_natCast]
      have hR1 : (a_int * q_int).map (Int.castRingHom ℚ) =
          (Polynomial.C (D : ℚ) * a) * (Polynomial.C (D : ℚ) * q) := by
        rw [Polynomial.map_mul, ha_map, hq_map]
      have hR2 : (Polynomial.C ((D : ℕ) : ℤ) * r_int).map (Int.castRingHom ℚ) =
          Polynomial.C (D : ℚ) * (Polynomial.C (D : ℚ) * r) := by
        rw [Polynomial.map_mul, hr_map, Polynomial.map_C, eq_intCast, Int.cast_natCast]
      rw [Polynomial.map_add, hL, hR1, hR2]
      have h_eq' : Polynomial.C ((D : ℚ) * (D : ℚ)) * b =
          Polynomial.C ((D : ℚ) * (D : ℚ)) * (a * q + r) := by rw [← h_div_eq]
      rw [mul_add] at h_eq'
      calc Polynomial.C (D : ℚ) * (Polynomial.C (D : ℚ) * b)
          = Polynomial.C ((D : ℚ) * (D : ℚ)) * b := by rw [← mul_assoc, ← Polynomial.C.map_mul]
        _ = Polynomial.C ((D : ℚ) * (D : ℚ)) * (a * q) + Polynomial.C ((D : ℚ) * (D : ℚ)) * r := h_eq'
        _ = (Polynomial.C (D : ℚ) * a) * (Polynomial.C (D : ℚ) * q) +
              Polynomial.C (D : ℚ) * (Polynomial.C (D : ℚ) * r) := by
            rw [← mul_assoc (Polynomial.C (D : ℚ)) (Polynomial.C (D : ℚ)) r, ← Polynomial.C.map_mul]
            congr 1
            calc Polynomial.C ((D : ℚ) * (D : ℚ)) * (a * q)
                = (Polynomial.C (D : ℚ) * Polynomial.C (D : ℚ)) * (a * q) := by rw [Polynomial.C.map_mul]
              _ = (Polynomial.C (D : ℚ) * a) * (Polynomial.C (D : ℚ) * q) := by ring
    have hr_int_ne : r_int ≠ 0 := by
      intro h0
      have h1 : (r_int.map (Int.castRingHom ℚ)) = 0 := by rw [h0, Polynomial.map_zero]
      rw [hr_map] at h1
      have hC_ne : Polynomial.C (D : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr (by positivity)
      exact hr_ne ((mul_eq_zero.mp h1).resolve_left hC_ne)
    have ha_int_deg : a_int.natDegree = a.natDegree := by
      have h_deg1 : (a_int.map (Int.castRingHom ℚ)).natDegree = a_int.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) _
      have h_deg2 : (Polynomial.C (D : ℚ) * a).natDegree = a.natDegree :=
        Polynomial.natDegree_C_mul (by positivity)
      rw [← h_deg1, ha_map, h_deg2]
    have hr_int_deg : r_int.natDegree < a_int.natDegree := by
      have h_deg1 : (r_int.map (Int.castRingHom ℚ)).natDegree = r_int.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) _
      have h_deg2 : (Polynomial.C (D : ℚ) * r).natDegree = r.natDegree :=
        Polynomial.natDegree_C_mul (by positivity)
      rw [← h_deg1, hr_map, h_deg2, ha_int_deg]
      exact hr_deg
    -- For sufficiently large |m|, 0 < |(D * r_int).eval m| < |a_int.eval m|
    let R_poly := Polynomial.C ((D : ℕ) : ℤ) * r_int
    have hR_ne : R_poly ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (by positivity)) hr_int_ne
    have hR_deg : R_poly.natDegree < a_int.natDegree :=
      lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hr_int_deg
    let M_coeff_R : ℕ := ∑ i ∈ Finset.range (R_poly.natDegree + 1), (R_poly.coeff i).natAbs
    let M_coeff_a : ℕ := ∑ i ∈ Finset.range a_int.natDegree, (a_int.coeff i).natAbs
    let R_roots_bound : ℕ :=
      ((R_poly.map (Int.castRingHom ℝ)).roots.toFinset).sup (fun x : ℝ => Nat.ceil |x|)
    let B : ℕ := max R_roots_bound (M_coeff_R + M_coeff_a + 2)
    refine ⟨B, fun m hm z hz => ?_⟩
    rw [hg_eq, Polynomial.evalEval_add, Polynomial.evalEval_mul, Polynomial.evalEval_C,
      Polynomial.evalEval_X, Polynomial.evalEval_C] at hz
    have h_ab_m : a_int.eval m * z + b_int.eval m = 0 := by
      apply Int.cast_injective (α := ℚ)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_zero]
      have ha_ev : ((a_int.eval m : ℤ) : ℚ) = (D : ℚ) * a.eval (m : ℚ) := by
        have h1 : (a_int.map (Int.castRingHom ℚ)).eval (m : ℚ) = ((a_int.eval m : ℤ) : ℚ) := by
          rw [Polynomial.eval_map]
          exact Polynomial.eval₂_hom (Int.castRingHom ℚ) m
        rw [← h1, ha_map, Polynomial.eval_mul, Polynomial.eval_C]
      have hb_ev : ((b_int.eval m : ℤ) : ℚ) = (D : ℚ) * b.eval (m : ℚ) := by
        have h1 : (b_int.map (Int.castRingHom ℚ)).eval (m : ℚ) = ((b_int.eval m : ℤ) : ℚ) := by
          rw [Polynomial.eval_map]
          exact Polynomial.eval₂_hom (Int.castRingHom ℚ) m
        rw [← h1, hb_map, Polynomial.eval_mul, Polynomial.eval_C]
      rw [ha_ev, hb_ev]
      calc (D : ℚ) * a.eval (m : ℚ) * (z : ℚ) + (D : ℚ) * b.eval (m : ℚ)
          = (D : ℚ) * (a.eval (m : ℚ) * (z : ℚ) + b.eval (m : ℚ)) := by ring
        _ = 0 := by rw [hz, mul_zero]
    have hdvd_b : a_int.eval m ∣ b_int.eval m := ⟨-z, by linarith⟩
    have hdvd_R : a_int.eval m ∣ R_poly.eval m := by
      have h_rel_m := congrArg (Polynomial.eval m) h_int_rel
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at h_rel_m
      have hdvd1 : a_int.eval m ∣ (D : ℤ) * b_int.eval m := dvd_mul_of_dvd_right hdvd_b _
      have hdvd2 : a_int.eval m ∣ a_int.eval m * q_int.eval m := dvd_mul_right _ _
      rw [h_rel_m] at hdvd1
      have hdvd1' : a_int.eval m ∣ a_int.eval m * q_int.eval m + R_poly.eval m := by
        simpa only [R_poly, Polynomial.eval_mul, Polynomial.eval_C] using hdvd1
      exact (dvd_add_right hdvd2).mp hdvd1'
    have hR_ne_m : R_poly.eval m ≠ 0 := by
      intro h0
      have h_map_R : (R_poly.map (Int.castRingHom ℝ)).eval (m : ℝ) = 0 := by
        rw [Polynomial.eval_map]
        change R_poly.eval₂ (Int.castRingHom ℝ) ((Int.castRingHom ℝ) m) = 0
        rw [Polynomial.eval₂_hom (Int.castRingHom ℝ) m, h0, map_zero]
      have hR_map_ne : R_poly.map (Int.castRingHom ℝ) ≠ 0 := by
        intro h0'
        exact hR_ne (Polynomial.map_injective (Int.castRingHom ℝ) (Int.cast_injective (α := ℝ)) (by simpa using h0'))
      have hmem : (m : ℝ) ∈ (R_poly.map (Int.castRingHom ℝ)).roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_map_ne, Polynomial.IsRoot.def]
        exact h_map_R
      have hle := Finset.le_sup (f := fun x : ℝ => Nat.ceil |x|) hmem
      have h1 : (m.natAbs : ℝ) = |(m : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      have h2 : m.natAbs ≤ Nat.ceil |(m : ℝ)| := by
        have h_real : (m.natAbs : ℝ) ≤ (Nat.ceil |(m : ℝ)| : ℝ) := by
          rw [h1]; exact Nat.le_ceil _
        exact_mod_cast h_real
      omega
    have h_abs_nat : (a_int.eval m).natAbs ≤ (R_poly.eval m).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hR_ne_m) (Int.natAbs_dvd_natAbs.mpr hdvd_R)
    -- Compare |R_poly.eval m| < |a_int.eval m| for m.natAbs > B
    have hm_gt : M_coeff_R + M_coeff_a + 2 ≤ m.natAbs := by omega
    have hR_bound : (R_poly.eval m).natAbs ≤ M_coeff_R * m.natAbs ^ R_poly.natDegree := by
      rw [Polynomial.eval_eq_sum_range]
      calc (∑ i ∈ Finset.range (R_poly.natDegree + 1), R_poly.coeff i * m ^ i).natAbs
          ≤ ∑ i ∈ Finset.range (R_poly.natDegree + 1), (R_poly.coeff i * m ^ i).natAbs :=
            Int.natAbs_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (R_poly.natDegree + 1), (R_poly.coeff i).natAbs * m.natAbs ^ R_poly.natDegree := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Int.natAbs_mul, Int.natAbs_pow]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        _ = M_coeff_R * m.natAbs ^ R_poly.natDegree := (Finset.sum_mul _ _ _).symm
    have ha_lower : m.natAbs ^ a_int.natDegree ≤ (a_int.eval m).natAbs + M_coeff_a * m.natAbs ^ (a_int.natDegree - 1) := by
      have ha_eq : a_int.eval m = a_int.leadingCoeff * m ^ a_int.natDegree +
          ∑ i ∈ Finset.range a_int.natDegree, a_int.coeff i * m ^ i := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.leadingCoeff, add_comm]
      have hlc_ge : 1 ≤ a_int.leadingCoeff.natAbs := by
        have hlc_ne : a_int.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
          intro h0; rw [h0, Polynomial.natDegree_zero] at ha_int_deg; omega)
        omega
      have h1 : (a_int.leadingCoeff * m ^ a_int.natDegree).natAbs ≤
          (a_int.eval m).natAbs + (∑ i ∈ Finset.range a_int.natDegree, a_int.coeff i * m ^ i).natAbs := by
        have hsub : a_int.leadingCoeff * m ^ a_int.natDegree =
            a_int.eval m - ∑ i ∈ Finset.range a_int.natDegree, a_int.coeff i * m ^ i := by linarith
        rw [hsub]
        exact Int.natAbs_sub_le _ _
      have h2 : (∑ i ∈ Finset.range a_int.natDegree, a_int.coeff i * m ^ i).natAbs ≤
          M_coeff_a * m.natAbs ^ (a_int.natDegree - 1) := by
        calc (∑ i ∈ Finset.range a_int.natDegree, a_int.coeff i * m ^ i).natAbs
            ≤ ∑ i ∈ Finset.range a_int.natDegree, (a_int.coeff i * m ^ i).natAbs := Int.natAbs_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range a_int.natDegree, (a_int.coeff i).natAbs * m.natAbs ^ (a_int.natDegree - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [Int.natAbs_mul, Int.natAbs_pow]
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
                (Nat.le_pred_of_lt (Finset.mem_range.mp hi)))
          _ = M_coeff_a * m.natAbs ^ (a_int.natDegree - 1) := (Finset.sum_mul _ _ _).symm
      have h3 : m.natAbs ^ a_int.natDegree ≤ (a_int.leadingCoeff * m ^ a_int.natDegree).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_pow]
        exact Nat.le_mul_of_pos_left _ hlc_ge
      omega
    have ha_deg_pos : 1 ≤ a_int.natDegree := by omega
    have hR_deg_le : R_poly.natDegree ≤ a_int.natDegree - 1 := by omega
    have hpow_le : m.natAbs ^ R_poly.natDegree ≤ m.natAbs ^ (a_int.natDegree - 1) :=
      Nat.pow_le_pow_right (by omega) hR_deg_le
    have h_big : m.natAbs * m.natAbs ^ (a_int.natDegree - 1) ≤ (M_coeff_R + M_coeff_a) * m.natAbs ^ (a_int.natDegree - 1) := by
      calc m.natAbs * m.natAbs ^ (a_int.natDegree - 1)
          = m.natAbs ^ a_int.natDegree := by
              conv_rhs => rw [← Nat.sub_add_cancel ha_deg_pos, pow_succ']
        _ ≤ (a_int.eval m).natAbs + M_coeff_a * m.natAbs ^ (a_int.natDegree - 1) := ha_lower
        _ ≤ (R_poly.eval m).natAbs + M_coeff_a * m.natAbs ^ (a_int.natDegree - 1) := by omega
        _ ≤ M_coeff_R * m.natAbs ^ R_poly.natDegree + M_coeff_a * m.natAbs ^ (a_int.natDegree - 1) := by omega
        _ ≤ M_coeff_R * m.natAbs ^ (a_int.natDegree - 1) + M_coeff_a * m.natAbs ^ (a_int.natDegree - 1) := by gcongr
        _ = (M_coeff_R + M_coeff_a) * m.natAbs ^ (a_int.natDegree - 1) := by ring
    have hpow_pos : 0 < m.natAbs ^ (a_int.natDegree - 1) := Nat.pow_pos (by omega : 0 < m.natAbs)
    have hm_le := Nat.le_of_mul_le_mul_right h_big hpow_pos
    omega
  have h_deg1_const : ∀ g ∈ L, g.natDegree = 1 → (g.coeff 1).natDegree = 0 →
      ∃ c_int : ℤ, c_int ≠ 0 ∧ ∀ m : ℤ, c_int ∣ m → ∀ z : ℤ, g.evalEval (m : ℚ) (z : ℚ) ≠ 0 := by
    intro g hg hdeg1 ha_deg
    let a := g.coeff 1
    let b := g.coeff 0
    have ha_ne : a ≠ 0 := fun h0 => by
      exact absurd (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, hdeg1]; exact h0))
        (hL_irr g hg).ne_zero
    have ha_C := Polynomial.eq_C_of_natDegree_eq_zero ha_deg
    let c : ℚ := a.coeff 0
    have hc_ne : c ≠ 0 := by
      intro h0
      dsimp only [c] at h0
      rw [h0, map_zero] at ha_C
      exact ha_ne ha_C
    obtain ⟨Db, hDb_pos, b', hb'⟩ := OMA.Disproof504430.clearRatPolyDenom b
    let D : ℕ := c.den * Db
    have hD_pos : 0 < D := Nat.mul_pos c.pos hDb_pos
    let c_int : ℤ := c.num * (Db : ℤ)
    let b_int : ℤ[X] := Polynomial.C (c.den : ℤ) * b'
    have hc_int_ne : c_int ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hc_ne) (by exact_mod_cast hDb_pos.ne')
    have hc_eq : (c_int : ℚ) = (D : ℚ) * c := by
      push_cast [c_int, D]
      rw [← Rat.mul_den_eq_num]
      ring
    have hb_eq : ∀ m : ℤ, ((b_int.eval m : ℤ) : ℚ) = (D : ℚ) * b.eval (m : ℚ) := by
      intro m
      have h1 : (b_int.map (Int.castRingHom ℚ)).eval (m : ℚ) = ((b_int.eval m : ℤ) : ℚ) := by
        rw [Polynomial.eval_map]
        exact Polynomial.eval₂_hom (Int.castRingHom ℚ) m
      have h2 : b_int.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * b := by
        dsimp only [b_int]
        rw [Polynomial.map_mul, Polynomial.map_C, hb', ← mul_assoc]
        have h_c : Polynomial.C ((Int.castRingHom ℚ) (c.den : ℤ)) * Polynomial.C (Db : ℚ) =
            Polynomial.C (D : ℚ) := by
          rw [← Polynomial.C.map_mul]
          congr 1
          simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, D]
        rw [h_c]
      rw [← h1, h2, Polynomial.eval_mul, Polynomial.eval_C]
    have hg_eq : g = Polynomial.C a * Polynomial.X + Polynomial.C b := by
      rw [Polynomial.eq_X_add_C_of_degree_le_one (p := g)
        (by rw [Polynomial.degree_eq_natDegree (hL_irr g hg).ne_zero, hdeg1]; exact le_rfl)]
    have h_ev : ∀ m z : ℤ, g.evalEval (m : ℚ) (z : ℚ) = 0 ↔ c_int * z + b_int.eval m = 0 := by
      intro m z
      rw [hg_eq, Polynomial.evalEval_add, Polynomial.evalEval_mul, Polynomial.evalEval_C,
        Polynomial.evalEval_X, Polynomial.evalEval_C]
      dsimp only [a]
      rw [ha_C, Polynomial.eval_C]
      constructor
      · intro hz
        apply Int.cast_injective (α := ℚ)
        simp only [Int.cast_add, Int.cast_mul, Int.cast_zero]
        rw [hc_eq, hb_eq]
        calc (D : ℚ) * c * (z : ℚ) + (D : ℚ) * b.eval (m : ℚ)
            = (D : ℚ) * (c * (z : ℚ) + b.eval (m : ℚ)) := by ring
          _ = 0 := by rw [hz, mul_zero]
      · intro hz
        have hD_q : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
        apply mul_left_cancel₀ hD_q
        rw [mul_zero]
        have h1 : ((c_int * z + b_int.eval m : ℤ) : ℚ) = 0 := by rw [hz, Int.cast_zero]
        simp only [Int.cast_add, Int.cast_mul] at h1
        rw [hc_eq, hb_eq] at h1
        linarith
    have h_ndvd0 : ¬ c_int ∣ b_int.eval 0 := by
      rintro ⟨z, hz⟩
      apply hP_zero (-z)
      rw [hPQ_fac 0 (-z)]
      refine ⟨g, hg, ?_⟩
      rw [h_ev 0 (-z), hz]
      ring
    refine ⟨c_int, hc_int_ne, fun m hm z hz => ?_⟩
    rw [h_ev m z] at hz
    have hdvd_diff : c_int ∣ b_int.eval m - b_int.eval 0 := by
      have hm_sub : c_int ∣ m - 0 := by rwa [sub_zero]
      exact dvd_trans hm_sub (b_int.sub_dvd_eval_sub m 0)
    have hdvd_m : c_int ∣ b_int.eval m := ⟨-z, by linarith⟩
    have hdvd_0 : c_int ∣ b_int.eval 0 := (dvd_sub_right hdvd_m).mp hdvd_diff
    exact h_ndvd0 hdvd_0
  -- Collect bounds from L₀ and L₁, and divisors from L₁c
  let L₀ := L.filter (fun g => g.natDegree == 0)
  let L₁ := L.filter (fun g => g.natDegree == 1 && decide (1 ≤ (g.coeff 1).natDegree))
  let L₁c := L.filter (fun g => g.natDegree == 1 && (g.coeff 1).natDegree == 0)
  let L₂ := L.filter (fun g => decide (2 ≤ g.natDegree))
  have h_all_cases : ∀ g ∈ L, (g ∈ L₀) ∨ (g ∈ L₁) ∨ (g ∈ L₁c) ∨ (g ∈ L₂) := by
    intro g hg
    by_cases h0 : g.natDegree = 0
    · left; simp [L₀, hg, h0]
    · by_cases h1 : g.natDegree = 1
      · by_cases ha : 1 ≤ (g.coeff 1).natDegree
        · right; left; simp [L₁, hg, h1, ha]
        · right; right; left; simp [L₁c, hg, h1]; omega
      · right; right; right; simp [L₂, hg]; omega
  -- Pick uniform bound B_fin for L₀ and L₁
  have hex_B0 : ∃ B₀ : ℕ, ∀ g ∈ L₀, ∀ m : ℤ, B₀ < m.natAbs → ∀ z : ℤ, g.evalEval (m : ℚ) (z : ℚ) ≠ 0 := by
    have h_each : ∀ idx : Fin L₀.length, ∃ B : ℕ, ∀ m : ℤ, B < m.natAbs → ∀ z : ℤ, (L₀[idx]).evalEval (m : ℚ) (z : ℚ) ≠ 0 := by
      intro idx
      have hm := List.mem_filter.mp (List.getElem_mem idx.isLt)
      exact h_deg0 _ hm.1 (by simpa using hm.2)
    choose Bf hBf using h_each
    refine ⟨Finset.univ.sup Bf, fun g hg m hm z => ?_⟩
    obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hg
    exact hBf ⟨idx, hlt⟩ m (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ (⟨idx, hlt⟩ : Fin L₀.length))) hm) z
  have hex_B1 : ∃ B₁ : ℕ, ∀ g ∈ L₁, ∀ m : ℤ, B₁ < m.natAbs → ∀ z : ℤ, g.evalEval (m : ℚ) (z : ℚ) ≠ 0 := by
    have h_each : ∀ idx : Fin L₁.length, ∃ B : ℕ, ∀ m : ℤ, B < m.natAbs → ∀ z : ℤ, (L₁[idx]).evalEval (m : ℚ) (z : ℚ) ≠ 0 := by
      intro idx
      have hm := List.mem_filter.mp (List.getElem_mem idx.isLt)
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      exact h_deg1_nc _ hm.1 hm.2.1 hm.2.2
    choose Bf hBf using h_each
    refine ⟨Finset.univ.sup Bf, fun g hg m hm z => ?_⟩
    obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hg
    exact hBf ⟨idx, hlt⟩ m (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ (⟨idx, hlt⟩ : Fin L₁.length))) hm) z
  have hex_C : ∃ C_prod : ℤ, 0 < C_prod ∧ ∀ g ∈ L₁c, ∀ m : ℤ, C_prod ∣ m → ∀ z : ℤ, g.evalEval (m : ℚ) (z : ℚ) ≠ 0 := by
    have h_each : ∀ idx : Fin L₁c.length, ∃ c : ℤ, c ≠ 0 ∧ ∀ m : ℤ, c ∣ m → ∀ z : ℤ, (L₁c[idx]).evalEval (m : ℚ) (z : ℚ) ≠ 0 := by
      intro idx
      have hm := List.mem_filter.mp (List.getElem_mem idx.isLt)
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      exact h_deg1_const _ hm.1 hm.2.1 hm.2.2
    choose cf hcf_ne hcf using h_each
    let C_prod : ℤ := ∏ idx : Fin L₁c.length, |cf idx|
    have hC_pos : 0 < C_prod := Finset.prod_pos fun idx _ => abs_pos.mpr (hcf_ne idx)
    refine ⟨C_prod, hC_pos, fun g hg m hm z => ?_⟩
    obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hg
    have hdvd_abs : cf ⟨idx, hlt⟩ ∣ |cf ⟨idx, hlt⟩| := by
      rcases abs_choice (cf ⟨idx, hlt⟩) with h_eq | h_eq
      · rw [h_eq]
      · rw [h_eq]; exact dvd_neg.mpr dvd_rfl
    have hm' : (∏ idx : Fin L₁c.length, |cf idx|) ∣ m := hm
    have hdvd : cf ⟨idx, hlt⟩ ∣ m :=
      dvd_trans hdvd_abs (dvd_trans (Finset.dvd_prod_of_mem (fun idx => |cf idx|) (Finset.mem_univ (⟨idx, hlt⟩ : Fin L₁c.length))) hm')
    exact hcf ⟨idx, hlt⟩ m hdvd z
  obtain ⟨B₀, hB₀⟩ := hex_B0
  obtain ⟨B₁, hB₁⟩ := hex_B1
  obtain ⟨C_prod, hC_pos, hC⟩ := hex_C
  -- Build monic irreducible list Qs from L₂ by substituting X ↦ C_prod * X, clearing denominators, and monicizing Y
  let transform (g : ℚ[X][Y]) : ℚ[X][Y] := OMA.Disproof504430.monicizeY (g.map (OMA.Disproof504430.substXRingHom (C_prod : ℚ)))
  -- Also record integer multiplier for L.eval t * z: first clear denom of g₁ := g.map substX so leadingCoeff is in ℤ[X]!
  have hex_trans : ∀ g ∈ L₂, ∃ Q : ℚ[X][Y], Q.Monic ∧ 2 ≤ Q.natDegree ∧
      Irreducible (Q.map (algebraMap ℚ[X] (RatFunc ℚ))) ∧
      ∀ t z : ℤ, g.evalEval ((C_prod * t : ℤ) : ℚ) (z : ℚ) = 0 → ∃ w : ℤ, Q.evalEval (t : ℚ) (w : ℚ) = 0 := by
    intro g hg
    have hm := List.mem_filter.mp hg
    have hg_irr : Irreducible g := hL_irr g hm.1
    have hg_deg : 2 ≤ g.natDegree := by simpa using hm.2
    let eX := OMA.Disproof504430.substXRingEquiv (C_prod : ℚ) (by exact_mod_cast hC_pos.ne')
    let g₁ : ℚ[X][Y] := g.map eX.toRingHom
    have hg1_irr : Irreducible g₁ :=
      (MulEquiv.irreducible_iff (f := (Polynomial.mapEquiv eX).toMulEquiv) (x := g)).mpr hg_irr
    have hg1_deg : 2 ≤ g₁.natDegree := by
      dsimp only [g₁]
      rw [Polynomial.natDegree_map_eq_of_injective (show Function.Injective eX.toRingHom from eX.injective)]
      exact hg_deg
    obtain ⟨D, hD_pos, g₁_int, hg1_int⟩ := OMA.Disproof504430.clearRatBivarDenom g₁
    let g₂ : ℚ[X][Y] := g₁_int.map (Polynomial.mapRingHom (Int.castRingHom ℚ))
    have hg2_eq : g₂ = Polynomial.C (Polynomial.C (D : ℚ)) * g₁ := hg1_int
    have hg2_irr : Irreducible g₂ := by
      rw [hg2_eq]
      have hu : IsUnit (Polynomial.C (Polynomial.C (D : ℚ))) :=
        IsUnit.map Polynomial.C (IsUnit.map Polynomial.C (IsUnit.mk0 (D : ℚ) (by positivity)))
      exact (associated_unit_mul_left g₁ _ hu).irreducible_iff.mpr hg1_irr
    have hg2_deg : 2 ≤ g₂.natDegree := by
      rw [hg2_eq, Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.mpr (by positivity))]
      exact hg1_deg
    have hg2_prim : g₂.IsPrimitive := OMA.Disproof504430.isPrimitive_of_irreducible_gt_zero hg2_irr (by omega)
    have hg2_irr_K : Irreducible (g₂.map (algebraMap ℚ[X] (RatFunc ℚ))) :=
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hg2_prim).mp hg2_irr
    let Q := OMA.Disproof504430.monicizeY g₂
    refine ⟨Q, OMA.Disproof504430.monicizeY_monic g₂ hg2_deg,
      by rw [OMA.Disproof504430.monicizeY_natDegree g₂ hg2_deg]; exact hg2_deg,
      OMA.Disproof504430.monicizeY_irreducible g₂ hg2_deg hg2_irr_K, ?_⟩
    intro t z hz
    let w : ℤ := g₁_int.leadingCoeff.eval t * z
    have hL_eq : (g₂.leadingCoeff.eval (t : ℚ)) * (z : ℚ) = (w : ℚ) := by
      have h_lc : g₂.leadingCoeff = g₁_int.leadingCoeff.map (Int.castRingHom ℚ) := by
        dsimp only [g₂]
        rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff]
        have hdeg_map : (g₁_int.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).natDegree = g₁_int.natDegree :=
          Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ (Int.cast_injective (α := ℚ))) _
        rw [hdeg_map, Polynomial.coeff_map]
        rfl
      rw [h_lc, Polynomial.eval_map]
      change (g₁_int.leadingCoeff.eval₂ (Int.castRingHom ℚ) ((Int.castRingHom ℚ) t)) * (z : ℚ) = (w : ℚ)
      rw [Polynomial.eval₂_hom (Int.castRingHom ℚ) t]
      simp [w]
    refine ⟨w, ?_⟩
    rw [← hL_eq, OMA.Disproof504430.monicizeY_evalEval g₂ hg2_deg (t : ℚ) (z : ℚ)]
    have hg2_ev : g₂.evalEval (t : ℚ) (z : ℚ) = 0 := by
      rw [hg2_eq, Polynomial.evalEval_mul, Polynomial.evalEval_CC]
      have hg1_ev : g₁.evalEval (t : ℚ) (z : ℚ) = g.evalEval ((C_prod : ℚ) * (t : ℚ)) (z : ℚ) :=
        OMA.Disproof504430.evalEval_map_substX (C_prod : ℚ) g (t : ℚ) (z : ℚ)
      rw [hg1_ev]
      push_cast at hz
      rw [hz, mul_zero]
    rw [hg2_ev, mul_zero]
  have hex_Qs : ∃ (Qs : List ℚ[X][Y]),
      (∀ Q ∈ Qs, Q.Monic) ∧
      (∀ Q ∈ Qs, 2 ≤ Q.natDegree) ∧
      (∀ Q ∈ Qs, Irreducible (Q.map (algebraMap ℚ[X] (RatFunc ℚ)))) ∧
      (∀ t : ℤ, ∀ g ∈ L₂, ∀ z : ℤ, g.evalEval ((C_prod * t : ℤ) : ℚ) (z : ℚ) = 0 →
        ∃ Q ∈ Qs, ∃ w : ℤ, Q.evalEval (t : ℚ) (w : ℚ) = 0) := by
    have h_each : ∀ idx : Fin L₂.length, ∃ Q : ℚ[X][Y], Q.Monic ∧ 2 ≤ Q.natDegree ∧
        Irreducible (Q.map (algebraMap ℚ[X] (RatFunc ℚ))) ∧
        ∀ t z : ℤ, (L₂[idx]).evalEval ((C_prod * t : ℤ) : ℚ) (z : ℚ) = 0 →
          ∃ w : ℤ, Q.evalEval (t : ℚ) (w : ℚ) = 0 :=
      fun idx => hex_trans _ (List.getElem_mem idx.isLt)
    choose Qf hQf_monic hQf_deg hQf_irr hQf_ev using h_each
    refine ⟨List.ofFn Qf, ?_, ?_, ?_, ?_⟩
    · intro Q hQ; rw [List.mem_ofFn] at hQ; obtain ⟨idx, rfl⟩ := hQ; exact hQf_monic idx
    · intro Q hQ; rw [List.mem_ofFn] at hQ; obtain ⟨idx, rfl⟩ := hQ; exact hQf_deg idx
    · intro Q hQ; rw [List.mem_ofFn] at hQ; obtain ⟨idx, rfl⟩ := hQ; exact hQf_irr idx
    · intro t g hg z hz
      obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hg
      obtain ⟨w, hw⟩ := hQf_ev ⟨idx, hlt⟩ t z hz
      exact ⟨Qf ⟨idx, hlt⟩, List.mem_ofFn.mpr ⟨⟨idx, hlt⟩, rfl⟩, w, hw⟩
  obtain ⟨Qs, hQs_monic, hQs_deg, hQs_irr, hQs_cov⟩ := hex_Qs
  let T₀ : ℝ := max 1 ((max B₀ B₁ : ℕ) : ℝ)
  apply OMA.Disproof504430.monic_irreducible_family_contradiction Qs hQs_monic hQs_deg hQs_irr T₀ (le_max_left _ _)
  intro t ht
  let m : ℤ := C_prod * (t : ℤ)
  have hm_ne : m ≠ 0 := by
    have ht_pos : 0 < t := by
      have h1t : (1 : ℝ) < (t : ℝ) := lt_of_le_of_lt (le_max_left _ _) ht
      have h1t' : 1 < t := by exact_mod_cast h1t
      omega
    exact mul_ne_zero hC_pos.ne' (by exact_mod_cast ht_pos.ne')
  obtain ⟨z, hz⟩ := (hP_eval m 0).mp hm_ne
  rw [hPQ_fac] at hz
  obtain ⟨g, hg, hgz⟩ := hz
  have hm_abs : max B₀ B₁ < m.natAbs := by
    have hB_lt_t : max B₀ B₁ < t := by
      have h1 : ((max B₀ B₁ : ℕ) : ℝ) < (t : ℝ) := lt_of_le_of_lt (le_max_right _ _) ht
      exact_mod_cast h1
    have ht_le_m : t ≤ m.natAbs := by
      have hm_eq : m.natAbs = C_prod.natAbs * t := by
        dsimp [m]
        rw [Int.natAbs_mul]
        simp
      have hC_abs : 1 ≤ C_prod.natAbs := by omega
      rw [hm_eq]
      exact Nat.le_mul_of_pos_left t hC_abs
    omega
  rcases h_all_cases g hg with hg0 | hg1 | hg1c | hg2
  · exact absurd hgz (hB₀ g hg0 m (lt_of_le_of_lt (le_max_left _ _) hm_abs) z)
  · exact absurd hgz (hB₁ g hg1 m (lt_of_le_of_lt (le_max_right _ _) hm_abs) z)
  · exact absurd hgz (hC g hg1c m (dvd_mul_right _ _) z)
  · exact hQs_cov (t : ℤ) g hg2 z hgz

