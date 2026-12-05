import OMAStatements.S_mse_705193

/-!
Disproof of `mse-705193`: No smooth complete vector field on `ℝ × ℝ` has every orbit dense.

Proof outline (elementary 1D complex winding number, no Jordan Curve Theorem):
1. Any orbit of a dense flow is injective (a repeat makes it periodic, hence a compact C¹ arc
   with empty interior).
2. Either the forward or backward half-orbit of `0` has closure with nonempty interior `U`.
   Reversing time if needed, `U ⊆ closure {Φ t 0 | t ≥ 0}`.
3. Inside `U` there is a point `x_*` on the forward orbit with `V x_* ≠ 0`. Rotating and
   translating so `x_* = (0, 0)` and `V (0, 0) = (0, L)` (`L > 0`), the orbit leaves a small
   horizontal transversal `S = [-ε/2, ε/2] × {0}` upward and returns to `S` at a first return
   time `T > 0` at `(a, 0)` with `a ≠ 0` (reflecting `x` so `0 < a ≤ ε/2`).
4. Define the complex winding number `w(z)` of the piecewise-smooth closed curve
   `Γ = {Φ t 0 | t ∈ [0, T]} ∪ [0, a] × {0}`. By FTC with `Complex.exp`, `w(z)` is integer-valued
   and locally constant on `ℂ \ Γ`. Explicit `arctan` integration of the line segment shows `w`
   drops by exactly `1` whenever crossing `(0, a) × {0}` from `y < 0` to `y > 0`.
5. For `t > T`, `Φ t 0` never revisits `{Φ s 0 | s ∈ [0, T]}` (by injectivity) and crosses
   `(0, a) × {0}` only upward (`V_2 > 0`), so `t ↦ w(Φ t 0)` is antitone on `(T, ∞)`.
6. Taking two open sets `V_low`, `V_high ⊆ U \ Γ` just above and below `(a/2, 0)` with
   `w = w₀ - 1` and `w = w₀`, once `Φ t₁ 0 ∈ V_low` (`t₁ > T`), the orbit can never enter `V_high`
   for `t > t₁`. Since `Φ · 0 '' [0, t₁]` is compact with empty interior, this contradicts density
   of `{Φ t 0 | t ≥ 0}` in `U`.
-/

namespace Mse705193Disproof

open Set Filter Topology MeasureTheory intervalIntegral

private def toC (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private lemma toC_injective : Function.Injective toC := by
  intro p q h
  have h1 : p.1 = q.1 := by
    have := congrArg Complex.re h
    simpa [toC] using this
  have h2 : p.2 = q.2 := by
    have := congrArg Complex.im h
    simpa [toC] using this
  exact Prod.ext h1 h2

private lemma continuous_toC : Continuous toC := by
  unfold toC
  fun_prop

private lemma toC_re (p : ℝ × ℝ) : (toC p).re = p.1 := by
  simp [toC]

private lemma toC_im (p : ℝ × ℝ) : (toC p).im = p.2 := by
  simp [toC]

private lemma hasDerivAt_fst {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f v t) : HasDerivAt (fun τ => (f τ).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_snd {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f v t) : HasDerivAt (fun τ => (f τ).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_re {f : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hf : HasDerivAt f v t) : HasDerivAt (fun τ => (f τ).re) v.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_im {f : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hf : HasDerivAt f v t) : HasDerivAt (fun τ => (f τ).im) v.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_ofReal {f : ℝ → ℝ} {v : ℝ} {t : ℝ}
    (hf : HasDerivAt f v t) : HasDerivAt (fun τ => (f τ : ℂ)) (v : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_toC {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f v t) :
    HasDerivAt (fun τ => toC (f τ)) (toC v) t := by
  have hc1 := hasDerivAt_ofReal (hasDerivAt_fst hf)
  have hc2 := hasDerivAt_ofReal (hasDerivAt_snd hf)
  exact hc1.add (hc2.mul_const Complex.I)

private lemma convex_combo_lt {s a b c : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha : a < c) (hb : b < c) : (1 - s) * a + s * b < c := by
  by_cases h0 : s = 0
  · subst h0; linarith
  · have hpos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h0)
    nlinarith

private lemma convex_combo_gt {s a b c : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha : c < a) (hb : c < b) : c < (1 - s) * a + s * b := by
  by_cases h0 : s = 0
  · subst h0; linarith
  · have hpos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h0)
    nlinarith

/-! ### Section 1: Compact C¹ arcs have empty interior in `ℝ × ℝ` -/

private lemma compact_arc_empty_interior
    {γ γ' : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t : ℝ, HasDerivAt γ (γ' t) t)
    (hcont' : Continuous γ') :
    interior (γ '' Icc a b) = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  intro hp
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  by_cases heq : a = b
  · subst heq
    have h1 : (p.1 + r / 2, p.2) ∈ Metric.ball p r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero, abs_of_pos (half_pos hr_pos)]
      exact max_lt (by linarith) hr_pos
    have h2 : p ∈ Metric.ball p r := Metric.mem_ball_self hr_pos
    rcases hball h1 with ⟨t1, ht1, hgt1⟩
    rcases hball h2 with ⟨t2, ht2, hgt2⟩
    have ht1a : t1 = a := le_antisymm ht1.2 ht1.1
    have ht2a : t2 = a := le_antisymm ht2.2 ht2.1
    rw [ht1a] at hgt1
    rw [ht2a] at hgt2
    have hpeq : p = (p.1 + r / 2, p.2) := hgt2.symm.trans hgt1
    have : p.1 = p.1 + r / 2 := congrArg Prod.fst hpeq
    linarith
  have hab_lt : a < b := lt_of_le_of_ne hab heq
  have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun τ => (hderiv τ).continuousAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont'.continuousOn
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ t ∈ Icc a b, ‖γ' t‖ ≤ M := fun t ht =>
    (hM₀ t ht).trans (le_max_left _ _)
  have hlip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      max |(γ s).1 - (γ t).1| |(γ s).2 - (γ t).2| ≤ M * |s - t| := by
    intro s hs t ht
    have hcomp_lip : ∀ (π : ℝ × ℝ →L[ℝ] ℝ) (_ : ∀ v, |π v| ≤ ‖v‖),
        |π (γ s) - π (γ t)| ≤ M * |s - t| := by
      intro π hπ
      rcases lt_trichotomy s t with hst | rfl | hts
      · have hcont_on : ContinuousOn (fun τ => π (γ τ)) (Icc s t) :=
          (π.continuous.comp hγ_cont).continuousOn
        have hd_on : ∀ u ∈ Ioo s t, HasDerivAt (fun τ => π (γ τ)) (π (γ' u)) u :=
          fun u _ => π.hasFDerivAt.comp_hasDerivAt u (hderiv u)
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ => π (γ τ))
          (fun u => π (γ' u)) hst hcont_on hd_on
        have hts_pos : 0 < t - s := sub_pos.mpr hst
        have hdiff : π (γ t) - π (γ s) = π (γ' c) * (t - s) := by
          have := (eq_div_iff hts_pos.ne').mp hslope
          linarith
        have hc_ab : c ∈ Icc a b := ⟨le_trans hs.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) ht.2⟩
        calc |π (γ s) - π (γ t)| = |π (γ t) - π (γ s)| := abs_sub_comm _ _
          _ = |π (γ' c) * (t - s)| := by rw [hdiff]
          _ = |π (γ' c)| * |t - s| := abs_mul _ _
          _ ≤ ‖γ' c‖ * |s - t| := by
            rw [abs_sub_comm s t]
            exact mul_le_mul_of_nonneg_right (hπ _) (abs_nonneg _)
          _ ≤ M * |s - t| := mul_le_mul_of_nonneg_right (hM_bound c hc_ab) (abs_nonneg _)
      · simp
      · have hcont_on : ContinuousOn (fun τ => π (γ τ)) (Icc t s) :=
          (π.continuous.comp hγ_cont).continuousOn
        have hd_on : ∀ u ∈ Ioo t s, HasDerivAt (fun τ => π (γ τ)) (π (γ' u)) u :=
          fun u _ => π.hasFDerivAt.comp_hasDerivAt u (hderiv u)
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ => π (γ τ))
          (fun u => π (γ' u)) hts hcont_on hd_on
        have hst_pos : 0 < s - t := sub_pos.mpr hts
        have hdiff : π (γ s) - π (γ t) = π (γ' c) * (s - t) := by
          have := (eq_div_iff hst_pos.ne').mp hslope
          linarith
        have hc_ab : c ∈ Icc a b := ⟨le_trans ht.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hs.2⟩
        calc |π (γ s) - π (γ t)| = |π (γ' c) * (s - t)| := by rw [hdiff]
          _ = |π (γ' c)| * |s - t| := abs_mul _ _
          _ ≤ ‖γ' c‖ * |s - t| := mul_le_mul_of_nonneg_right (hπ _) (abs_nonneg _)
          _ ≤ M * |s - t| := mul_le_mul_of_nonneg_right (hM_bound c hc_ab) (abs_nonneg _)
    refine max_le ?_ ?_
    · exact hcomp_lip (ContinuousLinearMap.fst ℝ ℝ ℝ) (fun v => by
        simpa [Prod.norm_def] using le_max_left ‖v.1‖ ‖v.2‖)
    · exact hcomp_lip (ContinuousLinearMap.snd ℝ ℝ ℝ) (fun v => by
        simpa [Prod.norm_def] using le_max_right ‖v.1‖ ‖v.2‖)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (4 * M * (b - a) / r + 4)
  have hN_ge4 : 4 ≤ N := by
    have : (4 : ℝ) < (N : ℝ) := by
      have : 0 ≤ 4 * M * (b - a) / r := by positivity
      linarith
    exact_mod_cast le_of_lt this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set K : ℕ := N * N - 1
  have hK_pos : 0 < K := by
    have : 4 * 4 ≤ N * N := Nat.mul_le_mul hN_ge4 hN_ge4
    omega
  have hK_lt : K < N * N := by
    have : 1 ≤ N * N := by nlinarith
    omega
  let grid : Fin N × Fin N → ℝ × ℝ := fun ij =>
    (p.1 + (ij.1 : ℝ) / (N : ℝ) * (r / 2), p.2 + (ij.2 : ℝ) / (N : ℝ) * (r / 2))
  have hgrid_mem : ∀ ij : Fin N × Fin N, grid ij ∈ γ '' Icc a b := by
    intro ij
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    have h1 : (ij.1 : ℝ) / (N : ℝ) * (r / 2) < r := by
      have hi1 : (ij.1 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr ij.1.isLt
      have : (ij.1 : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr hi1
      nlinarith
    have h2 : (ij.2 : ℝ) / (N : ℝ) * (r / 2) < r := by
      have hi2 : (ij.2 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr ij.2.isLt
      have : (ij.2 : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr hi2
      nlinarith
    have h1nn : 0 ≤ (ij.1 : ℝ) / (N : ℝ) * (r / 2) := by positivity
    have h2nn : 0 ≤ (ij.2 : ℝ) / (N : ℝ) * (r / 2) := by positivity
    simp only [grid, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg h1nn, abs_of_nonneg h2nn]
    exact max_lt h1 h2
  choose t_of ht_mem ht_eq using hgrid_mem
  let bucket : Fin N × Fin N → Fin K := fun ij =>
    ⟨min (K - 1) (Nat.floor ((t_of ij - a) * (K : ℝ) / (b - a))),
      lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hK_pos zero_lt_one)⟩
  have hcard_lt : Fintype.card (Fin K) < Fintype.card (Fin N × Fin N) := by
    simpa [Fintype.card_prod] using hK_lt
  obtain ⟨ij₁, ij₂, hne, hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard_lt
  have htdiff : |t_of ij₁ - t_of ij₂| ≤ (b - a) / (K : ℝ) := by
    have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    set u₁ := (t_of ij₁ - a) * (K : ℝ) / (b - a)
    set u₂ := (t_of ij₂ - a) * (K : ℝ) / (b - a)
    have hu₁_nn : 0 ≤ u₁ := div_nonneg (mul_nonneg (sub_nonneg.mpr (ht_mem ij₁).1) hK_real_pos.le) hba_pos.le
    have hu₂_nn : 0 ≤ u₂ := div_nonneg (mul_nonneg (sub_nonneg.mpr (ht_mem ij₂).1) hK_real_pos.le) hba_pos.le
    have hu₁_le : u₁ ≤ (K : ℝ) := by
      rw [div_le_iff₀ hba_pos]
      have : t_of ij₁ - a ≤ b - a := sub_le_sub_right (ht_mem ij₁).2 a
      nlinarith
    have hu₂_le : u₂ ≤ (K : ℝ) := by
      rw [div_le_iff₀ hba_pos]
      have : t_of ij₂ - a ≤ b - a := sub_le_sub_right (ht_mem ij₂).2 a
      nlinarith
    have hval_eq : min (K - 1) (Nat.floor u₁) = min (K - 1) (Nat.floor u₂) :=
      congrArg Fin.val hsame
    set k := min (K - 1) (Nat.floor u₁)
    have hbound_u : ∀ u : ℝ, 0 ≤ u → u ≤ (K : ℝ) → min (K - 1) (Nat.floor u) = k →
        (k : ℝ) ≤ u ∧ u ≤ (k : ℝ) + 1 := by
      intro u hu0 huK hk
      by_cases hlt : Nat.floor u < K - 1
      · have hfl : Nat.floor u = k := by rw [← hk, Nat.min_eq_right (le_of_lt hlt)]
        constructor
        · rw [← hfl]; exact Nat.floor_le hu0
        · rw [← hfl]; exact le_of_lt (Nat.lt_floor_add_one u)
      · have hge : K - 1 ≤ Nat.floor u := not_lt.mp hlt
        have hk_eq : k = K - 1 := by rw [← hk, Nat.min_eq_left hge]
        have hk_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        rw [hk_eq, hk_cast]
        constructor
        · have : ((K - 1 : ℕ) : ℝ) ≤ (Nat.floor u : ℝ) := Nat.cast_le.mpr hge
          rw [hk_cast] at this
          exact this.trans (Nat.floor_le hu0)
        · linarith
    have hb₁ := hbound_u u₁ hu₁_nn hu₁_le rfl
    have hb₂ := hbound_u u₂ hu₂_nn hu₂_le hval_eq.symm
    have hudiff : |u₁ - u₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hrel : u₁ - u₂ = (t_of ij₁ - t_of ij₂) * ((K : ℝ) / (b - a)) := by
      simp only [u₁, u₂]; ring
    rw [hrel, abs_mul, abs_of_pos (div_pos hK_real_pos hba_pos)] at hudiff
    calc |t_of ij₁ - t_of ij₂| = |t_of ij₁ - t_of ij₂| * ((K : ℝ) / (b - a)) * ((b - a) / (K : ℝ)) := by
          field_simp [hK_real_pos.ne', hba_pos.ne']
      _ ≤ 1 * ((b - a) / (K : ℝ)) := mul_le_mul_of_nonneg_right hudiff (div_nonneg hba_pos.le hK_real_pos.le)
      _ = (b - a) / (K : ℝ) := one_mul _
  have hupper : max |(grid ij₁).1 - (grid ij₂).1| |(grid ij₁).2 - (grid ij₂).2| ≤
      M * ((b - a) / (K : ℝ)) := by
    rw [← ht_eq ij₁, ← ht_eq ij₂]
    exact (hlip _ (ht_mem ij₁) _ (ht_mem ij₂)).trans (mul_le_mul_of_nonneg_left htdiff hM_pos.le)
  have hlower : r / (2 * (N : ℝ)) ≤
      max |(grid ij₁).1 - (grid ij₂).1| |(grid ij₁).2 - (grid ij₂).2| := by
    have hcase : ij₁.1 ≠ ij₂.1 ∨ ij₁.2 ≠ ij₂.2 := by
      by_contra h
      push_neg at h
      exact hne (Prod.ext h.1 h.2)
    have hgap : ∀ (x y : Fin N), x ≠ y → (1 : ℝ) ≤ |(x : ℝ) - (y : ℝ)| := by
      intro x y hxy
      have hval : x.val ≠ y.val := fun h => hxy (Fin.ext h)
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · have : (x.val : ℝ) + 1 ≤ (y.val : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (y.val : ℝ) + 1 ≤ (x.val : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    rcases hcase with h1 | h2
    · refine le_trans ?_ (le_max_left _ _)
      have hg := hgap ij₁.1 ij₂.1 h1
      have hdiff : (grid ij₁).1 - (grid ij₂).1 = ((ij₁.1 : ℝ) - (ij₂.1 : ℝ)) * (r / (2 * (N : ℝ))) := by
        simp only [grid]; ring
      rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < r / (2 * (N : ℝ)))]
      nlinarith [div_pos hr_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hN_pos)]
    · refine le_trans ?_ (le_max_right _ _)
      have hg := hgap ij₁.2 ij₂.2 h2
      have hdiff : (grid ij₁).2 - (grid ij₂).2 = ((ij₁.2 : ℝ) - (ij₂.2 : ℝ)) * (r / (2 * (N : ℝ))) := by
        simp only [grid]; ring
      rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < r / (2 * (N : ℝ)))]
      nlinarith [div_pos hr_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hN_pos)]
  have hK_real : (K : ℝ) = (N : ℝ) * (N : ℝ) - 1 := by
    have h1 : 1 ≤ N * N := by nlinarith
    simp only [K, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one]
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hstrict : M * ((b - a) / (K : ℝ)) < r / (2 * (N : ℝ)) := by
    rw [mul_div_assoc', div_lt_div_iff₀ hK_real_pos (by positivity)]
    have hN_ineq : 4 * M * (b - a) < ((N : ℝ) - 4) * r := by
      have : 4 * M * (b - a) / r < (N : ℝ) - 4 := by linarith
      exact (div_lt_iff₀ hr_pos).mp this
    have hN_ge4_r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge4
    rw [hK_real]
    nlinarith
  linarith

private lemma open_diff_compact_arc_nonempty
    {γ γ' : ℝ → ℝ × ℝ} {a b : ℝ} {W : Set (ℝ × ℝ)}
    (hab : a ≤ b)
    (hderiv : ∀ t : ℝ, HasDerivAt γ (γ' t) t)
    (hcont' : Continuous γ')
    (hWopen : IsOpen W) (hWne : W.Nonempty) :
    (W \ (γ '' Icc a b)).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, diff_eq_empty] at h
  rcases hWne with ⟨p, hp⟩
  have hmem : p ∈ interior (γ '' Icc a b) := interior_maximal h hWopen hp
  rw [compact_arc_empty_interior hab hderiv hcont'] at hmem
  exact hmem

/-! ### Section 2: Orbit injectivity -/

private lemma orbit_injective
    {V : ℝ × ℝ → ℝ × ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hVcont : Continuous V)
    (h0 : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hderiv : ∀ x t, HasDerivAt (fun τ => Φ τ x) (V (Φ t x)) t)
    (hdense : ∀ x, Dense (range (fun t : ℝ => Φ t x)))
    (x : ℝ × ℝ) :
    Function.Injective (fun t : ℝ => Φ t x) := by
  have hlt_absurd : ∀ s t : ℝ, s < t → Φ s x = Φ t x → False := by
    intro s t hlt hst
    set p : ℝ := t - s
    have hp_pos : 0 < p := sub_pos.mpr hlt
    have hper1 : Φ p x = x := by
      have h1 : Φ p (Φ s x) = Φ s x := by
        rw [← hadd, show p + s = t by ring, hst]
      calc Φ p x = Φ (-s) (Φ s (Φ p x)) := by rw [← hadd (-s) s, neg_add_cancel, h0]
        _ = Φ (-s) (Φ p (Φ s x)) := by rw [← hadd s p, add_comm s p, hadd p s]
        _ = Φ (-s) (Φ s x) := by rw [h1]
        _ = x := by rw [← hadd (-s) s, neg_add_cancel, h0]
    have hper_int : ∀ (n : ℤ) (u : ℝ), Φ (u + (n : ℝ) * p) x = Φ u x := by
      intro n
      induction n using Int.induction_on with
      | zero => intro u; simp
      | succ k ih =>
        intro u
        simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
        rw [show u + ((k : ℝ) + 1) * p = (u + (k : ℝ) * p) + p by ring, hadd, hper1]
        simpa using ih u
      | pred k ih =>
        intro u
        simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
        have hneg : Φ (-p) x = x := by
          calc Φ (-p) x = Φ (-p) (Φ p x) := by rw [hper1]
            _ = Φ 0 x := by rw [← hadd, neg_add_cancel]
            _ = x := h0 x
        rw [show u + (-(k : ℝ) - 1) * p = (u + (-(k : ℝ)) * p) + (-p) by ring, hadd, hneg]
        simpa using ih u
    have hsub : range (fun u : ℝ => Φ u x) ⊆ (fun u => Φ u x) '' Icc 0 p := by
      rintro _ ⟨u, rfl⟩
      set n : ℤ := Int.floor (u / p)
      refine ⟨u - (n : ℝ) * p, ⟨?_, ?_⟩, ?_⟩
      · have hfl : (n : ℝ) ≤ u / p := Int.floor_le (u / p)
        have : (n : ℝ) * p ≤ u := (le_div_iff₀ hp_pos).mp hfl
        linarith
      · have hfl : u / p < (n : ℝ) + 1 := Int.lt_floor_add_one (u / p)
        have : u < ((n : ℝ) + 1) * p := (div_lt_iff₀ hp_pos).mp hfl
        linarith
      · have h := hper_int n (u - (n : ℝ) * p)
        simpa [sub_add_cancel] using h.symm
    have hcont_orb : Continuous (fun u : ℝ => Φ u x) :=
      continuous_iff_continuousAt.mpr fun u => (hderiv x u).continuousAt
    have hclosed : IsClosed ((fun u => Φ u x) '' Icc 0 p) :=
      (isCompact_Icc.image hcont_orb).isClosed
    have huniv : univ ⊆ (fun u => Φ u x) '' Icc 0 p := by
      calc univ = closure (range (fun u : ℝ => Φ u x)) := (hdense x).closure_eq.symm
        _ ⊆ closure ((fun u => Φ u x) '' Icc 0 p) := closure_mono hsub
        _ = (fun u => Φ u x) '' Icc 0 p := hclosed.closure_eq
    have hemp : interior ((fun u => Φ u x) '' Icc 0 p) = ∅ :=
      compact_arc_empty_interior hp_pos.le (hderiv x) (hVcont.comp hcont_orb)
    have h0mem : (0 : ℝ × ℝ) ∈ interior ((fun u => Φ u x) '' Icc 0 p) :=
      interior_mono huniv (by simp)
    rw [hemp] at h0mem
    exact h0mem
  intro s t hst
  dsimp only at hst
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · exact absurd hst (hlt_absurd s t hlt)
  · rfl
  · exact absurd hst.symm (hlt_absurd t s hgt)

/-! ### Section 3: Winding number of a piecewise-C¹ closed loop -/

section Winding

private noncomputable def arc1 (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℂ := toC (γ t)

private def seg2 (a : ℝ) (s : ℝ) : ℂ := (((1 - s) * a : ℝ) : ℂ)

private def loopSet (γ : ℝ → ℝ × ℝ) (T a : ℝ) : Set ℂ :=
  arc1 γ '' Icc 0 T ∪ seg2 a '' Icc 0 1

private noncomputable def windI1 (γ γ' : ℝ → ℝ × ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..T, toC (γ' t) / (arc1 γ t - z)

private noncomputable def windI2 (a : ℝ) (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, (-(a : ℂ)) / (seg2 a s - z)

private noncomputable def windC (γ γ' : ℝ → ℝ × ℝ) (T a : ℝ) (z : ℂ) : ℂ :=
  windI1 γ γ' T z + windI2 a z

private noncomputable def wind (γ γ' : ℝ → ℝ × ℝ) (T a : ℝ) (z : ℂ) : ℝ :=
  (windC γ γ' T a z).im / (2 * Real.pi)

private lemma continuous_seg2 (a : ℝ) : Continuous (seg2 a) := by
  unfold seg2
  fun_prop

private lemma hasDerivAt_seg2 (a s : ℝ) :
    HasDerivAt (seg2 a) (-(a : ℂ)) s := by
  have h1 : HasDerivAt (fun u : ℝ => (1 : ℝ) - u) (-1) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by norm_num)
  have hr : HasDerivAt (fun u : ℝ => (1 - u) * a) (-a) s :=
    (h1.mul_const a).congr_deriv (by ring)
  exact (hasDerivAt_ofReal hr).congr_deriv (by simp)

private lemma isClosed_loopSet {γ : ℝ → ℝ × ℝ} {T a : ℝ} (hγ : Continuous γ) :
    IsClosed (loopSet γ T a) :=
  ((isCompact_Icc.image (continuous_toC.comp hγ)).isClosed).union
    ((isCompact_Icc.image (continuous_seg2 a)).isClosed)

private lemma complex_eq_of_hasDerivAt_zero {F : ℝ → ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hF : ∀ t ∈ Icc c d, HasDerivAt F 0 t) : F d = F c := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · rfl
  have hcontF : ContinuousOn F (Icc c d) :=
    fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hre : (F d).re = (F c).re := by
    have hcr : ContinuousOn (fun t => (F t).re) (Icc c d) :=
      Complex.reCLM.continuous.comp_continuousOn hcontF
    have hdr : ∀ t ∈ Ioo c d, HasDerivAt (fun τ => (F τ).re) 0 t := fun t ht => by
      simpa using hasDerivAt_re (hF t ⟨ht.1.le, ht.2.le⟩)
    obtain ⟨u, _, hu⟩ := exists_hasDerivAt_eq_slope (fun t => (F t).re) (fun _ => 0) hlt hcr hdr
    have hpos : 0 < d - c := sub_pos.mpr hlt
    have := (div_eq_zero_iff.mp hu.symm).resolve_right hpos.ne'
    linarith
  have him : (F d).im = (F c).im := by
    have hci : ContinuousOn (fun t => (F t).im) (Icc c d) :=
      Complex.imCLM.continuous.comp_continuousOn hcontF
    have hdi : ∀ t ∈ Ioo c d, HasDerivAt (fun τ => (F τ).im) 0 t := fun t ht => by
      simpa using hasDerivAt_im (hF t ⟨ht.1.le, ht.2.le⟩)
    obtain ⟨u, _, hu⟩ := exists_hasDerivAt_eq_slope (fun t => (F t).im) (fun _ => 0) hlt hci hdi
    have hpos : 0 < d - c := sub_pos.mpr hlt
    have := (div_eq_zero_iff.mp hu.symm).resolve_right hpos.ne'
    linarith
  exact Complex.ext hre him

private lemma exp_integral_eq_ratio {f f' : ℝ → ℂ} {c d : ℝ} {z : ℂ}
    (hcd : c ≤ d)
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hcont' : Continuous f')
    (havoid : ∀ t ∈ Icc c d, f t ≠ z) :
    Complex.exp (∫ t in c..d, f' t / (f t - z)) = (f d - z) / (f c - z) := by
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hsub_ne : ∀ t ∈ Icc c d, f t - z ≠ 0 := fun t ht => sub_ne_zero.mpr (havoid t ht)
  have hopen : IsOpen {t : ℝ | f t ≠ z} := isOpen_ne.preimage hf_cont
  have hcont_g : ContinuousOn (fun t => f' t / (f t - z)) {t : ℝ | f t ≠ z} :=
    hcont'.continuousOn.div (hf_cont.sub continuous_const).continuousOn
      (fun t ht => sub_ne_zero.mpr ht)
  have hint_all : ∀ t ∈ Icc c d, IntervalIntegrable (fun u => f' u / (f u - z)) volume c t := by
    intro t ht
    refine ContinuousOn.intervalIntegrable (hcont_g.mono ?_)
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    exact havoid u ⟨hu.1, hu.2.trans ht.2⟩
  let F : ℝ → ℂ := fun t => (f t - z) * Complex.exp (-(∫ u in c..t, f' u / (f u - z)))
  have hF_deriv : ∀ t ∈ Icc c d, HasDerivAt F 0 t := by
    intro t ht
    have hcontAt : ContinuousAt (fun u => f' u / (f u - z)) t :=
      hcont_g.continuousAt (hopen.mem_nhds (havoid t ht))
    have hsm : StronglyMeasurableAtFilter (fun u => f' u / (f u - z)) (𝓝 t) volume :=
      hcont_g.stronglyMeasurableAtFilter hopen t (havoid t ht)
    have hI_deriv : HasDerivAt (fun x => ∫ u in c..x, f' u / (f u - z)) (f' t / (f t - z)) t :=
      intervalIntegral.integral_hasDerivAt_right (hint_all t ht) hsm hcontAt
    have hexp_deriv : HasDerivAt (fun x => Complex.exp (-(∫ u in c..x, f' u / (f u - z))))
        (Complex.exp (-(∫ u in c..t, f' u / (f u - z))) * (-(f' t / (f t - z)))) t :=
      hI_deriv.neg.cexp
    have hfz_deriv : HasDerivAt (fun x => f x - z) (f' t) t := (hderiv t).sub_const z
    have hprod := hfz_deriv.mul hexp_deriv
    have hzero : f' t * Complex.exp (-(∫ u in c..t, f' u / (f u - z))) +
        (f t - z) * (Complex.exp (-(∫ u in c..t, f' u / (f u - z))) * -(f' t / (f t - z))) = 0 := by
      have hne := hsub_ne t ht
      field_simp [hne]
      ring
    exact hprod.congr_deriv hzero
  have hconst : F d = F c := complex_eq_of_hasDerivAt_zero hcd hF_deriv
  have hFc : F c = f c - z := by simp [F]
  rw [hFc] at hconst
  have hinv : Complex.exp (∫ u in c..d, f' u / (f u - z)) =
      (Complex.exp (-(∫ u in c..d, f' u / (f u - z))))⁻¹ := by
    rw [Complex.exp_neg, inv_inv]
  rw [hinv]
  have h1 : Complex.exp (-(∫ u in c..d, f' u / (f u - z))) = (f c - z) / (f d - z) := by
    have hfd_ne : f d - z ≠ 0 := hsub_ne d ⟨hcd, le_refl d⟩
    rw [eq_div_iff hfd_ne, mul_comm]
    exact hconst
  rw [h1, inv_div]

private lemma wind_isInt {γ γ' : ℝ → ℝ × ℝ} {T a : ℝ} {z : ℂ}
    (hT : 0 ≤ T)
    (hderiv : ∀ t : ℝ, HasDerivAt γ (γ' t) t)
    (hcont' : Continuous γ')
    (hγ0 : γ 0 = (0, 0)) (hγT : γ T = (a, 0))
    (hz : z ∉ loopSet γ T a) :
    ∃ n : ℤ, wind γ γ' T a z = (n : ℝ) := by
  have hz1 : ∀ t ∈ Icc 0 T, arc1 γ t ≠ z := fun t ht heq =>
    hz (Or.inl ⟨t, ht, heq⟩)
  have hz2 : ∀ s ∈ Icc 0 1, seg2 a s ≠ z := fun s hs heq =>
    hz (Or.inr ⟨s, hs, heq⟩)
  have h1 := exp_integral_eq_ratio (f := arc1 γ) (f' := fun t => toC (γ' t)) hT
    (fun t => hasDerivAt_toC (hderiv t)) (continuous_toC.comp hcont') hz1
  have h2 := exp_integral_eq_ratio (f := seg2 a) (f' := fun _ => -(a : ℂ))
    (by norm_num : (0 : ℝ) ≤ 1) (hasDerivAt_seg2 a) continuous_const hz2
  have ha0 : arc1 γ 0 = 0 := by simp [arc1, hγ0, toC]
  have haT : arc1 γ T = (a : ℂ) := by simp [arc1, hγT, toC]
  have hs0 : seg2 a 0 = (a : ℂ) := by simp [seg2]
  have hs1 : seg2 a 1 = 0 := by simp [seg2]
  have hne0 : (0 : ℂ) - z ≠ 0 := by
    have := sub_ne_zero.mpr (hz1 0 ⟨le_refl 0, hT⟩)
    rwa [ha0] at this
  have hnea : (a : ℂ) - z ≠ 0 := by
    have := sub_ne_zero.mpr (hz1 T ⟨hT, le_refl T⟩)
    rwa [haT] at this
  have hexp1 : Complex.exp (windC γ γ' T a z) = 1 := by
    unfold windC windI1 windI2
    rw [Complex.exp_add, h1, h2, ha0, haT, hs0, hs1]
    field_simp [hne0, hnea]
  rw [Complex.exp_eq_one_iff] at hexp1
  rcases hexp1 with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  unfold wind
  rw [hn]
  have him : ((n : ℂ) * (2 * ↑Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
    simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [him, mul_div_cancel_right₀ _ (by positivity : (2 * Real.pi) ≠ 0)]

private lemma continuousAt_line_integral {f f' : ℝ → ℂ} {c d : ℝ} {z₀ : ℂ}
    (hcd : c ≤ d)
    (hf : Continuous f) (hf' : Continuous f')
    (hz₀ : z₀ ∉ f '' Icc c d) :
    ContinuousAt (fun z => ∫ t in c..d, f' t / (f t - z)) z₀ := by
  have hcomp : IsCompact (Icc c d) := isCompact_Icc
  have hne : (Icc c d).Nonempty := ⟨c, le_refl c, hcd⟩
  have hdist_cont : ContinuousOn (fun t => ‖f t - z₀‖) (Icc c d) :=
    (continuous_norm.comp (hf.sub continuous_const)).continuousOn
  obtain ⟨t_min, ht_min, hmin⟩ := hcomp.exists_isMinOn hne hdist_cont
  set δ : ℝ := ‖f t_min - z₀‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hz₀ ⟨t_min, ht_min, h⟩)
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hf'.continuousOn
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ t ∈ Icc c d, ‖f' t‖ ≤ M := fun t ht => (hM₀ t ht).trans (le_max_left _ _)
  rw [Metric.continuousAt_iff]
  intro ε hε
  set L : ℝ := (d - c) * (2 * M / (δ * δ)) + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨min (δ / 2) (ε / L), lt_min (by positivity) (div_pos hε hL_pos), ?_⟩
  intro z hz
  rw [Complex.dist_eq] at hz ⊢
  have hz_half : ‖z - z₀‖ < δ / 2 := lt_of_lt_of_le hz (min_le_left _ _)
  have hz_eps : ‖z - z₀‖ < ε / L := lt_of_lt_of_le hz (min_le_right _ _)
  have hbot : ∀ t ∈ Icc c d, δ / 2 ≤ ‖f t - z‖ := by
    intro t ht
    have h1 : δ ≤ ‖f t - z₀‖ := hmin ht
    have h2 : ‖f t - z₀‖ ≤ ‖f t - z‖ + ‖z - z₀‖ := by
      have : f t - z₀ = (f t - z) + (z - z₀) := by ring
      rw [this]
      exact norm_add_le _ _
    linarith
  have hint_z : IntervalIntegrable (fun t => f' t / (f t - z)) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hcd]
    exact hf'.continuousOn.div (hf.sub continuous_const).continuousOn fun t ht =>
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < δ / 2) (hbot t ht))
  have hint_z0 : IntervalIntegrable (fun t => f' t / (f t - z₀)) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hcd]
    exact hf'.continuousOn.div (hf.sub continuous_const).continuousOn fun t ht =>
      norm_pos_iff.mp (lt_of_lt_of_le hδ_pos (hmin ht))
  rw [← intervalIntegral.integral_sub hint_z hint_z0]
  have hpoint : ∀ t ∈ uIoc c d,
      ‖f' t / (f t - z) - f' t / (f t - z₀)‖ ≤ 2 * M / (δ * δ) * ‖z - z₀‖ := by
    intro t ht
    rw [uIoc_of_le hcd] at ht
    have ht' : t ∈ Icc c d := ⟨ht.1.le, ht.2⟩
    have hne_z : f t - z ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < δ / 2) (hbot t ht'))
    have hne_z0 : f t - z₀ ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le hδ_pos (hmin ht'))
    have halg : f' t / (f t - z) - f' t / (f t - z₀) =
        f' t * (z - z₀) / ((f t - z) * (f t - z₀)) := by
      field_simp [hne_z, hne_z0]; ring
    rw [halg, norm_div, norm_mul, norm_mul]
    have hden_ge : δ / 2 * δ ≤ ‖f t - z‖ * ‖f t - z₀‖ :=
      mul_le_mul (hbot t ht') (hmin ht') hδ_pos.le (by positivity)
    have hden_pos : 0 < δ / 2 * δ := by positivity
    calc ‖f' t‖ * ‖z - z₀‖ / (‖f t - z‖ * ‖f t - z₀‖)
        ≤ M * ‖z - z₀‖ / (δ / 2 * δ) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hM_bound t ht') (norm_nonneg _))
            hden_pos hden_ge
      _ = 2 * M / (δ * δ) * ‖z - z₀‖ := by ring
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  have habs_dc : |d - c| = d - c := abs_of_nonneg (sub_nonneg.mpr hcd)
  rw [habs_dc] at hnorm_le
  calc ‖∫ t in c..d, (f' t / (f t - z) - f' t / (f t - z₀))‖
      ≤ 2 * M / (δ * δ) * ‖z - z₀‖ * (d - c) := hnorm_le
    _ = ((d - c) * (2 * M / (δ * δ))) * ‖z - z₀‖ := by ring
    _ ≤ L * ‖z - z₀‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simp only [L]; linarith
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hz_eps hL_pos
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

private lemma continuousAt_wind {γ γ' : ℝ → ℝ × ℝ} {T a : ℝ} {z₀ : ℂ}
    (hT : 0 ≤ T) (hγ : Continuous γ) (hγ' : Continuous γ')
    (hz₀ : z₀ ∉ loopSet γ T a) :
    ContinuousAt (wind γ γ' T a) z₀ := by
  have h1 : ContinuousAt (windI1 γ γ' T) z₀ :=
    continuousAt_line_integral hT (continuous_toC.comp hγ) (continuous_toC.comp hγ')
      (fun h => hz₀ (Or.inl h))
  have h2 : ContinuousAt (windI2 a) z₀ :=
    continuousAt_line_integral (by norm_num : (0 : ℝ) ≤ 1) (continuous_seg2 a) continuous_const
      (fun h => hz₀ (Or.inr h))
  unfold wind windC
  exact ((Complex.imCLM.continuous.continuousAt.comp (h1.add h2)).div_const _)

private lemma wind_locally_const {γ γ' : ℝ → ℝ × ℝ} {T a : ℝ} {z₀ : ℂ}
    (hT : 0 ≤ T)
    (hderiv : ∀ t : ℝ, HasDerivAt γ (γ' t) t)
    (hcont' : Continuous γ')
    (hγ0 : γ 0 = (0, 0)) (hγT : γ T = (a, 0))
    (hz₀ : z₀ ∉ loopSet γ T a) :
    ∃ r > 0, ∀ z ∈ Metric.ball z₀ r, z ∉ loopSet γ T a ∧ wind γ γ' T a z = wind γ γ' T a z₀ := by
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hopen : IsOpen (loopSet γ T a)ᶜ := (isClosed_loopSet hγ).isOpen_compl
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  have hcont := continuousAt_wind hT hγ hcont' hz₀
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hcont (1 / 2) (by norm_num)
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, ?_⟩
  intro z hz
  have hz_out : z ∉ loopSet γ T a := hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hz)
  refine ⟨hz_out, ?_⟩
  have hdist : |wind γ γ' T a z - wind γ γ' T a z₀| < 1 / 2 := by
    simpa [Real.dist_eq] using hr₂ (Metric.ball_subset_ball (min_le_right _ _) hz)
  obtain ⟨n, hn⟩ := wind_isInt hT hderiv hcont' hγ0 hγT hz_out
  obtain ⟨n₀, hn₀⟩ := wind_isInt hT hderiv hcont' hγ0 hγT hz₀
  rw [hn, hn₀] at hdist ⊢
  have hsub : |(n - n₀ : ℤ)| < (1 : ℝ) := by
    push_cast
    linarith [abs_lt.mp hdist]
  have hsub_int : |n - n₀| < 1 := by exact_mod_cast hsub
  have habs := abs_lt.mp hsub_int
  have heq : n = n₀ := by omega
  rw [heq]

private lemma arctan_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun u => 1 / (1 + u ^ 2)) hpos
    Real.continuous_arctan.continuousOn (fun u _ => Real.hasDerivAt_arctan u)
  have h1 : 1 / (1 + c ^ 2) ≤ (1 : ℝ) := div_le_one_of_le₀ (by nlinarith) (by positivity)
  simp only [Real.arctan_zero, sub_zero] at hc
  have h2 : Real.arctan t / t ≤ 1 := by linarith
  exact (div_le_one hpos).mp h2

private lemma arctan_add_arctan_inv_of_pos {u : ℝ} (hu : 0 < u) :
    Real.arctan u + Real.arctan u⁻¹ = Real.pi / 2 := by
  let h : ℝ → ℝ := fun t => Real.arctan t + Real.arctan t⁻¹
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt h 0 t := by
    intro t ht
    have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
    have hcomp := (Real.hasDerivAt_arctan t⁻¹).comp t hinv
    have hsum := (Real.hasDerivAt_arctan t).add hcomp
    have hzero : 1 / (1 + t ^ 2) + 1 / (1 + (t⁻¹) ^ 2) * -(t ^ 2)⁻¹ = 0 := by
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
      have h1t2 : 1 + t ^ 2 ≠ 0 := by positivity
      have h1ti : 1 + (t⁻¹) ^ 2 ≠ 0 := by positivity
      field_simp [ht2, h1t2, h1ti]
      ring
    exact hsum.congr_deriv hzero
  have hconst : h u = h 1 := by
    rcases lt_trichotomy u 1 with hlt | rfl | hgt
    · have hcont : ContinuousOn h (Icc u 1) := by
        intro t ht
        exact (hd t (lt_of_lt_of_le hu ht.1)).continuousAt.continuousWithinAt
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) hlt hcont
        (fun t ht => hd t (lt_trans hu ht.1))
      have hpos : 0 < 1 - u := sub_pos.mpr hlt
      have := (div_eq_zero_iff.mp hc.symm).resolve_right hpos.ne'
      linarith
    · rfl
    · have hcont : ContinuousOn h (Icc 1 u) := by
        intro t ht
        exact (hd t (lt_of_lt_of_le one_pos ht.1)).continuousAt.continuousWithinAt
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) hgt hcont
        (fun t ht => hd t (lt_trans one_pos ht.1))
      have hpos : 0 < u - 1 := sub_pos.mpr hgt
      have := (div_eq_zero_iff.mp hc.symm).resolve_right hpos.ne'
      linarith
  calc Real.arctan u + Real.arctan u⁻¹ = h u := rfl
    _ = h 1 := hconst
    _ = Real.arctan 1 + Real.arctan 1 := by simp [h]
    _ = Real.pi / 2 := by rw [Real.arctan_one]; ring

private lemma windI2_im_formula {a x y : ℝ} (hy : y ≠ 0) :
    (windI2 a ((x : ℂ) + (y : ℂ) * Complex.I)).im =
      Real.arctan (-x / y) - Real.arctan ((a - x) / y) := by
  unfold windI2
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hden_ne : ∀ s : ℝ, seg2 a s - z ≠ 0 := by
    intro s heq
    have him := congrArg Complex.im heq
    simp [seg2, z] at him
    exact hy him
  have hint : IntervalIntegrable (fun s : ℝ => (-(a : ℂ)) / (seg2 a s - z)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuous_const.continuousOn.div
      ((continuous_seg2 a).sub continuous_const).continuousOn (fun s _ => hden_ne s)
  have hcomm := Complex.imCLM.intervalIntegral_comp_comm hint
  change Complex.imCLM (∫ s in (0 : ℝ)..1, (-(a : ℂ)) / (seg2 a s - z)) = _
  rw [← hcomm]
  have hpoint : ∀ s : ℝ,
      Complex.imCLM ((-(a : ℂ)) / (seg2 a s - z)) =
        (-a * y) / (((1 - s) * a - x) ^ 2 + y ^ 2) := by
    intro s
    have hsub : seg2 a s - z = ((((1 - s) * a - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) := by
      simp [seg2, z]; ring
    rw [hsub]
    change ((-(a : ℂ)) / ((((1 - s) * a - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)).im = _
    rw [Complex.div_im]
    simp [Complex.normSq_apply, sq]
    ring
  simp_rw [hpoint]
  let g : ℝ → ℝ := fun s => Real.arctan (((1 - s) * a - x) / y)
  have hg_deriv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt g ((-a * y) / (((1 - s) * a - x) ^ 2 + y ^ 2)) s := by
    intro s _
    have hlin : HasDerivAt (fun u : ℝ => ((1 - u) * a - x) / y) (-a / y) s := by
      have h1 : HasDerivAt (fun u : ℝ => (1 : ℝ) - u) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by norm_num)
      exact (((h1.mul_const a).sub_const x).div_const y).congr_deriv (by ring)
    have hcomp := (Real.hasDerivAt_arctan (((1 - s) * a - x) / y)).comp s hlin
    have halg : 1 / (1 + (((1 - s) * a - x) / y) ^ 2) * (-a / y) =
        (-a * y) / (((1 - s) * a - x) ^ 2 + y ^ 2) := by
      have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
      have hden1 : 1 + (((1 - s) * a - x) / y) ^ 2 ≠ 0 := by positivity
      have hden2 : ((1 - s) * a - x) ^ 2 + y ^ 2 ≠ 0 := by positivity
      field_simp [hy, hy2, hden1, hden2]
      ring
    exact hcomp.congr_deriv halg
  have hint_im : IntervalIntegrable (fun s : ℝ => (-a * y) / (((1 - s) * a - x) ^ 2 + y ^ 2))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuous_const.continuousOn.div (by fun_prop) ?_
    intro s _
    have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint_im]
  simp [g]

private lemma wind_const_on_rect {γ γ' : ℝ → ℝ × ℝ} {T a x₀ δ y₁ y₂ : ℝ}
    (hT : 0 ≤ T)
    (hderiv : ∀ t : ℝ, HasDerivAt γ (γ' t) t)
    (hcont' : Continuous γ')
    (hγ0 : γ 0 = (0, 0)) (hγT : γ T = (a, 0))
    (hrect_avoid : ∀ z : ℂ, |z.re - x₀| < δ → y₁ < z.im → z.im < y₂ → z ∉ loopSet γ T a)
    {z₁ z₂ : ℂ}
    (hz₁ : |z₁.re - x₀| < δ ∧ y₁ < z₁.im ∧ z₁.im < y₂)
    (hz₂ : |z₂.re - x₀| < δ ∧ y₁ < z₂.im ∧ z₂.im < y₂) :
    wind γ γ' T a z₁ = wind γ γ' T a z₂ := by
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  let seg : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₂
  have hseg_avoid : ∀ s ∈ Icc (0 : ℝ) 1, seg s ∉ loopSet γ T a := by
    intro s hs
    have hre : (seg s).re = (1 - s) * z₁.re + s * z₂.re := by simp [seg]
    have him : (seg s).im = (1 - s) * z₁.im + s * z₂.im := by simp [seg]
    apply hrect_avoid
    · rw [hre]
      have h1 := abs_lt.mp hz₁.1
      have h2 := abs_lt.mp hz₂.1
      rw [abs_lt]
      constructor
      · have := convex_combo_gt hs.1 hs.2 (show x₀ - δ < z₁.re by linarith) (show x₀ - δ < z₂.re by linarith)
        linarith
      · have := convex_combo_lt hs.1 hs.2 (show z₁.re < x₀ + δ by linarith) (show z₂.re < x₀ + δ by linarith)
        linarith
    · rw [him]; exact convex_combo_gt hs.1 hs.2 hz₁.2.1 hz₂.2.1
    · rw [him]; exact convex_combo_lt hs.1 hs.2 hz₁.2.2 hz₂.2.2
  have hcont_w : ContinuousOn (fun s => wind γ γ' T a (seg s)) (Icc 0 1) := by
    intro s hs
    have hc1 := continuousAt_wind hT hγ hcont' (hseg_avoid s hs)
    have hc2 : ContinuousAt seg s := by unfold seg; fun_prop
    exact (hc1.comp hc2).continuousWithinAt
  have hseg0 : seg 0 = z₁ := by simp [seg]
  have hseg1 : seg 1 = z₂ := by simp [seg]
  by_contra hne
  obtain ⟨n₁, hn₁⟩ := wind_isInt hT hderiv hcont' hγ0 hγT (hseg_avoid 0 ⟨le_refl 0, by norm_num⟩)
  obtain ⟨n₂, hn₂⟩ := wind_isInt hT hderiv hcont' hγ0 hγT (hseg_avoid 1 ⟨by norm_num, le_refl 1⟩)
  rw [hseg0] at hn₁
  rw [hseg1] at hn₂
  have hn_ne : n₁ ≠ n₂ := by intro h; apply hne; rw [hn₁, hn₂, h]
  rcases lt_or_gt_of_ne hn_ne with hlt | hgt
  · have hmid_in : (n₁ : ℝ) + 1 / 2 ∈ Icc (wind γ γ' T a (seg 0)) (wind γ γ' T a (seg 1)) := by
      rw [hseg0, hseg1, hn₁, hn₂]
      have : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨s, hs, hws⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont_w hmid_in
    dsimp only at hws
    obtain ⟨m, hm⟩ := wind_isInt hT hderiv hcont' hγ0 hγT (hseg_avoid s hs)
    rw [hm] at hws
    have h2 : (2 * m : ℤ) = 2 * n₁ + 1 := by
      have : ((2 * m : ℤ) : ℝ) = ((2 * n₁ + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · have hmid_in : (n₂ : ℝ) + 1 / 2 ∈ Icc (wind γ γ' T a (seg 1)) (wind γ γ' T a (seg 0)) := by
      rw [hseg0, hseg1, hn₁, hn₂]
      have : (n₂ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast hgt
      constructor <;> linarith
    obtain ⟨s, hs, hws⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont_w hmid_in
    dsimp only at hws
    obtain ⟨m, hm⟩ := wind_isInt hT hderiv hcont' hγ0 hγT (hseg_avoid s hs)
    rw [hm] at hws
    have h2 : (2 * m : ℤ) = 2 * n₂ + 1 := by
      have : ((2 * m : ℤ) : ℝ) = ((2 * n₂ + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

private lemma wind_jump_across_segment {γ γ' : ℝ → ℝ × ℝ} {T a x₀ : ℝ}
    (hT : 0 ≤ T)
    (hderiv : ∀ t : ℝ, HasDerivAt γ (γ' t) t)
    (hcont' : Continuous γ')
    (hγ0 : γ 0 = (0, 0)) (hγT : γ T = (a, 0))
    (hx₀_pos : 0 < x₀) (hx₀_lt : x₀ < a)
    (hx₀_avoid : (x₀ : ℂ) ∉ arc1 γ '' Icc 0 T) :
    ∃ (δ : ℝ) (w_below : ℤ), 0 < δ ∧
      (∀ x y : ℝ, |x - x₀| < δ → -δ < y → y < 0 →
        toC (x, y) ∉ loopSet γ T a ∧ wind γ γ' T a (toC (x, y)) = (w_below : ℝ)) ∧
      (∀ x y : ℝ, |x - x₀| < δ → 0 < y → y < δ →
        toC (x, y) ∉ loopSet γ T a ∧ wind γ γ' T a (toC (x, y)) = ((w_below - 1 : ℤ) : ℝ)) := by
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hclosed1 : IsClosed (arc1 γ '' Icc 0 T) :=
    (isCompact_Icc.image (continuous_toC.comp hγ)).isClosed
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hclosed1.isOpen_compl (x₀ : ℂ) hx₀_avoid
  set δ : ℝ := min (r / 2) (min (x₀ / 2) ((a - x₀) / 2))
  have hδ_pos : 0 < δ := by
    have : 0 < a - x₀ := sub_pos.mpr hx₀_lt
    positivity
  have hbox_avoid1 : ∀ z : ℂ, |z.re - x₀| < δ → |z.im| < δ → z ∉ arc1 γ '' Icc 0 T := by
    intro z hre him
    apply hr_sub
    rw [Metric.mem_ball, Complex.dist_eq]
    have hnorm : ‖z - (x₀ : ℂ)‖ ≤ |z.re - x₀| + |z.im| := by
      have hdecomp : z - (x₀ : ℂ) = ((z.re - x₀ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hdecomp]
      calc ‖((z.re - x₀ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I‖
          ≤ ‖((z.re - x₀ : ℝ) : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |z.re - x₀| + |z.im| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have hδ_le : δ ≤ r / 2 := min_le_left _ _
    linarith
  have hseg_im : ∀ z ∈ seg2 a '' Icc 0 1, z.im = 0 := by
    rintro z ⟨s, _, rfl⟩
    simp [seg2]
  have hplus_avoid : ∀ z : ℂ, |z.re - x₀| < δ → 0 < z.im → z.im < δ → z ∉ loopSet γ T a := by
    intro z hre him1 him2 hmem
    rcases hmem with h1 | h2
    · exact hbox_avoid1 z hre (by rw [abs_of_pos him1]; exact him2) h1
    · linarith [hseg_im z h2]
  have hminus_avoid : ∀ z : ℂ, |z.re - x₀| < δ → -δ < z.im → z.im < 0 → z ∉ loopSet γ T a := by
    intro z hre him1 him2 hmem
    rcases hmem with h1 | h2
    · exact hbox_avoid1 z hre (by rw [abs_of_neg him2]; linarith) h1
    · linarith [hseg_im z h2]
  have hcont1 : ContinuousAt (windI1 γ γ' T) (x₀ : ℂ) :=
    continuousAt_line_integral (f := arc1 γ) (f' := fun t => toC (γ' t)) hT
      (continuous_toC.comp hγ) (continuous_toC.comp hcont') hx₀_avoid
  rw [Metric.continuousAt_iff] at hcont1
  obtain ⟨r_c, hr_c_pos, hr_c⟩ := hcont1 (1 / 4) (by norm_num)
  set y : ℝ := min (δ / 2) (min (r_c / 2) (min (x₀ / 10) ((a - x₀) / 10)))
  have hy_pos : 0 < y := by
    have : 0 < a - x₀ := sub_pos.mpr hx₀_lt
    positivity
  set zp : ℂ := toC (x₀, y)
  set zm : ℂ := toC (x₀, -y)
  have hzp_in : |zp.re - x₀| < δ ∧ 0 < zp.im ∧ zp.im < δ := by
    simp only [zp, toC_re, toC_im, sub_self, abs_zero]
    refine ⟨hδ_pos, hy_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have hzm_in : |zm.re - x₀| < δ ∧ -δ < zm.im ∧ zm.im < 0 := by
    simp only [zm, toC_re, toC_im, sub_self, abs_zero]
    have hy_lt : y < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact ⟨hδ_pos, by linarith, by linarith⟩
  have hzp_avoid : zp ∉ loopSet γ T a := hplus_avoid zp hzp_in.1 hzp_in.2.1 hzp_in.2.2
  have hzm_avoid : zm ∉ loopSet γ T a := hminus_avoid zm hzm_in.1 hzm_in.2.1 hzm_in.2.2
  obtain ⟨w_below, hw_below⟩ := wind_isInt hT hderiv hcont' hγ0 hγT hzm_avoid
  obtain ⟨w_above, hw_above⟩ := wind_isInt hT hderiv hcont' hγ0 hγT hzp_avoid
  have hI1_diff : |(windI1 γ γ' T zp).im - (windI1 γ γ' T zm).im| < 1 / 2 := by
    have hzp_dist : dist zp (x₀ : ℂ) < r_c := by
      rw [Complex.dist_eq]
      have : zp - (x₀ : ℂ) = (y : ℂ) * Complex.I := by simp [zp, toC]
      rw [this, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_pos hy_pos]
      have hy_rc : y ≤ r_c / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hzm_dist : dist zm (x₀ : ℂ) < r_c := by
      rw [Complex.dist_eq]
      have : zm - (x₀ : ℂ) = ((-y : ℝ) : ℂ) * Complex.I := by simp [zm, toC]
      rw [this, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_neg, abs_of_pos hy_pos]
      have hy_rc : y ≤ r_c / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have h1 := hr_c hzp_dist
    have h2 := hr_c hzm_dist
    rw [Complex.dist_eq] at h1 h2
    have him1 : |(windI1 γ γ' T zp).im - (windI1 γ γ' T (x₀ : ℂ)).im| < 1 / 4 :=
      lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (windI1 γ γ' T zp - windI1 γ γ' T (x₀ : ℂ))) h1
    have him2 : |(windI1 γ γ' T zm).im - (windI1 γ γ' T (x₀ : ℂ)).im| < 1 / 4 :=
      lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (windI1 γ γ' T zm - windI1 γ γ' T (x₀ : ℂ))) h2
    have htri : |(windI1 γ γ' T zp).im - (windI1 γ γ' T zm).im| ≤
        |(windI1 γ γ' T zp).im - (windI1 γ γ' T (x₀ : ℂ)).im| +
        |(windI1 γ γ' T zm).im - (windI1 γ γ' T (x₀ : ℂ)).im| := by
      have := abs_sub_le (windI1 γ γ' T zp).im (windI1 γ γ' T (x₀ : ℂ)).im (windI1 γ γ' T zm).im
      rwa [abs_sub_comm (windI1 γ γ' T (x₀ : ℂ)).im (windI1 γ γ' T zm).im] at this
    linarith
  have hI2p : (windI2 a zp).im = Real.arctan (-x₀ / y) - Real.arctan ((a - x₀) / y) := by
    simpa [zp, toC] using windI2_im_formula (a := a) (x := x₀) hy_pos.ne'
  have hI2m : (windI2 a zm).im = Real.arctan (-x₀ / (-y)) - Real.arctan ((a - x₀) / (-y)) := by
    simpa [zm, toC] using windI2_im_formula (a := a) (x := x₀) (neg_ne_zero.mpr hy_pos.ne')
  have hI2m_eq : (windI2 a zm).im = -(windI2 a zp).im := by
    rw [hI2p, hI2m]
    simp only [div_neg, neg_div, neg_neg, Real.arctan_neg]
    ring
  have hu1_ge : (10 : ℝ) ≤ x₀ / y := by
    have hy1 : y ≤ x₀ / 10 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    rw [le_div_iff₀ hy_pos]; linarith
  have hu2_ge : (10 : ℝ) ≤ (a - x₀) / y := by
    have hy2 : y ≤ (a - x₀) / 10 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [le_div_iff₀ hy_pos]; linarith
  have harctan_hi : ∀ u : ℝ, 10 ≤ u → Real.pi / 2 - 1 / 10 ≤ Real.arctan u ∧ Real.arctan u < Real.pi / 2 := by
    intro u hu
    have hu_pos : 0 < u := by linarith
    refine ⟨?_, Real.arctan_lt_pi_div_two u⟩
    have hsum := arctan_add_arctan_inv_of_pos hu_pos
    have hinv : Real.arctan u⁻¹ ≤ u⁻¹ := arctan_le_self_of_nonneg (inv_nonneg.mpr hu_pos.le)
    have hinv10 : u⁻¹ ≤ 1 / 10 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hu
    linarith
  have hb1 := harctan_hi (x₀ / y) hu1_ge
  have hb2 := harctan_hi ((a - x₀) / y) hu2_ge
  have hI2p_bound : -Real.pi < (windI2 a zp).im ∧ (windI2 a zp).im ≤ -Real.pi + 1 / 5 := by
    rw [hI2p, neg_div, Real.arctan_neg]
    constructor <;> linarith
  have hI2_diff_lo : -2 * Real.pi < (windI2 a zp).im - (windI2 a zm).im := by
    rw [hI2m_eq]; linarith
  have hI2_diff_hi : (windI2 a zp).im - (windI2 a zm).im ≤ -2 * Real.pi + 2 / 5 := by
    rw [hI2m_eq]; linarith
  have hwind_diff : (windC γ γ' T a zp).im - (windC γ γ' T a zm).im =
      ((w_above - w_below : ℤ) : ℝ) * (2 * Real.pi) := by
    have hp : (windC γ γ' T a zp).im = (w_above : ℝ) * (2 * Real.pi) := by
      have := hw_above; unfold wind at this
      exact (div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mp this
    have hm : (windC γ γ' T a zm).im = (w_below : ℝ) * (2 * Real.pi) := by
      have := hw_below; unfold wind at this
      exact (div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mp this
    rw [hp, hm]; push_cast; ring
  have hC_split : (windC γ γ' T a zp).im - (windC γ γ' T a zm).im =
      ((windI1 γ γ' T zp).im - (windI1 γ γ' T zm).im) +
      ((windI2 a zp).im - (windI2 a zm).im) := by
    simp [windC]; ring
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hI1_abs := abs_lt.mp hI1_diff
  have hw_eq : w_above = w_below - 1 := by
    have hlt_up : ((w_above - w_below : ℤ) : ℝ) * (2 * Real.pi) < -(2 * Real.pi) + 1 := by linarith
    have hgt_dn : -(2 * Real.pi) - 1 < ((w_above - w_below : ℤ) : ℝ) * (2 * Real.pi) := by linarith
    have hlt0 : w_above - w_below < 0 := by
      by_contra hge
      have h0 : (0 : ℝ) ≤ ((w_above - w_below : ℤ) : ℝ) := by exact_mod_cast (not_lt.mp hge)
      nlinarith
    have hgt_m2 : -2 < w_above - w_below := by
      by_contra hle
      have hm2 : ((w_above - w_below : ℤ) : ℝ) ≤ -2 := by exact_mod_cast (not_lt.mp hle)
      nlinarith
    omega
  refine ⟨δ, w_below, hδ_pos, ?_, ?_⟩
  · intro x y' hx hy1 hy2
    have hmem : |((toC (x, y')).re) - x₀| < δ ∧ -δ < (toC (x, y')).im ∧ (toC (x, y')).im < 0 := by
      simpa [toC_re, toC_im] using ⟨hx, hy1, hy2⟩
    refine ⟨hminus_avoid _ hmem.1 hmem.2.1 hmem.2.2, ?_⟩
    rw [wind_const_on_rect hT hderiv hcont' hγ0 hγT hminus_avoid hmem hzm_in, hw_below]
  · intro x y' hx hy1 hy2
    have hmem : |((toC (x, y')).re) - x₀| < δ ∧ 0 < (toC (x, y')).im ∧ (toC (x, y')).im < δ := by
      simpa [toC_re, toC_im] using ⟨hx, hy1, hy2⟩
    refine ⟨hplus_avoid _ hmem.1 hmem.2.1 hmem.2.2, ?_⟩
    rw [wind_const_on_rect hT hderiv hcont' hγ0 hγT hplus_avoid hmem hzp_in, hw_above, hw_eq]

end Winding

/-! ### Section 4: Positive-return winding contradiction -/

private lemma normalized_pos_contradiction
    {V₁ : ℝ × ℝ → ℝ × ℝ} {Φ₁ : ℝ → ℝ × ℝ → ℝ × ℝ} {U₁ : Set (ℝ × ℝ)} {ε L T a : ℝ}
    (hε_pos : 0 < ε) (hL_pos : 0 < L) (hT_pos : 0 < T)
    (hV₁cont : Continuous V₁)
    (h0₁ : ∀ x, Φ₁ 0 x = x)
    (hderiv₁ : ∀ x t, HasDerivAt (fun τ => Φ₁ τ x) (V₁ (Φ₁ t x)) t)
    (hinj₁ : Function.Injective (fun t => Φ₁ t (0, 0)))
    (hQ₁U : Icc (-ε) ε ×ˢ Icc (-ε) ε ⊆ U₁)
    (hQ₁V2 : ∀ p ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε, L / 2 < (V₁ p).2)
    (hU₁dense : U₁ ⊆ closure ((fun t => Φ₁ t (0, 0)) '' Ici 0))
    (ha_pos : 0 < a) (ha_le : a ≤ ε / 2)
    (hΦ₁T : Φ₁ T (0, 0) = (a, 0))
    (hno_early₁ : ∀ t ∈ Ioo 0 T, Φ₁ t (0, 0) ∉ Icc (-(ε / 2)) (ε / 2) ×ˢ {(0 : ℝ)}) :
    False := by
  let γ₁ : ℝ → ℝ × ℝ := fun t => Φ₁ t (0, 0)
  let γ₁' : ℝ → ℝ × ℝ := fun t => V₁ (γ₁ t)
  have hγ₁_deriv : ∀ t, HasDerivAt γ₁ (γ₁' t) t := hderiv₁ (0, 0)
  have hγ₁_cont : Continuous γ₁ :=
    continuous_iff_continuousAt.mpr fun t => (hγ₁_deriv t).continuousAt
  have hγ₁'_cont : Continuous γ₁' := hV₁cont.comp hγ₁_cont
  have hγ₁0 : γ₁ 0 = (0, 0) := h0₁ (0, 0)
  have havoid_open_seg : ∀ x₀ : ℝ, 0 < x₀ → x₀ < a → (x₀ : ℂ) ∉ arc1 γ₁ '' Icc 0 T := by
    intro x₀ hx0 hxa ⟨t, ht, hteq⟩
    have hpt : γ₁ t = (x₀, 0) := toC_injective (by simpa [arc1, toC] using hteq)
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [hγ₁0] at hpt; have := congrArg Prod.fst hpt; linarith
    rcases eq_or_lt_of_le ht.2 with heqT | htT
    · rw [heqT, show γ₁ T = (a, 0) from hΦ₁T] at hpt; have := congrArg Prod.fst hpt; linarith
    exact hno_early₁ t ⟨ht0, htT⟩ (by change γ₁ t ∈ _; rw [hpt]; exact ⟨⟨by linarith, by linarith⟩, rfl⟩)
  obtain ⟨δ_m, w₀, hδ_m_pos, hw_below_m, hw_above_m⟩ :=
    wind_jump_across_segment hT_pos.le hγ₁_deriv hγ₁'_cont hγ₁0 hΦ₁T
      (by positivity : 0 < a / 2) (by linarith : a / 2 < a)
      (havoid_open_seg (a / 2) (by positivity) (by linarith))
  have hanti : ∀ t₁ t₂ : ℝ, T < t₁ → t₁ ≤ t₂ →
      toC (γ₁ t₁) ∉ loopSet γ₁ T a → toC (γ₁ t₂) ∉ loopSet γ₁ T a →
      wind γ₁ γ₁' T a (toC (γ₁ t₂)) ≤ wind γ₁ γ₁' T a (toC (γ₁ t₁)) := by
    intro t₁ t₂ ht₁ ht₁₂ h1_out h2_out
    set c : ℝ := wind γ₁ γ₁' T a (toC (γ₁ t₁))
    let Sok : Set ℝ := {t ∈ Icc t₁ t₂ | ∀ s ∈ Icc t₁ t, toC (γ₁ s) ∉ loopSet γ₁ T a →
      wind γ₁ γ₁' T a (toC (γ₁ s)) ≤ c}
    have hSok_ne : Sok.Nonempty := ⟨t₁, ⟨le_refl t₁, ht₁₂⟩, fun s hs _ => by
      have : s = t₁ := le_antisymm hs.2 hs.1
      rw [this]⟩
    have hSok_bdd : BddAbove Sok := ⟨t₂, fun t ht => ht.1.2⟩
    set t_star : ℝ := sSup Sok
    have ht_star_ge : t₁ ≤ t_star := le_csSup hSok_bdd ⟨⟨le_refl t₁, ht₁₂⟩, fun s hs _ => by
      have : s = t₁ := le_antisymm hs.2 hs.1; rw [this]⟩
    have ht_star_le : t_star ≤ t₂ := csSup_le hSok_ne fun t ht => ht.1.2
    have hle_before : ∀ s : ℝ, t₁ ≤ s → s < t_star → toC (γ₁ s) ∉ loopSet γ₁ T a →
        wind γ₁ γ₁' T a (toC (γ₁ s)) ≤ c := by
      intro s hs1 hs2 hs_out
      obtain ⟨t_ok, ht_ok, hs_lt⟩ := exists_lt_of_lt_csSup hSok_ne hs2
      exact ht_ok.2 s ⟨hs1, hs_lt.le⟩ hs_out
    have hnot_arc1 : toC (γ₁ t_star) ∉ arc1 γ₁ '' Icc 0 T := by
      rintro ⟨u, hu, heq⟩
      have hu_eq : u = t_star := hinj₁ (toC_injective heq)
      linarith [hu.2]
    by_cases hstar_out : toC (γ₁ t_star) ∉ loopSet γ₁ T a
    · obtain ⟨r, hr_pos, hr_const⟩ :=
        wind_locally_const hT_pos.le hγ₁_deriv hγ₁'_cont hγ₁0 hΦ₁T hstar_out
      obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
        (continuous_toC.comp hγ₁_cont).continuousAt r hr_pos
      have hstar_le_c : wind γ₁ γ₁' T a (toC (γ₁ t_star)) ≤ c := by
        rcases eq_or_lt_of_le ht_star_ge with heq | hgt
        · rw [← heq]
        · set s₀ := max t₁ (t_star - η / 2)
          have hs₀_ge : t₁ ≤ s₀ := le_max_left _ _
          have hs₀_lt : s₀ < t_star := max_lt hgt (by linarith)
          have hs₀_ball : toC (γ₁ s₀) ∈ Metric.ball (toC (γ₁ t_star)) r := by
            apply hη
            rw [Real.dist_eq, abs_of_neg (by linarith)]
            have : t_star - η / 2 ≤ s₀ := le_max_right _ _
            linarith
          have ⟨hs₀_out, hs₀_eq⟩ := hr_const _ hs₀_ball
          rw [← hs₀_eq]
          exact hle_before s₀ hs₀_ge hs₀_lt hs₀_out
      by_cases heq2 : t_star = t₂
      · rwa [← heq2]
      · have hlt2 : t_star < t₂ := lt_of_le_of_ne ht_star_le heq2
        set t_new := min t₂ (t_star + η / 2)
        have ht_new_gt : t_star < t_new := lt_min hlt2 (by linarith)
        have ht_new_ok : t_new ∈ Sok := by
          refine ⟨⟨ht_star_ge.trans ht_new_gt.le, min_le_left _ _⟩, ?_⟩
          intro s hs hs_out
          by_cases hlt : s < t_star
          · exact hle_before s hs.1 hlt hs_out
          · have hge : t_star ≤ s := not_lt.mp hlt
            have hs_ball : toC (γ₁ s) ∈ Metric.ball (toC (γ₁ t_star)) r := by
              apply hη
              rw [Real.dist_eq, abs_of_nonneg (by linarith)]
              have : t_new ≤ t_star + η / 2 := min_le_right _ _
              linarith [hs.2]
            rw [(hr_const _ hs_ball).2]
            exact hstar_le_c
        linarith [le_csSup hSok_bdd ht_new_ok]
    · push_neg at hstar_out
      have hseg2 : toC (γ₁ t_star) ∈ seg2 a '' Icc 0 1 :=
        hstar_out.resolve_left hnot_arc1
      rcases hseg2 with ⟨u, hu, hueq⟩
      set x₀ : ℝ := (1 - u) * a
      have hpt : γ₁ t_star = (x₀, 0) := toC_injective (by
        rw [← hueq]
        simp [seg2, toC, x₀])
      have hx₀_pos : 0 < x₀ := by
        have hnn : 0 ≤ x₀ := mul_nonneg (sub_nonneg.mpr hu.2) ha_pos.le
        refine lt_of_le_of_ne hnn fun h0x => ?_
        have : γ₁ t_star = γ₁ 0 := by rw [hpt, ← h0x, hγ₁0]
        linarith [hinj₁ this]
      have hx₀_lt : x₀ < a := by
        have hle : x₀ ≤ a := by nlinarith [hu.1, ha_pos]
        refine lt_of_le_of_ne hle fun hax => ?_
        have : γ₁ t_star = γ₁ T := by rw [hpt, hax, show γ₁ T = (a, 0) from hΦ₁T]
        linarith [hinj₁ this]
      have ht_star_gt1 : t₁ < t_star :=
        lt_of_le_of_ne ht_star_ge (fun h => h1_out (h ▸ hstar_out))
      have ht_star_lt2 : t_star < t₂ :=
        lt_of_le_of_ne ht_star_le (fun h => h2_out (h ▸ hstar_out))
      obtain ⟨δ_x, w_b, hδ_x_pos, hw_b, hw_a⟩ :=
        wind_jump_across_segment hT_pos.le hγ₁_deriv hγ₁'_cont hγ₁0 hΦ₁T
          hx₀_pos hx₀_lt (havoid_open_seg x₀ hx₀_pos hx₀_lt)
      have hx₀_Q : γ₁ t_star ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε := by
        rw [hpt]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hv2_pos : 0 < (V₁ (γ₁ t_star)).2 := lt_trans (by positivity) (hQ₁V2 _ hx₀_Q)
      have hd_y : HasDerivAt (fun τ => (γ₁ τ).2) (V₁ (γ₁ t_star)).2 t_star :=
        hasDerivAt_snd (hγ₁_deriv t_star)
      have hslope_tend := hd_y.tendsto_slope_zero
      rw [Metric.tendsto_nhdsWithin_nhds] at hslope_tend
      obtain ⟨η₁, hη₁_pos, hη₁⟩ := hslope_tend ((V₁ (γ₁ t_star)).2 / 2) (by positivity)
      obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousAt_iff.mp hγ₁_cont.continuousAt δ_x hδ_x_pos
      set η : ℝ := min η₁ η₂
      have hη_pos : 0 < η := lt_min hη₁_pos hη₂_pos
      have hbefore_sign : ∀ s : ℝ, t_star - η < s → s < t_star →
          |(γ₁ s).1 - x₀| < δ_x ∧ -δ_x < (γ₁ s).2 ∧ (γ₁ s).2 < 0 := by
        intro s hs1 hs2
        have hclose : dist (γ₁ s) (γ₁ t_star) < δ_x := by
          apply hη₂
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          have : η ≤ η₂ := min_le_right _ _
          linarith
        rw [Prod.dist_eq, hpt] at hclose
        have h1 : |(γ₁ s).1 - x₀| < δ_x := by
          simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hclose
        have h2 : |(γ₁ s).2| < δ_x := by
          simpa [Real.dist_eq, sub_zero] using lt_of_le_of_lt (le_max_right _ _) hclose
        have hdy : (γ₁ s).2 < 0 := by
          set h := s - t_star
          have hh_neg : h < 0 := sub_neg.mpr hs2
          have hh_ball : dist h 0 < η₁ := by
            rw [Real.dist_eq, sub_zero, abs_of_neg hh_neg]
            have : η ≤ η₁ := min_le_left _ _
            linarith
          have hsl := hη₁ hh_neg.ne hh_ball
          rw [Real.dist_eq, smul_eq_mul] at hsl
          have hy0 : (γ₁ t_star).2 = 0 := by rw [hpt]
          rw [show t_star + h = s by ring, hy0, sub_zero] at hsl
          have hpos_q : 0 < h⁻¹ * (γ₁ s).2 := by linarith [(abs_lt.mp hsl).1]
          nlinarith [inv_neg''.mpr hh_neg]
        exact ⟨h1, by linarith [(abs_lt.mp h2).1], hdy⟩
      have hafter_sign : ∀ s : ℝ, t_star < s → s < t_star + η →
          |(γ₁ s).1 - x₀| < δ_x ∧ 0 < (γ₁ s).2 ∧ (γ₁ s).2 < δ_x := by
        intro s hs1 hs2
        have hclose : dist (γ₁ s) (γ₁ t_star) < δ_x := by
          apply hη₂
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          have : η ≤ η₂ := min_le_right _ _
          linarith
        rw [Prod.dist_eq, hpt] at hclose
        have h1 : |(γ₁ s).1 - x₀| < δ_x := by
          simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hclose
        have h2 : |(γ₁ s).2| < δ_x := by
          simpa [Real.dist_eq, sub_zero] using lt_of_le_of_lt (le_max_right _ _) hclose
        have hdy : 0 < (γ₁ s).2 := by
          set h := s - t_star
          have hh_pos : 0 < h := sub_pos.mpr hs1
          have hh_ball : dist h 0 < η₁ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
            have : η ≤ η₁ := min_le_left _ _
            linarith
          have hsl := hη₁ hh_pos.ne' hh_ball
          rw [Real.dist_eq, smul_eq_mul] at hsl
          have hy0 : (γ₁ t_star).2 = 0 := by rw [hpt]
          rw [show t_star + h = s by ring, hy0, sub_zero] at hsl
          have hpos_q : 0 < h⁻¹ * (γ₁ s).2 := by linarith [(abs_lt.mp hsl).1]
          nlinarith [inv_pos.mpr hh_pos]
        exact ⟨h1, hdy, by linarith [(abs_lt.mp h2).2]⟩
      set s₀ := (max t₁ (t_star - η) + t_star) / 2
      have hmax_lt : max t₁ (t_star - η) < t_star := max_lt ht_star_gt1 (by linarith)
      have hs₀_ge1 : t₁ ≤ s₀ := by
        have : t₁ ≤ max t₁ (t_star - η) := le_max_left _ _
        dsimp only [s₀]; linarith
      have hs₀_gt : t_star - η < s₀ := by
        have : t_star - η ≤ max t₁ (t_star - η) := le_max_right _ _
        dsimp only [s₀]; linarith
      have hs₀_lt : s₀ < t_star := by
        dsimp only [s₀]; linarith
      have hb0 := hbefore_sign s₀ hs₀_gt hs₀_lt
      have ⟨hs₀_out, hs₀_val⟩ := hw_b (γ₁ s₀).1 (γ₁ s₀).2 hb0.1 hb0.2.1 hb0.2.2
      have hwb_le_c : (w_b : ℝ) ≤ c := by
        rw [← hs₀_val]
        exact hle_before s₀ hs₀_ge1 hs₀_lt hs₀_out
      set t_new := min t₂ (t_star + η / 2)
      have ht_new_gt : t_star < t_new := lt_min ht_star_lt2 (by linarith)
      have ht_new_ok : t_new ∈ Sok := by
        refine ⟨⟨ht_star_ge.trans ht_new_gt.le, min_le_left _ _⟩, ?_⟩
        intro s hs hs_out
        rcases lt_trichotomy s t_star with hlt | rfl | hgt
        · exact hle_before s hs.1 hlt hs_out
        · exact absurd hstar_out hs_out
        · have hs_lt : s < t_star + η := by
            have : t_new ≤ t_star + η / 2 := min_le_right _ _
            linarith [hs.2]
          have ha_s := hafter_sign s hgt hs_lt
          have ⟨_, hs_val⟩ := hw_a (γ₁ s).1 (γ₁ s).2 ha_s.1 ha_s.2.1 ha_s.2.2
          rw [hs_val]
          push_cast
          linarith
      linarith [le_csSup hSok_bdd ht_new_ok]
  set r_m : ℝ := min δ_m (ε / 4)
  have hr_m_pos : 0 < r_m := lt_min hδ_m_pos (by positivity)
  let V_low : Set (ℝ × ℝ) := Ioo (a / 2 - r_m) (a / 2 + r_m) ×ˢ Ioo 0 r_m
  let V_high : Set (ℝ × ℝ) := Ioo (a / 2 - r_m) (a / 2 + r_m) ×ˢ Ioo (-r_m) 0
  have hVlow_open : IsOpen V_low := isOpen_Ioo.prod isOpen_Ioo
  have hVhigh_open : IsOpen V_high := isOpen_Ioo.prod isOpen_Ioo
  have hVlow_ne : V_low.Nonempty := ⟨(a / 2, r_m / 2), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hVhigh_ne : V_high.Nonempty := ⟨(a / 2, -(r_m / 2)), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hVlow_sub_U : V_low ⊆ U₁ := by
    intro p hp
    apply hQ₁U
    have hr_le : r_m ≤ ε / 4 := min_le_right _ _
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
           ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hVhigh_sub_U : V_high ⊆ U₁ := by
    intro p hp
    apply hQ₁U
    have hr_le : r_m ≤ ε / 4 := min_le_right _ _
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
           ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hVlow_wind : ∀ p ∈ V_low, toC p ∉ loopSet γ₁ T a ∧ wind γ₁ γ₁' T a (toC p) = ((w₀ - 1 : ℤ) : ℝ) := by
    intro p hp
    have hr_le : r_m ≤ δ_m := min_le_left _ _
    exact hw_above_m p.1 p.2 (abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
      hp.2.1 (lt_of_lt_of_le hp.2.2 hr_le)
  have hVhigh_wind : ∀ p ∈ V_high, toC p ∉ loopSet γ₁ T a ∧ wind γ₁ γ₁' T a (toC p) = (w₀ : ℝ) := by
    intro p hp
    have hr_le : r_m ≤ δ_m := min_le_left _ _
    exact hw_below_m p.1 p.2 (abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
      (by linarith [hp.2.1]) hp.2.2
  have hW1_open : IsOpen (V_low \ (γ₁ '' Icc 0 T)) :=
    hVlow_open.sdiff (isCompact_Icc.image hγ₁_cont).isClosed
  have hW1_ne : (V_low \ (γ₁ '' Icc 0 T)).Nonempty :=
    open_diff_compact_arc_nonempty hT_pos.le hγ₁_deriv hγ₁'_cont hVlow_open hVlow_ne
  rcases hW1_ne with ⟨p₁, hp₁⟩
  have hp₁_cl : p₁ ∈ closure (γ₁ '' Ici 0) := hU₁dense (hVlow_sub_U hp₁.1)
  rw [mem_closure_iff] at hp₁_cl
  obtain ⟨q₁, hq₁W, ⟨t₁, ht₁_nn, hq₁_eq⟩⟩ := hp₁_cl _ hW1_open hp₁
  have ht₁_gt : T < t₁ := by
    by_contra hle
    exact hq₁W.2 ⟨t₁, ⟨ht₁_nn, not_lt.mp hle⟩, hq₁_eq⟩
  have hγt₁_low : γ₁ t₁ ∈ V_low := by rw [hq₁_eq]; exact hq₁W.1
  have hW2_open : IsOpen (V_high \ (γ₁ '' Icc 0 t₁)) :=
    hVhigh_open.sdiff (isCompact_Icc.image hγ₁_cont).isClosed
  have hW2_ne : (V_high \ (γ₁ '' Icc 0 t₁)).Nonempty :=
    open_diff_compact_arc_nonempty ht₁_nn hγ₁_deriv hγ₁'_cont hVhigh_open hVhigh_ne
  rcases hW2_ne with ⟨p₂, hp₂⟩
  have hp₂_cl : p₂ ∈ closure (γ₁ '' Ici 0) := hU₁dense (hVhigh_sub_U hp₂.1)
  rw [mem_closure_iff] at hp₂_cl
  obtain ⟨q₂, hq₂W, ⟨t₂, ht₂_nn, hq₂_eq⟩⟩ := hp₂_cl _ hW2_open hp₂
  have ht₂_gt : t₁ < t₂ := by
    by_contra hle
    exact hq₂W.2 ⟨t₂, ⟨ht₂_nn, not_lt.mp hle⟩, hq₂_eq⟩
  have hγt₂_high : γ₁ t₂ ∈ V_high := by rw [hq₂_eq]; exact hq₂W.1
  have ⟨h1_out, h1_val⟩ := hVlow_wind (γ₁ t₁) hγt₁_low
  have ⟨h2_out, h2_val⟩ := hVhigh_wind (γ₁ t₂) hγt₂_high
  have hle := hanti t₁ t₂ ht₁_gt ht₂_gt.le h1_out h2_out
  rw [h1_val, h2_val] at hle
  push_cast at hle
  linarith

/-! ### Section 5: Normalized flow contradiction -/

private lemma normalized_contradiction
    {V : ℝ × ℝ → ℝ × ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {L : ℝ}
    (hVcont : Continuous V)
    (h0 : ∀ x, Φ 0 x = x)
    (hderiv : ∀ x t, HasDerivAt (fun τ => Φ τ x) (V (Φ t x)) t)
    (hinj : Function.Injective (fun t : ℝ => Φ t (0, 0)))
    (hUopen : IsOpen U) (h0U : (0, 0) ∈ U)
    (hUdense : U ⊆ closure ((fun t : ℝ => Φ t (0, 0)) '' Ici 0))
    (hL_pos : 0 < L) (hV0 : V (0, 0) = (0, L)) :
    False := by
  let γ : ℝ → ℝ × ℝ := fun t => Φ t (0, 0)
  let γ' : ℝ → ℝ × ℝ := fun t => V (γ t)
  have hγ_deriv : ∀ t, HasDerivAt γ (γ' t) t := hderiv (0, 0)
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t => (hγ_deriv t).continuousAt
  have hγ'_cont : Continuous γ' := hVcont.comp hγ_cont
  obtain ⟨rU, hrU_pos, hrU⟩ := Metric.isOpen_iff.mp hUopen (0, 0) h0U
  have hV2_open : IsOpen {p : ℝ × ℝ | L / 2 < (V p).2} :=
    isOpen_lt continuous_const (continuous_snd.comp hVcont)
  have h0_V2 : (0, 0) ∈ {p : ℝ × ℝ | L / 2 < (V p).2} := by
    simp only [mem_setOf_eq, hV0]; linarith
  obtain ⟨rV, hrV_pos, hrV⟩ := Metric.isOpen_iff.mp hV2_open (0, 0) h0_V2
  set ε : ℝ := min (rU / 2) (rV / 2)
  have hε_pos : 0 < ε := by positivity
  let Q : Set (ℝ × ℝ) := Icc (-ε) ε ×ˢ Icc (-ε) ε
  have hQ_sub_U : Q ⊆ U := by
    intro p hp
    apply hrU
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero]
    have h1 : |p.1| ≤ ε := abs_le.mpr hp.1
    have h2 : |p.2| ≤ ε := abs_le.mpr hp.2
    have hεU : ε < rU := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact max_lt (lt_of_le_of_lt h1 hεU) (lt_of_le_of_lt h2 hεU)
  have hQ_V2 : ∀ p ∈ Q, L / 2 < (V p).2 := by
    intro p hp
    apply hrV
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero]
    have h1 : |p.1| ≤ ε := abs_le.mpr hp.1
    have h2 : |p.2| ≤ ε := abs_le.mpr hp.2
    have hεV : ε < rV := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact max_lt (lt_of_le_of_lt h1 hεV) (lt_of_le_of_lt h2 hεV)
  have hQ_comp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hQ_comp.exists_bound_of_continuousOn hVcont.continuousOn
  set M : ℝ := max M₀ (L + 1)
  have hM_pos : 0 < M := by positivity
  have hQ_norm : ∀ p ∈ Q, ‖V p‖ ≤ M := fun p hp => (hM₀ p hp).trans (le_max_left _ _)
  have hγ0 : γ 0 = (0, 0) := h0 (0, 0)
  have hopen_Qint : IsOpen (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) := isOpen_Ioo.prod isOpen_Ioo
  have h0_Qint : γ 0 ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε := by
    rw [hγ0]; exact ⟨⟨by linarith, hε_pos⟩, ⟨by linarith, hε_pos⟩⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.isOpen_iff.mp (hopen_Qint.preimage hγ_cont) 0 h0_Qint
  have hγ_in_Q : ∀ t ∈ Icc 0 (δ / 2), γ t ∈ Q := by
    intro t ht
    have hmem : t ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
    have h := hδ_sub hmem
    exact ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.le, h.2.2.le⟩⟩
  have hγ_pos_on : ∀ t ∈ Ioc 0 (δ / 2), 0 < (γ t).2 := by
    intro t ht
    have hcont2 : ContinuousOn (fun τ => (γ τ).2) (Icc 0 t) :=
      (continuous_snd.comp hγ_cont).continuousOn
    have hd2 : ∀ u ∈ Ioo 0 t, HasDerivAt (fun τ => (γ τ).2) (V (γ u)).2 u :=
      fun u _ => hasDerivAt_snd (hγ_deriv u)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ => (γ τ).2)
      (fun u => (V (γ u)).2) ht.1 hcont2 hd2
    have hcQ : γ c ∈ Q := hγ_in_Q c ⟨hc.1.le, hc.2.le.trans ht.2⟩
    have hv2 : L / 2 < (V (γ c)).2 := hQ_V2 (γ c) hcQ
    have h02 : (γ 0).2 = 0 := by rw [hγ0]
    rw [h02, sub_zero, sub_zero] at hslope
    have : 0 < (γ t).2 / t := by linarith
    exact (div_pos_iff_of_pos_right ht.1).mp this
  let S : Set (ℝ × ℝ) := Icc (-(ε / 2)) (ε / 2) ×ˢ {(0 : ℝ)}
  have hreturn : ∃ t ≥ δ / 2, γ t ∈ S := by
    set η : ℝ := min (ε / 8) ((ε / 8) * (L / (4 * M)))
    have hη_pos : 0 < η := by positivity
    set τ₀ : ℝ := 4 * η / L
    have hτ₀_pos : 0 < τ₀ := by positivity
    let B : Set (ℝ × ℝ) := Ioo (-(ε / 4)) (ε / 4) ×ˢ Ioo (-η) 0
    have hB_open : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
    have hB_ne : B.Nonempty := ⟨(0, -(η / 2)), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hB_sub_U : B ⊆ U := by
      intro p hp
      apply hQ_sub_U
      have hη_le : η ≤ ε / 8 := min_le_left _ _
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
             ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hW_open : IsOpen (B \ (γ '' Icc 0 (δ / 2))) :=
      hB_open.sdiff (isCompact_Icc.image hγ_cont).isClosed
    have hW_ne : (B \ (γ '' Icc 0 (δ / 2))).Nonempty :=
      open_diff_compact_arc_nonempty (by positivity) hγ_deriv hγ'_cont hB_open hB_ne
    rcases hW_ne with ⟨p₀, hp₀⟩
    have hp₀_cl : p₀ ∈ closure (γ '' Ici 0) := hUdense (hB_sub_U hp₀.1)
    rw [mem_closure_iff] at hp₀_cl
    obtain ⟨q, hqW, ⟨t_a, ht_a_nn, hq_eq⟩⟩ := hp₀_cl _ hW_open hp₀
    have ht_a_gt : δ / 2 < t_a := by
      by_contra hle
      exact hqW.2 ⟨t_a, ⟨ht_a_nn, not_lt.mp hle⟩, hq_eq⟩
    have hga_B : γ t_a ∈ B := by rw [hq_eq]; exact hqW.1
    have hstay_Q : ∀ s ∈ Icc 0 τ₀, γ (t_a + s) ∈ Icc (-(ε / 2)) (ε / 2) ×ˢ Icc (-(ε / 2)) (ε / 2) := by
      by_contra hfail
      push_neg at hfail
      rcases hfail with ⟨s_bad, hs_bad, hbad⟩
      let E : Set ℝ := {s ∈ Icc 0 τ₀ | γ (t_a + s) ∉ Ioo (-(ε / 2)) (ε / 2) ×ˢ Ioo (-(ε / 2)) (ε / 2)}
      have hE_ne : E.Nonempty := ⟨s_bad, hs_bad, fun h => hbad ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.le, h.2.2.le⟩⟩⟩
      have hE_closed : IsClosed E :=
        isClosed_Icc.inter ((isOpen_Ioo.prod isOpen_Ioo).preimage
          (hγ_cont.comp (continuous_const.add continuous_id))).isClosed_compl
      have hE_bdd : BddBelow E := ⟨0, fun s hs => hs.1.1⟩
      set s₁ := sInf E
      have hs₁_mem : s₁ ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
      have hs₁_pos : 0 < s₁ := by
        by_contra hle
        have hs₁0 : s₁ = 0 := le_antisymm (not_lt.mp hle) hs₁_mem.1.1
        have hnot_in : γ (t_a + s₁) ∉ Ioo (-(ε / 2)) (ε / 2) ×ˢ Ioo (-(ε / 2)) (ε / 2) := hs₁_mem.2
        rw [hs₁0, add_zero] at hnot_in
        have hη_le : η ≤ ε / 8 := min_le_left _ _
        exact hnot_in ⟨⟨by linarith [hga_B.1.1], by linarith [hga_B.1.2]⟩,
                       ⟨by linarith [hga_B.2.1], by linarith [hga_B.2.2]⟩⟩
      have hsub_Q : ∀ u ∈ Icc 0 s₁, γ (t_a + u) ∈ Q := by
        intro u hu
        rcases eq_or_lt_of_le hu.2 with rfl | hlt
        · have hmem_cl : γ (t_a + s₁) ∈ closure (Ioo (-(ε / 2)) (ε / 2) ×ˢ Ioo (-(ε / 2)) (ε / 2)) := by
            have hseq : ∀ n : ℕ, γ (t_a + s₁ * ((n : ℝ) / ((n : ℝ) + 1))) ∈
                Ioo (-(ε / 2)) (ε / 2) ×ˢ Ioo (-(ε / 2)) (ε / 2) := by
              intro n
              have hu_lt : s₁ * ((n : ℝ) / ((n : ℝ) + 1)) < s₁ := by
                have hfrac : (n : ℝ) / ((n : ℝ) + 1) < 1 := by
                  rw [div_lt_one (by positivity)]; linarith
                nlinarith
              have hu_nn : 0 ≤ s₁ * ((n : ℝ) / ((n : ℝ) + 1)) := by positivity
              by_contra hout
              have : s₁ ≤ s₁ * ((n : ℝ) / ((n : ℝ) + 1)) :=
                csInf_le hE_bdd ⟨⟨hu_nn, hu_lt.le.trans hs₁_mem.1.2⟩, hout⟩
              linarith
            have htend : Tendsto (fun n : ℕ => γ (t_a + s₁ * ((n : ℝ) / ((n : ℝ) + 1))))
                atTop (𝓝 (γ (t_a + s₁))) := by
              have ht1 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
                have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
                  tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat)
                rw [sub_zero] at h1
                refine h1.congr fun n => ?_
                have : (n : ℝ) + 1 ≠ 0 := by positivity
                field_simp [this]; ring
              have ht2 := (tendsto_const_nhds (x := t_a)).add (ht1.const_mul s₁)
              simp only [mul_one] at ht2
              exact (hγ_cont.tendsto _).comp ht2
            exact mem_closure_of_tendsto htend (Eventually.of_forall hseq)
          have hcl_sub : closure (Ioo (-(ε / 2)) (ε / 2) ×ˢ Ioo (-(ε / 2)) (ε / 2)) ⊆ Q := by
            refine closure_minimal ?_ (isClosed_Icc.prod isClosed_Icc)
            intro p hp
            exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
                   ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
          exact hcl_sub hmem_cl
        · have hu_in : γ (t_a + u) ∈ Ioo (-(ε / 2)) (ε / 2) ×ˢ Ioo (-(ε / 2)) (ε / 2) := by
            by_contra hout
            have : s₁ ≤ u := csInf_le hE_bdd ⟨⟨hu.1, hlt.le.trans hs₁_mem.1.2⟩, hout⟩
            linarith
          exact ⟨⟨by linarith [hu_in.1.1], by linarith [hu_in.1.2]⟩,
                 ⟨by linarith [hu_in.2.1], by linarith [hu_in.2.2]⟩⟩
      have hdisp : ∀ (π : ℝ × ℝ →L[ℝ] ℝ) (_ : ∀ v, |π v| ≤ ‖v‖),
          |π (γ (t_a + s₁)) - π (γ t_a)| ≤ M * s₁ := by
        intro π hπ
        have hcont_on : ContinuousOn (fun τ => π (γ τ)) (Icc t_a (t_a + s₁)) :=
          (π.continuous.comp hγ_cont).continuousOn
        have hd_on : ∀ u ∈ Ioo t_a (t_a + s₁), HasDerivAt (fun τ => π (γ τ)) (π (V (γ u))) u :=
          fun u _ => π.hasFDerivAt.comp_hasDerivAt u (hγ_deriv u)
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ => π (γ τ))
          (fun u => π (V (γ u))) (by linarith) hcont_on hd_on
        have hdiff : π (γ (t_a + s₁)) - π (γ t_a) = π (V (γ c)) * s₁ := by
          have : t_a + s₁ - t_a = s₁ := by ring
          rw [this] at hslope
          exact ((eq_div_iff hs₁_pos.ne').mp hslope).symm
        have hcQ : γ c ∈ Q := by
          have := hsub_Q (c - t_a) ⟨by linarith [hc.1], by linarith [hc.2]⟩
          simpa [add_sub_cancel] using this
        rw [hdiff, abs_mul, abs_of_pos hs₁_pos]
        exact mul_le_mul_of_nonneg_right ((hπ _).trans (hQ_norm _ hcQ)) hs₁_pos.le
      have hdx : |(γ (t_a + s₁)).1 - (γ t_a).1| ≤ M * s₁ :=
        hdisp (ContinuousLinearMap.fst ℝ ℝ ℝ) (fun v => by
          simpa [Prod.norm_def] using le_max_left ‖v.1‖ ‖v.2‖)
      have hdy : |(γ (t_a + s₁)).2 - (γ t_a).2| ≤ M * s₁ :=
        hdisp (ContinuousLinearMap.snd ℝ ℝ ℝ) (fun v => by
          simpa [Prod.norm_def] using le_max_right ‖v.1‖ ‖v.2‖)
      have hMs1 : M * s₁ ≤ ε / 8 := by
        have hη2 : η ≤ (ε / 8) * (L / (4 * M)) := min_le_right _ _
        have hMτ : M * τ₀ ≤ ε / 8 := by
          simp only [τ₀]
          have : M * (4 * η / L) = η * (4 * M / L) := by ring
          rw [this]
          have : η * (4 * M / L) ≤ (ε / 8) * (L / (4 * M)) * (4 * M / L) :=
            mul_le_mul_of_nonneg_right hη2 (by positivity)
          have hcancel : (ε / 8) * (L / (4 * M)) * (4 * M / L) = ε / 8 := by
            field_simp [hL_pos.ne', hM_pos.ne']
          linarith
        exact le_trans (mul_le_mul_of_nonneg_left hs₁_mem.1.2 hM_pos.le) hMτ
      have hη_le : η ≤ ε / 8 := min_le_left _ _
      have hdx_b := abs_le.mp hdx
      have hdy_b := abs_le.mp hdy
      exact hs₁_mem.2 ⟨⟨by linarith [hga_B.1.1], by linarith [hga_B.1.2]⟩,
                       ⟨by linarith [hga_B.2.1], by linarith [hga_B.2.2]⟩⟩
    have hy_pos_end : 0 < (γ (t_a + τ₀)).2 := by
      have hcont2 : ContinuousOn (fun τ => (γ τ).2) (Icc t_a (t_a + τ₀)) :=
        (continuous_snd.comp hγ_cont).continuousOn
      have hd2 : ∀ u ∈ Ioo t_a (t_a + τ₀), HasDerivAt (fun τ => (γ τ).2) (V (γ u)).2 u :=
        fun u _ => hasDerivAt_snd (hγ_deriv u)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ => (γ τ).2)
        (fun u => (V (γ u)).2) (by linarith) hcont2 hd2
      have hc_box := hstay_Q (c - t_a) ⟨by linarith [hc.1], by linarith [hc.2]⟩
      have hcQ : γ c ∈ Q := by
        rw [show t_a + (c - t_a) = c by ring] at hc_box
        exact ⟨⟨by linarith [hc_box.1.1], by linarith [hc_box.1.2]⟩,
               ⟨by linarith [hc_box.2.1], by linarith [hc_box.2.2]⟩⟩
      have hv2 : L / 2 < (V (γ c)).2 := hQ_V2 (γ c) hcQ
      have hdiff : (γ (t_a + τ₀)).2 - (γ t_a).2 = (V (γ c)).2 * τ₀ := by
        have : t_a + τ₀ - t_a = τ₀ := by ring
        rw [this] at hslope
        exact ((eq_div_iff hτ₀_pos.ne').mp hslope).symm
      have hLτ : (L / 2) * τ₀ = 2 * η := by
        simp only [τ₀]; field_simp [hL_pos.ne']; ring
      have : 2 * η < (γ (t_a + τ₀)).2 - (γ t_a).2 := by nlinarith
      linarith [hga_B.2.1]
    have hcont_y : ContinuousOn (fun s => (γ (t_a + s)).2) (Icc 0 τ₀) :=
      (continuous_snd.comp (hγ_cont.comp (continuous_const.add continuous_id))).continuousOn
    have h0_in : (0 : ℝ) ∈ Icc (γ (t_a + 0)).2 (γ (t_a + τ₀)).2 := by
      rw [add_zero]; exact ⟨hga_B.2.2.le, hy_pos_end.le⟩
    obtain ⟨s_hit, hs_hit, hy_hit⟩ := intermediate_value_Icc hτ₀_pos.le hcont_y h0_in
    refine ⟨t_a + s_hit, by linarith [hs_hit.1], ?_⟩
    exact ⟨(hstay_Q s_hit hs_hit).1, hy_hit⟩
  let E_ret : Set ℝ := {t : ℝ | δ / 2 ≤ t ∧ γ t ∈ S}
  have hE_ret_ne : E_ret.Nonempty := hreturn
  have hE_ret_closed : IsClosed E_ret :=
    isClosed_Ici.inter ((isClosed_Icc.prod isClosed_singleton).preimage hγ_cont)
  have hE_ret_bdd : BddBelow E_ret := ⟨δ / 2, fun t ht => ht.1⟩
  set T : ℝ := sInf E_ret
  have hT_mem : T ∈ E_ret := hE_ret_closed.csInf_mem hE_ret_ne hE_ret_bdd
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT_mem.1
  have hT_S : γ T ∈ S := hT_mem.2
  have hno_early : ∀ t ∈ Ioo 0 T, γ t ∉ S := by
    intro t ht hS
    by_cases hle : t ≤ δ / 2
    · have hypos := hγ_pos_on t ⟨ht.1, hle⟩
      have hy0 : (γ t).2 = 0 := hS.2
      linarith
    · have hge : δ / 2 ≤ t := le_of_not_ge hle
      have : T ≤ t := csInf_le hE_ret_bdd ⟨hge, hS⟩
      linarith [ht.2]
  set a₀ : ℝ := (γ T).1
  have hγT_eq : γ T = (a₀, 0) := Prod.ext rfl hT_S.2
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0a
    have : γ T = γ 0 := by rw [hγT_eq, h0a, hγ0]
    exact hT_pos.ne' (hinj this)
  have ha₀_bound : |a₀| ≤ ε / 2 := abs_le.mpr hT_S.1
  rcases lt_or_gt_of_ne ha₀_ne with hneg | hpos
  · let refl : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1, p.2)
    have hrefl_inv : ∀ p, refl (refl p) = p := fun p => by simp [refl]
    have hrefl_cont : Continuous refl := by unfold refl; fun_prop
    have hrefl_0 : refl (0, 0) = (0, 0) := by simp [refl]
    have hrefl_deriv : ∀ {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ},
        HasDerivAt f v t → HasDerivAt (fun τ => refl (f τ)) (refl v) t := by
      intro f v t hf
      exact (hasDerivAt_fst hf).neg.prodMk (hasDerivAt_snd hf)
    refine normalized_pos_contradiction
      (V₁ := fun p => refl (V (refl p)))
      (Φ₁ := fun t p => refl (Φ t (refl p)))
      (U₁ := refl '' U)
      (a := -a₀)
      hε_pos hL_pos hT_pos
      (hrefl_cont.comp (hVcont.comp hrefl_cont))
      (fun x => by rw [h0, hrefl_inv])
      (fun x t => by
        have := hrefl_deriv (hderiv (refl x) t)
        simpa only [hrefl_inv] using this)
      (fun s t hst => hinj (by
        have := congrArg refl hst
        simpa [hrefl_inv, hrefl_0] using this))
      ?_ ?_ ?_ (neg_pos.mpr hneg) (by linarith [(abs_le.mp ha₀_bound).1])
      (by simp [refl, γ, hγT_eq]) ?_
    · intro p hp
      refine ⟨refl p, hQ_sub_U ?_, hrefl_inv p⟩
      exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
    · intro p hp
      have hrp : refl p ∈ Q := ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
      exact hQ_V2 (refl p) hrp
    · intro p hp
      rcases hp with ⟨q, hq, rfl⟩
      have hqcl : q ∈ closure (γ '' Ici 0) := hUdense hq
      have himg : refl '' (γ '' Ici 0) = (fun t => refl (Φ t (refl (0, 0)))) '' Ici 0 := by
        ext r
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          exact ⟨t, ht, by simp [γ, hrefl_0]⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨γ t, ⟨t, ht, rfl⟩, by simp [γ, hrefl_0]⟩
      rw [← himg]
      exact image_closure_subset_closure_image hrefl_cont ⟨q, hqcl, rfl⟩
    · intro t ht hmem
      apply hno_early t ht
      rw [hrefl_0] at hmem
      exact ⟨⟨by linarith [hmem.1.2], by linarith [hmem.1.1]⟩, hmem.2⟩
  · exact normalized_pos_contradiction hε_pos hL_pos hT_pos
      hVcont h0 hderiv hinj hQ_sub_U hQ_V2 hUdense
      hpos (abs_le.mp ha₀_bound).2 hγT_eq hno_early

/-! ### Section 6: Reduction from general dense flow to normalized flow -/

private lemma forward_dense_contradiction
    {V : ℝ × ℝ → ℝ × ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hVcont : Continuous V)
    (h0 : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hderiv : ∀ x t, HasDerivAt (fun τ => Φ τ x) (V (Φ t x)) t)
    (hdense : ∀ x, Dense (range (fun t : ℝ => Φ t x)))
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hUdense : U ⊆ closure ((fun t : ℝ => Φ t (0, 0)) '' Ici 0)) :
    False := by
  have hinj0 : Function.Injective (fun t : ℝ => Φ t (0, 0)) :=
    orbit_injective hVcont h0 hadd hderiv hdense (0, 0)
  have hγ0_cont : Continuous (fun t : ℝ => Φ t (0, 0)) :=
    continuous_iff_continuousAt.mpr fun t => (hderiv (0, 0) t).continuousAt
  have hV_nontriv : ∃ x_v ∈ U, V x_v ≠ 0 := by
    by_contra hall
    push_neg at hall
    rcases hUne with ⟨u₀, hu₀⟩
    have hu₀_cl : u₀ ∈ closure ((fun t : ℝ => Φ t (0, 0)) '' Ici 0) := hUdense hu₀
    rw [mem_closure_iff] at hu₀_cl
    obtain ⟨q, hqU, ⟨t₀, _, hq_eq⟩⟩ := hu₀_cl U hUopen hu₀
    dsimp only at hq_eq
    have ht₀U : Φ t₀ (0, 0) ∈ U := by rwa [hq_eq]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (hUopen.preimage hγ0_cont) t₀ ht₀U
    have hVzero : ∀ t ∈ Icc t₀ (t₀ + δ / 2), HasDerivAt (fun τ => Φ τ (0, 0)) 0 t := by
      intro t ht
      have ht_ball : t ∈ Metric.ball t₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
      have h0v : V (Φ t (0, 0)) = 0 := hall _ (hδ ht_ball)
      simpa [h0v] using hderiv (0, 0) t
    have hconst_c : toC (Φ (t₀ + δ / 2) (0, 0)) = toC (Φ t₀ (0, 0)) :=
      complex_eq_of_hasDerivAt_zero (c := t₀) (d := t₀ + δ / 2) (by linarith) fun t ht => by
        have := hasDerivAt_toC (hVzero t ht)
        simpa [toC] using this
    have hconst := toC_injective hconst_c
    have := hinj0 hconst
    linarith
  rcases hV_nontriv with ⟨x_v, hx_vU, hx_vne⟩
  have hU'_open : IsOpen {p ∈ U | V p ≠ 0} := hUopen.inter (isOpen_ne.preimage hVcont)
  have hx_v_cl : x_v ∈ closure ((fun t : ℝ => Φ t (0, 0)) '' Ici 0) := hUdense hx_vU
  rw [mem_closure_iff] at hx_v_cl
  obtain ⟨x_star, ⟨hx_starU, hx_star_Vne⟩, ⟨t_star, ht_star_nn, hx_star_eq⟩⟩ :=
    hx_v_cl _ hU'_open ⟨hx_vU, hx_vne⟩
  dsimp only at hx_star_eq
  have hUdense_star : U ⊆ closure ((fun t : ℝ => Φ t x_star) '' Ici 0) := by
    intro p hpU
    rw [mem_closure_iff]
    intro W hWopen hpW
    have hUW_open : IsOpen (U ∩ W) := hUopen.inter hWopen
    have hW'_open : IsOpen ((U ∩ W) \ ((fun t : ℝ => Φ t (0, 0)) '' Icc 0 t_star)) :=
      hUW_open.sdiff (isCompact_Icc.image hγ0_cont).isClosed
    have hW'_ne : ((U ∩ W) \ ((fun t : ℝ => Φ t (0, 0)) '' Icc 0 t_star)).Nonempty :=
      open_diff_compact_arc_nonempty ht_star_nn (hderiv (0, 0)) (hVcont.comp hγ0_cont)
        hUW_open ⟨p, hpU, hpW⟩
    rcases hW'_ne with ⟨p', hp'⟩
    have hp'_cl : p' ∈ closure ((fun t : ℝ => Φ t (0, 0)) '' Ici 0) := hUdense hp'.1.1
    rw [mem_closure_iff] at hp'_cl
    obtain ⟨q, hqW', ⟨t, ht_nn, hq_eq⟩⟩ := hp'_cl _ hW'_open hp'
    dsimp only at hq_eq
    have ht_gt : t_star < t := by
      by_contra hle
      exact hqW'.2 ⟨t, ⟨ht_nn, not_lt.mp hle⟩, hq_eq⟩
    refine ⟨q, hqW'.1.2, t - t_star, sub_nonneg.mpr ht_gt.le, ?_⟩
    dsimp only
    rw [← hx_star_eq, ← hadd, sub_add_cancel, hq_eq]
  set v : ℝ × ℝ := V x_star
  set L : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  have hv_sq_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    by_contra hle
    have h0sq : v.1 ^ 2 + v.2 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have h1 : v.1 = 0 := by nlinarith
    have h2 : v.2 = 0 := by nlinarith
    exact hx_star_Vne (Prod.ext h1 h2)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hv_sq_pos
  have hL_sq : L ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt hv_sq_pos.le
  let rot : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((v.2 * p.1 - v.1 * p.2) / L, (v.1 * p.1 + v.2 * p.2) / L)
  let rotInv : ℝ × ℝ → ℝ × ℝ := fun q =>
    ((v.2 * q.1 + v.1 * q.2) / L, (-v.1 * q.1 + v.2 * q.2) / L)
  have hrot_inv : ∀ q, rot (rotInv q) = q := by
    intro q
    apply Prod.ext <;> simp only [rot, rotInv] <;> field_simp [hL_pos.ne']
    · linear_combination -q.1 * hL_sq
    · linear_combination -q.2 * hL_sq
  have hinv_rot : ∀ p, rotInv (rot p) = p := by
    intro p
    apply Prod.ext <;> simp only [rot, rotInv] <;> field_simp [hL_pos.ne']
    · linear_combination -p.1 * hL_sq
    · linear_combination -p.2 * hL_sq
  have hrot_v : rot v = (0, L) := by
    apply Prod.ext <;> simp only [rot] <;> field_simp [hL_pos.ne']
    · ring
    · linear_combination -hL_sq
  let A : ℝ × ℝ → ℝ × ℝ := fun p => rot (p - x_star)
  let Ainv : ℝ × ℝ → ℝ × ℝ := fun q => rotInv q + x_star
  have hA_inv : ∀ q, A (Ainv q) = q := fun q => by simp [A, Ainv, hrot_inv]
  have hinv_A : ∀ p, Ainv (A p) = p := fun p => by simp [A, Ainv, hinv_rot]
  have hA_cont : Continuous A := by unfold A rot; fun_prop
  have hAinv_cont : Continuous Ainv := by unfold Ainv rotInv; fun_prop
  have hrot_cont : Continuous rot := by unfold rot; fun_prop
  have hA_deriv : ∀ {f : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {t : ℝ},
      HasDerivAt f w t → HasDerivAt (fun τ => A (f τ)) (rot w) t := by
    intro f w t hf
    have h1 := (hasDerivAt_fst hf).sub_const x_star.1
    have h2 := (hasDerivAt_snd hf).sub_const x_star.2
    have hc1 := ((h1.const_mul v.2).sub (h2.const_mul v.1)).div_const L
    have hc2 := ((h1.const_mul v.1).add (h2.const_mul v.2)).div_const L
    simpa [A, rot] using hc1.prodMk hc2
  have hAinv0 : Ainv (0, 0) = x_star := by
    simp [Ainv, rotInv]
  have hinj_star : Function.Injective (fun t : ℝ => Φ t x_star) :=
    orbit_injective hVcont h0 hadd hderiv hdense x_star
  refine normalized_contradiction
    (V := fun q => rot (V (Ainv q)))
    (Φ := fun t q => A (Φ t (Ainv q)))
    (U := A '' U)
    (L := L)
    (hrot_cont.comp (hVcont.comp hAinv_cont))
    (fun q => by simp [h0, hA_inv])
    (fun q t => by
      have := hA_deriv (hderiv (Ainv q) t)
      simpa [hinv_A] using this)
    (fun s t hst => hinj_star (by
      have := congrArg Ainv hst
      simpa [hinv_A, hAinv0] using this))
    ?_
    ⟨x_star, hx_starU, by simp [A, rot]⟩
    ?_
    hL_pos
    (by simpa [hAinv0] using hrot_v)
  · have heq : A '' U = Ainv ⁻¹' U := by
      ext q; constructor
      · rintro ⟨p, hp, rfl⟩; simpa [hinv_A] using hp
      · intro hq; exact ⟨Ainv q, hq, hA_inv q⟩
    rw [heq]; exact hUopen.preimage hAinv_cont
  · intro q hq
    rcases hq with ⟨p, hpU, rfl⟩
    have hp_cl := hUdense_star hpU
    have himg : A '' ((fun t : ℝ => Φ t x_star) '' Ici 0) =
        (fun t : ℝ => A (Φ t (Ainv (0, 0)))) '' Ici 0 := by
      ext r; simp [hAinv0]
    rw [← himg]
    exact image_closure_subset_closure_image hA_cont ⟨p, hp_cl, rfl⟩

end Mse705193Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_705193.main) := by
  rintro ⟨V, Φ, hVsmooth, h0, hadd, hderiv, hdense⟩
  have hVcont : Continuous V := hVsmooth.continuous
  let Fp : Set (ℝ × ℝ) := closure ((fun t : ℝ => Φ t (0, 0)) '' Set.Ici 0)
  let Fm : Set (ℝ × ℝ) := closure ((fun t : ℝ => Φ t (0, 0)) '' Set.Iic 0)
  have hunion : Fp ∪ Fm = Set.univ := by
    rw [← closure_union, ← Set.image_union]
    have hI : Set.Ici (0 : ℝ) ∪ Set.Iic 0 = Set.univ := by
      ext t; simp
    rw [hI, Set.image_univ]
    exact (hdense (0, 0)).closure_eq
  by_cases hFp : (interior Fp).Nonempty
  · exact Mse705193Disproof.forward_dense_contradiction hVcont h0 hadd hderiv hdense
      isOpen_interior hFp interior_subset
  · have hFp_ne_univ : Fp ≠ Set.univ := by
      intro h
      apply hFp
      rw [h, interior_univ]
      exact ⟨(0, 0), trivial⟩
    have hU_open : IsOpen Fpᶜ := isClosed_closure.isOpen_compl
    have hU_ne : Fpᶜ.Nonempty := Set.nonempty_compl.mpr hFp_ne_univ
    have hU_sub_Fm : Fpᶜ ⊆ Fm := by
      intro x hx
      have hmem : x ∈ Fp ∪ Fm := by rw [hunion]; trivial
      exact hmem.resolve_left hx
    refine Mse705193Disproof.forward_dense_contradiction
      (V := fun x => -V x) (Φ := fun t x => Φ (-t) x) (U := Fpᶜ)
      hVcont.neg
      (fun x => by simpa using h0 x)
      (fun s t x => by rw [neg_add, hadd])
      (fun x t => by
        have hcomp := (hderiv x (-t)).scomp t (hasDerivAt_neg t)
        exact hcomp.congr_deriv (by simp))
      (fun x => by
        have hr : Set.range (fun t : ℝ => Φ (-t) x) = Set.range (fun t : ℝ => Φ t x) := by
          ext y; constructor
          · rintro ⟨t, rfl⟩; exact ⟨-t, rfl⟩
          · rintro ⟨t, rfl⟩; exact ⟨-t, by simp⟩
        rw [hr]; exact hdense x)
      hU_open hU_ne ?_
    have himg : (fun t : ℝ => Φ (-t) (0, 0)) '' Set.Ici 0 =
        (fun t : ℝ => Φ t (0, 0)) '' Set.Iic 0 := by
      ext y; constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨-t, Set.mem_Iic.mpr (neg_nonpos.mpr (Set.mem_Ici.mp ht)), rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨-t, Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp ht)), by simp⟩
    rw [himg]
    exact hU_sub_Fm
