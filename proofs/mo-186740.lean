import OMAStatements.S_mo_186740

/-!
# Proof of Pinelis's Hilbert-Space Hoeffding Inequality (MO #186740)

We prove `OMA.S_mo_186740.main` by establishing the smooth 1-step Pinelis differential inequality
for `t ↦ cosh(λ √(‖u + t v‖² + ε²))` on `[0, 1]`, eliminating the linear inner-product term by
independence and zero mean at each step, letting `ε → 0⁺`, and applying Markov's inequality with
`λ = x / n`.
-/

noncomputable section

namespace MO186740

lemma sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) : Real.sinh t ≤ t * Real.cosh t := by
  let f : ℝ → ℝ := fun s => s * Real.cosh s - Real.sinh s
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (s * Real.sinh s) s := fun s =>
    (((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)).congr_deriv
      (by dsimp; ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ fun s hs => ?_
    · exact (continuous_id.mul Real.continuous_cosh |>.sub Real.continuous_sinh).continuousOn
    · exact fun s _ => (hf_deriv s).differentiableAt.differentiableWithinAt
    · rw [(hf_deriv s).deriv]
      have hs0 : 0 ≤ s := interior_subset hs
      exact mul_nonneg hs0 (Real.sinh_nonneg_iff.mpr hs0)
  have h0 : f 0 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [f, zero_mul, Real.sinh_zero, sub_zero, sub_nonneg] at h0
  exact h0

lemma cosh_le_exp_half_sq (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  suffices h : ∀ s : ℝ, 0 ≤ s → Real.cosh s ≤ Real.exp (s ^ 2 / 2) by
    rcases le_total 0 t with ht | ht
    · exact h t ht
    · simpa [Real.cosh_neg] using h (-t) (neg_nonneg.mpr ht)
  intro s hs
  let g : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 / 2)) * Real.cosh u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u)) u := by
    intro u
    have hpoly : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-u) u :=
      (((hasDerivAt_pow 2 u).div_const 2).neg).congr_deriv (by simp)
    exact (hpoly.exp.mul (Real.hasDerivAt_cosh u)).congr_deriv (by ring)
  have hanti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ fun u hu => ?_
    · exact ((Real.continuous_exp.comp
        (((continuous_id (X := ℝ)).pow 2 |>.div_const 2).neg)).mul Real.continuous_cosh).continuousOn
    · exact fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt
    · rw [(hg_deriv u).deriv]
      have hu0 : 0 ≤ u := interior_subset hu
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (sinh_le_mul_cosh hu0))
  have hg0 : g s ≤ g 0 := hanti (Set.mem_Ici.mpr le_rfl) hs hs
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, Real.cosh_zero, mul_one] at hg0
  calc Real.cosh s
      = Real.exp (s ^ 2 / 2) * (Real.exp (-(s ^ 2 / 2)) * Real.cosh s) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (s ^ 2 / 2) * 1 := by gcongr
    _ = Real.exp (s ^ 2 / 2) := mul_one _

lemma pinelis_step {d : ℕ} {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (u v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ ≤ 1) :
    Real.cosh (lam * √(‖u + v‖ ^ 2 + ε ^ 2)) ≤
      Real.cosh (lam * √(‖u‖ ^ 2 + ε ^ 2)) * Real.cosh lam +
        (Real.sinh lam * Real.sinh (lam * √(‖u‖ ^ 2 + ε ^ 2)) / √(‖u‖ ^ 2 + ε ^ 2)) *
          inner ℝ u v := by
  let q : ℝ → ℝ := fun t => ‖u + t • v‖ ^ 2 + ε ^ 2
  let r : ℝ → ℝ := fun t => √(q t)
  let h : ℝ → ℝ := fun t => Real.cosh (lam * r t)
  let r' : ℝ → ℝ := fun t => inner ℝ (u + t • v) v / r t
  let h' : ℝ → ℝ := fun t => lam * r' t * Real.sinh (lam * r t)
  let h'' : ℝ → ℝ := fun t =>
    lam ^ 2 * r' t ^ 2 * Real.cosh (lam * r t) +
      lam * ((‖v‖ ^ 2 - r' t ^ 2) / r t) * Real.sinh (lam * r t)
  have hq_pos : ∀ t : ℝ, 0 < q t := fun t => by positivity
  have hr_pos : ∀ t : ℝ, 0 < r t := fun t => Real.sqrt_pos.mpr (hq_pos t)
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (2 * inner ℝ (u + t • v) v) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ => u + s • v) v t := by
      have := (hasDerivAt_id t).smul_const v
      simpa using this.const_add u
    exact (hline.norm_sq).add_const (ε ^ 2)
  have hr_deriv : ∀ t : ℝ, HasDerivAt r (r' t) t := fun t =>
    ((hq_deriv t).sqrt (hq_pos t).ne').congr_deriv (by simp only [r', r]; ring)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t =>
    ((hr_deriv t).const_mul lam).cosh.congr_deriv (by simp only [h']; ring)
  have hinner_eq : ∀ t : ℝ, inner ℝ (u + t • v) v = inner ℝ u v + t * ‖v‖ ^ 2 := by
    intro t
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp
  have hr'_deriv : ∀ t : ℝ, HasDerivAt r' ((‖v‖ ^ 2 - r' t ^ 2) / r t) t := by
    intro t
    have hnum : HasDerivAt (fun s => inner ℝ (u + s • v) v) (‖v‖ ^ 2) t := by
      have hpoly : HasDerivAt (fun s : ℝ => inner ℝ u v + s * ‖v‖ ^ 2) (‖v‖ ^ 2) t := by
        simpa using ((hasDerivAt_id t).mul_const (‖v‖ ^ 2)).const_add (inner ℝ u v)
      exact hpoly.congr_of_eventuallyEq (Filter.Eventually.of_forall hinner_eq)
    refine (hnum.div (hr_deriv t) (hr_pos t).ne').congr_deriv ?_
    have hrt : r t ≠ 0 := (hr_pos t).ne'
    simp only [r']
    field_simp
  have hh'_deriv : ∀ t : ℝ, HasDerivAt h' (h'' t) t := fun t =>
    (((hr'_deriv t).const_mul lam).mul ((hr_deriv t).const_mul lam).sinh).congr_deriv
      (by simp only [h'']; ring)
  have hr'_sq_le : ∀ t : ℝ, r' t ^ 2 ≤ ‖v‖ ^ 2 := by
    intro t
    have hcs : |inner ℝ (u + t • v) v| ≤ ‖u + t • v‖ * ‖v‖ := abs_real_inner_le_norm _ _
    have hnorm_le : ‖u + t • v‖ ≤ r t := by
      nth_rw 1 [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by simp [q]; positivity)
    have habs : |r' t| ≤ ‖v‖ := by
      rw [show r' t = inner ℝ (u + t • v) v / r t from rfl, abs_div, abs_of_pos (hr_pos t),
        div_le_iff₀ (hr_pos t)]
      exact (hcs.trans (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg v))).trans_eq (mul_comm _ _)
    rw [← sq_abs (r' t)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hh''_le : ∀ t : ℝ, h'' t ≤ lam ^ 2 * h t := by
    intro t
    have hsinh_le : Real.sinh (lam * r t) ≤ lam * r t * Real.cosh (lam * r t) :=
      sinh_le_mul_cosh (mul_nonneg hlam.le (hr_pos t).le)
    have hterm_nonneg : 0 ≤ (‖v‖ ^ 2 - r' t ^ 2) / r t :=
      div_nonneg (sub_nonneg.mpr (hr'_sq_le t)) (hr_pos t).le
    have hstep1 : lam * ((‖v‖ ^ 2 - r' t ^ 2) / r t) * Real.sinh (lam * r t) ≤
        lam ^ 2 * (‖v‖ ^ 2 - r' t ^ 2) * Real.cosh (lam * r t) := by
      calc lam * ((‖v‖ ^ 2 - r' t ^ 2) / r t) * Real.sinh (lam * r t)
          ≤ lam * ((‖v‖ ^ 2 - r' t ^ 2) / r t) * (lam * r t * Real.cosh (lam * r t)) := by
            gcongr
        _ = lam ^ 2 * (‖v‖ ^ 2 - r' t ^ 2) * Real.cosh (lam * r t) := by
            have hrt : r t ≠ 0 := (hr_pos t).ne'
            field_simp
    calc h'' t ≤ lam ^ 2 * r' t ^ 2 * Real.cosh (lam * r t) +
          lam ^ 2 * (‖v‖ ^ 2 - r' t ^ 2) * Real.cosh (lam * r t) := by
          unfold h''
          linarith
      _ = lam ^ 2 * ‖v‖ ^ 2 * h t := by
          simp only [h]
          ring
      _ ≤ lam ^ 2 * 1 ^ 2 * h t := by
          have hv2 : ‖v‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
          have hcosh_nonneg : 0 ≤ h t := (Real.cosh_pos _).le
          gcongr
      _ = lam ^ 2 * h t := by ring
  let φ : ℝ → ℝ := fun t => h' t * Real.sinh (lam * (1 - t)) + lam * h t * Real.cosh (lam * (1 - t))
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ((h'' t - lam ^ 2 * h t) * Real.sinh (lam * (1 - t))) t := by
    intro t
    have harg : HasDerivAt (fun s : ℝ => lam * (1 - s)) (-lam) t := by
      have : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using ((hasDerivAt_id t).const_sub 1)
      simpa using this.const_mul lam
    have hA := (hh'_deriv t).mul harg.sinh
    have hB := ((hh_deriv t).const_mul lam).mul harg.cosh
    exact (hA.add hB).congr_deriv (by simp only [h'']; ring)
  have hanti : AntitoneOn φ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun t => (hφ_deriv t).continuousAt).continuousOn
      (fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hφ_deriv t).deriv]
    have ht1 : t ≤ 1 := (interior_subset ht).2
    have hsinh_nonneg : 0 ≤ Real.sinh (lam * (1 - t)) :=
      Real.sinh_nonneg_iff.mpr (mul_nonneg hlam.le (sub_nonneg.mpr ht1))
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hh''_le t)) hsinh_nonneg
  have hφ10 : φ 1 ≤ φ 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ1 : φ 1 = lam * h 1 := by simp [φ]
  have hφ0 : φ 0 = h' 0 * Real.sinh lam + lam * h 0 * Real.cosh lam := by simp [φ]
  rw [hφ1, hφ0] at hφ10
  have hdiv : h 1 ≤ h 0 * Real.cosh lam + (h' 0 / lam) * Real.sinh lam := by
    have := div_le_div_of_nonneg_right hφ10 hlam.le
    rw [mul_div_cancel_left₀ _ hlam.ne'] at this
    refine this.trans_eq ?_
    field_simp [hlam.ne']
    ring
  have hr0 : √(‖u‖ ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc Real.cosh (lam * √(‖u + v‖ ^ 2 + ε ^ 2))
      = h 1 := by simp [h, r, q]
    _ ≤ h 0 * Real.cosh lam + (h' 0 / lam) * Real.sinh lam := hdiv
    _ = Real.cosh (lam * √(‖u‖ ^ 2 + ε ^ 2)) * Real.cosh lam +
          (Real.sinh lam * Real.sinh (lam * √(‖u‖ ^ 2 + ε ^ 2)) / √(‖u‖ ^ 2 + ε ^ 2)) *
            inner ℝ u v := by
        simp only [h, h', r, r', q, zero_smul, add_zero]
        field_simp [hlam.ne', hr0]

end MO186740

theorem OMA.solution : type_of% @OMA.S_mo_186740.main := by
  intro d n hn Ω _ P _ X hmeas hindep hbound hzero x hx
  let S : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω => ∑ i : Fin n with i.val < k, X i ω
  have hS_meas : ∀ k, Measurable (S k) := fun k =>
    Finset.measurable_sum _ fun i _ => hmeas i
  have hS_bound : ∀ k ω, ‖S k ω‖ ≤ k := by
    intro k ω
    calc ‖S k ω‖ ≤ ∑ i : Fin n with i.val < k, ‖X i ω‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n with _i.val < k, (1 : ℝ) := Finset.sum_le_sum fun i _ => hbound i ω
      _ = ((Finset.univ.filter (fun i : Fin n => i.val < k)).card : ℝ) := by simp
      _ ≤ k := by
        have hcard : (Finset.univ.filter (fun i : Fin n => i.val < k)).card ≤ k := by
          calc (Finset.univ.filter (fun i : Fin n => i.val < k)).card
              ≤ (Finset.image Fin.val (Finset.univ.filter (fun i : Fin n => i.val < k))).card := by
                rw [Finset.card_image_of_injective _ Fin.val_injective]
            _ ≤ (Finset.range k).card := Finset.card_le_card fun m hm => by
                rw [Finset.mem_image] at hm
                obtain ⟨i, hi, rfl⟩ := hm
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
            _ = k := Finset.card_range k
        exact_mod_cast hcard
  have hmgf_eps : ∀ (lam ε : ℝ), 0 < lam → 0 < ε →
      ∀ k : ℕ, k ≤ n →
        ∫ ω, Real.cosh (lam * √(‖S k ω‖ ^ 2 + ε ^ 2)) ∂P ≤
          Real.cosh (lam * ε) * Real.cosh lam ^ k := by
    intro lam ε hlam hε k hk
    induction k with
    | zero =>
      have hS0 : ∀ ω, S 0 ω = 0 := fun ω => by simp [S]
      simp only [hS0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        Real.sqrt_sq hε.le, pow_zero, mul_one, MeasureTheory.integral_const,
        MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one, smul_eq_mul,
        one_mul]
      exact le_rfl
    | succ k ih =>
      have hk_lt : k < n := hk
      let hk_fin : Fin n := ⟨k, hk_lt⟩
      have hSk_succ : ∀ ω, S (k + 1) ω = S k ω + X hk_fin ω := fun ω => by
        have hfilt : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
            insert hk_fin (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, hk_fin]
          omega
        have hnot : hk_fin ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by
          simp [hk_fin]
        simp only [S, hfilt, Finset.sum_insert hnot]
        rw [add_comm]
      let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun u =>
        Real.sinh lam * Real.sinh (lam * √(‖u‖ ^ 2 + ε ^ 2)) / √(‖u‖ ^ 2 + ε ^ 2)
      have hψ_cont : Continuous ψ := by
        have hrt : Continuous (fun u : EuclideanSpace ℝ (Fin d) => √(‖u‖ ^ 2 + ε ^ 2)) :=
          Continuous.sqrt ((continuous_norm.pow 2).add continuous_const)
        exact (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul hrt))).div
          hrt fun u => (Real.sqrt_pos.mpr (by positivity)).ne'
      have hψ_bound : ∀ u : EuclideanSpace ℝ (Fin d),
          |ψ u| ≤ Real.sinh lam * Real.sinh (lam * (‖u‖ + ε)) / ε := by
        intro u
        have hrt_ge : ε ≤ √(‖u‖ ^ 2 + ε ^ 2) := by
          nth_rw 1 [← Real.sqrt_sq hε.le]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
        have hrt_le : √(‖u‖ ^ 2 + ε ^ 2) ≤ ‖u‖ + ε := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          nlinarith [norm_nonneg u]
        have hnonneg : 0 ≤ ψ u := by
          apply div_nonneg (mul_nonneg (Real.sinh_nonneg_iff.mpr hlam.le)
            (Real.sinh_nonneg_iff.mpr (mul_nonneg hlam.le (Real.sqrt_nonneg _))))
            (Real.sqrt_nonneg _)
        rw [abs_of_nonneg hnonneg]
        apply div_le_div₀ (by positivity) ?_ hε hrt_ge
        gcongr
        exact Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hrt_le hlam.le)
      have hpt : ∀ ω, Real.cosh (lam * √(‖S (k + 1) ω‖ ^ 2 + ε ^ 2)) ≤
          Real.cosh (lam * √(‖S k ω‖ ^ 2 + ε ^ 2)) * Real.cosh lam +
            inner ℝ (ψ (S k ω) • S k ω) (X hk_fin ω) := by
        intro ω
        rw [hSk_succ ω, inner_smul_left, starRingEnd_apply, star_trivial]
        simpa [ψ] using MO186740.pinelis_step hε hlam (S k ω) (X hk_fin ω) (hbound hk_fin ω)
      have hint_lhs : MeasureTheory.Integrable
          (fun ω => Real.cosh (lam * √(‖S (k + 1) ω‖ ^ 2 + ε ^ 2))) P := by
        refine MeasureTheory.Integrable.of_bound ?_ (Real.cosh (lam * ((k + 1 : ℕ) + ε))) ?_
        · exact ((Real.continuous_cosh.comp (continuous_const.mul
            (Continuous.sqrt ((continuous_norm.pow 2).add continuous_const)))).measurable.comp
            (hS_meas (k + 1))).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun ω => ?_
          have hrt_le : √(‖S (k + 1) ω‖ ^ 2 + ε ^ 2) ≤ (k + 1 : ℕ) + ε := by
            rw [Real.sqrt_le_iff]
            refine ⟨by positivity, ?_⟩
            have hsb := hS_bound (k + 1) ω
            nlinarith [norm_nonneg (S (k + 1) ω)]
          rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
          exact Real.cosh_le_cosh.mpr (by
            rw [abs_of_nonneg (mul_nonneg hlam.le (Real.sqrt_nonneg _)),
              abs_of_nonneg (mul_nonneg hlam.le (by positivity))]
            exact mul_le_mul_of_nonneg_left hrt_le hlam.le)
      have hint_main : MeasureTheory.Integrable
          (fun ω => Real.cosh (lam * √(‖S k ω‖ ^ 2 + ε ^ 2)) * Real.cosh lam) P := by
        refine MeasureTheory.Integrable.of_bound ?_
          (Real.cosh (lam * ((k : ℝ) + ε)) * Real.cosh lam) ?_
        · exact (((Real.continuous_cosh.comp (continuous_const.mul
            (Continuous.sqrt ((continuous_norm.pow 2).add continuous_const)))).mul
            continuous_const).measurable.comp (hS_meas k)).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun ω => ?_
          have hrt_le : √(‖S k ω‖ ^ 2 + ε ^ 2) ≤ (k : ℝ) + ε := by
            rw [Real.sqrt_le_iff]
            refine ⟨by positivity, ?_⟩
            have hsb := hS_bound k ω
            nlinarith [norm_nonneg (S k ω)]
          rw [Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le)]
          refine mul_le_mul_of_nonneg_right (Real.cosh_le_cosh.mpr ?_) (Real.cosh_pos _).le
          rw [abs_of_nonneg (mul_nonneg hlam.le (Real.sqrt_nonneg _)),
            abs_of_nonneg (mul_nonneg hlam.le (by positivity))]
          exact mul_le_mul_of_nonneg_left hrt_le hlam.le
      let Cψ : ℝ := Real.sinh lam * Real.sinh (lam * ((k : ℝ) + ε)) / ε
      have hnorm_smul : ∀ ω, ‖ψ (S k ω) • S k ω‖ ≤ Cψ * k := fun ω => by
        have hψk : |ψ (S k ω)| ≤ Cψ := by
          refine (hψ_bound (S k ω)).trans ?_
          have hsb := hS_bound k ω
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (add_le_add hsb le_rfl) hlam.le))
              (Real.sinh_nonneg_iff.mpr hlam.le))
            hε.le
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hψk (hS_bound k ω) (norm_nonneg _) (by positivity)
      have hm_smul : Measurable (fun ω => ψ (S k ω) • S k ω) :=
        (hψ_cont.smul continuous_id).measurable.comp (hS_meas k)
      have hint_err : MeasureTheory.Integrable (fun ω => inner ℝ (ψ (S k ω) • S k ω) (X hk_fin ω)) P := by
        refine MeasureTheory.Integrable.of_bound ?_ (Cψ * k) ?_
        · exact (((continuous_fst (X := EuclideanSpace ℝ (Fin d))
              (Y := EuclideanSpace ℝ (Fin d))).inner continuous_snd).measurable.comp
            (hm_smul.prodMk (hmeas hk_fin))).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun ω => ?_
          rw [Real.norm_eq_abs]
          calc |inner ℝ (ψ (S k ω) • S k ω) (X hk_fin ω)|
              ≤ ‖ψ (S k ω) • S k ω‖ * ‖X hk_fin ω‖ := abs_real_inner_le_norm _ _
            _ ≤ (Cψ * k) * 1 := mul_le_mul (hnorm_smul ω) (hbound hk_fin ω) (norm_nonneg _) (by positivity)
            _ = Cψ * k := mul_one _
      have hint_zero : ∫ ω, inner ℝ (ψ (S k ω) • S k ω) (X hk_fin ω) ∂P = 0 := by
        have hind : ProbabilityTheory.IndepFun (S k) (X hk_fin) P := by
          have hnot : hk_fin ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by simp [hk_fin]
          have hSeq : S k = ∑ j ∈ Finset.univ.filter (fun i : Fin n => i.val < k), X j :=
            funext fun ω => by simp [S, Finset.sum_apply]
          rw [hSeq]
          exact hindep.indepFun_finsetSum_of_notMem hmeas hnot
        have hcoord_zero : ∀ j : Fin d, ∫ ω, (X hk_fin ω).ofLp j ∂P = 0 := fun j => by
          have hintX : MeasureTheory.Integrable (X hk_fin) P :=
            MeasureTheory.Integrable.of_bound (hmeas hk_fin).aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun ω => hbound hk_fin ω)
          have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hintX
          rw [hzero hk_fin, map_zero] at hproj
          exact hproj
        simp_rw [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
        rw [MeasureTheory.integral_finsetSum]
        · refine Finset.sum_eq_zero fun j _ => ?_
          have hproj_cont : Continuous (fun u : EuclideanSpace ℝ (Fin d) => u.ofLp j) :=
            (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
          have hm_left : Measurable (fun u : EuclideanSpace ℝ (Fin d) => (ψ u • u).ofLp j) :=
            (hψ_cont.mul hproj_cont).measurable
          have hcomp : ProbabilityTheory.IndepFun
              (fun ω => (ψ (S k ω) • S k ω).ofLp j) (fun ω => (X hk_fin ω).ofLp j) P :=
            hind.comp hm_left hproj_cont.measurable
          have hm1 : MeasureTheory.AEStronglyMeasurable (fun ω => (ψ (S k ω) • S k ω).ofLp j) P :=
            (hm_left.comp (hS_meas k)).aestronglyMeasurable
          have hm2 : MeasureTheory.AEStronglyMeasurable (fun ω => (X hk_fin ω).ofLp j) P :=
            (hproj_cont.measurable.comp (hmeas hk_fin)).aestronglyMeasurable
          have hmul_int := hcomp.integral_fun_mul_eq_mul_integral hm1 hm2
          calc ∫ ω, (X hk_fin ω).ofLp j * (ψ (S k ω) • S k ω).ofLp j ∂P
              = ∫ ω, (ψ (S k ω) • S k ω).ofLp j * (X hk_fin ω).ofLp j ∂P := by
                congr 1; ext ω; ring
            _ = (∫ ω, (ψ (S k ω) • S k ω).ofLp j ∂P) * (∫ ω, (X hk_fin ω).ofLp j ∂P) := hmul_int
            _ = 0 := by rw [hcoord_zero j, mul_zero]
        · intro j _
          have hproj_meas : Measurable (fun u : EuclideanSpace ℝ (Fin d) => u.ofLp j) :=
            (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
          refine MeasureTheory.Integrable.of_bound ?_ (Cψ * k) ?_
          · exact ((hproj_meas.comp (hmeas hk_fin)).mul (hproj_meas.comp hm_smul)).aestronglyMeasurable
          · refine Filter.Eventually.of_forall fun ω => ?_
            have h1 : |(X hk_fin ω).ofLp j| ≤ ‖X hk_fin ω‖ := PiLp.norm_apply_le (X hk_fin ω) j
            have h2 : |(ψ (S k ω) • S k ω).ofLp j| ≤ ‖ψ (S k ω) • S k ω‖ :=
              PiLp.norm_apply_le (ψ (S k ω) • S k ω) j
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (h1.trans (hbound hk_fin ω)) (h2.trans (hnorm_smul ω))
              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      calc ∫ ω, Real.cosh (lam * √(‖S (k + 1) ω‖ ^ 2 + ε ^ 2)) ∂P
          ≤ ∫ ω, Real.cosh (lam * √(‖S k ω‖ ^ 2 + ε ^ 2)) * Real.cosh lam +
              inner ℝ (ψ (S k ω) • S k ω) (X hk_fin ω) ∂P :=
            MeasureTheory.integral_mono hint_lhs (hint_main.add hint_err) hpt
        _ = (∫ ω, Real.cosh (lam * √(‖S k ω‖ ^ 2 + ε ^ 2)) * Real.cosh lam ∂P) +
              ∫ ω, inner ℝ (ψ (S k ω) • S k ω) (X hk_fin ω) ∂P :=
            MeasureTheory.integral_add hint_main hint_err
        _ = (∫ ω, Real.cosh (lam * √(‖S k ω‖ ^ 2 + ε ^ 2)) ∂P) * Real.cosh lam := by
            rw [hint_zero, add_zero, MeasureTheory.integral_mul_const]
        _ ≤ (Real.cosh (lam * ε) * Real.cosh lam ^ k) * Real.cosh lam := by
            gcongr
            exact ih (Nat.le_of_succ_le hk)
        _ = Real.cosh (lam * ε) * Real.cosh lam ^ (k + 1) := by ring
  have hSn_eq : ∀ ω, S n ω = ∑ i : Fin n, X i ω := fun ω => by
    simp [S]
  have hSn_meas : Measurable (fun ω => ∑ i : Fin n, X i ω) := by
    have hfn : S n = fun ω => ∑ i : Fin n, X i ω := funext hSn_eq
    exact hfn ▸ hS_meas n
  have hmgf : ∀ lam : ℝ, 0 < lam →
      ∫ ω, Real.cosh (lam * ‖∑ i : Fin n, X i ω‖) ∂P ≤ Real.exp (n * lam ^ 2 / 2) := by
    intro lam hlam
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        ∫ ω, Real.cosh (lam * ‖∑ i : Fin n, X i ω‖) ∂P ≤ Real.cosh (lam * ε) * Real.cosh lam ^ n := by
      intro ε hε
      have hint0 : MeasureTheory.Integrable (fun ω => Real.cosh (lam * ‖∑ i : Fin n, X i ω‖)) P := by
        refine MeasureTheory.Integrable.of_bound ?_ (Real.cosh (lam * n)) ?_
        · exact ((Real.continuous_cosh.comp (continuous_const.mul continuous_norm)).measurable.comp
            hSn_meas).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun ω => ?_
          rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
          refine Real.cosh_le_cosh.mpr ?_
          rw [abs_of_nonneg (mul_nonneg hlam.le (norm_nonneg _)),
            abs_of_nonneg (mul_nonneg hlam.le (Nat.cast_nonneg n))]
          exact mul_le_mul_of_nonneg_left (by simpa [hSn_eq] using hS_bound n ω) hlam.le
      have hint_e : MeasureTheory.Integrable (fun ω => Real.cosh (lam * √(‖S n ω‖ ^ 2 + ε ^ 2))) P := by
        refine MeasureTheory.Integrable.of_bound ?_ (Real.cosh (lam * ((n : ℝ) + ε))) ?_
        · exact ((Real.continuous_cosh.comp (continuous_const.mul
            (Continuous.sqrt ((continuous_norm.pow 2).add continuous_const)))).measurable.comp
            (hS_meas n)).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun ω => ?_
          have hrt_le : √(‖S n ω‖ ^ 2 + ε ^ 2) ≤ (n : ℝ) + ε := by
            rw [Real.sqrt_le_iff]
            refine ⟨by positivity, ?_⟩
            have hsb := hS_bound n ω
            nlinarith [norm_nonneg (S n ω)]
          rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
          refine Real.cosh_le_cosh.mpr ?_
          rw [abs_of_nonneg (mul_nonneg hlam.le (Real.sqrt_nonneg _)),
            abs_of_nonneg (mul_nonneg hlam.le (by positivity))]
          exact mul_le_mul_of_nonneg_left hrt_le hlam.le
      have hmono_pt : ∀ ω, Real.cosh (lam * ‖∑ i : Fin n, X i ω‖) ≤
          Real.cosh (lam * √(‖S n ω‖ ^ 2 + ε ^ 2)) := by
        intro ω
        rw [← hSn_eq ω]
        refine Real.cosh_le_cosh.mpr ?_
        rw [abs_of_nonneg (mul_nonneg hlam.le (norm_nonneg _)),
          abs_of_nonneg (mul_nonneg hlam.le (Real.sqrt_nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ hlam.le
        nth_rw 1 [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      exact (MeasureTheory.integral_mono hint0 hint_e hmono_pt).trans (hmgf_eps lam ε hlam hε n le_rfl)
    have hlim : Filter.Tendsto (fun ε : ℝ => Real.cosh (lam * ε) * Real.cosh lam ^ n)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.cosh lam ^ n)) := by
      have hc : Continuous (fun ε : ℝ => Real.cosh (lam * ε) * Real.cosh lam ^ n) :=
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).mul continuous_const
      have ht := hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ)))
      simpa using ht
    have hcosh_n : ∫ ω, Real.cosh (lam * ‖∑ i : Fin n, X i ω‖) ∂P ≤ Real.cosh lam ^ n :=
      ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hle_eps ε hε)
    refine hcosh_n.trans ?_
    calc Real.cosh lam ^ n ≤ Real.exp (lam ^ 2 / 2) ^ n :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (MO186740.cosh_le_exp_half_sq lam) n
      _ = Real.exp (n * lam ^ 2 / 2) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  by_cases hx0 : x = 0
  · subst hx0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    calc (P {ω | 0 < ‖∑ i : Fin n, X i ω‖}).toReal ≤ (P Set.univ).toReal :=
          ENNReal.toReal_mono (MeasureTheory.measure_ne_top P _) (MeasureTheory.measure_mono (Set.subset_univ _))
      _ = 1 := by simp
      _ ≤ 2 := by norm_num
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let lam : ℝ := x / n
  have hlam : 0 < lam := div_pos hx_pos hn_pos
  have hint_cosh : MeasureTheory.Integrable (fun ω => Real.cosh (lam * ‖∑ i : Fin n, X i ω‖)) P := by
    refine MeasureTheory.Integrable.of_bound ?_ (Real.cosh (lam * n)) ?_
    · exact ((Real.continuous_cosh.comp (continuous_const.mul continuous_norm)).measurable.comp
        hSn_meas).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ω => ?_
      rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
      refine Real.cosh_le_cosh.mpr ?_
      rw [abs_of_nonneg (mul_nonneg hlam.le (norm_nonneg _)),
        abs_of_nonneg (mul_nonneg hlam.le (Nat.cast_nonneg n))]
      exact mul_le_mul_of_nonneg_left (by simpa [hSn_eq] using hS_bound n ω) hlam.le
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => (Real.cosh_pos _).le) hint_cosh (Real.exp (lam * x) / 2)
  have hsub : {ω | x < ‖∑ i : Fin n, X i ω‖} ⊆
      {ω | Real.exp (lam * x) / 2 ≤ Real.cosh (lam * ‖∑ i : Fin n, X i ω‖)} := by
    intro ω hω
    have h1 : Real.exp (lam * x) / 2 ≤ Real.cosh (lam * x) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(lam * x))]
    refine h1.trans (Real.cosh_le_cosh.mpr ?_)
    rw [abs_of_nonneg (mul_nonneg hlam.le hx),
      abs_of_nonneg (mul_nonneg hlam.le (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (le_of_lt hω) hlam.le
  have hmeas_le : (P {ω | x < ‖∑ i : Fin n, X i ω‖}).toReal ≤
      P.real {ω | Real.exp (lam * x) / 2 ≤ Real.cosh (lam * ‖∑ i : Fin n, X i ω‖)} := by
    change (P {ω | x < ‖∑ i : Fin n, X i ω‖}).toReal ≤
      (P {ω | Real.exp (lam * x) / 2 ≤ Real.cosh (lam * ‖∑ i : Fin n, X i ω‖)}).toReal
    exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top P _) (MeasureTheory.measure_mono hsub)
  have hbound_prob : (Real.exp (lam * x) / 2) * (P {ω | x < ‖∑ i : Fin n, X i ω‖}).toReal ≤
      Real.exp (n * lam ^ 2 / 2) :=
    (mul_le_mul_of_nonneg_left hmeas_le (by positivity)).trans (hmarkov.trans (hmgf lam hlam))
  calc (P {ω | x < ‖∑ i : Fin n, X i ω‖}).toReal
      ≤ Real.exp (n * lam ^ 2 / 2) / (Real.exp (lam * x) / 2) :=
        (le_div_iff₀' (by positivity)).mpr hbound_prob
    _ = 2 * Real.exp (n * lam ^ 2 / 2 - lam * x) := by
        rw [div_div_eq_mul_div, mul_comm _ 2, div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
        ring_nf
    _ = 2 * Real.exp (-x ^ 2 / (2 * (n : ℝ))) := by
        congr 2
        simp only [lam]
        field_simp
        ring
