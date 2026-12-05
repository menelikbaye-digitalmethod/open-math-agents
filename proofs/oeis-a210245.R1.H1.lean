import OMAReductions.R_oeis_a210245_R1

open Real Finset

private lemma nat_div_bounds {num den : ℕ} (hden : 0 < den) :
    ((num / den : ℕ) : ℝ) ≤ (num : ℝ) / (den : ℝ) ∧
    (num : ℝ) / (den : ℝ) ≤ ((num / den + 1 : ℕ) : ℝ) := by
  have hd : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  constructor
  · rw [le_div_iff₀ hd]
    exact_mod_cast Nat.div_mul_le_self num den
  · rw [div_le_iff₀ hd]
    have hmod := Nat.div_add_mod num den
    have hlt := Nat.mod_lt num hden
    have hle : num ≤ (num / den + 1) * den := by nlinarith
    exact_mod_cast hle

private lemma nonneg_of_hasDerivAt_nonneg {a : ℝ} {f f' : ℝ → ℝ}
    (h0 : 0 ≤ f 0) (ha : 0 ≤ a)
    (hderiv : ∀ t ∈ Set.Icc 0 a, HasDerivAt f (f' t) t)
    (hpos : ∀ t ∈ Set.Icc 0 a, 0 ≤ f' t) : 0 ≤ f a := by
  have hcont : ContinuousOn f (Set.Icc 0 a) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 a)) := fun t ht =>
    (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Set.Icc 0 a) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 a) hcont hdiff fun t ht => by
      rw [(hderiv t (interior_subset ht)).deriv]
      exact hpos t (interior_subset ht)
  exact h0.trans (hmono ⟨le_rfl, ha⟩ ⟨ha, le_rfl⟩ ha)

private lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : arctan x ≤ x := by
  suffices h : 0 ≤ x - arctan x by linarith
  refine nonneg_of_hasDerivAt_nonneg (f := fun t => t - arctan t)
    (f' := fun t => 1 - 1 / (1 + t ^ 2)) (by simp) hx
    (fun t _ => (hasDerivAt_id t).sub (hasDerivAt_arctan t)) fun t _ => ?_
  have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith
  have hdiv : 1 / (1 + t ^ 2) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
  linarith

private lemma hasDerivAt_pow_div_succ (m : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => u ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (t ^ m) t := by
  have hp := (hasDerivAt_pow (m + 1) t).div_const ((m + 1 : ℕ) : ℝ)
  have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsub : m + 1 - 1 = m := by omega
  have hval : ((m + 1 : ℕ) : ℝ) * t ^ (m + 1 - 1) / ((m + 1 : ℕ) : ℝ) = t ^ m := by
    rw [hsub, mul_div_cancel_left₀ _ hne]
  rwa [hval] at hp

private lemma hasDerivAt_range_sum (N : ℕ) (g g' : ℕ → ℝ → ℝ) (t : ℝ)
    (h : ∀ k < N, HasDerivAt (g k) (g' k t) t) :
    HasDerivAt (fun u => ∑ k ∈ range N, g k u) (∑ k ∈ range N, g' k t) t := by
  induction N with
  | zero => simpa using hasDerivAt_const t (0 : ℝ)
  | succ n ih =>
    have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h n (Nat.lt_succ_self n)
    have hsum := h1.fun_add h2
    simpa only [sum_range_succ] using hsum

private lemma geom_even_alt (N : ℕ) (t : ℝ) :
    (1 + t ^ 2) * (∑ k ∈ range N, (t ^ (4 * k) - t ^ (4 * k + 2))) = 1 - t ^ (4 * N) := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; ring

private lemma geom_even_two (N : ℕ) (t : ℝ) :
    (1 - t ^ 2) * (∑ k ∈ range N, (2 : ℝ) * t ^ (2 * k)) = 2 - 2 * t ^ (2 * N) := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; ring

private lemma arctan_pair_bounds (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ k ∈ range N, (x ^ (4 * k + 1) / ((4 * k + 1 : ℕ) : ℝ) -
      x ^ (4 * k + 3) / ((4 * k + 3 : ℕ) : ℝ))) ≤ arctan x ∧
    arctan x ≤ (∑ k ∈ range N, (x ^ (4 * k + 1) / ((4 * k + 1 : ℕ) : ℝ) -
      x ^ (4 * k + 3) / ((4 * k + 3 : ℕ) : ℝ))) +
      x ^ (4 * N + 1) / ((4 * N + 1 : ℕ) : ℝ) := by
  let P (t : ℝ) : ℝ :=
    ∑ k ∈ range N, (t ^ (4 * k + 1) / ((4 * k + 1 : ℕ) : ℝ) -
      t ^ (4 * k + 3) / ((4 * k + 3 : ℕ) : ℝ))
  let P' (t : ℝ) : ℝ := ∑ k ∈ range N, (t ^ (4 * k) - t ^ (4 * k + 2))
  have hP_deriv (t : ℝ) : HasDerivAt P (P' t) t :=
    hasDerivAt_range_sum N
      (fun k u => u ^ (4 * k + 1) / ((4 * k + 1 : ℕ) : ℝ) - u ^ (4 * k + 3) / ((4 * k + 3 : ℕ) : ℝ))
      (fun k u => u ^ (4 * k) - u ^ (4 * k + 2)) t
      (fun k _ => (hasDerivAt_pow_div_succ (4 * k) t).sub (hasDerivAt_pow_div_succ (4 * k + 2) t))
  have hP0 : P 0 = 0 := by
    unfold P; refine sum_eq_zero fun k _ => ?_
    simp [zero_pow (by omega : 4 * k + 1 ≠ 0), zero_pow (by omega : 4 * k + 3 ≠ 0)]
  have hP'_eq (t : ℝ) : 1 / (1 + t ^ 2) - P' t = t ^ (4 * N) / (1 + t ^ 2) := by
    have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have hg : (1 + t ^ 2) * P' t = 1 - t ^ (4 * N) := geom_even_alt N t
    field_simp; linarith
  constructor
  · suffices h : 0 ≤ arctan x - P x by linarith
    refine nonneg_of_hasDerivAt_nonneg (f := fun t => arctan t - P t)
      (f' := fun t => 1 / (1 + t ^ 2) - P' t) (by simp [hP0]) hx
      (fun t _ => (hasDerivAt_arctan t).sub (hP_deriv t)) fun t ht => ?_
    rw [hP'_eq]; exact div_nonneg (pow_nonneg ht.1 _) (by positivity)
  · suffices h : 0 ≤ P x + x ^ (4 * N + 1) / ((4 * N + 1 : ℕ) : ℝ) - arctan x by linarith
    refine nonneg_of_hasDerivAt_nonneg
      (f := fun t => P t + t ^ (4 * N + 1) / ((4 * N + 1 : ℕ) : ℝ) - arctan t)
      (f' := fun t => P' t + t ^ (4 * N) - 1 / (1 + t ^ 2))
      (by simp [hP0, zero_pow (by omega : 4 * N + 1 ≠ 0)]) hx
      (fun t _ => ((hP_deriv t).add (hasDerivAt_pow_div_succ (4 * N) t)).sub (hasDerivAt_arctan t))
      fun t ht => ?_
    have heq : P' t + t ^ (4 * N) - 1 / (1 + t ^ 2) = t ^ (4 * N + 2) / (1 + t ^ 2) := by
      have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have h1 := hP'_eq t
      have hpow : t ^ (4 * N + 2) = t ^ (4 * N) * t ^ 2 := by ring
      rw [hpow]; field_simp at h1 ⊢; linarith
    rw [heq]; exact div_nonneg (pow_nonneg ht.1 _) (by positivity)

private lemma log_two_bounds (N : ℕ) :
    (∑ k ∈ range N, (2 : ℝ) * ((1 / 3 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))) ≤ log 2 ∧
    log 2 ≤ (∑ k ∈ range N, (2 : ℝ) * ((1 / 3 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))) +
      (9 / 4 : ℝ) * ((1 / 3 : ℝ) ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ)) := by
  let Q (t : ℝ) : ℝ := ∑ k ∈ range N, (2 : ℝ) * (t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
  let Q' (t : ℝ) : ℝ := ∑ k ∈ range N, (2 : ℝ) * t ^ (2 * k)
  have hQ_deriv (t : ℝ) : HasDerivAt Q (Q' t) t :=
    hasDerivAt_range_sum N
      (fun k u => (2 : ℝ) * (u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)))
      (fun k u => (2 : ℝ) * u ^ (2 * k)) t
      (fun k _ => (hasDerivAt_pow_div_succ (2 * k) t).const_mul 2)
  have hQ0 : Q 0 = 0 := by
    unfold Q; refine sum_eq_zero fun k _ => ?_; simp [zero_pow (by omega : 2 * k + 1 ≠ 0)]
  have hlog_deriv {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 3)) :
      HasDerivAt (fun u => log (1 + u) - log (1 - u)) (2 / (1 - t ^ 2)) t := by
    have hp1 : 1 + t ≠ 0 := by linarith [ht.1]
    have hp2 : 1 - t ≠ 0 := by linarith [ht.2]
    have d1 : HasDerivAt (fun u => log (1 + u)) ((1 + t)⁻¹) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log hp1
    have d2 : HasDerivAt (fun u => log (1 - u)) (-1 / (1 - t)) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log hp2
    have hval : (1 + t)⁻¹ - (-1 / (1 - t)) = 2 / (1 - t ^ 2) := by
      have hp12 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      field_simp; ring
    rw [← hval]
    exact d1.sub d2
  have hlog_at_third : log (1 + (1 / 3 : ℝ)) - log (1 - (1 / 3 : ℝ)) = log 2 := by
    rw [← log_div (by norm_num) (by norm_num)]; norm_num
  constructor
  · rw [← hlog_at_third]
    change Q (1 / 3 : ℝ) ≤ log (1 + (1 / 3 : ℝ)) - log (1 - (1 / 3 : ℝ))
    suffices h : 0 ≤ (log (1 + (1 / 3 : ℝ)) - log (1 - (1 / 3 : ℝ))) - Q (1 / 3 : ℝ) by linarith
    refine nonneg_of_hasDerivAt_nonneg
      (f := fun t => (log (1 + t) - log (1 - t)) - Q t)
      (f' := fun t => 2 / (1 - t ^ 2) - Q' t) (by simp [hQ0]) (by norm_num)
      (fun t ht => (hlog_deriv ht).sub (hQ_deriv t)) fun t ht => ?_
    have hpos : (0 : ℝ) < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hg : (1 - t ^ 2) * Q' t = 2 - 2 * t ^ (2 * N) := geom_even_two N t
    have heq : 2 / (1 - t ^ 2) - Q' t = 2 * t ^ (2 * N) / (1 - t ^ 2) := by field_simp; linarith
    rw [heq]; exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht.1 _)) hpos.le
  · rw [← hlog_at_third]
    change log (1 + (1 / 3 : ℝ)) - log (1 - (1 / 3 : ℝ)) ≤ Q (1 / 3 : ℝ) +
      (9 / 4 : ℝ) * ((1 / 3 : ℝ) ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ))
    suffices h : 0 ≤ Q (1 / 3 : ℝ) +
        (9 / 4 : ℝ) * ((1 / 3 : ℝ) ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ)) -
        (log (1 + (1 / 3 : ℝ)) - log (1 - (1 / 3 : ℝ))) by linarith
    refine nonneg_of_hasDerivAt_nonneg
      (f := fun t => Q t + (9 / 4 : ℝ) * (t ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ)) -
        (log (1 + t) - log (1 - t)))
      (f' := fun t => Q' t + (9 / 4 : ℝ) * t ^ (2 * N) - 2 / (1 - t ^ 2))
      (by simp [hQ0, zero_pow (by omega : 2 * N + 1 ≠ 0)]) (by norm_num)
      (fun t ht => ((hQ_deriv t).add ((hasDerivAt_pow_div_succ (2 * N) t).const_mul (9 / 4 : ℝ))).sub
        (hlog_deriv ht)) fun t ht => ?_
    have hpos : (0 : ℝ) < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hg : (1 - t ^ 2) * Q' t = 2 - 2 * t ^ (2 * N) := geom_even_two N t
    have heq : Q' t + (9 / 4 : ℝ) * t ^ (2 * N) - 2 / (1 - t ^ 2) =
        t ^ (2 * N) * (1 - 9 * t ^ 2) / (4 * (1 - t ^ 2)) := by field_simp; nlinarith [hg]
    rw [heq]
    have h9 : 0 ≤ 1 - 9 * t ^ 2 := by nlinarith [ht.1, ht.2]
    exact div_nonneg (mul_nonneg (pow_nonneg ht.1 _) h9) (by positivity)

private lemma arctan_sub_of_nonneg_le_one {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1) :
    arctan u - arctan v = arctan ((u - v) / (1 + u * v)) := by
  have hau_lo : 0 ≤ arctan u := arctan_nonneg.mpr (hv.trans hvu)
  have hav_lo : 0 ≤ arctan v := arctan_nonneg.mpr hv
  have hau_hi : arctan u ≤ π / 4 := arctan_one ▸ arctan_mono hu
  have hav_hi : arctan v ≤ π / 4 := arctan_one ▸ arctan_mono (hvu.trans hu)
  have hpi : 0 < π := pi_pos
  have hne : ∀ {w : ℝ}, 0 ≤ w → w ≤ π / 4 → ∀ k : ℤ, w ≠ (2 * (k : ℝ) + 1) * π / 2 := by
    intro w hw0 hw1 k heq
    by_cases hk : 0 ≤ k
    · have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith
  have htan := Real.tan_sub (x := arctan u) (y := arctan v)
    (Or.inl ⟨hne hau_lo hau_hi, hne hav_lo hav_hi⟩)
  rw [tan_arctan, tan_arctan] at htan
  rw [← htan, arctan_tan (by linarith) (by linarith)]

private lemma machin_pi : π = 16 * arctan (1 / 5 : ℝ) - 4 * arctan (1 / 239 : ℝ) := by
  have h1 : arctan (1 : ℝ) - arctan (1 / 5 : ℝ) = arctan (2 / 3 : ℝ) := by
    rw [arctan_sub_of_nonneg_le_one (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have h2 : arctan (2 / 3 : ℝ) - arctan (1 / 5 : ℝ) = arctan (7 / 17 : ℝ) := by
    rw [arctan_sub_of_nonneg_le_one (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have h3 : arctan (7 / 17 : ℝ) - arctan (1 / 5 : ℝ) = arctan (9 / 46 : ℝ) := by
    rw [arctan_sub_of_nonneg_le_one (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have h4 : arctan (1 / 5 : ℝ) - arctan (9 / 46 : ℝ) = arctan (1 / 239 : ℝ) := by
    rw [arctan_sub_of_nonneg_le_one (by norm_num) (by norm_num) (by norm_num)]; norm_num
  linarith [arctan_one]

private def log2Lo (S : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => log2Lo S n + (2 * S) / ((2 * n + 1) * 3 ^ (2 * n + 1))

private lemma log2Lo_sound {S : ℕ} (hS_pos : 0 < S) (N : ℕ)
    (hN : 9 * S ≤ 4 * (2 * N + 1) * 3 ^ (2 * N + 1)) :
    ((log2Lo S N : ℕ) : ℝ) / (S : ℝ) ≤ log 2 ∧
    log 2 ≤ ((log2Lo S N + N + 1 : ℕ) : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
  have hsum : ((log2Lo S N : ℕ) : ℝ) / (S : ℝ) ≤
        ∑ k ∈ range N, (2 : ℝ) * ((1 / 3 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) ∧
      (∑ k ∈ range N, (2 : ℝ) * ((1 / 3 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))) ≤
        ((log2Lo S N + N : ℕ) : ℝ) / (S : ℝ) := by
    clear hN
    induction N with
    | zero => simp [log2Lo]
    | succ n ih =>
      rw [sum_range_succ]; simp only [log2Lo]
      have hden_pos : 0 < (2 * n + 1) * 3 ^ (2 * n + 1) :=
        Nat.mul_pos (by omega) (pow_pos (by decide) _)
      obtain ⟨hlo, hhi⟩ := nat_div_bounds (num := 2 * S) hden_pos
      have hterm : (2 : ℝ) * ((1 / 3 : ℝ) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ)) =
          (((2 * S : ℕ) : ℝ) / (((2 * n + 1) * 3 ^ (2 * n + 1) : ℕ) : ℝ)) / (S : ℝ) := by
        have hS_ne : (S : ℝ) ≠ 0 := hS.ne'
        have hd_ne : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h3_ne : (3 : ℝ) ^ (2 * n + 1) ≠ 0 := by positivity
        push_cast; rw [one_div_pow]; field_simp
      rw [hterm]
      have hlo' := div_le_div_of_nonneg_right hlo hS.le
      have hhi' := div_le_div_of_nonneg_right hhi hS.le
      constructor
      · calc ((log2Lo S n + (2 * S) / ((2 * n + 1) * 3 ^ (2 * n + 1)) : ℕ) : ℝ) / (S : ℝ)
            = ((log2Lo S n : ℕ) : ℝ) / (S : ℝ) +
                (((2 * S) / ((2 * n + 1) * 3 ^ (2 * n + 1)) : ℕ) : ℝ) / (S : ℝ) := by
              push_cast; ring
          _ ≤ _ := add_le_add ih.1 hlo'
      · calc _ ≤ ((log2Lo S n + n : ℕ) : ℝ) / (S : ℝ) +
                (((2 * S) / ((2 * n + 1) * 3 ^ (2 * n + 1)) + 1 : ℕ) : ℝ) / (S : ℝ) :=
              add_le_add ih.2 hhi'
          _ = ((log2Lo S n + (2 * S) / ((2 * n + 1) * 3 ^ (2 * n + 1)) + (n + 1) : ℕ) : ℝ) / (S : ℝ) := by
              push_cast; ring
  obtain ⟨hl, hu⟩ := log_two_bounds N
  have htail : (9 / 4 : ℝ) * ((1 / 3 : ℝ) ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ)) ≤ 1 / (S : ℝ) := by
    have hN_r : (9 : ℝ) * (S : ℝ) ≤ 4 * ((2 * N + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (2 * N + 1) := by
      exact_mod_cast hN
    rw [one_div_pow]
    have hd_pos : (0 : ℝ) < 4 * ((2 * N + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (2 * N + 1) := by positivity
    have heq : (9 / 4 : ℝ) * ((1 / (3 : ℝ) ^ (2 * N + 1)) / ((2 * N + 1 : ℕ) : ℝ)) =
        (9 : ℝ) / (4 * ((2 * N + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (2 * N + 1)) := by field_simp
    rw [heq, div_le_div_iff₀ hd_pos hS]
    linarith
  refine ⟨hsum.1.trans hl, ?_⟩
  have hsum_hi : ((log2Lo S N + N : ℕ) : ℝ) / (S : ℝ) + 1 / (S : ℝ) =
      ((log2Lo S N + N + 1 : ℕ) : ℝ) / (S : ℝ) := by push_cast; ring
  linarith

private def arctanInvLo (S m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => arctanInvLo S m k +
      (((4 * k + 3) * m ^ 2 - (4 * k + 1)) * S) / ((4 * k + 1) * (4 * k + 3) * m ^ (4 * k + 3))

private lemma arctanInvLo_sound {S m : ℕ} (hS_pos : 0 < S) (hm : 1 ≤ m) (N : ℕ)
    (hN : S ≤ (4 * N + 1) * m ^ (4 * N + 1)) :
    ((arctanInvLo S m N : ℕ) : ℝ) / (S : ℝ) ≤ arctan (1 / (m : ℝ)) ∧
    arctan (1 / (m : ℝ)) ≤ ((arctanInvLo S m N + N + 1 : ℕ) : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
  have hsum : ((arctanInvLo S m N : ℕ) : ℝ) / (S : ℝ) ≤
        ∑ k ∈ range N, ((1 / (m : ℝ)) ^ (4 * k + 1) / ((4 * k + 1 : ℕ) : ℝ) -
          (1 / (m : ℝ)) ^ (4 * k + 3) / ((4 * k + 3 : ℕ) : ℝ)) ∧
      (∑ k ∈ range N, ((1 / (m : ℝ)) ^ (4 * k + 1) / ((4 * k + 1 : ℕ) : ℝ) -
          (1 / (m : ℝ)) ^ (4 * k + 3) / ((4 * k + 3 : ℕ) : ℝ))) ≤
        ((arctanInvLo S m N + N : ℕ) : ℝ) / (S : ℝ) := by
    clear hN
    induction N with
    | zero => simp [arctanInvLo]
    | succ k ih =>
      rw [sum_range_succ]; simp only [arctanInvLo]
      set num_k : ℕ := ((4 * k + 3) * m ^ 2 - (4 * k + 1)) * S
      set den_k : ℕ := (4 * k + 1) * (4 * k + 3) * m ^ (4 * k + 3)
      have hden_pos : 0 < den_k :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos (by omega) _)
      obtain ⟨hlo, hhi⟩ := nat_div_bounds (num := num_k) hden_pos
      have hsub_le : 4 * k + 1 ≤ (4 * k + 3) * m ^ 2 := by
        have hm2 : 1 ≤ m ^ 2 := by nlinarith
        nlinarith
      have hterm : (1 / (m : ℝ)) ^ (4 * k + 1) / ((4 * k + 1 : ℕ) : ℝ) -
          (1 / (m : ℝ)) ^ (4 * k + 3) / ((4 * k + 3 : ℕ) : ℝ) =
          ((num_k : ℝ) / (den_k : ℝ)) / (S : ℝ) := by
        have hS_ne : (S : ℝ) ≠ 0 := hS.ne'
        have hm_ne : (m : ℝ) ≠ 0 := by positivity
        have hc1 : ((4 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hc3 : ((4 * k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        have hnum_cast : (num_k : ℝ) =
            ((((4 * k + 3 : ℕ) : ℝ) * (m : ℝ) ^ 2 - ((4 * k + 1 : ℕ) : ℝ)) * (S : ℝ)) := by
          dsimp [num_k]
          rw [Nat.cast_mul, Nat.cast_sub hsub_le, Nat.cast_mul, Nat.cast_pow]
        have hden_cast : (den_k : ℝ) =
            ((4 * k + 1 : ℕ) : ℝ) * ((4 * k + 3 : ℕ) : ℝ) * (m : ℝ) ^ (4 * k + 3) := by
          dsimp [den_k]; push_cast; rfl
        rw [hnum_cast, hden_cast, one_div_pow, one_div_pow]
        have hm_pow : (m : ℝ) ^ (4 * k + 3) = (m : ℝ) ^ (4 * k + 1) * (m : ℝ) ^ 2 := by ring
        rw [hm_pow]; field_simp
      rw [hterm]
      have hlo' := div_le_div_of_nonneg_right hlo hS.le
      have hhi' := div_le_div_of_nonneg_right hhi hS.le
      constructor
      · calc ((arctanInvLo S m k + num_k / den_k : ℕ) : ℝ) / (S : ℝ)
            = ((arctanInvLo S m k : ℕ) : ℝ) / (S : ℝ) + ((num_k / den_k : ℕ) : ℝ) / (S : ℝ) := by
              push_cast; ring
          _ ≤ _ := add_le_add ih.1 hlo'
      · calc _ ≤ ((arctanInvLo S m k + k : ℕ) : ℝ) / (S : ℝ) +
                ((num_k / den_k + 1 : ℕ) : ℝ) / (S : ℝ) := add_le_add ih.2 hhi'
          _ = ((arctanInvLo S m k + num_k / den_k + (k + 1) : ℕ) : ℝ) / (S : ℝ) := by
              push_cast; ring
  obtain ⟨hl, hu⟩ := arctan_pair_bounds N (x := 1 / (m : ℝ)) (by positivity)
  have htail : (1 / (m : ℝ)) ^ (4 * N + 1) / ((4 * N + 1 : ℕ) : ℝ) ≤ 1 / (S : ℝ) := by
    have hN_r : (S : ℝ) ≤ ((4 * N + 1 : ℕ) : ℝ) * (m : ℝ) ^ (4 * N + 1) := by exact_mod_cast hN
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hd_pos : (0 : ℝ) < ((4 * N + 1 : ℕ) : ℝ) * (m : ℝ) ^ (4 * N + 1) := by positivity
    rw [one_div_pow]
    have heq : (1 / (m : ℝ) ^ (4 * N + 1)) / ((4 * N + 1 : ℕ) : ℝ) =
        1 / (((4 * N + 1 : ℕ) : ℝ) * (m : ℝ) ^ (4 * N + 1)) := by field_simp
    rw [heq, div_le_div_iff₀ hd_pos hS]
    linarith
  refine ⟨hsum.1.trans hl, ?_⟩
  have hsum_hi : ((arctanInvLo S m N + N : ℕ) : ℝ) / (S : ℝ) + 1 / (S : ℝ) =
      ((arctanInvLo S m N + N + 1 : ℕ) : ℝ) / (S : ℝ) := by push_cast; ring
  linarith

private lemma ratio_bounds {S a_lo a_hi b_lo b_hi : ℕ} (hS_pos : 0 < S) {x y : ℝ}
    (hb_pos : 0 < b_lo) (hb_le : b_lo ≤ b_hi)
    (hx : (a_lo : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (a_hi : ℝ) / (S : ℝ))
    (hy : (b_lo : ℝ) / (S : ℝ) ≤ y ∧ y ≤ (b_hi : ℝ) / (S : ℝ)) :
    (((a_lo * S) / b_hi : ℕ) : ℝ) / (S : ℝ) ≤ x / y ∧
    x / y ≤ (((a_hi * S) / b_lo + 1 : ℕ) : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
  have hblo_pos : (0 : ℝ) < (b_lo : ℝ) := by exact_mod_cast hb_pos
  have hbhi_pos : (0 : ℝ) < (b_hi : ℝ) := by exact_mod_cast (lt_of_lt_of_le hb_pos hb_le)
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hblo_pos hS) hy.1
  have hx_nn : 0 ≤ x := (div_nonneg (Nat.cast_nonneg a_lo) hS.le).trans hx.1
  obtain ⟨d1_lo, _⟩ := nat_div_bounds (num := a_lo * S) (lt_of_lt_of_le hb_pos hb_le)
  obtain ⟨_, d2_hi⟩ := nat_div_bounds (num := a_hi * S) hb_pos
  constructor
  · calc (((a_lo * S) / b_hi : ℕ) : ℝ) / (S : ℝ)
        ≤ (((a_lo * S : ℕ) : ℝ) / (b_hi : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right d1_lo hS.le
      _ = ((a_lo : ℝ) / (S : ℝ)) / ((b_hi : ℝ) / (S : ℝ)) := by push_cast; field_simp
      _ ≤ x / ((b_hi : ℝ) / (S : ℝ)) := div_le_div_of_nonneg_right hx.1 (div_nonneg hbhi_pos.le hS.le)
      _ ≤ x / y := div_le_div_of_nonneg_left hx_nn hy_pos hy.2
  · calc x / y
        ≤ ((a_hi : ℝ) / (S : ℝ)) / y := div_le_div_of_nonneg_right hx.2 hy_pos.le
      _ ≤ ((a_hi : ℝ) / (S : ℝ)) / ((b_lo : ℝ) / (S : ℝ)) :=
          div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg a_hi) hS.le) (div_pos hblo_pos hS) hy.1
      _ = (((a_hi * S : ℕ) : ℝ) / (b_lo : ℝ)) / (S : ℝ) := by push_cast; field_simp
      _ ≤ (((a_hi * S) / b_lo + 1 : ℕ) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right d2_hi hS.le

private lemma egyptian_step_mono {m : ℝ} (hm : 0 < m) {u1 u2 : ℝ}
    (hu1 : 0 ≤ u1) (h12 : u1 ≤ u2) :
    (m * u1 - 1) / (m + u1) ≤ (m * u2 - 1) / (m + u2) := by
  have hd1 : 0 < m + u1 := by linarith
  have hd2 : 0 < m + u2 := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith [sq_nonneg m]

private def evalEgyptian (S : ℕ) : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], _, u_hi => if u_hi ≤ S then some (0, u_hi) else none
  | N :: rest, u_lo, u_hi =>
    let m := S / u_lo + 1
    if 0 < u_lo && u_lo ≤ u_hi && u_hi ≤ S && S ≤ (4 * N + 1) * m ^ (4 * N + 1) then
      let nxt_lo := ((m * u_lo - S) * S) / (m * S + u_lo)
      let nxt_hi := ((m * u_hi - S) * S) / (m * S + u_hi) + 1
      match evalEgyptian S rest nxt_lo nxt_hi with
      | none => none
      | some (r_lo, r_hi) =>
        let t_lo := arctanInvLo S m N
        let t_hi := t_lo + N + 1
        some (t_lo + r_lo, t_hi + r_hi)
    else none

private lemma evalEgyptian_sound {S : ℕ} (hS_pos : 0 < S) :
    ∀ (Ns : List ℕ) {u_lo u_hi a_lo a_hi : ℕ} {u : ℝ},
      0 ≤ u →
      (u_lo : ℝ) / (S : ℝ) ≤ u → u ≤ (u_hi : ℝ) / (S : ℝ) →
      evalEgyptian S Ns u_lo u_hi = some (a_lo, a_hi) →
      (a_lo : ℝ) / (S : ℝ) ≤ arctan u ∧ arctan u ≤ (a_hi : ℝ) / (S : ℝ)
  | [], u_lo, u_hi, a_lo, a_hi, u, hu0, _, huhi, hev => by
    unfold evalEgyptian at hev
    split_ifs at hev with hle
    simp only [Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    exact ⟨by simpa using arctan_nonneg.mpr hu0, (arctan_le_self_of_nonneg hu0).trans huhi⟩
  | N :: rest, u_lo, u_hi, a_lo, a_hi, u, hu0, hulo, huhi, hev => by
    have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
    unfold evalEgyptian at hev
    dsimp only at hev
    set m : ℕ := S / u_lo + 1
    split_ifs at hev with hcond
    repeat rw [Bool.and_eq_true] at hcond
    repeat rw [decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨hulo_pos, hlohi⟩, huhi_le⟩, hN_pow⟩ := hcond
    set nxt_lo : ℕ := ((m * u_lo - S) * S) / (m * S + u_lo)
    set nxt_hi : ℕ := ((m * u_hi - S) * S) / (m * S + u_hi) + 1
    cases hrec : evalEgyptian S rest nxt_lo nxt_hi with
    | none => rw [hrec] at hev; cases hev
    | some pair =>
      rcases pair with ⟨r_lo, r_hi⟩
      rw [hrec] at hev
      dsimp only at hev
      injection hev with hev_pair
      injection hev_pair with h1_eq h2_eq
      subst h1_eq; subst h2_eq
      have hm1 : 1 ≤ m := Nat.le_add_left 1 (S / u_lo)
      have hm_pos_r : (0 : ℝ) < (m : ℝ) := by positivity
      have hS_lt_mlo : S < m * u_lo := by
        have hmod := Nat.div_add_mod S u_lo
        have hlt := Nat.mod_lt S hulo_pos
        dsimp [m]
        nlinarith
      have hS_le_mhi : S ≤ m * u_hi :=
        hS_lt_mlo.le.trans (Nat.mul_le_mul_left m hlohi)
      have hinv_le_u : 1 / (m : ℝ) ≤ u := by
        have h1 : 1 / (m : ℝ) ≤ (u_lo : ℝ) / (S : ℝ) := by
          rw [div_le_div_iff₀ hm_pos_r hS]
          have : (S : ℝ) ≤ (m : ℝ) * (u_lo : ℝ) := by exact_mod_cast hS_lt_mlo.le
          linarith
        exact h1.trans hulo
      have hu_le_one : u ≤ 1 := by
        have : (u_hi : ℝ) / (S : ℝ) ≤ 1 := by
          rw [div_le_one hS]; exact_mod_cast huhi_le
        exact huhi.trans this
      have hsub := arctan_sub_of_nonneg_le_one (v := 1 / (m : ℝ)) (by positivity) hinv_le_u hu_le_one
      have harg_eq : (u - 1 / (m : ℝ)) / (1 + u * (1 / (m : ℝ))) = ((m : ℝ) * u - 1) / ((m : ℝ) + u) := by
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos_r.ne'
        have hd_ne : (m : ℝ) + u ≠ 0 := by linarith
        have hd2_ne : 1 + u * (1 / (m : ℝ)) ≠ 0 := by positivity
        field_simp
      rw [harg_eq] at hsub
      set u' : ℝ := ((m : ℝ) * u - 1) / ((m : ℝ) + u)
      have hu'_nn : 0 ≤ u' := by
        dsimp [u']
        have hmu : 1 ≤ (m : ℝ) * u := by
          have := mul_le_mul_of_nonneg_left hinv_le_u hm_pos_r.le
          rwa [mul_one_div_cancel hm_pos_r.ne'] at this
        exact div_nonneg (by linarith) (by linarith)
      have hden_lo_pos : 0 < m * S + u_lo := Nat.add_pos_right _ hulo_pos
      have hden_hi_pos : 0 < m * S + u_hi := Nat.add_pos_right _ (lt_of_lt_of_le hulo_pos hlohi)
      obtain ⟨dlo, _⟩ := nat_div_bounds (num := (m * u_lo - S) * S) hden_lo_pos
      obtain ⟨_, dhi⟩ := nat_div_bounds (num := (m * u_hi - S) * S) hden_hi_pos
      have hu'_lo : (nxt_lo : ℝ) / (S : ℝ) ≤ u' := by
        have hstep := egyptian_step_mono hm_pos_r (div_nonneg (Nat.cast_nonneg u_lo) hS.le) hulo
        have halg : (((m * u_lo - S) * S : ℕ) : ℝ) / ((m * S + u_lo : ℕ) : ℝ) / (S : ℝ) =
            ((m : ℝ) * ((u_lo : ℝ) / (S : ℝ)) - 1) / ((m : ℝ) + (u_lo : ℝ) / (S : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_sub hS_lt_mlo.le]
          push_cast
          have hS_ne : (S : ℝ) ≠ 0 := hS.ne'
          field_simp
        calc (nxt_lo : ℝ) / (S : ℝ)
            ≤ (((m * u_lo - S) * S : ℕ) : ℝ) / ((m * S + u_lo : ℕ) : ℝ) / (S : ℝ) :=
              div_le_div_of_nonneg_right dlo hS.le
          _ = ((m : ℝ) * ((u_lo : ℝ) / (S : ℝ)) - 1) / ((m : ℝ) + (u_lo : ℝ) / (S : ℝ)) := halg
          _ ≤ u' := hstep
      have hu'_hi : u' ≤ (nxt_hi : ℝ) / (S : ℝ) := by
        have hstep := egyptian_step_mono hm_pos_r hu0 huhi
        have halg : ((m : ℝ) * ((u_hi : ℝ) / (S : ℝ)) - 1) / ((m : ℝ) + (u_hi : ℝ) / (S : ℝ)) =
            (((m * u_hi - S) * S : ℕ) : ℝ) / ((m * S + u_hi : ℕ) : ℝ) / (S : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_sub hS_le_mhi]
          push_cast
          have hS_ne : (S : ℝ) ≠ 0 := hS.ne'
          field_simp
        calc u' ≤ ((m : ℝ) * ((u_hi : ℝ) / (S : ℝ)) - 1) / ((m : ℝ) + (u_hi : ℝ) / (S : ℝ)) := hstep
          _ = (((m * u_hi - S) * S : ℕ) : ℝ) / ((m * S + u_hi : ℕ) : ℝ) / (S : ℝ) := halg
          _ ≤ (nxt_hi : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right dhi hS.le
      obtain ⟨hr_lo, hr_hi⟩ := evalEgyptian_sound hS_pos rest hu'_nn hu'_lo hu'_hi hrec
      obtain ⟨ht_lo, ht_hi⟩ := arctanInvLo_sound hS_pos hm1 N hN_pow
      have hatan_eq : arctan u = arctan (1 / (m : ℝ)) + arctan u' := by linarith [hsub]
      rw [hatan_eq]
      constructor
      · calc ((arctanInvLo S m N + r_lo : ℕ) : ℝ) / (S : ℝ)
            = ((arctanInvLo S m N : ℕ) : ℝ) / (S : ℝ) + (r_lo : ℝ) / (S : ℝ) := by push_cast; ring
          _ ≤ _ := add_le_add ht_lo hr_lo
      · calc _ ≤ ((arctanInvLo S m N + N + 1 : ℕ) : ℝ) / (S : ℝ) + (r_hi : ℝ) / (S : ℝ) :=
              add_le_add ht_hi hr_hi
          _ = ((arctanInvLo S m N + N + 1 + r_hi : ℕ) : ℝ) / (S : ℝ) := by push_cast; ring

private def computeABounds (S : ℕ) : Option (ℕ × ℕ) :=
  let l2_lo := log2Lo S 2170
  let l2_hi := l2_lo + 2171
  let a5_lo := arctanInvLo S 5 740
  let a5_hi := a5_lo + 741
  let a239_lo := arctanInvLo S 239 220
  let a239_hi := a239_lo + 221
  if 4 * a239_hi < 16 * a5_lo then
    let pi_lo := 16 * a5_lo - 4 * a239_hi
    let pi_hi := 16 * a5_hi - 4 * a239_lo
    let x_lo := (l2_lo * S) / pi_hi
    let x_hi := (l2_hi * S) / pi_lo + 1
    match evalEgyptian S [740, 302, 135, 67, 34, 17, 8, 4, 2, 1, 1] x_lo x_hi with
    | none => none
    | some (ax_lo, ax_hi) =>
      let two_lo := (2 * ax_lo * S) / pi_hi
      let two_hi := (2 * ax_hi * S) / pi_lo + 1
      if two_hi ≤ S then
        some (S - two_hi, S - two_lo)
      else none
  else none

private lemma computeABounds_sound {S A_lo A_hi : ℕ} (hS_pos : 0 < S)
    (hc_l2 : 9 * S ≤ 4 * (2 * 2170 + 1) * 3 ^ (2 * 2170 + 1))
    (hc_5 : S ≤ (4 * 740 + 1) * 5 ^ (4 * 740 + 1))
    (hc_239 : S ≤ (4 * 220 + 1) * 239 ^ (4 * 220 + 1))
    (hcomp : computeABounds S = some (A_lo, A_hi)) :
    (A_lo : ℝ) / (S : ℝ) ≤ 2 * arctan (π / log 2) / π ∧
    2 * arctan (π / log 2) / π ≤ (A_hi : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
  obtain ⟨hl2_lo, hl2_hi⟩ := log2Lo_sound hS_pos 2170 hc_l2
  obtain ⟨ha5_lo, ha5_hi⟩ := arctanInvLo_sound hS_pos (by decide : 1 ≤ 5) 740 hc_5
  obtain ⟨ha239_lo, ha239_hi⟩ := arctanInvLo_sound hS_pos (by decide : 1 ≤ 239) 220 hc_239
  unfold computeABounds at hcomp
  dsimp only at hcomp
  set l2_lo := log2Lo S 2170
  set l2_hi := l2_lo + 2171
  set a5_lo := arctanInvLo S 5 740
  set a5_hi := a5_lo + 741
  set a239_lo := arctanInvLo S 239 220
  set a239_hi := a239_lo + 221
  split_ifs at hcomp with hpi_pos_nat
  set pi_lo := 16 * a5_lo - 4 * a239_hi
  set pi_hi := 16 * a5_hi - 4 * a239_lo
  set x_lo := (l2_lo * S) / pi_hi
  set x_hi := (l2_hi * S) / pi_lo + 1
  cases hev : evalEgyptian S [740, 302, 135, 67, 34, 17, 8, 4, 2, 1, 1] x_lo x_hi with
  | none => rw [hev] at hcomp; cases hcomp
  | some pair =>
    rcases pair with ⟨ax_lo, ax_hi⟩
    rw [hev] at hcomp
    dsimp only at hcomp
    set two_lo := (2 * ax_lo * S) / pi_hi
    set two_hi := (2 * ax_hi * S) / pi_lo + 1
    split_ifs at hcomp with htwo_le
    injection hcomp with hcomp_pair
    injection hcomp_pair with hA1 hA2
    subst hA1; subst hA2
    have hpi_lo : (pi_lo : ℝ) / (S : ℝ) ≤ π := by
      have hcast : (pi_lo : ℝ) = 16 * (a5_lo : ℝ) - 4 * (a239_hi : ℝ) := by
        dsimp [pi_lo]
        rw [Nat.cast_sub hpi_pos_nat.le, Nat.cast_mul, Nat.cast_mul]; push_cast; rfl
      have hdiv : (pi_lo : ℝ) / (S : ℝ) =
          16 * ((a5_lo : ℝ) / (S : ℝ)) - 4 * ((a239_hi : ℝ) / (S : ℝ)) := by
        rw [hcast]; ring
      rw [hdiv, machin_pi]
      linarith
    have hpi_hi : π ≤ (pi_hi : ℝ) / (S : ℝ) := by
      have hle_sub : 4 * a239_lo ≤ 16 * a5_hi := by
        have : a239_lo ≤ a239_hi := by dsimp [a239_hi]; omega
        have : a5_lo ≤ a5_hi := by dsimp [a5_hi]; omega
        omega
      have hcast : (pi_hi : ℝ) = 16 * (a5_hi : ℝ) - 4 * (a239_lo : ℝ) := by
        dsimp [pi_hi]
        rw [Nat.cast_sub hle_sub, Nat.cast_mul, Nat.cast_mul]; push_cast; rfl
      have hdiv : (pi_hi : ℝ) / (S : ℝ) =
          16 * ((a5_hi : ℝ) / (S : ℝ)) - 4 * ((a239_lo : ℝ) / (S : ℝ)) := by
        rw [hcast]; ring
      rw [hdiv, machin_pi]
      linarith
    have hpilo_pos : 0 < pi_lo := by dsimp [pi_lo]; omega
    have hpilo_le_hi : pi_lo ≤ pi_hi := by
      have : a239_lo ≤ a239_hi := by dsimp [a239_hi]; omega
      have : a5_lo ≤ a5_hi := by dsimp [a5_hi]; omega
      dsimp [pi_lo, pi_hi]; omega
    obtain ⟨hx_lo, hx_hi⟩ := ratio_bounds hS_pos hpilo_pos hpilo_le_hi ⟨hl2_lo, hl2_hi⟩ ⟨hpi_lo, hpi_hi⟩
    have hx_nn : 0 ≤ log 2 / π := div_nonneg (log_nonneg (by norm_num)) pi_pos.le
    obtain ⟨hax_lo, hax_hi⟩ := evalEgyptian_sound hS_pos _ hx_nn hx_lo hx_hi hev
    have h2ax : ((2 * ax_lo : ℕ) : ℝ) / (S : ℝ) ≤ 2 * arctan (log 2 / π) ∧
        2 * arctan (log 2 / π) ≤ ((2 * ax_hi : ℕ) : ℝ) / (S : ℝ) := by
      constructor
      · push_cast; rw [mul_div_assoc]; linarith
      · push_cast; rw [mul_div_assoc]; linarith
    obtain ⟨htwo_lo, htwo_hi⟩ := ratio_bounds hS_pos hpilo_pos hpilo_le_hi h2ax ⟨hpi_lo, hpi_hi⟩
    have hA_ident : 2 * arctan (π / log 2) / π = 1 - (2 * arctan (log 2 / π)) / π := by
      have hpos : 0 < log 2 / π := div_pos (log_pos (by norm_num : (1 : ℝ) < 2)) pi_pos
      have hinv : (log 2 / π)⁻¹ = π / log 2 := inv_div (log 2) π
      have hatan := Real.arctan_inv_of_pos hpos
      rw [hinv] at hatan
      rw [hatan]
      have hpi_ne : π ≠ 0 := pi_pos.ne'
      field_simp
    rw [hA_ident]
    have htwo_lo_le : two_lo ≤ S := by
      have h1 : (two_lo : ℝ) / (S : ℝ) ≤ (two_hi : ℝ) / (S : ℝ) := htwo_lo.trans htwo_hi
      have h2 : (two_lo : ℝ) ≤ (two_hi : ℝ) := (div_le_div_iff_of_pos_right hS).mp h1
      have h3 : two_lo ≤ two_hi := by exact_mod_cast h2
      omega
    constructor
    · have hcast : ((S - two_hi : ℕ) : ℝ) / (S : ℝ) = 1 - (two_hi : ℝ) / (S : ℝ) := by
        rw [Nat.cast_sub htwo_le]; field_simp
      rw [hcast]; linarith
    · have hcast : ((S - two_lo : ℕ) : ℝ) / (S : ℝ) = 1 - (two_lo : ℝ) / (S : ℝ) := by
        rw [Nat.cast_sub htwo_lo_le]; field_simp
      rw [hcast]; linarith

private def checkSmallPoint (S A_lo A_hi q k : ℕ) : Bool :=
  (decide (q * A_hi < (2 * k + 1) * S) && decide (3 * 3 ^ q * S ≤ 8 ^ q * ((2 * k + 1) * S - q * A_hi))) ||
  (decide ((2 * k + 1) * S < q * A_lo) && decide (3 * 3 ^ q * S ≤ 8 ^ q * (q * A_lo - (2 * k + 1) * S)))

private lemma checkSmallPoint_sound {S q k A_lo A_hi : ℕ} (hS_pos : 0 < S) {A : ℝ}
    (hA : (A_lo : ℝ) / (S : ℝ) ≤ A ∧ A ≤ (A_hi : ℝ) / (S : ℝ))
    (hok : checkSmallPoint S A_lo A_hi q k = true) :
    3 * (3 / 8 : ℝ) ^ q ≤ |(q : ℝ) * A - (2 * (k : ℝ) + 1)| := by
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
  have h8 : (0 : ℝ) < (8 : ℝ) ^ q := by positivity
  unfold checkSmallPoint at hok
  rw [Bool.or_eq_true] at hok
  rcases hok with h1 | h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨hlt, hmul⟩ := h1
    have hlt_r : (q : ℝ) * (A_hi : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) * (S : ℝ) := by
      have : q * A_hi ≤ (2 * k + 1) * S := hlt.le
      exact_mod_cast this
    have hqA : (q : ℝ) * A ≤ 2 * (k : ℝ) + 1 := by
      have hqhi : (q : ℝ) * A ≤ (q : ℝ) * ((A_hi : ℝ) / (S : ℝ)) :=
        mul_le_mul_of_nonneg_left hA.2 (Nat.cast_nonneg q)
      have hdiv : (q : ℝ) * ((A_hi : ℝ) / (S : ℝ)) ≤ 2 * (k : ℝ) + 1 := by
        rw [← mul_div_assoc, div_le_iff₀ hS]
        push_cast at hlt_r
        exact hlt_r
      exact hqhi.trans hdiv
    have habs : |(q : ℝ) * A - (2 * (k : ℝ) + 1)| = (2 * (k : ℝ) + 1) - (q : ℝ) * A := by
      rw [abs_of_nonpos (by linarith)]; ring
    rw [habs]
    have hmul_r : (3 : ℝ) * (3 : ℝ) ^ q * (S : ℝ) ≤
        (8 : ℝ) ^ q * (((2 * k + 1) * S - q * A_hi : ℕ) : ℝ) := by exact_mod_cast hmul
    rw [Nat.cast_sub hlt.le] at hmul_r
    push_cast at hmul_r
    have hdiff : (((2 * (k : ℝ) + 1) * (S : ℝ) - (q : ℝ) * (A_hi : ℝ)) / (S : ℝ)) ≤
        (2 * (k : ℝ) + 1) - (q : ℝ) * A := by
      have h1' : ((2 * (k : ℝ) + 1) * (S : ℝ) - (q : ℝ) * (A_hi : ℝ)) / (S : ℝ) =
          (2 * (k : ℝ) + 1) - (q : ℝ) * ((A_hi : ℝ) / (S : ℝ)) := by field_simp
      rw [h1']
      have hqhi := mul_le_mul_of_nonneg_left hA.2 (Nat.cast_nonneg q)
      linarith
    have h38 : 3 * (3 / 8 : ℝ) ^ q ≤
        ((2 * (k : ℝ) + 1) * (S : ℝ) - (q : ℝ) * (A_hi : ℝ)) / (S : ℝ) := by
      have hrew : 3 * ((3 : ℝ) ^ q / (8 : ℝ) ^ q) * (S : ℝ) =
          (3 * (3 : ℝ) ^ q * (S : ℝ)) / (8 : ℝ) ^ q := by ring
      rw [div_pow, le_div_iff₀ hS, hrew, div_le_iff₀ h8]
      linarith
    exact h38.trans hdiff
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨hlt, hmul⟩ := h2
    have hlt_r : ((2 * k + 1 : ℕ) : ℝ) * (S : ℝ) ≤ (q : ℝ) * (A_lo : ℝ) := by
      have : (2 * k + 1) * S ≤ q * A_lo := hlt.le
      exact_mod_cast this
    have hqA : 2 * (k : ℝ) + 1 ≤ (q : ℝ) * A := by
      have hqlo : (q : ℝ) * ((A_lo : ℝ) / (S : ℝ)) ≤ (q : ℝ) * A :=
        mul_le_mul_of_nonneg_left hA.1 (Nat.cast_nonneg q)
      have hdiv : 2 * (k : ℝ) + 1 ≤ (q : ℝ) * ((A_lo : ℝ) / (S : ℝ)) := by
        rw [← mul_div_assoc, le_div_iff₀ hS]
        push_cast at hlt_r
        exact hlt_r
      exact hdiv.trans hqlo
    have habs : |(q : ℝ) * A - (2 * (k : ℝ) + 1)| = (q : ℝ) * A - (2 * (k : ℝ) + 1) :=
      abs_of_nonneg (by linarith)
    rw [habs]
    have hmul_r : (3 : ℝ) * (3 : ℝ) ^ q * (S : ℝ) ≤
        (8 : ℝ) ^ q * ((q * A_lo - (2 * k + 1) * S : ℕ) : ℝ) := by exact_mod_cast hmul
    rw [Nat.cast_sub hlt.le] at hmul_r
    push_cast at hmul_r
    have hdiff : (((q : ℝ) * (A_lo : ℝ) - (2 * (k : ℝ) + 1) * (S : ℝ)) / (S : ℝ)) ≤
        (q : ℝ) * A - (2 * (k : ℝ) + 1) := by
      have h1' : ((q : ℝ) * (A_lo : ℝ) - (2 * (k : ℝ) + 1) * (S : ℝ)) / (S : ℝ) =
          (q : ℝ) * ((A_lo : ℝ) / (S : ℝ)) - (2 * (k : ℝ) + 1) := by field_simp
      rw [h1']
      have hqlo := mul_le_mul_of_nonneg_left hA.1 (Nat.cast_nonneg q)
      linarith
    have h38 : 3 * (3 / 8 : ℝ) ^ q ≤
        ((q : ℝ) * (A_lo : ℝ) - (2 * (k : ℝ) + 1) * (S : ℝ)) / (S : ℝ) := by
      have hrew : 3 * ((3 : ℝ) ^ q / (8 : ℝ) ^ q) * (S : ℝ) =
          (3 * (3 : ℝ) ^ q * (S : ℝ)) / (8 : ℝ) ^ q := by ring
      rw [div_pow, le_div_iff₀ hS, hrew, div_le_iff₀ h8]
      linarith
    exact h38.trans hdiff

private def checkCert (S A_lo A_hi L Q a b : ℕ) (u v : ℤ) : Bool :=
  decide (u * (b : ℤ) + v * (a : ℤ) = 1) &&
  decide (Q < b) &&
  decide (-(S : ℤ) ≤ 2 * (Q : ℤ) * ((b : ℤ) * (A_lo : ℤ) - (a : ℤ) * (S : ℤ))) &&
  decide (2 * (Q : ℤ) * ((b : ℤ) * (A_hi : ℤ) - (a : ℤ) * (S : ℤ)) ≤ (S : ℤ)) &&
  decide (6 * b ≤ 1 <<< L)

private lemma checkCert_sound {S L Q a b A_lo A_hi : ℕ} (hS_pos : 0 < S) {u v : ℤ} {A : ℝ}
    (hA : (A_lo : ℝ) / (S : ℝ) ≤ A ∧ A ≤ (A_hi : ℝ) / (S : ℝ))
    (hok : checkCert S A_lo A_hi L Q a b u v = true) :
    ∃ (a_z : ℤ) (b_n : ℕ), IsCoprime (b_n : ℤ) a_z ∧ Q < b_n ∧
      (Q : ℝ) * |(b_n : ℝ) * A - (a_z : ℝ)| ≤ 1 / 2 ∧
      3 * (3 / 8 : ℝ) ^ L ≤ 1 / (2 * (b_n : ℝ)) := by
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
  unfold checkCert at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hbez, hQb⟩, herr_lo⟩, herr_hi⟩, hpow⟩ := hok
  have hb_pos : 0 < b := by omega
  refine ⟨(a : ℤ), b, ⟨u, v, hbez⟩, hQb, ?_, ?_⟩
  · push_cast
    by_cases hQ0 : Q = 0
    · subst hQ0; simp
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
    have hlo_r : -(S : ℝ) ≤ 2 * (Q : ℝ) * ((b : ℝ) * (A_lo : ℝ) - (a : ℝ) * (S : ℝ)) := by
      exact_mod_cast herr_lo
    have hhi_r : 2 * (Q : ℝ) * ((b : ℝ) * (A_hi : ℝ) - (a : ℝ) * (S : ℝ)) ≤ (S : ℝ) := by
      exact_mod_cast herr_hi
    have hb_lo : ((b : ℝ) * (A_lo : ℝ) - (a : ℝ) * (S : ℝ)) / (S : ℝ) ≤ (b : ℝ) * A - (a : ℝ) := by
      have heq : ((b : ℝ) * (A_lo : ℝ) - (a : ℝ) * (S : ℝ)) / (S : ℝ) =
          (b : ℝ) * ((A_lo : ℝ) / (S : ℝ)) - (a : ℝ) := by field_simp
      rw [heq]
      have := mul_le_mul_of_nonneg_left hA.1 (Nat.cast_nonneg b)
      linarith
    have hb_hi : (b : ℝ) * A - (a : ℝ) ≤ ((b : ℝ) * (A_hi : ℝ) - (a : ℝ) * (S : ℝ)) / (S : ℝ) := by
      have heq : ((b : ℝ) * (A_hi : ℝ) - (a : ℝ) * (S : ℝ)) / (S : ℝ) =
          (b : ℝ) * ((A_hi : ℝ) / (S : ℝ)) - (a : ℝ) := by field_simp
      rw [heq]
      have := mul_le_mul_of_nonneg_left hA.2 (Nat.cast_nonneg b)
      linarith
    rw [← abs_of_pos hQ_pos, ← abs_mul, abs_le]
    constructor
    · have h1 : -(1 / 2 : ℝ) ≤
          (Q : ℝ) * (((b : ℝ) * (A_lo : ℝ) - (a : ℝ) * (S : ℝ)) / (S : ℝ)) := by
        rw [← mul_div_assoc, le_div_iff₀ hS]; linarith
      have h2 := mul_le_mul_of_nonneg_left hb_lo hQ_pos.le
      linarith
    · have h1 : (Q : ℝ) * (((b : ℝ) * (A_hi : ℝ) - (a : ℝ) * (S : ℝ)) / (S : ℝ)) ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hS]; linarith
      have h2 := mul_le_mul_of_nonneg_left hb_hi hQ_pos.le
      linarith
  · rw [Nat.shiftLeft_eq, one_mul] at hpow
    have hpow_r : (6 : ℝ) * (b : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hpow
    have hstep1 : (3 / 8 : ℝ) ^ L ≤ (1 / 2 : ℝ) ^ L :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) L
    calc 3 * (3 / 8 : ℝ) ^ L ≤ 3 * (1 / 2 : ℝ) ^ L := by linarith
      _ = 3 / (2 : ℝ) ^ L := by rw [one_div_pow]; ring
      _ ≤ 1 / (2 * (b : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith

private def cert2_a : ℕ := 9222426592880145276991974050403235397364604626985946304922122022584231123663613565222965569173917808200767288198818420206273960642542135873997738090772526901854699884306490904443671561036931022493277480781358793070041071710490853891372661273836844370468643242909930881740941610142513154473046318112861846921284703658772301927805395329782303279749861762263418045561643860106011563850928935193360217257649522893416772754561846388075775417556103308644871585339322587115342427295100486666272001912522283431127512346834360534324581279196378179084487230955740289089110591365551929826922920968083412936039254946470552348565134500126398468386457469779817395371818561949190084403205299329318766541658449088559744565744088781045461244463646952504616676272369607808854466235697609405141470912443017293466201534794812952479096120080182053507026717358280779788913188304246440006793615004848273372905288696550701711361715871014518620094399871346926441285142968738188682645316984487196565988003181076574261438435427
private def cert2_b : ℕ := 10701926265686977977323875517911676144865901299652612796642238222149309870017755534139680579787839648883511589234570327340536729990270723564958760845392385109627918779744723249402515623277876437097898980241695526975930272387970469055561021361537933217359720227038060435423618105308247391427045892285497242445194375013196736824644894406043786675423479648452656575597655066639082977106067717663526592934477240004926714057043022066273588071919241434281417333459249926920270570828226660019892572512164371760064293797341604218705280166129571663363214380175700024007538411805666712655675598950154396117525233219202212329991001906564359884756426786604727746567182898751459890975622238975285238161655116750395545436084430630012384790213855291048965650693440621785816825508258989757482049365445537071840544595323324949882438707668769522674112894103472069135660019781963005655644333143665654910769384473534301052698841687106355059923341013327072704612142918617185314050383640073593130287752874565949314617167099
private def cert2_u : ℤ := -3589636107193595941065587821382963931223425193557094221225195709009588140592717131374027087560811866967645694198973407698894476821218137100864069631326178870812367062347686607737067931008329222957793931152266129395028389142097209769811355518932365770401656314411306020925412895590833312133037395469325422508095124763436736773618832088541385859102110826322363236418755380380556273960182099282475584322381959036116843911865707212873795857997868461675468168611549578797162856647858540845912155022741352620480392504758312062549795169963370155669867089991908341432948608149156027250525116273153285890551610837261538875297115845975416556100796375443216300979468758650900391345767306324157912997557832154805579826584987908329141569507690461477232273136022760158049860747812524898476433422876380726570392444362580392592443763962946332687130214119632046600302394675078123385038300761601987119014239462692073413592792508437345514054763448441302845900771736034635395611268523489790744424133132700557570110593851
private def cert2_v : ℤ := 4165500321736500232286249496370544432243923198976249949946953053000537799427509068222739117555263125143186262313670200351033869809380364419002415087620206417271021229724423447337579669940608546221518329550924109998670910765754400825887861575790411172110623746438236129473019620905371865230316338604550715565292513070533821792406758697750474985026711654597690330458926056153373127932905071973457645691882573214484854031545985120343847541147075583787834128395430521324974762038747773770775505859860240567390188954778705007986486049352969600800444672174540959698811542173727324736404876302276431833895687987789629145303021452217818999062426008939133743805104520703400708945056835815094090342621380356922021770717823451453656202914100311412589177801036800878706578103967986488317735751093183136520825702548694550971462575319285079888349694089100776512923926902561437941017052541952105947047437152277876182662650769800910230203738313388924886242490315949088088655194692520978627305312980883809034888694750

private def runAll (S : ℕ) : Bool :=
  decide (0 < S) &&
  decide (9 * S ≤ 4 * (2 * 2170 + 1) * 3 ^ (2 * 2170 + 1)) &&
  decide (S ≤ (4 * 740 + 1) * 5 ^ (4 * 740 + 1)) &&
  decide (S ≤ (4 * 220 + 1) * 239 ^ (4 * 220 + 1)) &&
  match computeABounds S with
  | none => false
  | some (A_lo, A_hi) =>
    decide (0 < A_lo) && decide (A_hi ≤ S) &&
    (List.range' 2 31).all (fun q => (List.range 17).all (fun k => checkSmallPoint S A_lo A_hi q k)) &&
    checkCert S A_lo A_hi 33 10000 23201 26923 (-7262) (8427) &&
    checkCert S A_lo A_hi 10001 (10 ^ 1000 + 1) cert2_a cert2_b cert2_u cert2_v

private lemma mem_range'_of_bounds {n a x : ℕ} (ha : a ≤ x) (hb : x < a + n) :
    x ∈ List.range' a n := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    simp only [List.range', List.mem_cons]
    by_cases heq : x = a
    · exact Or.inl heq
    · exact Or.inr (ih (by omega) (by omega))

set_option maxRecDepth 20000 in
private lemma runAll_sound {S : ℕ} (hok : runAll S = true) : OMA.R_oeis_a210245_R1.H1 := by
  unfold runAll at hok
  repeat rw [Bool.and_eq_true] at hok
  repeat rw [decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hS_pos, hc_l2⟩, hc_5⟩, hc_239⟩, hrest⟩ := hok
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
  cases hcomp : computeABounds S with
  | none => rw [hcomp] at hrest; cases hrest
  | some pair =>
    rcases pair with ⟨A_lo, A_hi⟩
    rw [hcomp] at hrest
    dsimp only at hrest
    repeat rw [Bool.and_eq_true] at hrest
    obtain ⟨⟨⟨⟨hAlo_b, hAhi_b⟩, hsmall_b⟩, hcert1⟩, hcert2⟩ := hrest
    have hAlo_pos : 0 < A_lo := of_decide_eq_true hAlo_b
    have hAhi_le : A_hi ≤ S := of_decide_eq_true hAhi_b
    have hsmall_all : ∀ q ∈ List.range' 2 31, ∀ k ∈ List.range 17, checkSmallPoint S A_lo A_hi q k = true :=
      fun q hq k hk => List.all_eq_true.mp (List.all_eq_true.mp hsmall_b q hq) k hk
    have hA := computeABounds_sound hS_pos hc_l2 hc_5 hc_239 hcomp
    set A : ℝ := 2 * arctan (π / log 2) / π
    change (∀ q : ℕ, 2 ≤ q → q ≤ 32 → ∀ j : ℤ, 3 * (3 / 8 : ℝ) ^ q ≤ |(q : ℝ) * A - (2 * (j : ℝ) + 1)|) ∧
      (∀ L Q : ℕ, (L = 33 ∧ Q = 10000 ∨ L = 10001 ∧ Q = 10 ^ 1000 + 1) →
        ∃ (a : ℤ) (b : ℕ), IsCoprime (b : ℤ) a ∧ Q < b ∧
          (Q : ℝ) * |(b : ℝ) * A - (a : ℝ)| ≤ 1 / 2 ∧ 3 * (3 / 8 : ℝ) ^ L ≤ 1 / (2 * (b : ℝ)))
    have hA_pos : 0 < A := lt_of_lt_of_le (div_pos (by exact_mod_cast hAlo_pos) hS) hA.1
    have hA_le_one : A ≤ 1 := hA.2.trans ((div_le_one hS).mpr (by exact_mod_cast hAhi_le))
    constructor
    · intro q hq2 hq32 j
      have hpow_le_one : 3 * (3 / 8 : ℝ) ^ q ≤ 1 := by
        have hstep : (3 / 8 : ℝ) ^ q ≤ (3 / 8 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hq2
        linarith [show (3 : ℝ) * (3 / 8 : ℝ) ^ 2 = 27 / 64 by norm_num]
      by_cases hj_neg : j < 0
      · have hj_le : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
        have hqA_nn : 0 ≤ (q : ℝ) * A := mul_nonneg (Nat.cast_nonneg q) hA_pos.le
        have habs : 1 ≤ |(q : ℝ) * A - (2 * (j : ℝ) + 1)| :=
          le_trans (by linarith) (le_abs_self _)
        exact hpow_le_one.trans habs
      by_cases hj_big : 17 ≤ j
      · have hj_ge : (17 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_big
        have hqA_hi : (q : ℝ) * A ≤ 32 := by
          have hq_r : (q : ℝ) ≤ 32 := by exact_mod_cast hq32
          nlinarith
        have habs : 3 ≤ |(q : ℝ) * A - (2 * (j : ℝ) + 1)| := by
          rw [abs_of_nonpos (by linarith)]
          linarith
        linarith
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k : ℤ) := ⟨j.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
        have hk17 : k < 17 := by omega
        have hq_mem : q ∈ List.range' 2 31 := mem_range'_of_bounds hq2 (by omega)
        have hk_mem : k ∈ List.range 17 := List.mem_range.mpr hk17
        have hpt := hsmall_all q hq_mem k hk_mem
        simpa using checkSmallPoint_sound hS_pos hA hpt
    · rintro L Q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact checkCert_sound hS_pos hA hcert1
      · exact checkCert_sound hS_pos hA hcert2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma runAll_6850 : runAll (1 <<< 6850) = true := by
  decide

theorem OMA.solution : OMA.R_oeis_a210245_R1.H1 :=
  runAll_sound runAll_6850
