import OMAStatements.S_mo_445902
import Mathlib

open OMA.S_mo_445902

/-!
Answer: yes, and in fact every irrational `r > 0` is almost rational; we take `r = √2 - 1`.
`appr r` lists the strict records of `alpha r` (each value is below all earlier ones).  If `d < d'`
are consecutive records with small gap `e = d' - d < E`, then
`e alpha(e) ≤ d alpha(d) + d' alpha(d') < 3 d alpha(d)`, while Dirichlet gives `m < d` with
`m alpha(m) ≤ 1/d` and the record property gives `alpha(d) < alpha(m)`.  Since `e alpha(e)` and
`m alpha(m)` are bounded below on finite ranges, this forces `d` to be bounded.  So for every `E`
the gaps between records are eventually at least `E`, the counting function is at most
`n0 + N/E + 1`, the density tends to `0`, and the limsup is `0`.
-/

namespace HV12ar

variable {r : ℝ}

theorem alpha_le (n m : ℕ) : alpha r n ≤ |r - (m : ℝ) / n| :=
  ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩ m

theorem alpha_nonneg (n : ℕ) : 0 ≤ alpha r n := le_ciInf fun _ => abs_nonneg _

/-- `e * alpha e ≤ |e r - j|` for every integer `j`. -/
theorem mul_alpha_le (hr0 : 0 < r) (e : ℕ) (he : 1 ≤ e) (j : ℤ) :
    (e : ℝ) * alpha r e ≤ |(e : ℝ) * r - j| := by
  have hep : (0 : ℝ) < e := by exact_mod_cast he
  have h1 := alpha_le (r := r) e j.toNat
  have h2 : |r - (j.toNat : ℝ) / e| = |(e : ℝ) * r - j.toNat| / e := by
    rw [← abs_of_pos hep, ← abs_div, abs_of_pos hep]
    congr 1
    field_simp
  have h3 : |(e : ℝ) * r - j.toNat| ≤ |(e : ℝ) * r - j| := by
    rcases le_or_gt 0 j with hj | hj
    · have : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj
      rw [this]
    · have : j.toNat = 0 := Int.toNat_eq_zero.mpr hj.le
      rw [this, Nat.cast_zero, sub_zero]
      have hj' : (j : ℝ) < 0 := by exact_mod_cast hj
      have hpos : 0 < (e : ℝ) * r := by positivity
      rw [abs_of_pos hpos, abs_of_pos (by linarith)]
      linarith
  rw [h2] at h1
  calc (e : ℝ) * alpha r e ≤ (e : ℝ) * (|(e : ℝ) * r - j.toNat| / e) :=
        mul_le_mul_of_nonneg_left h1 hep.le
    _ = |(e : ℝ) * r - j.toNat| := by field_simp
    _ ≤ _ := h3

theorem alpha_pos (hr : Irrational r) (hr0 : 0 < r) (n : ℕ) (hn : 1 ≤ n) : 0 < alpha r n := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  set x := (n : ℝ) * r
  have hx0 : 0 ≤ x := by positivity
  have hxi : Irrational x := by
    exact hr.natCast_mul (by omega : n ≠ 0)
  set k := ⌊x⌋₊
  have hk1 : (k : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx0) (fun h => hxi.ne_nat k h.symm)
  have hk2 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have key : ∀ m : ℕ, min ((x - k) / n) ((k + 1 - x) / n) ≤ |r - (m : ℝ) / n| := by
    intro m
    have e : |r - (m : ℝ) / n| = |x - m| / n := by
      rw [← abs_of_pos hnp, ← abs_div, abs_of_pos hnp]
      congr 1
      simp only [x]
      field_simp
    rw [e]
    rcases le_or_gt m k with hm | hm
    · have : (m : ℝ) ≤ k := by exact_mod_cast hm
      apply (min_le_left _ _).trans
      rw [abs_of_pos (by linarith)]
      gcongr
    · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hm
      apply (min_le_right _ _).trans
      rw [abs_of_neg (by linarith)]
      gcongr
      linarith
  have hpos : 0 < min ((x - k) / n) ((k + 1 - x) / n) :=
    lt_min (div_pos (by linarith) hnp) (div_pos (by linarith) hnp)
  exact lt_of_lt_of_le hpos (le_ciInf key)

theorem alpha_le_inv (hr0 : 0 < r) (n : ℕ) (hn : 1 ≤ n) : alpha r n ≤ 1 / n := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have h := mul_alpha_le hr0 n hn ⌊(n : ℝ) * r⌋
  have h1 := Int.floor_le ((n : ℝ) * r)
  have h2 := Int.lt_floor_add_one ((n : ℝ) * r)
  rw [abs_of_nonneg (by linarith)] at h
  rw [le_div_iff₀ hnp]
  linarith

/-- Dirichlet: some `1 ≤ m < d` has `m * alpha m ≤ 1/d`. -/
theorem dirichlet (hr0 : 0 < r) (d : ℕ) (hd : 2 ≤ d) :
    ∃ m : ℕ, 1 ≤ m ∧ m < d ∧ (m : ℝ) * alpha r m ≤ 1 / d := by
  obtain ⟨k, hk0, hk1, hk⟩ := Real.exists_nat_abs_mul_sub_round_le r (n := d - 1) (by omega)
  refine ⟨k, hk0, by omega, ?_⟩
  have := mul_alpha_le hr0 k hk0 (round ((k : ℝ) * r))
  have e : ((d - 1 : ℕ) : ℝ) + 1 = d := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e] at hk
  linarith

/-- Triangle inequality between two denominators. -/
theorem gap_ineq (hr0 : 0 < r) (d d' : ℕ) (hd : 1 ≤ d) (hdd : d < d') :
    ((d' - d : ℕ) : ℝ) * alpha r (d' - d) ≤ d * alpha r d + d' * alpha r d' := by
  apply le_of_forall_pos_lt_add
  intro δ hδ
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hdp' : (0 : ℝ) < d' := by exact_mod_cast (by omega : 0 < d')
  obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt (show alpha r d < alpha r d + δ / (2 * d) by
    have : 0 < δ / (2 * d) := by positivity
    linarith)
  obtain ⟨k', hk'⟩ := exists_lt_of_ciInf_lt (show alpha r d' < alpha r d' + δ / (2 * d') by
    have : 0 < δ / (2 * d') := by positivity
    linarith)
  have h := mul_alpha_le hr0 (d' - d) (by omega) ((k' : ℤ) - k)
  have e1 : |r - (k : ℝ) / d| = |(d : ℝ) * r - k| / d := by
    rw [← abs_of_pos hdp, ← abs_div, abs_of_pos hdp]; congr 1; field_simp
  have e2 : |r - (k' : ℝ) / d'| = |(d' : ℝ) * r - k'| / d' := by
    rw [← abs_of_pos hdp', ← abs_div, abs_of_pos hdp']; congr 1; field_simp
  rw [e1, div_lt_iff₀ hdp] at hk
  rw [e2, div_lt_iff₀ hdp'] at hk'
  have e3 : ((d' - d : ℕ) : ℝ) * r - ((k' : ℤ) - k : ℤ) = ((d' : ℝ) * r - k') - ((d : ℝ) * r - k) := by
    rw [Nat.cast_sub hdd.le]; push_cast; ring
  rw [e3] at h
  have h4 := abs_sub ((d' : ℝ) * r - k') ((d : ℝ) * r - k)
  have e4 : (alpha r d + δ / (2 * d)) * d = d * alpha r d + δ / 2 := by field_simp
  have e5 : (alpha r d' + δ / (2 * d')) * d' = d' * alpha r d' + δ / 2 := by field_simp
  linarith

theorem appr_spec (hr : Irrational r) (hr0 : 0 < r) (n : ℕ) :
    1 ≤ appr r n ∧ ∀ m, 1 ≤ m → m < appr r n → alpha r (appr r n) < alpha r m := by
  induction n with
  | zero => exact ⟨le_refl _, fun m h1 h2 => absurd h2 (by simp [appr]; omega)⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    set d := appr r n
    have hpos := alpha_pos hr hr0 d h1
    have hne : ({m : ℕ | d ≤ m ∧ alpha r m < alpha r d} : Set ℕ).Nonempty := by
      refine ⟨max d (⌈1 / alpha r d⌉₊ + 1), le_max_left _ _, ?_⟩
      set M := max d (⌈1 / alpha r d⌉₊ + 1)
      have hM1 : 1 ≤ M := le_trans h1 (le_max_left _ _)
      have hMr : (1 / alpha r d) < M := by
        have := Nat.le_ceil (1 / alpha r d)
        have : ((⌈1 / alpha r d⌉₊ + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast le_max_right _ _
        push_cast at this
        linarith
      have hMp : (0 : ℝ) < M := by exact_mod_cast hM1
      have := alpha_le_inv hr0 M hM1
      have : 1 / (M : ℝ) < alpha r d := by
        rw [div_lt_iff₀ hMp]
        rw [div_lt_iff₀ hpos] at hMr
        linarith
      linarith
    have hmem := Nat.sInf_mem hne
    have happ : appr r (n + 1) = sInf {m : ℕ | d ≤ m ∧ alpha r m < alpha r d} := rfl
    rw [happ]
    refine ⟨le_trans h1 hmem.1, fun m hm1 hm2 => ?_⟩
    rcases lt_or_ge m d with hmd | hmd
    · exact lt_trans hmem.2 (h2 m hm1 hmd)
    · have : m ∉ {m : ℕ | d ≤ m ∧ alpha r m < alpha r d} := Nat.notMem_of_lt_sInf hm2
      simp only [Set.mem_setOf_eq, not_and, not_lt] at this
      exact lt_of_lt_of_le hmem.2 (this hmd)

theorem appr_step (hr : Irrational r) (hr0 : 0 < r) (n : ℕ) :
    appr r n < appr r (n + 1) ∧ alpha r (appr r (n + 1)) < alpha r (appr r n) := by
  obtain ⟨h1, -⟩ := appr_spec hr hr0 n
  set d := appr r n
  obtain ⟨h1', h2'⟩ := appr_spec hr hr0 (n + 1)
  have hpos := alpha_pos hr hr0 d h1
  have hne : ({m : ℕ | d ≤ m ∧ alpha r m < alpha r d} : Set ℕ).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    have happ : appr r (n + 1) = sInf {m : ℕ | d ≤ m ∧ alpha r m < alpha r d} := rfl
    rw [hc, Nat.sInf_empty] at happ
    omega
  have hmem := Nat.sInf_mem hne
  have happ : appr r (n + 1) = sInf {m : ℕ | d ≤ m ∧ alpha r m < alpha r d} := rfl
  rw [← happ] at hmem
  refine ⟨lt_of_le_of_ne hmem.1 ?_, hmem.2⟩
  intro h
  rw [← h] at hmem
  exact lt_irrefl _ hmem.2

theorem pmin (hr : Irrational r) (hr0 : 0 < r) (K : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ e : ℕ, 1 ≤ e → e < K → c ≤ e * alpha r e := by
  induction K with
  | zero => exact ⟨1, one_pos, fun e _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ K ih =>
    obtain ⟨c, hc, h⟩ := ih
    by_cases hK : 1 ≤ K
    · have hp : 0 < (K : ℝ) * alpha r K := mul_pos (by exact_mod_cast hK) (alpha_pos hr hr0 K hK)
      refine ⟨min c (K * alpha r K), lt_min hc hp, fun e he1 he2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp he2 with h' | h'
      · exact (min_le_left _ _).trans (h e he1 h')
      · rw [h']; exact min_le_right _ _
    · refine ⟨c, hc, fun e he1 he2 => h e he1 (by omega)⟩

theorem gap (hr : Irrational r) (hr0 : 0 < r) (E : ℕ) (hE : 1 ≤ E) :
    ∃ D : ℕ, ∀ n, D ≤ appr r n → appr r n + E ≤ appr r (n + 1) := by
  obtain ⟨c, hc, hcE⟩ := pmin hr hr0 E
  set M := ⌈3 / c⌉₊ + 1
  obtain ⟨c', hc', hcM⟩ := pmin hr hr0 M
  refine ⟨max (max E 2) (⌈1 / c'⌉₊ + 1), fun n hn => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  set d := appr r n
  set d' := appr r (n + 1)
  obtain ⟨hlt, hal⟩ := appr_step hr hr0 n
  have hdE : E ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hd2 : 2 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hdc : ⌈1 / c'⌉₊ + 1 ≤ d := le_trans (le_max_right _ _) hn
  have hrec := (appr_spec hr hr0 n).2
  obtain ⟨m, hm1, hmd, hmal⟩ := dirichlet hr0 d hd2
  have hrm := hrec m hm1 hmd
  have he := hcE (d' - d) (by omega) (by omega)
  have hg := gap_ineq hr0 d d' (by omega) hlt
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm1
  have hd'2 : (d' : ℝ) ≤ 2 * d := by exact_mod_cast (by omega : d' ≤ 2 * d)
  have ha0 := alpha_nonneg (r := r) d'
  have ham0 := alpha_nonneg (r := r) m
  -- c ≤ 3 d alpha d < 3 d alpha m, and m alpha m * d ≤ 1
  have h1 : c ≤ 3 * d * alpha r d := by nlinarith
  have h2 : (m : ℝ) * alpha r m * d ≤ 1 := by
    rw [le_div_iff₀ hdp] at hmal; linarith
  have hrm' : alpha r d < alpha r m := hrm
  have h3a : c * m ≤ 3 * d * alpha r d * m := mul_le_mul_of_nonneg_right h1 hmp.le
  have h3b : 3 * d * alpha r d * m ≤ 3 * d * alpha r m * m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrm'.le (by positivity)) hmp.le
  have h3c : (3 : ℝ) * d * alpha r m * m = 3 * (m * alpha r m * d) := by ring
  have h3 : c * m ≤ 3 := by linarith
  have hmM : m < M := by
    have : (m : ℝ) ≤ 3 / c := by rw [le_div_iff₀ hc]; linarith
    have := Nat.le_ceil (3 / c)
    have : (m : ℝ) < M := by push_cast [M]; linarith
    exact_mod_cast this
  have h4 := hcM m hm1 hmM
  have h5 : c' * d ≤ 1 := by nlinarith
  have h6 : (d : ℝ) ≤ 1 / c' := by rw [le_div_iff₀ hc']; linarith
  have := Nat.le_ceil (1 / c')
  have : ((⌈1 / c'⌉₊ + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hdc
  push_cast at this
  linarith

theorem appr_mono (hr : Irrational r) (hr0 : 0 < r) : StrictMono (appr r) :=
  strictMono_nat_of_lt_succ fun n => (appr_step hr hr0 n).1

theorem count_bound (hr : Irrational r) (hr0 : 0 < r) (E : ℕ) (hE : 1 ≤ E) :
    ∃ n0 : ℕ, ∀ N : ℕ, (Set.range (appr r) ∩ Set.Icc 1 N).ncard ≤ n0 + N / E + 1 := by
  obtain ⟨D, hD⟩ := gap hr hr0 E hE
  have hmono := appr_mono hr hr0
  refine ⟨D, fun N => ?_⟩
  have hgrow : ∀ t, appr r D + t * E ≤ appr r (D + t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have := hD (D + t) (le_trans (hmono.id_le D) (hmono.monotone (by omega)))
      rw [← add_assoc]
      nlinarith
  have hsub : Set.range (appr r) ∩ Set.Icc 1 N ⊆
      ↑((Finset.range (D + N / E + 1)).image (appr r)) := by
    rintro _ ⟨⟨k, rfl⟩, -, hk⟩
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    refine ⟨k, ?_, rfl⟩
    by_contra hk'
    push Not at hk'
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right D (N / E + 1)) hk')
    have h1 := hgrow t
    have h2 : N / E < t := by omega
    have h3 : N < t * E := by
      rw [Nat.div_lt_iff_lt_mul (by omega)] at h2; linarith
    omega
  calc (Set.range (appr r) ∩ Set.Icc 1 N).ncard
      ≤ (↑((Finset.range (D + N / E + 1)).image (appr r)) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((Finset.range (D + N / E + 1)).image (appr r)).card := Set.ncard_coe_finset _
    _ ≤ (Finset.range (D + N / E + 1)).card := Finset.card_image_le
    _ = D + N / E + 1 := Finset.card_range _

theorem thin (hr : Irrational r) (hr0 : 0 < r) : IsThin (Set.range (appr r)) := by
  unfold IsThin
  apply Filter.Tendsto.limsup_eq
  rw [Metric.tendsto_atTop]
  intro ε hε
  set E := ⌈2 / ε⌉₊ + 1 with hEdef
  have hE1 : 1 ≤ E := by omega
  have hEp : (0 : ℝ) < E := by exact_mod_cast hE1
  have hEε : 1 / (E : ℝ) < ε / 2 := by
    have := Nat.le_ceil (2 / ε)
    have : (2 / ε) < E := by push_cast [hEdef]; linarith
    rw [div_lt_iff₀ hEp]
    rw [div_lt_iff₀ hε] at this
    linarith
  obtain ⟨n0, hn0⟩ := count_bound hr hr0 E hE1
  refine ⟨⌈2 * (n0 + 1) / ε⌉₊, fun n hn => ?_⟩
  have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hb := hn0 (n + 1)
  have hb' : (((Set.range (appr r) ∩ Set.Icc 1 (n + 1)).ncard : ℕ) : ℝ) ≤ n0 + (n + 1) / E + 1 := by
    have h1 : (((n + 1) / E : ℕ) : ℝ) ≤ ((n : ℝ) + 1) / E := by
      rw [le_div_iff₀ hEp]
      have := Nat.div_mul_le_self (n + 1) E
      exact_mod_cast this
    have : (((Set.range (appr r) ∩ Set.Icc 1 (n + 1)).ncard : ℕ) : ℝ) ≤ ((n0 + (n + 1) / E + 1 : ℕ) : ℝ) := by
      exact_mod_cast hb
    push_cast at this
    linarith
  have hnε : 2 * ((n0 : ℝ) + 1) / ε ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hnp]
  have e1 : ((n : ℝ) + 1) / E = ((n : ℝ) + 1) * (1 / E) := by ring
  rw [e1] at hb'
  have h2 : ((n : ℝ) + 1) * (1 / E) ≤ ((n : ℝ) + 1) * (ε / 2) :=
    mul_le_mul_of_nonneg_left hEε.le hnp.le
  rw [div_le_iff₀ hε] at hnε
  nlinarith

end HV12ar

open HV12ar in
theorem OMA.solution : type_of% @OMA.S_mo_445902.main := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hr : Irrational (Real.sqrt 2 - 1) := by
    have := irrational_sqrt_two.sub_natCast 1
    simpa using this
  have hr0 : 0 < Real.sqrt 2 - 1 := by nlinarith
  exact ⟨_, hr, thin hr hr0⟩
