import OMAStatements.S_mse_470527

/-!
# Reduction of mse-470527 to an irrationality measure bound for pi

The question asks whether the series of `tan n / n^2` converges. We prove that its partial sums
converge (in fact the series converges absolutely) from two inputs.

* `H1` (the arithmetic input, open in the classical literature): the irrationality measure of
  `pi` is less than `3`, in the explicit form `|pi - p/q| ≥ q^(-ν)` for some `ν < 3` and all large
  `q`. The best classical bound is about `7.1` (Zeilberger and Zudilin, 2020). The OpenAI preprint
  `The irrationality exponent of pi is 2` (24 September 2026) claims `ν = 2 + ε` for every `ε > 0`,
  with a Lean proof of that theorem in the openai/math repository; the same exponent statement is
  being formalized on this site as step `FlintCooksonHills.flint_hills_series_converges.R1.H1`,
  and any proof of it gives `H1` at once.
* `H2` (the analytic input, an elementary dyadic spacing lemma for an arbitrary real `α`): if
  `‖qα‖ ≥ c q^(1-ν)` for all `q ≥ 1` with `1 < ν < 3`, then `∑ 1/(q^2 ‖qα‖)` converges.

`main` carries the rest: the uniform bound for `pi` from `H1`, the transfer from `|sin N|` to
`‖mπ‖` with `m` the nearest multiple index of `N`, the identity `|tan n| · |sin 2n| = 2 sin^2 n`
(so `|tan n| / n^2 ≤ 8 / ((2n)^2 |sin 2n|)`, as in the Math.SE answer 5151538), absolute
convergence, and the passage to the partial sums over `[1, N]` of the formal target.

The transfer lemmas from `|sin N|` to `‖mπ‖` and the uniform lower bound are adapted from
`reductions/FlintCooksonHills.flint_hills_series_converges.R1.lean` on main.
-/

namespace OMA.R_mse_470527_R1

open Filter Topology

/-- The irrationality measure of `pi` is less than `3`, in explicit form. -/
def H1 : Prop :=
  ∃ ν : ℝ, ν < 3 ∧ ∃ Q : ℕ, ∀ (p : ℤ) (q : ℕ), Q ≤ q →
    (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|

/-- Dyadic spacing lemma: a uniform bound `‖qα‖ ≥ c q^(1-ν)` with `ν < 3` makes the series of
`1/(q^2 ‖qα‖)` converge, where `‖qα‖ = |qα - round(qα)|`. -/
def H2 : Prop :=
  ∀ α c ν : ℝ, 0 < c → 1 < ν → ν < 3 →
    (∀ q : ℕ, 0 < q →
      c * (q : ℝ) ^ (1 - ν) ≤ |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)|) →
    Summable (fun q : ℕ =>
      1 / ((q : ℝ) ^ 2 * |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)|))

theorem dist_mul_pos {α : ℝ} (hα : Irrational α) {q : ℕ}
    (hq : 0 < q) : 0 < |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)| := by
  exact abs_pos.mpr (sub_ne_zero.mpr ((hα.natCast_mul hq.ne').ne_int _))

theorem finite_relative_lower_bound (f g : ℕ → ℝ)
    (hf : ∀ n, 0 < f n) (hg : ∀ n, 0 < g n) (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ n < N, c * g n ≤ f n := by
  induction N with
  | zero => exact ⟨1, zero_lt_one, le_rfl, by simp⟩
  | succ N ih =>
    rcases ih with ⟨c, hc, hc1, hbound⟩
    refine ⟨min c (f N / g N), lt_min hc (div_pos (hf N) (hg N)),
      (min_le_left _ _).trans hc1, ?_⟩
    intro n hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hg n).le).trans (hbound n hn)
    · exact (le_div_iff₀ (hg n)).mp (min_le_right _ _)

theorem uniform_relative_lower_bound (f g : ℕ → ℝ)
    (hf : ∀ n, 0 < f n) (hg : ∀ n, 0 < g n)
    (htail : ∃ N : ℕ, ∀ n, N ≤ n → g n ≤ f n) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ n, c * g n ≤ f n := by
  rcases htail with ⟨N, hN⟩
  rcases finite_relative_lower_bound f g hf hg N with ⟨c, hc, hc1, hbound⟩
  refine ⟨c, hc, hc1, fun n => ?_⟩
  by_cases hn : n < N
  · exact hbound n hn
  · exact (mul_le_of_le_one_left (hg n).le hc1).trans (hN n (Nat.le_of_not_gt hn))

theorem dist_lower_bound {α ν : ℝ} {q : ℕ} (hq : 0 < q)
    (h : ∀ p : ℤ, (q : ℝ) ^ (-ν) ≤ |α - p / (q : ℝ)|) :
    (q : ℝ) ^ (1 - ν) ≤ |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hh := mul_le_mul_of_nonneg_left (h (round ((q : ℝ) * α))) hqR.le
  have heq : (q : ℝ) * |α - (round ((q : ℝ) * α) : ℝ) / q| =
      |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)| := by
    calc
      _ = |(q : ℝ) * (α - (round ((q : ℝ) * α) : ℝ) / q)| := by
        rw [abs_mul, abs_of_pos hqR]
      _ = _ := by
        congr 1
        field_simp
  rw [heq] at hh
  simpa only [sub_eq_add_neg, Real.rpow_add hqR, Real.rpow_one] using hh

theorem uniform_dist_lower_bound {α ν : ℝ} (hα : Irrational α)
    (h : ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → 0 < q →
      ∀ p : ℤ, (q : ℝ) ^ (-ν) ≤ |α - p / (q : ℝ)|) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ q : ℕ, 0 < q →
      c * (q : ℝ) ^ (1 - ν) ≤ |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)| := by
  let f : ℕ → ℝ := fun n =>
    |((n + 1 : ℕ) : ℝ) * α - (round (((n + 1 : ℕ) : ℝ) * α) : ℝ)|
  let g : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) ^ (1 - ν)
  have hf : ∀ n, 0 < f n := fun n => dist_mul_pos hα (Nat.succ_pos n)
  have hg : ∀ n, 0 < g n := fun n => Real.rpow_pos_of_pos (by positivity) _
  have htail : ∃ N : ℕ, ∀ n, N ≤ n → g n ≤ f n := by
    rcases h with ⟨Q, hQ⟩
    exact ⟨Q, fun n hn => dist_lower_bound (Nat.succ_pos n)
      (hQ (n + 1) (Nat.le_trans hn (Nat.le_succ n)) (Nat.succ_pos n))⟩
  rcases uniform_relative_lower_bound f g hf hg htail with ⟨c, hc, hc1, hbound⟩
  refine ⟨c, hc, hc1, ?_⟩
  rintro (_ | q) hq
  · exact False.elim (Nat.not_lt_zero _ hq)
  · exact hbound q

theorem round_div_pi_nonneg (n : ℕ) : 0 ≤ round ((n : ℝ) / Real.pi) := by
  have h := sub_half_lt_round ((n : ℝ) / Real.pi)
  have hn : (0 : ℝ) ≤ (n : ℝ) / Real.pi := by positivity
  have hh : (-1 : ℝ) < (round ((n : ℝ) / Real.pi) : ℝ) := by linarith
  have : (-1 : ℤ) < round ((n : ℝ) / Real.pi) := by exact_mod_cast hh
  omega

theorem grp_cast (n : ℕ) :
    (((round ((n : ℝ) / Real.pi)).toNat : ℕ) : ℝ) = round ((n : ℝ) / Real.pi) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (round_div_pi_nonneg n)]

theorem grp_distance (n : ℕ) :
    |(n : ℝ) - ((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi| ≤ Real.pi / 2 := by
  have hh := mul_le_mul_of_nonneg_right (abs_sub_round ((n : ℝ) / Real.pi)) Real.pi_pos.le
  rw [grp_cast]
  calc
    |(n : ℝ) - (round ((n : ℝ) / Real.pi) : ℝ) * Real.pi| =
        |(n : ℝ) / Real.pi - (round ((n : ℝ) / Real.pi) : ℝ)| * Real.pi := by
      calc
        _ = |((n : ℝ) / Real.pi - (round ((n : ℝ) / Real.pi) : ℝ)) * Real.pi| := by
          congr 1
          field_simp
        _ = _ := by rw [abs_mul, abs_of_pos Real.pi_pos]
    _ ≤ Real.pi / 2 := by linarith

theorem grp_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (round ((n : ℝ) / Real.pi)).toNat := by
  have hh := grp_distance n
  have hlow := (abs_le.mp hh).2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra h
  have hz : (round ((n : ℝ) / Real.pi)).toNat = 0 := Nat.eq_zero_of_not_pos h
  rw [hz] at hlow
  norm_num at hlow
  linarith [Real.pi_lt_four]

theorem grp_lower {n : ℕ} (hn : 2 ≤ n) :
    Real.pi * ((round ((n : ℝ) / Real.pi)).toNat : ℝ) / 2 ≤ n := by
  have hh := (abs_le.mp (grp_distance n)).1
  have hq : (1 : ℝ) ≤ ((round ((n : ℝ) / Real.pi)).toNat : ℝ) := by
    exact_mod_cast grp_pos hn
  nlinarith [Real.pi_pos]

theorem abs_sin_lower_dist (n : ℕ) :
    (2 / Real.pi) * |((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi -
      (round (((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi) : ℝ)| ≤
      |Real.sin n| := by
  have hs := Real.mul_abs_le_abs_sin (grp_distance n)
  have hd := round_le (((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi) (n : ℤ)
  have heq : |Real.sin ((n : ℝ) - ((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi)| =
      |Real.sin n| := by
    rw [Real.sin_sub_nat_mul_pi, abs_mul, abs_pow]
    norm_num
  rw [heq] at hs
  have : |((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi -
      (round (((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi) : ℝ)| ≤
      |(n : ℝ) - ((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi| := by
    simpa only [Int.cast_natCast, abs_sub_comm] using hd
  exact (mul_le_mul_of_nonneg_left this (by positivity)).trans hs

theorem grp_residue_injective : Function.Injective
    (fun n : ℕ => ((round ((n : ℝ) / Real.pi)).toNat,
      (⟨n % 4, Nat.mod_lt n (by norm_num)⟩ : Fin 4))) := by
  intro a b hab
  have hg : (round ((a : ℝ) / Real.pi)).toNat = (round ((b : ℝ) / Real.pi)).toNat :=
    congrArg Prod.fst hab
  have hm : a % 4 = b % 4 := congrArg (fun x : ℕ × Fin 4 => (x.2 : ℕ)) hab
  have ha := abs_le.mp (grp_distance a)
  have hb := abs_le.mp (grp_distance b)
  rw [hg] at ha
  have habR : (a : ℝ) - b < 4 := by linarith [Real.pi_lt_four]
  have hbaR : (b : ℝ) - a < 4 := by linarith [Real.pi_lt_four]
  have habN : a < b + 4 := by exact_mod_cast (show (a : ℝ) < b + 4 by linarith)
  have hbaN : b < a + 4 := by exact_mod_cast (show (b : ℝ) < a + 4 by linarith)
  omega

/-- `|sin N|` is positive and controls `‖mπ‖` for the nearest multiple index `m` of `N`:
`1/(N^2 |sin N|) ≤ 2/(m^2 ‖mπ‖)`. -/
theorem sin_term_le_dist_term {n : ℕ} (hn : 2 ≤ n) :
    0 < |Real.sin n| ∧
    1 / ((n : ℝ) ^ 2 * |Real.sin n|) ≤
      2 / (((round ((n : ℝ) / Real.pi)).toNat : ℝ) ^ 2 *
        |((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi -
          (round (((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi) : ℝ)|) := by
  set m : ℕ := (round ((n : ℝ) / Real.pi)).toNat with hmdef
  set D : ℝ := |(m : ℝ) * Real.pi - (round ((m : ℝ) * Real.pi) : ℝ)| with hDdef
  have hqN : 0 < m := grp_pos hn
  have hq : (0 : ℝ) < m := by exact_mod_cast hqN
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < D := dist_mul_pos irrational_pi hqN
  have hlow : (2 / Real.pi) * D ≤ |Real.sin n| := abs_sin_lower_dist n
  have h2 : D ≤ 2 * |Real.sin n| := by
    have hp : 0 < Real.pi := Real.pi_pos
    have hm := (div_le_iff₀ hp).mp (show 2 * D / Real.pi ≤ |Real.sin n| by
      simpa only [div_mul_eq_mul_div] using hlow)
    nlinarith [Real.pi_lt_four]
  have hs : 0 < |Real.sin n| := by
    have : (0 : ℝ) < 2 / Real.pi * D := by positivity
    linarith
  refine ⟨hs, ?_⟩
  have hqle : (m : ℝ) ≤ n := by
    have h := grp_lower hn
    nlinarith [Real.pi_gt_three]
  have hsq := pow_le_pow_left₀ hq.le hqle 2
  have hp : (m : ℝ) ^ 2 * D ≤ 2 * ((n : ℝ) ^ 2 * |Real.sin n|) := by
    calc
      _ ≤ (m : ℝ) ^ 2 * (2 * |Real.sin n|) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (n : ℝ) ^ 2 * (2 * |Real.sin n|) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = _ := by ring
  exact (div_le_div_iff₀ (mul_pos (pow_pos hnR 2) hs)
    (mul_pos (pow_pos hq 2) hd)).mpr (by simpa using hp)

theorem summable_grp_comp {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hf : Summable f) :
    Summable (fun n : ℕ => f (round ((n : ℝ) / Real.pi)).toNat) := by
  have hp : Summable (fun p : ℕ × Fin 4 => f p.1) := by
    apply (summable_prod_of_nonneg (fun p => hf0 p.1)).mpr
    constructor
    · intro n
      exact Summable.of_finite
    · simpa using hf.mul_left 4
  exact hp.comp_injective grp_residue_injective

/-- From the series of `1/(q^2 ‖qπ‖)` to the series of `1/(N^2 |sin N|)`. -/
theorem sin_series_of_dist_summable
    (h : Summable (fun q : ℕ =>
      1 / ((q : ℝ) ^ 2 * |(q : ℝ) * Real.pi - (round ((q : ℝ) * Real.pi) : ℝ)|))) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 2 * |Real.sin n|)) := by
  have hh : Summable (fun q : ℕ =>
      2 / ((q : ℝ) ^ 2 * |(q : ℝ) * Real.pi - (round ((q : ℝ) * Real.pi) : ℝ)|)) := by
    simpa only [mul_one_div] using h.mul_left 2
  have hcomp := summable_grp_comp (fun q => by positivity) hh
  have htail := (summable_nat_add_iff 2).mpr hcomp
  apply (summable_nat_add_iff 2).mp
  exact Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => (sin_term_le_dist_term (show 2 ≤ n + 2 by omega)).2) htail

/-- `|tan n / n^2| ≤ 8 / ((2n)^2 |sin 2n|)` for every natural `n` (both sides vanish at `0`). -/
theorem tan_term_le (n : ℕ) :
    ‖Real.tan n / (n : ℝ) ^ 2‖ ≤
      8 * (1 / (((2 * n : ℕ) : ℝ) ^ 2 * |Real.sin ((2 * n : ℕ) : ℝ)|)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h2n : 2 ≤ 2 * n := by omega
  obtain ⟨hs, -⟩ := sin_term_le_dist_term h2n
  have hcast : (((2 * n : ℕ) : ℝ)) = 2 * (n : ℝ) := by push_cast; ring
  rw [hcast] at hs ⊢
  have hsin2 : Real.sin (2 * (n : ℝ)) = 2 * Real.sin n * Real.cos n := Real.sin_two_mul _
  have habs2 : |Real.sin (2 * (n : ℝ))| = 2 * |Real.sin n| * |Real.cos n| := by
    rw [hsin2, abs_mul, abs_mul, abs_two]
  have hc : 0 < |Real.cos n| := by
    rcases (abs_nonneg (Real.cos n)).lt_or_eq with h | h
    · exact h
    · rw [habs2, ← h, mul_zero] at hs
      exact absurd hs (lt_irrefl 0)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : |Real.sin n| ≤ 1 := Real.abs_sin_le_one _
  rw [Real.norm_eq_abs, abs_div, Real.tan_eq_sin_div_cos, abs_div, abs_pow, abs_of_pos hnR,
    habs2]
  have hsn0 : 0 ≤ |Real.sin n| := abs_nonneg _
  have hsp : 0 < |Real.sin n| := by
    rcases hsn0.lt_or_eq with h | h
    · exact h
    · rw [habs2, ← h, mul_zero, zero_mul] at hs
      exact absurd hs (lt_irrefl 0)
  have hA : 0 < |Real.cos n| * (n : ℝ) ^ 2 := mul_pos hc (pow_pos hnR 2)
  have hB : 0 < (2 * (n : ℝ)) ^ 2 * (2 * |Real.sin n| * |Real.cos n|) := by positivity
  rw [div_div, mul_one_div, div_le_div_iff₀ hA hB]
  have key : |Real.sin n| * |Real.sin n| ≤ 1 := by nlinarith
  nlinarith [mul_pos hc (pow_pos hnR 2)]

theorem main : H1 → H2 → type_of% @OMA.S_mse_470527.main := by
  intro h1 h2
  obtain ⟨ν, hν3, Q, hQ⟩ := h1
  set ν' : ℝ := max ν 2 with hν'
  have hν'3 : ν' < 3 := max_lt hν3 (by norm_num)
  have hν'1 : 1 < ν' := lt_of_lt_of_le (by norm_num) (le_max_right ν 2)
  -- the irrationality bound for pi with exponent ν'
  have hbound : ∃ Q' : ℕ, ∀ q : ℕ, Q' ≤ q → 0 < q →
      ∀ p : ℤ, (q : ℝ) ^ (-ν') ≤ |Real.pi - p / (q : ℝ)| := by
    refine ⟨Q, fun q hq hq0 p => ?_⟩
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    have hle : (q : ℝ) ^ (-ν') ≤ (q : ℝ) ^ (-ν) :=
      Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg (le_max_left ν 2))
    exact hle.trans (hQ p q hq)
  obtain ⟨c, hc, -, hlow⟩ := uniform_dist_lower_bound irrational_pi hbound
  have hdist := h2 Real.pi c ν' hc hν'1 hν'3 hlow
  have hsin := sin_series_of_dist_summable hdist
  -- the even subsequence
  have heven : Summable (fun n : ℕ =>
      1 / (((2 * n : ℕ) : ℝ) ^ 2 * |Real.sin ((2 * n : ℕ) : ℝ)|)) :=
    hsin.comp_injective (fun a b hab => by simpa using hab)
  have habs : Summable (fun n : ℕ => Real.tan n / (n : ℝ) ^ 2) :=
    Summable.of_norm_bounded (heven.mul_left 8) tan_term_le
  -- partial sums over [1, N]
  refine ⟨∑' n : ℕ, Real.tan n / (n : ℝ) ^ 2, ?_⟩
  have hrange := habs.hasSum.tendsto_sum_nat
  have hshift := hrange.comp (tendsto_add_atTop_nat 1)
  have heq : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, Real.tan n / (n : ℝ) ^ 2 =
      ∑ n ∈ Finset.range (N + 1), Real.tan n / (n : ℝ) ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ (n := N + 1)]
  simp only [Function.comp_def] at hshift
  simpa only [heq] using hshift

end OMA.R_mse_470527_R1
