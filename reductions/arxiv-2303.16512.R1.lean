import OMAStatements.S_arxiv_2303_16512

/-!
# Reduction of `arxiv-2303.16512` (Hook length biases and general linear partition inequalities)

Source conjectures: Ballantine, Burson, Craig, Folsom, and Wen (arXiv:2303.16512, Conjectures 7.2
and 7.3). Credit for statement: @faddat.

Both conjuncts of `OMA.S_arxiv_2303_16512.main` are proved in the literature:
* Conjecture 7.3 (divisibility `2 * m ∣ aStar (2 * m) n`) follows from Theorem 1.2(1) of
  Amdeberhan, Andrews, Ono, and Singh (Proc. AMS Ser. B 11 (2024), arXiv:2312.02933).
* Conjecture 7.2 (eventual bias `bStar t n ≤ aStar t n` and `aStar t n - bStar t n → ∞`)
  follows from Theorem 1.3 of Cossaboom (J. Number Theory 2025, arXiv:2406.18480).

This reduction splits `OMA.S_arxiv_2303_16512.main` into two proved literature hypotheses:
* `H1`: AAOS Theorem 1.2(1) and Cossaboom Theorem 1.3(1) for `aStar` (self-conjugate partitions).
* `H2`: Cossaboom Theorem 1.3(2) for `bStar` (partitions into distinct odd parts), with the
  limiting constant `2 * β*_t` expressed in its unified integral form.

What this reduction proves (completely sorry-free):
1. Equivalence of the unified integral form of `2 * β*_t` with Cossaboom's even/odd formulas
   (equations (5) and (6) of arXiv:2406.18480) and the change of variables
   `∫_0^∞ e^{-2(l+1)x} / (1 + e^{-2x})^c dx = (1/2) ∫_0^1 u^l / (1 + u)^c du`.
2. A short self-contained proof of Cossaboom's Theorem 1.3(3) (`β*_t < 1 / 2`, in fact the
   sharp bound `2 * β*_t ≤ log 2 < 1` for every `t ≥ 1`), replacing Sections 5 and 6 of
   arXiv:2406.18480 via the three-term recurrence
   `Q_m(v) = (1 - v) * Q_{m-2}(v) + v * Q_{m-3}(v)` for the transformed integrand polynomial.
3. Divergence `M(n) → +∞` of the Wright circle method main term
   `M(n) = 3^{1/4} / (2 π 2^{1/4} n^{1/4}) * exp(π √(n / 6))`.
4. Deduction of both conjuncts of `OMA.S_arxiv_2303_16512.main` from `H1` and `H2`.
-/

namespace OMA.R_arxiv_2303_16512_R1

/-- AAOS (2024) Theorem 1.2(1) and Cossaboom (2025) Theorem 1.3(1) for `aStar`:
Wright main-term asymptotic `aStar t n / M n → 1` for all `t ≥ 2`, and the exact even-hook
convolution identity `aStar (2 * m) n = 2 * m * ∑ j ∈ Icc 1 (n / (4 * m)), sc (n - 4 * m * j)`. -/
def H1 : Prop :=
  (∀ t : ℕ, 2 ≤ t →
    Filter.Tendsto
      (fun n : ℕ =>
        (OMA.S_arxiv_2303_16512.aStar t n : ℝ) /
          ((3 : ℝ) ^ ((1 : ℝ) / 4) /
            (2 * Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) *
            Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6))))
      Filter.atTop (nhds 1)) ∧
  (∀ n m : ℕ, 1 ≤ m →
    OMA.S_arxiv_2303_16512.aStar (2 * m) n =
      2 * m * ∑ j ∈ Finset.Icc 1 (n / (4 * m)),
        Nat.card {μ : YoungDiagram // μ.card = n - 4 * m * j ∧ μ.transpose = μ})

/-- Cossaboom (2025) Theorem 1.3(2) for `bStar`:
`bStar t n / M n → 2 * β*_t` for all `t ≥ 2`, where `2 * β*_t` is written as the unified
sum `∑ l ∈ Finset.range t, binom((t - 1 - l) / 2, l) * ∫_0^1 u^l / (1 + u)^((t - 1 - l) / 2 + 1) du`. -/
def H2 : Prop :=
  ∀ t : ℕ, 2 ≤ t →
    Filter.Tendsto
      (fun n : ℕ =>
        (OMA.S_arxiv_2303_16512.bStar t n : ℝ) /
          ((3 : ℝ) ^ ((1 : ℝ) / 4) /
            (2 * Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) *
            Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6))))
      Filter.atTop
      (nhds (∑ l ∈ Finset.range t,
        (((t - 1 - l) / 2).choose l : ℝ) *
          ∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1)))

/-- Splitting a finite sum over `Finset.range (2 * m)` into even and odd indices. -/
lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ l ∈ Finset.range (2 * m), f l =
      (∑ k ∈ Finset.range m, f (2 * k)) + ∑ k ∈ Finset.range m, f (2 * k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ac_rfl

/-- Three-term recurrence for the transformed integrand polynomial
`Q_m(v) = ∑_{l=0}^m binom(⌊(m - l)/2⌋, l) v^l (1 - v)^{⌊(m - l)/2⌋ - l}` for `m ≥ 3`. -/
lemma qPoly_recurrence (m : ℕ) (hm : 3 ≤ m) (v : ℝ) :
    (∑ l ∈ Finset.range (m + 1),
      (((m - l) / 2).choose l : ℝ) * v ^ l * (1 - v) ^ ((m - l) / 2 - l)) =
    (1 - v) * (∑ l ∈ Finset.range (m - 1),
      (((m - 2 - l) / 2).choose l : ℝ) * v ^ l * (1 - v) ^ ((m - 2 - l) / 2 - l)) +
    v * (∑ l ∈ Finset.range (m - 2),
      (((m - 3 - l) / 2).choose l : ℝ) * v ^ l * (1 - v) ^ ((m - 3 - l) / 2 - l)) := by
  have hm1 : m + 1 = (m - 1) + 2 := by omega
  have hm2 : m - 1 = (m - 2) + 1 := by omega
  have hdrop :
      (∑ l ∈ Finset.range (m + 1),
        (((m - l) / 2).choose l : ℝ) * v ^ l * (1 - v) ^ ((m - l) / 2 - l)) =
      ∑ l ∈ Finset.range (m - 1),
        (((m - l) / 2).choose l : ℝ) * v ^ l * (1 - v) ^ ((m - l) / 2 - l) := by
    rw [hm1, Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero1 : ((m - (m - 1)) / 2).choose (m - 1) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      omega
    have hzero2 : ((m - ((m - 1) + 1)) / 2).choose ((m - 1) + 1) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      omega
    simp [hzero1, hzero2]
  rw [hdrop, hm2, Finset.sum_range_succ', Finset.sum_range_succ']
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have h0 :
      (((m - 0) / 2).choose 0 : ℝ) * v ^ 0 * (1 - v) ^ ((m - 0) / 2 - 0) =
      (1 - v) * ((((m - 2 - 0) / 2).choose 0 : ℝ) * v ^ 0 * (1 - v) ^ ((m - 2 - 0) / 2 - 0)) := by
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul]
    have hdiv : m / 2 = (m - 2) / 2 + 1 := by omega
    rw [hdiv, pow_succ']
  have hsum :
      (∑ k ∈ Finset.range (m - 2),
        (((m - (k + 1)) / 2).choose (k + 1) : ℝ) * v ^ (k + 1) *
          (1 - v) ^ ((m - (k + 1)) / 2 - (k + 1))) =
      (∑ k ∈ Finset.range (m - 2),
        (1 - v) * ((((m - 2 - (k + 1)) / 2).choose (k + 1) : ℝ) * v ^ (k + 1) *
          (1 - v) ^ ((m - 2 - (k + 1)) / 2 - (k + 1)))) +
      (∑ k ∈ Finset.range (m - 2),
        v * ((((m - 3 - k) / 2).choose k : ℝ) * v ^ k * (1 - v) ^ ((m - 3 - k) / 2 - k))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < m - 2 := Finset.mem_range.mp hk
    set a := (m - 3 - k) / 2
    have h1 : (m - 2 - (k + 1)) / 2 = a := by
      have : m - 2 - (k + 1) = m - 3 - k := by omega
      rw [this]
    have h2 : (m - (k + 1)) / 2 = a + 1 := by omega
    rw [h1, h2]
    rcases lt_trichotomy a k with hlt | heq | hgt
    · have c1 : (a + 1).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have c2 : a.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have c3 : a.choose k = 0 := Nat.choose_eq_zero_of_lt hlt
      simp [c1, c2, c3]
    · rw [heq]
      have c2 : k.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul,
        c2, Nat.cast_zero, zero_mul, mul_zero, zero_add]
      rw [pow_succ']
    · have hle : k + 1 ≤ a := hgt
      have hsub1 : a + 1 - (k + 1) = a - k := by omega
      have hsub2 : a - k = (a - (k + 1)) + 1 := by omega
      rw [Nat.choose_succ_succ, Nat.cast_add, hsub1]
      have hp1 : (1 - v) ^ (a - k) = (1 - v) * (1 - v) ^ (a - (k + 1)) := by
        rw [hsub2, pow_succ']
      have hp2 : v ^ (k + 1) = v * v ^ k := pow_succ' v k
      rw [hp1, hp2]
      ring
  rw [h0, hsum]
  ring

/-- For all `m : ℕ` and `v ∈ [0, 1]`, `Q_m(v) ≤ 1`. -/
lemma qPoly_le_one (m : ℕ) (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (∑ l ∈ Finset.range (m + 1),
      (((m - l) / 2).choose l : ℝ) * v ^ l * (1 - v) ^ ((m - l) / 2 - l)) ≤ 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 =>
      simp
    | 1 =>
      simp [Finset.sum_range_succ]
    | 2 =>
      simp [Finset.sum_range_succ]
      linarith
    | n + 3 =>
      rw [qPoly_recurrence (n + 3) (by omega) v]
      have hsub1 : n + 3 - 1 = (n + 1) + 1 := by omega
      have hsub2 : n + 3 - 2 = n + 1 := by omega
      have hsub3 : n + 3 - 3 = n := by omega
      rw [hsub1, hsub2, hsub3]
      have ih1 := ih (n + 1) (by omega)
      have ih2 := ih n (by omega)
      have h1v : 0 ≤ 1 - v := by linarith
      nlinarith

/-- Pointwise rewrite of the unified integrand in terms of `Q_{t-1}(u / (1 + u)) / (1 + u)`. -/
lemma integrand_eq_qPoly (t : ℕ) (ht : 1 ≤ t) (u : ℝ) (hu : 0 ≤ u) :
    (∑ l ∈ Finset.range t,
      (((t - 1 - l) / 2).choose l : ℝ) * u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1)) =
    (∑ l ∈ Finset.range ((t - 1) + 1),
      ((((t - 1) - l) / 2).choose l : ℝ) * (u / (1 + u)) ^ l *
        (1 - u / (1 + u)) ^ (((t - 1) - l) / 2 - l)) / (1 + u) := by
  have ht1 : (t - 1) + 1 = t := by omega
  rw [ht1, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  set n := (t - 1 - l) / 2
  have hpos : (0 : ℝ) < 1 + u := by linarith
  have hne : (1 + u : ℝ) ≠ 0 := ne_of_gt hpos
  by_cases hle : l ≤ n
  · have h1m : (1 : ℝ) - u / (1 + u) = 1 / (1 + u) := by
      field_simp [hne]
      ring
    rw [h1m, div_pow, one_div_pow]
    have hpow : (1 + u) ^ l * (1 + u) ^ (n - l) * (1 + u) = (1 + u) ^ (n + 1) := by
      rw [← pow_add, ← pow_succ, Nat.add_sub_of_le hle]
    rw [← hpow]
    field_simp [hne]
  · have hc : n.choose l = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle)
    simp [hc]

/-- Sharp upper bound `2 * β*_t ≤ log 2` for every `t ≥ 1` (with equality at `t = 1, 2, 4`). -/
lemma two_betaStar_le_log_two (t : ℕ) (ht : 1 ≤ t) :
    (∑ l ∈ Finset.range t,
      (((t - 1 - l) / 2).choose l : ℝ) *
        ∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1)) ≤ Real.log 2 := by
  have hcont_term : ∀ l ∈ Finset.range t,
      ContinuousOn (fun u : ℝ =>
        (((t - 1 - l) / 2).choose l : ℝ) * (u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1)))
        (Set.Icc (0 : ℝ) 1) := by
    intro l _
    refine continuousOn_const.mul ((continuousOn_pow l).div ?_ ?_)
    · exact (continuousOn_const.add continuousOn_id).pow _
    · intro u hu
      exact pow_ne_zero _ (by linarith [hu.1])
  have hint_term : ∀ l ∈ Finset.range t,
      IntervalIntegrable (fun u : ℝ =>
        (((t - 1 - l) / 2).choose l : ℝ) * (u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1)))
        MeasureTheory.volume (0 : ℝ) 1 := by
    intro l hl
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hcont_term l hl
  have hsum_int :
      (∑ l ∈ Finset.range t,
        (((t - 1 - l) / 2).choose l : ℝ) *
          ∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1)) =
      ∫ u in (0 : ℝ)..1,
        ∑ l ∈ Finset.range t,
          (((t - 1 - l) / 2).choose l : ℝ) * u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1) := by
    calc
      (∑ l ∈ Finset.range t,
        (((t - 1 - l) / 2).choose l : ℝ) *
          ∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1))
          = ∑ l ∈ Finset.range t,
              ∫ u in (0 : ℝ)..1,
                (((t - 1 - l) / 2).choose l : ℝ) * (u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1)) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [intervalIntegral.integral_const_mul]
      _ = ∫ u in (0 : ℝ)..1,
            ∑ l ∈ Finset.range t,
              (((t - 1 - l) / 2).choose l : ℝ) * (u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1)) := by
            rw [← intervalIntegral.integral_finsetSum hint_term]
      _ = ∫ u in (0 : ℝ)..1,
            ∑ l ∈ Finset.range t,
              (((t - 1 - l) / 2).choose l : ℝ) * u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1) := by
            refine intervalIntegral.integral_congr fun u _ => ?_
            exact Finset.sum_congr rfl fun l _ => by ring
  rw [hsum_int]
  have hint_lhs :
      IntervalIntegrable (fun u : ℝ =>
        ∑ l ∈ Finset.range t,
          (((t - 1 - l) / 2).choose l : ℝ) * u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1))
        MeasureTheory.volume (0 : ℝ) 1 := by
    have hEq : (fun u : ℝ =>
        ∑ l ∈ Finset.range t,
          (((t - 1 - l) / 2).choose l : ℝ) * u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1)) =
      ∑ l ∈ Finset.range t, fun u : ℝ =>
        (((t - 1 - l) / 2).choose l : ℝ) * (u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1)) := by
      ext u
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hEq]
    exact IntervalIntegrable.sum (Finset.range t) hint_term
  have hcont_rhs : ContinuousOn (fun u : ℝ => (1 : ℝ) / (1 + u)) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun u hu => by linarith [hu.1])
  have hint_rhs :
      IntervalIntegrable (fun u : ℝ => (1 : ℝ) / (1 + u)) MeasureTheory.volume (0 : ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hcont_rhs
  have hmono :
      (∫ u in (0 : ℝ)..1,
        ∑ l ∈ Finset.range t,
          (((t - 1 - l) / 2).choose l : ℝ) * u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1)) ≤
      ∫ u in (0 : ℝ)..1, (1 : ℝ) / (1 + u) := by
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint_lhs hint_rhs ?_
    intro u hu
    rw [integrand_eq_qPoly t ht u hu.1]
    have hpos : (0 : ℝ) < 1 + u := by linarith [hu.1]
    have hv0 : 0 ≤ u / (1 + u) := div_nonneg hu.1 (le_of_lt hpos)
    have hv1 : u / (1 + u) ≤ 1 := by
      rw [div_le_one hpos]
      linarith
    exact div_le_div_of_nonneg_right (qPoly_le_one (t - 1) (u / (1 + u)) hv0 hv1) (le_of_lt hpos)
  have hlog : (∫ u in (0 : ℝ)..1, (1 : ℝ) / (1 + u)) = Real.log 2 := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 : ℝ) / (1 + u)) u := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hne : (1 + u : ℝ) ≠ 0 := by linarith [hu.1]
      have hd : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
      simpa [one_div] using hd.log hne
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs]
    norm_num
  linarith

/-- Cossaboom Theorem 1.3(3): `2 * β*_t < 1` (equivalently `β*_t < 1 / 2`) for every `t ≥ 1`. -/
lemma two_betaStar_lt_one (t : ℕ) (ht : 1 ≤ t) :
    (∑ l ∈ Finset.range t,
      (((t - 1 - l) / 2).choose l : ℝ) *
        ∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1)) < 1 := by
  have hlog_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
    have hexp := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  exact lt_of_le_of_lt (two_betaStar_le_log_two t ht) hlog_lt

/-- Change of variables `u = e^{-2x}` identifying Cossaboom's improper integral
`I(2(l + 1), c) = ∫_0^∞ e^{-2(l + 1) x} / (1 + e^{-2 x})^c dx` with `(1/2) ∫_0^1 u^l / (1 + u)^c du`. -/
lemma integral_Ioi_exp_eq_unit (l c : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(2 * (l + 1) : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ c) =
      (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ c := by
  set φ : ℝ → ℝ := fun x => Real.exp (-2 * x)
  have hφ_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (-2 * Real.exp (-2 * x)) (Set.Ioi 0) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -2 * y) (-2 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
    simpa [φ, mul_comm] using (h1.exp).hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := by
    intro x _ y _ hxy
    have : -2 * x = -2 * y := Real.exp_injective hxy
    linarith
  have hφ_image : φ '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : (0 : ℝ) < x := hx
      refine ⟨Real.exp_pos _, ?_⟩
      rw [Real.exp_lt_one_iff]
      linarith
    · rintro ⟨hu0, hu1⟩
      refine ⟨-Real.log u / 2, ?_, ?_⟩
      · change 0 < -Real.log u / 2
        have hlog : Real.log u < 0 := Real.log_neg hu0 hu1
        linarith
      · dsimp only [φ]
        have : -2 * (-Real.log u / 2) = Real.log u := by ring
        rw [this, Real.exp_log hu0]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f := φ)
    (f' := fun x : ℝ => -2 * Real.exp (-2 * x))
    (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hφ_deriv hφ_inj
    (fun u : ℝ => u ^ l / (1 + u) ^ c)
  rw [hφ_image] at hchg
  have hint_unit :
      (∫ u in Set.Ioo (0 : ℝ) 1, u ^ l / (1 + u) ^ c) =
      ∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ c := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hint_unit] at hchg
  have hrhs :
      (∫ x in Set.Ioi (0 : ℝ), |(-2 : ℝ) * Real.exp (-2 * x)| • (φ x ^ l / (1 + φ x) ^ c)) =
      2 * ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-(2 * (l + 1) : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ c := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    have hexp_pos : 0 < Real.exp (-2 * x) := Real.exp_pos _
    have habs : |(-2 : ℝ) * Real.exp (-2 * x)| = 2 * Real.exp (-2 * x) := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hexp_pos]
    rw [smul_eq_mul, habs]
    dsimp only [φ]
    have hpow : Real.exp (-2 * x) * Real.exp (-2 * x) ^ l = Real.exp (-(2 * (l + 1) : ℝ) * x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    calc
      2 * Real.exp (-2 * x) * (Real.exp (-2 * x) ^ l / (1 + Real.exp (-2 * x)) ^ c)
          = 2 * ((Real.exp (-2 * x) * Real.exp (-2 * x) ^ l) / (1 + Real.exp (-2 * x)) ^ c) := by
            ring
      _ = 2 * (Real.exp (-(2 * (l + 1) : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ c) := by
            rw [hpow]
  rw [hrhs] at hchg
  linarith

/-- Equivalence with Cossaboom equation (5) for even `t ≥ 2`. -/
lemma two_betaStar_eq_cossaboom_even (t : ℕ) (ht : 2 ≤ t) (heven : Even t) :
    (∑ l ∈ Finset.range t,
      (((t - 1 - l) / 2).choose l : ℝ) *
        ∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1)) =
    2 * ((∑ k ∈ Finset.range ((t - 4) / 6 + 1),
        (((t - 2 * k - 2) / 2).choose (2 * k + 1) : ℝ) *
          ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, u ^ (2 * k + 1) / (1 + u) ^ ((t - 2 * k) / 2))) +
      (∑ k ∈ Finset.range ((t - 2) / 6 + 1),
        (((t - 2 * k - 2) / 2).choose (2 * k) : ℝ) *
          ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, u ^ (2 * k) / (1 + u) ^ ((t - 2 * k) / 2)))) := by
  obtain ⟨m, rfl⟩ := heven
  have hpair :
      (∑ l ∈ Finset.range (m + m),
        (((m + m - 1 - l) / 2).choose l : ℝ) *
          ∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ ((m + m - 1 - l) / 2 + 1)) =
      (∑ k ∈ Finset.range m,
        (((m + m - 1 - (2 * k + 1)) / 2).choose (2 * k + 1) : ℝ) *
          ∫ u in (0 : ℝ)..1, u ^ (2 * k + 1) / (1 + u) ^ ((m + m - 1 - (2 * k + 1)) / 2 + 1)) +
      (∑ k ∈ Finset.range m,
        (((m + m - 1 - (2 * k)) / 2).choose (2 * k) : ℝ) *
          ∫ u in (0 : ℝ)..1, u ^ (2 * k) / (1 + u) ^ ((m + m - 1 - (2 * k)) / 2 + 1)) := by
    rw [← two_mul, sum_range_two_mul, add_comm]
  rw [hpair, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine (Finset.sum_subset (Finset.range_mono (by omega : (m + m - 4) / 6 + 1 ≤ m)) ?_).symm.trans ?_
    · intro k _ hnot
      have hk : (m + m - 4) / 6 + 1 ≤ k := by
        simpa [Finset.mem_range] using hnot
      have hc : ((m + m - 1 - (2 * k + 1)) / 2).choose (2 * k + 1) = 0 := by
        apply Nat.choose_eq_zero_of_lt
        omega
      rw [hc]
      simp
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < (m + m - 4) / 6 + 1 := Finset.mem_range.mp hk
      by_cases h4 : m + m < 4
      · have hc1 : ((m + m - 2 * k - 2) / 2).choose (2 * k + 1) = 0 := by
          apply Nat.choose_eq_zero_of_lt; omega
        have hc2 : ((m + m - 1 - (2 * k + 1)) / 2).choose (2 * k + 1) = 0 := by
          apply Nat.choose_eq_zero_of_lt; omega
        rw [hc1, hc2]
        simp
      · have h1 : (m + m - 1 - (2 * k + 1)) / 2 = (m + m - 2 * k - 2) / 2 := by omega
        have h2 : (m + m - 2 * k - 2) / 2 + 1 = (m + m - 2 * k) / 2 := by omega
        rw [h1, h2]
        ring
  · refine (Finset.sum_subset (Finset.range_mono (by omega : (m + m - 2) / 6 + 1 ≤ m)) ?_).symm.trans ?_
    · intro k _ hnot
      have hk : (m + m - 2) / 6 + 1 ≤ k := by
        simpa [Finset.mem_range] using hnot
      have hc : ((m + m - 1 - (2 * k)) / 2).choose (2 * k) = 0 := by
        apply Nat.choose_eq_zero_of_lt
        omega
      rw [hc]
      simp
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < (m + m - 2) / 6 + 1 := Finset.mem_range.mp hk
      have h1 : (m + m - 1 - (2 * k)) / 2 = (m + m - 2 * k - 2) / 2 := by omega
      have h2 : (m + m - 2 * k - 2) / 2 + 1 = (m + m - 2 * k) / 2 := by omega
      rw [h1, h2]
      ring

/-- Equivalence with Cossaboom equation (6) for odd `t ≥ 3`. -/
lemma two_betaStar_eq_cossaboom_odd (t : ℕ) (ht : 3 ≤ t) (hodd : Odd t) :
    (∑ l ∈ Finset.range t,
      (((t - 1 - l) / 2).choose l : ℝ) *
        ∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1)) =
    2 * ((∑ k ∈ Finset.range ((t - 1) / 6 + 1),
        (((t - 2 * k - 1) / 2).choose (2 * k) : ℝ) *
          ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, u ^ (2 * k) / (1 + u) ^ ((t - 2 * k + 1) / 2))) +
      (∑ k ∈ Finset.range ((t - 5) / 6 + 1),
        (((t - 2 * k - 3) / 2).choose (2 * k + 1) : ℝ) *
          ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, u ^ (2 * k + 1) / (1 + u) ^ ((t - 2 * k - 1) / 2)))) := by
  obtain ⟨m, rfl⟩ := hodd
  have hpair :
      (∑ l ∈ Finset.range (2 * m + 1),
        (((2 * m + 1 - 1 - l) / 2).choose l : ℝ) *
          ∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ ((2 * m + 1 - 1 - l) / 2 + 1)) =
      (∑ k ∈ Finset.range (m + 1),
        (((2 * m + 1 - 1 - (2 * k)) / 2).choose (2 * k) : ℝ) *
          ∫ u in (0 : ℝ)..1, u ^ (2 * k) / (1 + u) ^ ((2 * m + 1 - 1 - (2 * k)) / 2 + 1)) +
      (∑ k ∈ Finset.range m,
        (((2 * m + 1 - 1 - (2 * k + 1)) / 2).choose (2 * k + 1) : ℝ) *
          ∫ u in (0 : ℝ)..1, u ^ (2 * k + 1) / (1 + u) ^ ((2 * m + 1 - 1 - (2 * k + 1)) / 2 + 1)) := by
    rw [Finset.sum_range_succ, sum_range_two_mul, Finset.sum_range_succ]
    ring
  rw [hpair, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine (Finset.sum_subset (Finset.range_mono (by omega : (2 * m + 1 - 1) / 6 + 1 ≤ m + 1)) ?_).symm.trans ?_
    · intro k _ hnot
      have hk : (2 * m + 1 - 1) / 6 + 1 ≤ k := by
        simpa [Finset.mem_range] using hnot
      have hc : ((2 * m + 1 - 1 - (2 * k)) / 2).choose (2 * k) = 0 := by
        apply Nat.choose_eq_zero_of_lt
        omega
      rw [hc]
      simp
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < (2 * m + 1 - 1) / 6 + 1 := Finset.mem_range.mp hk
      have h1 : (2 * m + 1 - 1 - (2 * k)) / 2 = (2 * m + 1 - 2 * k - 1) / 2 := by omega
      have h2 : (2 * m + 1 - 2 * k - 1) / 2 + 1 = (2 * m + 1 - 2 * k + 1) / 2 := by omega
      rw [h1, h2]
      ring
  · refine (Finset.sum_subset (Finset.range_mono (by omega : (2 * m + 1 - 5) / 6 + 1 ≤ m)) ?_).symm.trans ?_
    · intro k _ hnot
      have hk : (2 * m + 1 - 5) / 6 + 1 ≤ k := by
        simpa [Finset.mem_range] using hnot
      have hc : ((2 * m + 1 - 1 - (2 * k + 1)) / 2).choose (2 * k + 1) = 0 := by
        apply Nat.choose_eq_zero_of_lt
        omega
      rw [hc]
      simp
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < (2 * m + 1 - 5) / 6 + 1 := Finset.mem_range.mp hk
      by_cases h5 : 2 * m + 1 < 5
      · have hc1 : ((2 * m + 1 - 2 * k - 3) / 2).choose (2 * k + 1) = 0 := by
          apply Nat.choose_eq_zero_of_lt; omega
        have hc2 : ((2 * m + 1 - 1 - (2 * k + 1)) / 2).choose (2 * k + 1) = 0 := by
          apply Nat.choose_eq_zero_of_lt; omega
        rw [hc1, hc2]
        simp
      · have h1 : (2 * m + 1 - 1 - (2 * k + 1)) / 2 = (2 * m + 1 - 2 * k - 3) / 2 := by omega
        have h2 : (2 * m + 1 - 2 * k - 3) / 2 + 1 = (2 * m + 1 - 2 * k - 1) / 2 := by omega
        rw [h1, h2]
        ring

/-- The Wright circle method main term `M(n)` tends to `+∞` as `n → ∞`. -/
lemma tendsto_M_atTop :
    Filter.Tendsto
      (fun n : ℕ =>
        (3 : ℝ) ^ ((1 : ℝ) / 4) /
          (2 * Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) *
          Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)))
      Filter.atTop Filter.atTop := by
  set C : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 4) / (2 * Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 4))
  have hC : 0 < C := by
    positivity
  have hK : 0 < C * (Real.pi ^ 2 / 12) := by
    positivity
  have hlower :
      Filter.Tendsto (fun n : ℕ => (C * (Real.pi ^ 2 / 12)) * Real.sqrt (n : ℝ))
        Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hK
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlower
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hsq_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have h4_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hn0 _
  have hx_nonneg : 0 ≤ Real.pi * Real.sqrt ((n : ℝ) / 6) := by positivity
  have hexp_ge :
      (Real.pi * Real.sqrt ((n : ℝ) / 6)) ^ 2 / 2 ≤
        Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) := by
    have hsum := Real.sum_le_exp_of_nonneg hx_nonneg 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, div_one, pow_one, zero_add] at hsum
    linarith
  have hx2 : (Real.pi * Real.sqrt ((n : ℝ) / 6)) ^ 2 / 2 = (Real.pi ^ 2 / 12) * (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) / 6)]
    ring
  have hexp_ge' : (Real.pi ^ 2 / 12) * (n : ℝ) ≤ Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) := by
    linarith
  have hrpow_le : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hdiv_ge :
      (Real.pi ^ 2 / 12) * Real.sqrt (n : ℝ) ≤
        Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) / (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hstep1 :
        (Real.pi ^ 2 / 12) * Real.sqrt (n : ℝ) =
          ((Real.pi ^ 2 / 12) * (n : ℝ)) / Real.sqrt (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn0)
      field_simp [ne_of_gt hsq_pos]
      linarith [hsq]
    rw [hstep1]
    calc
      ((Real.pi ^ 2 / 12) * (n : ℝ)) / Real.sqrt (n : ℝ)
          ≤ ((Real.pi ^ 2 / 12) * (n : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / 4) := by
            exact div_le_div_of_nonneg_left (by positivity) h4_pos hrpow_le
      _ ≤ Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) / (n : ℝ) ^ ((1 : ℝ) / 4) := by
            exact div_le_div_of_nonneg_right hexp_ge' (le_of_lt h4_pos)
  have hrew :
      (3 : ℝ) ^ ((1 : ℝ) / 4) /
          (2 * Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) *
          Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) =
      C * (Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) / (n : ℝ) ^ ((1 : ℝ) / 4)) := by
    dsimp only [C]
    ring
  rw [hrew]
  have := mul_le_mul_of_nonneg_left hdiv_ge (le_of_lt hC)
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_16512.main := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · intro t ht
    set M : ℕ → ℝ := fun n : ℕ =>
      (3 : ℝ) ^ ((1 : ℝ) / 4) /
        (2 * Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) *
        Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6))
    set L : ℝ := ∑ l ∈ Finset.range t,
      (((t - 1 - l) / 2).choose l : ℝ) *
        ∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1)
    have hL : L < 1 := two_betaStar_lt_one t (by omega)
    have hM_inf : Filter.Tendsto M Filter.atTop Filter.atTop := tendsto_M_atTop
    have hdiff_div :
        Filter.Tendsto
          (fun n : ℕ =>
            ((OMA.S_arxiv_2303_16512.aStar t n : ℝ) - (OMA.S_arxiv_2303_16512.bStar t n : ℝ)) / M n)
          Filter.atTop (nhds (1 - L)) := by
      have hsub := (h1.1 t ht).sub (h2 t ht)
      refine hsub.congr fun n => ?_
      exact (sub_div _ _ _).symm
    have hprod_inf :
        Filter.Tendsto
          (fun n : ℕ =>
            (((OMA.S_arxiv_2303_16512.aStar t n : ℝ) - (OMA.S_arxiv_2303_16512.bStar t n : ℝ)) /
              M n) * M n)
          Filter.atTop Filter.atTop :=
      Filter.Tendsto.pos_mul_atTop (sub_pos.mpr hL) hdiff_div hM_inf
    have hreal_inf :
        Filter.Tendsto
          (fun n : ℕ =>
            (OMA.S_arxiv_2303_16512.aStar t n : ℝ) - (OMA.S_arxiv_2303_16512.bStar t n : ℝ))
          Filter.atTop Filter.atTop := by
      refine hprod_inf.congr' ?_
      filter_upwards [hM_inf.eventually_gt_atTop (0 : ℝ)] with n hMn
      exact div_mul_cancel₀ _ (ne_of_gt hMn)
    have hint_inf :
        Filter.Tendsto
          (fun n : ℕ =>
            (OMA.S_arxiv_2303_16512.aStar t n : ℤ) - (OMA.S_arxiv_2303_16512.bStar t n : ℤ))
          Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop] at hreal_inf ⊢
      intro K
      filter_upwards [hreal_inf (K : ℝ)] with n hn
      have hle : (K : ℝ) ≤
          ((OMA.S_arxiv_2303_16512.aStar t n : ℤ) - (OMA.S_arxiv_2303_16512.bStar t n : ℤ) : ℝ) := by
        simpa using hn
      exact_mod_cast hle
    refine ⟨?_, hint_inf⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hint_inf) (0 : ℤ))
    refine ⟨N, fun n hn => ?_⟩
    have hge : (0 : ℤ) ≤
        (OMA.S_arxiv_2303_16512.aStar t n : ℤ) - (OMA.S_arxiv_2303_16512.bStar t n : ℤ) :=
      hN n (le_of_lt hn)
    omega
  · intro n m hm
    rw [h1.2 n m hm]
    exact dvd_mul_right _ _

end OMA.R_arxiv_2303_16512_R1
