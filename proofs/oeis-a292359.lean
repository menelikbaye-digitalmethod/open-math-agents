import OMAStatements.S_oeis_a292359
import Mathlib

namespace OMA.A292359Proof

open OMA.S_oeis_a292359 Filter Topology Asymptotics
open scoped BigOperators

/-! ### 1. Formal power series exponential `pexp` and exact factorization of `F` -/

theorem coeff_mul_eq_sum_range (A B : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (A * B) =
      ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j A * PowerSeries.coeff (n - j) B := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B) n

theorem coeff_pow_eq_zero_of_lt {A : PowerSeries ℝ} (h0 : PowerSeries.constantCoeff A = 0) :
    ∀ r n : ℕ, n < r → PowerSeries.coeff n (A ^ r) = 0
  | 0, _, h => by omega
  | r + 1, n, h => by
    rw [pow_succ, coeff_mul_eq_sum_range]
    apply Finset.sum_eq_zero
    intro j hj
    have hjn : j ≤ n := by have := Finset.mem_range.1 hj; omega
    by_cases hjn' : j = n
    · subst hjn'
      rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, h0, mul_zero]
    · have hjr : j < r := by omega
      rw [coeff_pow_eq_zero_of_lt h0 r j hjr, zero_mul]

/-- Formal power series exponential for series with zero constant term:
`coeff n (pexp A) = ∑_{r=0}^n coeff n (A^r) / r!`. -/
noncomputable def pexp (A : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n =>
    ∑ r ∈ Finset.range (n + 1), PowerSeries.coeff n (A ^ r) / (r.factorial : ℝ)

theorem coeff_pexp_eq_sum_range_of_ge {A : PowerSeries ℝ} (h0 : PowerSeries.constantCoeff A = 0)
    (n M : ℕ) (hM : n ≤ M) :
    PowerSeries.coeff n (pexp A) =
      ∑ r ∈ Finset.range (M + 1), PowerSeries.coeff n (A ^ r) / (r.factorial : ℝ) := by
  simp only [pexp, PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro r _ hr
  rw [Finset.mem_range] at hr
  have hnr : n < r := by omega
  rw [coeff_pow_eq_zero_of_lt h0 r n hnr, zero_div]

theorem constantCoeff_pexp (A : PowerSeries ℝ) : PowerSeries.constantCoeff (pexp A) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [pexp]

theorem pexp_zero : pexp 0 = 1 := by
  ext n
  simp only [pexp, PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]
    apply Finset.sum_eq_zero
    intro r _
    cases r with
    | zero => simp [PowerSeries.coeff_one]
    | succ r => simp [zero_pow (Nat.succ_ne_zero r)]

theorem pexp_add {A B : PowerSeries ℝ}
    (hA : PowerSeries.constantCoeff A = 0) (hB : PowerSeries.constantCoeff B = 0) :
    pexp (A + B) = pexp A * pexp B := by
  have hAB : PowerSeries.constantCoeff (A + B) = 0 := by simp [hA, hB]
  ext n
  rw [coeff_mul_eq_sum_range]
  -- Expand LHS using binomial theorem
  have hLHS : PowerSeries.coeff n (pexp (A + B)) =
      ∑ r ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (r + 1),
        PowerSeries.coeff n (A ^ i * B ^ (r - i)) / ((i.factorial : ℝ) * ((r - i).factorial : ℝ)) := by
    simp only [pexp, PowerSeries.coeff_mk]
    apply Finset.sum_congr rfl; intro r _
    rw [add_pow, map_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i hi
    have hir : i ≤ r := by have := Finset.mem_range.1 hi; omega
    rw [mul_comm (A ^ i * B ^ (r - i)), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    have hch : (r.choose i : ℝ) * (i.factorial : ℝ) * ((r - i).factorial : ℝ) = (r.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hir
    have h1 : (i.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((r - i).factorial : ℝ) ≠ 0 := by positivity
    have h3 : (r.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    rw [← hch]; ring
  -- Expand RHS over (i, j) with i ≤ n, j ≤ n
  have hRHS : (∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (pexp A) * PowerSeries.coeff (n - k) (pexp B)) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff n (A ^ i * B ^ j) / ((i.factorial : ℝ) * (j.factorial : ℝ)) := by
    have h1 : ∀ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (pexp A) * PowerSeries.coeff (n - k) (pexp B) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (PowerSeries.coeff k (A ^ i) * PowerSeries.coeff (n - k) (B ^ j)) /
            ((i.factorial : ℝ) * (j.factorial : ℝ)) := by
      intro k hk
      have hkn : k ≤ n := by have := Finset.mem_range.1 hk; omega
      rw [coeff_pexp_eq_sum_range_of_ge hA k n hkn,
        coeff_pexp_eq_sum_range_of_ge hB (n - k) n (by omega),
        Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_div, ← coeff_mul_eq_sum_range]
  -- Match triangle {(r, i) : i ≤ r ≤ n} with {(i, j) : i + j ≤ n} (rest vanishes!)
  rw [hLHS, hRHS]
  have hvanish : ∀ i j : ℕ, n < i + j → PowerSeries.coeff n (A ^ i * B ^ j) = 0 := by
    intro i j hij
    rw [coeff_mul_eq_sum_range]
    apply Finset.sum_eq_zero; intro k hk
    have hkn : k ≤ n := by have := Finset.mem_range.1 hk; omega
    by_cases hki : k < i
    · rw [coeff_pow_eq_zero_of_lt hA i k hki, zero_mul]
    · rw [coeff_pow_eq_zero_of_lt hB j (n - k) (by omega), mul_zero]
  have hRHS2 : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff n (A ^ i * B ^ j) / ((i.factorial : ℝ) * (j.factorial : ℝ))) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
        PowerSeries.coeff n (A ^ p.1 * B ^ p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hnot
    simp only [Finset.mem_filter, not_and, not_le] at hnot
    rw [hvanish p.1 p.2 (hnot hp), zero_div]
  rw [hRHS2]
  have hLHS2 : (∑ r ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (r + 1),
        PowerSeries.coeff n (A ^ i * B ^ (r - i)) / ((i.factorial : ℝ) * ((r - i).factorial : ℝ))) =
      ∑ q ∈ (Finset.range (n + 1)).sigma (fun r => Finset.range (r + 1)),
        PowerSeries.coeff n (A ^ q.2 * B ^ (q.1 - q.2)) / ((q.2.factorial : ℝ) * ((q.1 - q.2).factorial : ℝ)) :=
    (Finset.sum_sigma (Finset.range (n + 1)) (fun r => Finset.range (r + 1))
      (fun q => PowerSeries.coeff n (A ^ q.2 * B ^ (q.1 - q.2)) /
        ((q.2.factorial : ℝ) * ((q.1 - q.2).factorial : ℝ)))).symm
  rw [hLHS2]
  refine Finset.sum_bij (fun q _ => (q.2, q.1 - q.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    rcases Finset.mem_sigma.1 hq with ⟨hr, hi⟩
    rw [Finset.mem_range] at hr hi
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro q₁ hq₁ q₂ hq₂ heq
    rcases Finset.mem_sigma.1 hq₁ with ⟨hr₁, hi₁⟩
    rcases Finset.mem_sigma.1 hq₂ with ⟨hr₂, hi₂⟩
    rw [Finset.mem_range] at hr₁ hi₁ hr₂ hi₂
    have h1 : q₁.2 = q₂.2 := congrArg Prod.fst heq
    have h2 : q₁.1 - q₁.2 = q₂.1 - q₂.2 := congrArg Prod.snd heq
    cases q₁; cases q₂; dsimp at h1 h2 hr₁ hi₁ hr₂ hi₂
    have : ‹ℕ› = ‹ℕ› := rfl
    congr 1; omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    refine ⟨⟨p.1 + p.2, p.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 (by dsimp; omega), Finset.mem_range.2 (by dsimp; omega)⟩, ?_⟩
    exact Prod.ext rfl (by dsimp; omega)

theorem pexp_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℝ)
    (h0 : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 0) :
    pexp (∑ i ∈ s, f i) = ∏ i ∈ s, pexp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pexp_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : PowerSeries.constantCoeff (f a) = 0 := h0 a (Finset.mem_insert_self a s)
    have hs0 : PowerSeries.constantCoeff (∑ i ∈ s, f i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    rw [pexp_add ha0 hs0, ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))]

theorem pexp_X : pexp (PowerSeries.X : PowerSeries ℝ) = PowerSeries.exp ℝ := by
  ext n
  rw [PowerSeries.coeff_exp]
  simp only [pexp, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, map_div₀, map_one, map_natCast]
  rw [Finset.sum_eq_single n]
  · simp
  · intro r _ hr; simp [hr.symm]
  · intro hn; exact (hn (Finset.mem_range.2 (Nat.lt_succ_self n))).elim

theorem derivative_pexp {A : PowerSeries ℝ} (h0 : PowerSeries.constantCoeff A = 0) :
    PowerSeries.derivative ℝ (pexp A) = pexp A * PowerSeries.derivative ℝ A := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_pexp_eq_sum_range_of_ge h0 (n + 1) (n + 1) le_rfl]
  rw [Finset.sum_mul, Finset.sum_range_succ']
  have hzero : PowerSeries.coeff (n + 1) (A ^ 0) = 0 := by simp [PowerSeries.coeff_one]
  rw [hzero, zero_div, zero_mul, add_zero]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      PowerSeries.coeff (n + 1) (A ^ (r + 1)) / ((r + 1).factorial : ℝ) * ((n : ℝ) + 1) =
        PowerSeries.coeff n (A ^ r * PowerSeries.derivative ℝ A) / (r.factorial : ℝ) := by
    intro r _
    have hderiv := PowerSeries.derivative_pow A (r + 1)
    have hcoeff := congrArg (PowerSeries.coeff n) hderiv
    rw [PowerSeries.coeff_derivative] at hcoeff
    rw [Nat.add_sub_cancel, mul_assoc, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at hcoeff
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : (r.factorial : ℝ) ≠ 0 := by positivity
    calc PowerSeries.coeff (n + 1) (A ^ (r + 1)) / (((r : ℝ) + 1) * (r.factorial : ℝ)) * ((n : ℝ) + 1)
        = (PowerSeries.coeff (n + 1) (A ^ (r + 1)) * ((n : ℝ) + 1)) / (((r : ℝ) + 1) * (r.factorial : ℝ)) := by ring
      _ = (((r : ℝ) + 1) * PowerSeries.coeff n (A ^ r * PowerSeries.derivative ℝ A)) /
            (((r : ℝ) + 1) * (r.factorial : ℝ)) := by
          rw [hcoeff]; push_cast; ring
      _ = PowerSeries.coeff n (A ^ r * PowerSeries.derivative ℝ A) / (r.factorial : ℝ) := by
          field_simp
  rw [Finset.sum_congr rfl hterm]
  rw [coeff_mul_eq_sum_range]
  have hRHS : (∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff j (pexp A) * PowerSeries.coeff (n - j) (PowerSeries.derivative ℝ A)) =
      ∑ r ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (n + 1),
          PowerSeries.coeff j (A ^ r) * PowerSeries.coeff (n - j) (PowerSeries.derivative ℝ A)) / (r.factorial : ℝ) := by
    have h1 : ∀ j ∈ Finset.range (n + 1),
        PowerSeries.coeff j (pexp A) * PowerSeries.coeff (n - j) (PowerSeries.derivative ℝ A) =
        ∑ r ∈ Finset.range (n + 1),
          (PowerSeries.coeff j (A ^ r) * PowerSeries.coeff (n - j) (PowerSeries.derivative ℝ A)) / (r.factorial : ℝ) := by
      intro j hj
      have hjn : j ≤ n := by have := Finset.mem_range.1 hj; omega
      rw [coeff_pexp_eq_sum_range_of_ge h0 j n hjn, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_div]
  rw [hRHS]
  apply Finset.sum_congr rfl; intro r _
  rw [coeff_mul_eq_sum_range]

theorem eq_C_of_derivative_eq_zero {f : PowerSeries ℝ}
    (hd : PowerSeries.derivative ℝ f = 0) :
    f = PowerSeries.C (PowerSeries.constantCoeff f) := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n)]
    have h := congrArg (PowerSeries.coeff n) hd
    rw [PowerSeries.coeff_derivative, map_zero] at h
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.1 h).resolve_right hne

/-- Formal logarithm `L k = log(1 - X^k / k) = -∑_{m≥1} X^(k*m) / (m * k^m)`. -/
noncomputable def L (k : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n =>
    if k ∣ n ∧ 0 < n then -(1 : ℝ) / (((n / k : ℕ) : ℝ) * (k : ℝ) ^ (n / k)) else 0

theorem constantCoeff_L (k : ℕ) : PowerSeries.constantCoeff (L k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [L]

theorem pexp_L (k : ℕ) (hk : 1 ≤ k) :
    pexp (L k) = 1 - PowerSeries.C (1 / (k : ℝ)) * (PowerSeries.X : PowerSeries ℝ) ^ k := by
  let Q : PowerSeries ℝ := 1 - PowerSeries.C (1 / (k : ℝ)) * (PowerSeries.X : PowerSeries ℝ) ^ k
  have hQ_deriv : PowerSeries.derivative ℝ Q = -(PowerSeries.X : PowerSeries ℝ) ^ (k - 1) := by
    ext n
    rw [PowerSeries.coeff_derivative]
    simp only [Q, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, map_neg]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    by_cases hn : n + 1 = k
    · have hn' : n = k - 1 := by omega
      have hne0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
      rw [if_neg hne0, if_pos hn, if_pos hn']
      have hcast : ((n : ℝ) + 1) = (k : ℝ) := by exact_mod_cast hn
      rw [zero_sub, mul_one, neg_mul, hcast]; field_simp
    · have hn' : n ≠ k - 1 := by omega
      simp [hn, hn']
  have hQ_mul_L : Q * PowerSeries.derivative ℝ (L k) = PowerSeries.derivative ℝ Q := by
    rw [hQ_deriv]
    ext n
    have hL_deriv : ∀ m : ℕ, PowerSeries.coeff m (PowerSeries.derivative ℝ (L k)) =
        if k ∣ (m + 1) then -(1 : ℝ) / (k : ℝ) ^ ((m + 1) / k - 1) else 0 := by
      intro m
      rw [PowerSeries.coeff_derivative]
      simp only [L, PowerSeries.coeff_mk]
      by_cases hdvd : k ∣ (m + 1)
      · rw [if_pos ⟨hdvd, Nat.succ_pos m⟩, if_pos hdvd]
        rcases hdvd with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by
          by_contra h0; push Not at h0
          have : q = 0 := by omega
          subst this; simp at hq
        have hdiv : (m + 1) / k = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
        rw [hdiv]
        have hm1 : ((m : ℝ) + 1) = (k : ℝ) * (q : ℝ) := by exact_mod_cast hq
        have hpow : (k : ℝ) ^ q = (k : ℝ) * (k : ℝ) ^ (q - 1) := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
        have hkq : (q : ℝ) ≠ 0 := by positivity
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        rw [hm1, hpow]
        field_simp
      · rw [if_neg (fun h => hdvd h.1), if_neg hdvd, zero_mul]
    rw [show Q * PowerSeries.derivative ℝ (L k) =
        PowerSeries.derivative ℝ (L k) -
          PowerSeries.C (1 / (k : ℝ)) * ((PowerSeries.X : PowerSeries ℝ) ^ k * PowerSeries.derivative ℝ (L k))
      by dsimp [Q]; ring]
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [map_neg, PowerSeries.coeff_X_pow]
    by_cases hnk : k ≤ n
    · rw [if_pos hnk, hL_deriv n, hL_deriv (n - k)]
      have hne : n ≠ k - 1 := by omega
      rw [if_neg hne, neg_zero]
      have hdvd_iff : k ∣ (n - k + 1) ↔ k ∣ (n + 1) := by
        have hsub : n - k + 1 + k = n + 1 := by omega
        constructor
        · intro ⟨q, hq⟩; refine ⟨q + 1, ?_⟩
          have : k * (q + 1) = k * q + k := by ring
          omega
        · intro ⟨q, hq⟩
          have hq1 : 1 ≤ q := by
            by_contra h0; push Not at h0
            have hq0 : q = 0 := by omega
            subst hq0; simp at hq
          refine ⟨q - 1, ?_⟩
          have : k * (q - 1) + k = k * q := by
            calc k * (q - 1) + k = k * ((q - 1) + 1) := by ring
              _ = k * q := by rw [Nat.sub_add_cancel hq1]
          omega
      by_cases hd : k ∣ (n + 1)
      · have hd' : k ∣ (n - k + 1) := hdvd_iff.2 hd
        rw [if_pos hd, if_pos hd']
        rcases hd' with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by
          by_contra h0; push Not at h0
          have hq0 : q = 0 := by omega
          subst hq0; simp at hq
        have h1 : (n - k + 1) / k = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
        have h2 : (n + 1) / k = q + 1 := by
          have hk1 : k * (q + 1) = k * q + k := by ring
          have : n + 1 = k * (q + 1) := by omega
          rw [this, Nat.mul_div_cancel_left (q + 1) (by omega)]
        rw [h1, h2, Nat.add_sub_cancel]
        have hpow : (k : ℝ) ^ q = (k : ℝ) * (k : ℝ) ^ (q - 1) := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
        rw [hpow]
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      · have hd' : ¬ k ∣ (n - k + 1) := fun h => hd (hdvd_iff.1 h)
        rw [if_neg hd, if_neg hd']; ring
    · rw [if_neg hnk, mul_zero, sub_zero, hL_deriv n]
      by_cases hn1 : n = k - 1
      · have hnk1 : n + 1 = k := by omega
        rw [if_pos hn1, hnk1, if_pos (dvd_refl k), Nat.div_self (by omega)]; simp
      · have hndvd : ¬ k ∣ (n + 1) := by
          intro ⟨q, hq⟩
          have hq1 : 1 ≤ q := by
            by_contra h0; push Not at h0
            have hq0 : q = 0 := by omega
            subst hq0; simp at hq
          have : k ≤ k * q := Nat.le_mul_of_pos_right k hq1
          omega
        rw [if_neg hn1, if_neg hndvd, neg_zero]
  have hneg0 : PowerSeries.constantCoeff (-L k) = 0 := by simp [constantCoeff_L]
  have hprod_deriv : PowerSeries.derivative ℝ (Q * pexp (-L k)) = 0 := by
    rw [Derivation.leibniz, derivative_pexp hneg0, map_neg]
    simp only [smul_eq_mul]
    rw [show Q * (pexp (-L k) * -PowerSeries.derivative ℝ (L k)) + pexp (-L k) * PowerSeries.derivative ℝ Q =
      pexp (-L k) * (PowerSeries.derivative ℝ Q - Q * PowerSeries.derivative ℝ (L k)) by ring]
    rw [hQ_mul_L, sub_self, mul_zero]
  have hconst : PowerSeries.constantCoeff (Q * pexp (-L k)) = 1 := by
    rw [map_mul, constantCoeff_pexp, mul_one]
    simp [Q, show k ≠ 0 by omega]
  have hinv : Q * pexp (-L k) = 1 := by
    have h := eq_C_of_derivative_eq_zero hprod_deriv
    rw [hconst, map_one] at h
    exact h
  have hmul : pexp (-L k) * pexp (L k) = 1 := by
    rw [← pexp_add hneg0 (constantCoeff_L k), neg_add_cancel, pexp_zero]
  calc pexp (L k) = 1 * pexp (L k) := (one_mul _).symm
    _ = (Q * pexp (-L k)) * pexp (L k) := by rw [hinv]
    _ = Q * (pexp (-L k) * pexp (L k)) := mul_assoc _ _ _
    _ = Q := by rw [hmul, mul_one]

theorem coeff_pow_congr {A B : PowerSeries ℝ} {n : ℕ}
    (h : ∀ j ≤ n, PowerSeries.coeff j A = PowerSeries.coeff j B) :
    ∀ r : ℕ, ∀ j ≤ n, PowerSeries.coeff j (A ^ r) = PowerSeries.coeff j (B ^ r)
  | 0, j, _ => rfl
  | r + 1, j, hj => by
    rw [pow_succ, pow_succ, coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
    apply Finset.sum_congr rfl; intro i hi
    have hij : i ≤ j := by have := Finset.mem_range.1 hi; omega
    rw [coeff_pow_congr h r i (by omega), h (j - i) (by omega)]

theorem coeff_pexp_congr {A B : PowerSeries ℝ} {n : ℕ}
    (h : ∀ j ≤ n, PowerSeries.coeff j A = PowerSeries.coeff j B) :
    PowerSeries.coeff n (pexp A) = PowerSeries.coeff n (pexp B) := by
  simp only [pexp, PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl; intro r _
  rw [coeff_pow_congr h r n le_rfl]

/-- Substitute `x ↦ x^2` in a formal power series. -/
noncomputable def substSq (A : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => if n % 2 = 0 then PowerSeries.coeff (n / 2) A else 0

theorem coeff_substSq (A : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (substSq A) = if n % 2 = 0 then PowerSeries.coeff (n / 2) A else 0 := by
  simp [substSq]

theorem substSq_mul (A B : PowerSeries ℝ) :
    substSq (A * B) = substSq A * substSq B := by
  ext n
  rw [coeff_substSq, coeff_mul_eq_sum_range (substSq A) (substSq B)]
  by_cases hn : n % 2 = 0
  · rw [if_pos hn, coeff_mul_eq_sum_range]
    have hsplit : (∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff j (substSq A) * PowerSeries.coeff (n - j) (substSq B)) =
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j % 2 = 0),
        PowerSeries.coeff j (substSq A) * PowerSeries.coeff (n - j) (substSq B) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro j _ hj
      simp only [Finset.mem_filter, not_and] at hj
      have hjodd : j % 2 ≠ 0 := by intro h; exact hj (by assumption) h
      rw [coeff_substSq, if_neg hjodd, zero_mul]
    rw [hsplit]
    refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩
    · intro j₁ _ j₂ _ heq; omega
    · intro j hj
      rcases Finset.mem_filter.1 hj with ⟨hjr, hj2⟩
      rw [Finset.mem_range] at hjr
      exact ⟨j / 2, Finset.mem_range.2 (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [coeff_substSq, coeff_substSq, if_pos (by omega), if_pos (by omega)]
      have h1 : (2 * j) / 2 = j := by omega
      have h2 : (n - 2 * j) / 2 = n / 2 - j := by omega
      rw [h1, h2]
  · rw [if_neg hn]
    symm
    apply Finset.sum_eq_zero; intro j hj
    have hjn : j ≤ n := by have := Finset.mem_range.1 hj; omega
    by_cases hj2 : j % 2 = 0
    · have hnj : (n - j) % 2 ≠ 0 := by omega
      rw [coeff_substSq B, if_neg hnj, mul_zero]
    · rw [coeff_substSq A, if_neg hj2, zero_mul]

theorem substSq_pow (A : PowerSeries ℝ) : ∀ r : ℕ, substSq (A ^ r) = (substSq A) ^ r
  | 0 => by
    ext n; rw [pow_zero, pow_zero, coeff_substSq, PowerSeries.coeff_one, PowerSeries.coeff_one]
    cases n with
    | zero => simp
    | succ m =>
      by_cases h : (m + 1) % 2 = 0
      · simp [h, show (m + 1) / 2 ≠ 0 by omega]
      · simp [h]
  | r + 1 => by rw [pow_succ, pow_succ, substSq_mul, substSq_pow A r]

theorem substSq_pexp (A : PowerSeries ℝ) (h0 : PowerSeries.constantCoeff A = 0) :
    substSq (pexp A) = pexp (substSq A) := by
  have h0' : PowerSeries.constantCoeff (substSq A) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_substSq]; simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
  ext n
  rw [coeff_substSq]
  by_cases hn : n % 2 = 0
  · rw [if_pos hn, coeff_pexp_eq_sum_range_of_ge h0 (n / 2) n (by omega)]
    simp only [pexp, PowerSeries.coeff_mk]
    apply Finset.sum_congr rfl; intro r _
    rw [← substSq_pow, coeff_substSq, if_pos hn]
  · rw [if_neg hn]
    simp only [pexp, PowerSeries.coeff_mk]
    symm; apply Finset.sum_eq_zero; intro r _
    rw [← substSq_pow, coeff_substSq, if_neg hn, zero_div]

/-- `W(y) = -(1/2) ∑_{k≥2} y^k / k^2`. -/
noncomputable def W : PowerSeries ℝ :=
  PowerSeries.mk fun k => if 2 ≤ k then -(1 : ℝ) / (2 * (k : ℝ) ^ 2) else 0

/-- `U(x) = ∑_{m≥3, k≥2} x^(k*m) / (m * k^m)`. -/
noncomputable def U : PowerSeries ℝ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ (Finset.Icc 2 n).filter (fun k => k ∣ n ∧ 3 ≤ n / k),
      (1 : ℝ) / (((n / k : ℕ) : ℝ) * (k : ℝ) ^ (n / k))

theorem constantCoeff_W : PowerSeries.constantCoeff W = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [W]

theorem constantCoeff_U : PowerSeries.constantCoeff U = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [U]

noncomputable def E2 : PowerSeries ℝ := substSq (pexp W)
noncomputable def E3 : PowerSeries ℝ := pexp (-U)
noncomputable def P : PowerSeries ℝ := (1 - PowerSeries.X) ^ 2 * PowerSeries.exp ℝ * E3
noncomputable def F : PowerSeries ℝ := P * E2

theorem a_eq_fact_coeff_F (n : ℕ) :
    (a n : ℝ) = (n.factorial : ℝ) * PowerSeries.coeff n F := by
  -- Step 1: relate polynomial product over ℚ to PowerSeries product over ℝ
  have hpoly_to_ps :
      ((∏ k ∈ Finset.Icc 1 n, (1 - Polynomial.C (1 / (k : ℚ)) * Polynomial.X ^ k)).coeff n : ℝ) =
        PowerSeries.coeff n (∏ k ∈ Finset.Icc 1 n,
          (1 - PowerSeries.C (1 / (k : ℝ)) * (PowerSeries.X : PowerSeries ℝ) ^ k)) := by
    have hmap : ∀ (s : Finset ℕ),
        ((∏ k ∈ s, (1 - Polynomial.C (1 / (k : ℚ)) * Polynomial.X ^ k)).coeff n : ℝ) =
          PowerSeries.coeff n (∏ k ∈ s,
            (1 - PowerSeries.C (1 / (k : ℝ)) * (PowerSeries.X : PowerSeries ℝ) ^ k)) := by
      intro s
      let φ : Polynomial ℚ →+* PowerSeries ℝ :=
        (Polynomial.coeToPowerSeries.ringHom (R := ℝ)).comp (Polynomial.mapRingHom (algebraMap ℚ ℝ))
      have hcoeff : ∀ p : Polynomial ℚ, PowerSeries.coeff n (φ p) = (p.coeff n : ℝ) := by
        intro p
        simp [φ, Polynomial.coeff_coe]
      rw [← hcoeff, map_prod]
      congr 1; apply Finset.prod_congr rfl; intro k _
      simp [φ]
    exact hmap (Finset.Icc 1 n)
  unfold a
  rw [Rat.cast_mul, Rat.cast_natCast, hpoly_to_ps]
  congr 1
  -- Step 2: rewrite product using pexp_L and compare coefficients up to n
  cases n with
  | zero =>
    simp [F, P, E2, E3, substSq, pexp, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_exp]
  | succ m =>
    have hsplit_prod :
        (∏ k ∈ Finset.Icc 1 (m + 1),
          (1 - PowerSeries.C (1 / (k : ℝ)) * (PowerSeries.X : PowerSeries ℝ) ^ k)) =
        (1 - PowerSeries.X) * ∏ k ∈ Finset.Icc 2 (m + 1), pexp (L k) := by
      have hIcc : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      congr 1
      · simp
      · apply Finset.prod_congr rfl; intro k hk
        rw [pexp_L k (by have := (Finset.mem_Icc.1 hk).1; omega)]
    rw [hsplit_prod, ← pexp_sum _ _ (fun k _ => constantCoeff_L k)]
    -- Compare coeff j of (∑_{k=2}^{m+1} L k) with (L 1 + X + substSq W - U) for all j ≤ m + 1
    let S_all : PowerSeries ℝ := L 1 + PowerSeries.X + substSq W - U
    have hcoeff_eq : ∀ j ≤ m + 1,
        PowerSeries.coeff j (∑ k ∈ Finset.Icc 2 (m + 1), L k) = PowerSeries.coeff j S_all := by
      intro j hj
      rw [map_sum]
      simp only [S_all, map_sub, map_add, coeff_substSq]
      cases j with
      | zero =>
        simp [L, W, U]
      | succ j' =>
        cases j' with
        | zero =>
          -- j = 1
          have hL0 : ∑ k ∈ Finset.Icc 2 (m + 1), PowerSeries.coeff 1 (L k) = 0 := by
            apply Finset.sum_eq_zero; intro k hk
            have hk2 : 2 ≤ k := (Finset.mem_Icc.1 hk).1
            simp only [L, PowerSeries.coeff_mk]
            rw [if_neg (by intro ⟨hdvd, _⟩; have := Nat.le_of_dvd (by omega) hdvd; omega)]
          rw [hL0]
          simp [L, U]
        | succ j'' =>
          -- j = j'' + 2 ≥ 2
          set j := j'' + 2
          have hj2 : 2 ≤ j := by omega
          have hL1 : PowerSeries.coeff j (L 1) = -(1 : ℝ) / (j : ℝ) := by
            simp [L, show 0 < j by omega]
          have hX : PowerSeries.coeff j (PowerSeries.X : PowerSeries ℝ) = 0 := by
            rw [PowerSeries.coeff_X, if_neg (by omega)]
          rw [hL1, hX, add_zero]
          -- Restrict sum on LHS to k ∈ Icc 2 j with k | j
          have hLHS_filt : (∑ k ∈ Finset.Icc 2 (m + 1), PowerSeries.coeff j (L k)) =
              ∑ k ∈ (Finset.Icc 2 j).filter (fun k => k ∣ j),
                -(1 : ℝ) / (((j / k : ℕ) : ℝ) * (k : ℝ) ^ (j / k)) := by
            have hsub : (Finset.Icc 2 j).filter (fun k => k ∣ j) ⊆ Finset.Icc 2 (m + 1) := by
              intro k hk
              have h1 := (Finset.mem_filter.1 hk).1
              simp only [Finset.mem_Icc] at h1 ⊢; omega
            rw [← Finset.sum_subset hsub]
            · apply Finset.sum_congr rfl; intro k hk
              have hd := (Finset.mem_filter.1 hk).2
              simp [L, hd, show 0 < j by omega]
            · intro k hk hnot
              simp only [L, PowerSeries.coeff_mk]
              rw [if_neg]
              intro ⟨hdvd, _⟩
              have hle : k ≤ j := Nat.le_of_dvd (by omega) hdvd
              have hge : 2 ≤ k := (Finset.mem_Icc.1 hk).1
              exact hnot (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hge, hle⟩, hdvd⟩)
          rw [hLHS_filt]
          -- Partition {k ∈ Icc 2 j | k | j} into j/k = 1, j/k = 2, and j/k ≥ 3
          let D := (Finset.Icc 2 j).filter (fun k => k ∣ j)
          have hpart1 : (∑ k ∈ D, -(1 : ℝ) / (((j / k : ℕ) : ℝ) * (k : ℝ) ^ (j / k))) =
              (∑ k ∈ D.filter (fun k => j / k = 1), -(1 : ℝ) / (((j / k : ℕ) : ℝ) * (k : ℝ) ^ (j / k))) +
              (∑ k ∈ D.filter (fun k => j / k = 2), -(1 : ℝ) / (((j / k : ℕ) : ℝ) * (k : ℝ) ^ (j / k))) +
              (∑ k ∈ D.filter (fun k => 3 ≤ j / k), -(1 : ℝ) / (((j / k : ℕ) : ℝ) * (k : ℝ) ^ (j / k))) := by
            have hd1 : Disjoint (D.filter (fun k => j / k = 1)) (D.filter (fun k => j / k = 2)) :=
              Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
            have hd2 : Disjoint (D.filter (fun k => j / k = 1) ∪ D.filter (fun k => j / k = 2))
                (D.filter (fun k => 3 ≤ j / k)) := by
              rw [Finset.disjoint_left]; intro k hk1 hk2
              simp only [Finset.mem_union, Finset.mem_filter] at hk1 hk2
              omega
            rw [← Finset.sum_union hd1, ← Finset.sum_union hd2]
            congr 1; ext k
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hk
              have hle : k ≤ j := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).2
              have hpos : 0 < k := by have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1; omega
              have hq1 : 1 ≤ j / k := Nat.div_pos hle hpos
              by_cases h1 : j / k = 1
              · left; left; exact ⟨hk, h1⟩
              · by_cases h2 : j / k = 2
                · left; right; exact ⟨hk, h2⟩
                · right; exact ⟨hk, by omega⟩
            · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
          rw [hpart1]
          -- Term 1: j / k = 1 iff k = j
          have hT1 : (∑ k ∈ D.filter (fun k => j / k = 1),
              -(1 : ℝ) / (((j / k : ℕ) : ℝ) * (k : ℝ) ^ (j / k))) = -(1 : ℝ) / (j : ℝ) := by
            have hset : D.filter (fun k => j / k = 1) = {j} := by
              ext k; simp only [D, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨⟨_, _⟩, ⟨q, hq⟩⟩, hdiv⟩
                have hq1 : q = 1 := by
                  have : j / k = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
                  omega
                subst hq1; omega
              · rintro rfl; exact ⟨⟨⟨hj2, le_rfl⟩, dvd_refl j⟩, Nat.div_self (by omega)⟩
            rw [hset, Finset.sum_singleton, Nat.div_self (by omega)]; simp
          -- Term 2: j / k = 2 iff j % 2 = 0 ∧ 2 ≤ j / 2 ∧ k = j / 2
          have hT2 : (∑ k ∈ D.filter (fun k => j / k = 2),
              -(1 : ℝ) / (((j / k : ℕ) : ℝ) * (k : ℝ) ^ (j / k))) =
              if j % 2 = 0 then PowerSeries.coeff (j / 2) W else 0 := by
            by_cases heven : j % 2 = 0
            · rw [if_pos heven]
              simp only [W, PowerSeries.coeff_mk]
              by_cases hhalf : 2 ≤ j / 2
              · rw [if_pos hhalf]
                have hset : D.filter (fun k => j / k = 2) = {j / 2} := by
                  ext k; simp only [D, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
                  constructor
                  · rintro ⟨⟨⟨hk2, _⟩, ⟨q, hq⟩⟩, hdiv⟩
                    have hq2 : q = 2 := by
                      have : j / k = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
                      omega
                    subst hq2; omega
                  · rintro rfl
                    refine ⟨⟨⟨hhalf, by omega⟩, ⟨2, by omega⟩⟩, ?_⟩
                    rw [show j / (j / 2) = ((j / 2) * 2) / (j / 2) by congr 1; omega]
                    exact Nat.mul_div_cancel_left 2 (by omega)
                rw [hset, Finset.sum_singleton]
                have hdiv2 : j / (j / 2) = 2 := by
                  rw [show j / (j / 2) = ((j / 2) * 2) / (j / 2) by congr 1; omega]
                  exact Nat.mul_div_cancel_left 2 (by omega)
                rw [hdiv2]; norm_num
              · rw [if_neg hhalf]
                have hset : D.filter (fun k => j / k = 2) = ∅ := by
                  ext k; simp only [D, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
                  rintro ⟨⟨⟨hk2, _⟩, ⟨q, hq⟩⟩, hdiv⟩
                  have hq2 : q = 2 := by
                    have : j / k = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
                    omega
                  subst hq2; omega
                rw [hset, Finset.sum_empty]
            · rw [if_neg heven]
              have hset : D.filter (fun k => j / k = 2) = ∅ := by
                ext k; simp only [D, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
                rintro ⟨⟨⟨hk2, _⟩, ⟨q, hq⟩⟩, hdiv⟩
                have hq2 : q = 2 := by
                  have : j / k = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
                  omega
                subst hq2; omega
              rw [hset, Finset.sum_empty]
          -- Term 3: j / k ≥ 3 gives -coeff j U
          have hT3 : (∑ k ∈ D.filter (fun k => 3 ≤ j / k),
              -(1 : ℝ) / (((j / k : ℕ) : ℝ) * (k : ℝ) ^ (j / k))) = -PowerSeries.coeff j U := by
            simp only [U, PowerSeries.coeff_mk, ← Finset.sum_neg_distrib]
            have hset : D.filter (fun k => 3 ≤ j / k) =
                (Finset.Icc 2 j).filter (fun k => k ∣ j ∧ 3 ≤ j / k) := by
              ext k; simp only [D, Finset.mem_filter]; tauto
            rw [hset]
            apply Finset.sum_congr rfl; intro k _; ring
          rw [hT1, hT2, hT3]; ring
    -- Apply coeff_mul_eq_sum_range and coeff_pexp_congr!
    have hF_eq : (1 - PowerSeries.X) * pexp S_all = F := by
      have h1 : PowerSeries.constantCoeff (L 1) = 0 := constantCoeff_L 1
      have h2 : PowerSeries.constantCoeff (PowerSeries.X : PowerSeries ℝ) = 0 := by simp
      have h3 : PowerSeries.constantCoeff (substSq W) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_substSq]
        simpa [PowerSeries.coeff_zero_eq_constantCoeff] using constantCoeff_W
      have h4 : PowerSeries.constantCoeff (-U) = 0 := by simp [constantCoeff_U]
      have hS : S_all = L 1 + PowerSeries.X + substSq W + (-U) := by dsimp [S_all]; ring
      rw [hS, pexp_add (by simp [h1, h2, h3]) h4, pexp_add (by simp [h1, h2]) h3,
        pexp_add h1 h2, pexp_L 1 le_rfl, pexp_X, ← substSq_pexp W constantCoeff_W]
      simp only [Nat.cast_one, div_one, map_one, pow_one, one_mul]
      dsimp [F, P, E2, E3]
      ring
    rw [← hF_eq, coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
    apply Finset.sum_congr rfl; intro j hj
    have hjm : j ≤ m + 1 := by have := Finset.mem_range.1 hj; omega
    congr 1
    exact coeff_pexp_congr (fun i hi => hcoeff_eq i (by omega))

/-! ### 2. Elementary `B₂` and `B₃` Banach-algebra bounds, Cauchy product, and evaluation -/

theorem sum_inv_sq_le_two (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with
    | zero => norm_num
    | succ M =>
      -- Prove stronger bound ≤ 2 - 1 / (M + 2)
      suffices h : ∀ K : ℕ, 1 ≤ K →
          ∑ j ∈ Finset.range K, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 - 1 / (K : ℝ) by
        have h1 := h (M + 2) (by omega)
        have hpos : (0 : ℝ) < 1 / ((M + 2 : ℕ) : ℝ) := by positivity
        linarith
      intro K hK
      induction K with
      | zero => omega
      | succ K ihK =>
        cases K with
        | zero => norm_num
        | succ K' =>
          rw [Finset.sum_range_succ]
          have hprev := ihK (by omega)
          have hstep : (1 : ℝ) / ((K' + 1 + 1 : ℕ) : ℝ) ^ 2 ≤
              1 / ((K' + 1 : ℕ) : ℝ) - 1 / ((K' + 1 + 1 : ℕ) : ℝ) := by
            have hp1 : (0 : ℝ) < ((K' + 1 : ℕ) : ℝ) := by positivity
            have hp2 : (0 : ℝ) < ((K' + 1 + 1 : ℕ) : ℝ) := by positivity
            rw [div_sub_div _ _ (ne_of_gt hp1) (ne_of_gt hp2)]
            have hnum : (1 : ℝ) * ((K' + 1 + 1 : ℕ) : ℝ) - ((K' + 1 : ℕ) : ℝ) * 1 = 1 := by
              push_cast; ring
            rw [hnum]
            apply div_le_div_of_nonneg_left zero_le_one (by positivity)
            push_cast; nlinarith
          linarith

theorem sum_inv_cube_le_two (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3 ≤ 2 := by
  calc ∑ j ∈ Finset.range N, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3
      ≤ ∑ j ∈ Finset.range N, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
        apply Finset.sum_le_sum; intro j _
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        nlinarith
    _ ≤ 2 := sum_inv_sq_le_two N

theorem conv_B3 {a b : ℕ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ n, |a n| ≤ A / ((n + 1 : ℕ) : ℝ) ^ 3)
    (hb : ∀ n, |b n| ≤ B / ((n + 1 : ℕ) : ℝ) ^ 3) (n : ℕ) :
    |∑ j ∈ Finset.range (n + 1), a j * b (n - j)| ≤ 32 * A * B / ((n + 1 : ℕ) : ℝ) ^ 3 := by
  calc |∑ j ∈ Finset.range (n + 1), a j * b (n - j)|
      ≤ ∑ j ∈ Finset.range (n + 1), |a j * b (n - j)| := Finset.abs_sum_le_sum_abs _ _
    _ = (∑ j ∈ (Finset.range (n + 1)).filter (fun j => j ≤ n / 2), |a j| * |b (n - j)|) +
        (∑ j ∈ (Finset.range (n + 1)).filter (fun j => ¬ j ≤ n / 2), |a j| * |b (n - j)|) := by
        simp_rw [abs_mul]
        exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ (16 * A * B / ((n + 1 : ℕ) : ℝ) ^ 3) + (16 * A * B / ((n + 1 : ℕ) : ℝ) ^ 3) := by
        apply add_le_add
        · calc ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j ≤ n / 2), |a j| * |b (n - j)|
              ≤ ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j ≤ n / 2),
                  (A / ((j + 1 : ℕ) : ℝ) ^ 3) * (8 * B / ((n + 1 : ℕ) : ℝ) ^ 3) := by
                apply Finset.sum_le_sum; intro j hj
                have hjle : j ≤ n / 2 := (Finset.mem_filter.1 hj).2
                have hhalf : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n - j + 1 : ℕ) : ℝ) := by
                  have : n + 1 ≤ 2 * (n - j + 1) := by omega
                  exact_mod_cast this
                have hcube : ((n + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * ((n - j + 1 : ℕ) : ℝ) ^ 3 := by
                  calc ((n + 1 : ℕ) : ℝ) ^ 3 ≤ (2 * ((n - j + 1 : ℕ) : ℝ)) ^ 3 :=
                        pow_le_pow_left₀ (by positivity) hhalf 3
                    _ = 8 * ((n - j + 1 : ℕ) : ℝ) ^ 3 := by ring
                have hb' : |b (n - j)| ≤ 8 * B / ((n + 1 : ℕ) : ℝ) ^ 3 := by
                  calc |b (n - j)| ≤ B / ((n - j + 1 : ℕ) : ℝ) ^ 3 := hb (n - j)
                    _ = 8 * B / (8 * ((n - j + 1 : ℕ) : ℝ) ^ 3) := by field_simp
                    _ ≤ 8 * B / ((n + 1 : ℕ) : ℝ) ^ 3 :=
                        div_le_div_of_nonneg_left (by positivity) (by positivity) hcube
                exact mul_le_mul (ha j) hb' (abs_nonneg _) (by positivity)
            _ ≤ ∑ j ∈ Finset.range (n + 1),
                  (A / ((j + 1 : ℕ) : ℝ) ^ 3) * (8 * B / ((n + 1 : ℕ) : ℝ) ^ 3) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
            _ = (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3) *
                  (8 * A * B / ((n + 1 : ℕ) : ℝ) ^ 3) := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
            _ ≤ 2 * (8 * A * B / ((n + 1 : ℕ) : ℝ) ^ 3) :=
                mul_le_mul_of_nonneg_right (sum_inv_cube_le_two _) (by positivity)
            _ = 16 * A * B / ((n + 1 : ℕ) : ℝ) ^ 3 := by ring
        · calc ∑ j ∈ (Finset.range (n + 1)).filter (fun j => ¬ j ≤ n / 2), |a j| * |b (n - j)|
              ≤ ∑ j ∈ (Finset.range (n + 1)).filter (fun j => ¬ j ≤ n / 2),
                  (8 * A / ((n + 1 : ℕ) : ℝ) ^ 3) * (B / ((n - j + 1 : ℕ) : ℝ) ^ 3) := by
                apply Finset.sum_le_sum; intro j hj
                have hjgt : ¬ j ≤ n / 2 := (Finset.mem_filter.1 hj).2
                have hhalf : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by
                  have : n + 1 ≤ 2 * (j + 1) := by omega
                  exact_mod_cast this
                have hcube : ((n + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * ((j + 1 : ℕ) : ℝ) ^ 3 := by
                  calc ((n + 1 : ℕ) : ℝ) ^ 3 ≤ (2 * ((j + 1 : ℕ) : ℝ)) ^ 3 :=
                        pow_le_pow_left₀ (by positivity) hhalf 3
                    _ = 8 * ((j + 1 : ℕ) : ℝ) ^ 3 := by ring
                have ha' : |a j| ≤ 8 * A / ((n + 1 : ℕ) : ℝ) ^ 3 := by
                  calc |a j| ≤ A / ((j + 1 : ℕ) : ℝ) ^ 3 := ha j
                    _ = 8 * A / (8 * ((j + 1 : ℕ) : ℝ) ^ 3) := by field_simp
                    _ ≤ 8 * A / ((n + 1 : ℕ) : ℝ) ^ 3 :=
                        div_le_div_of_nonneg_left (by positivity) (by positivity) hcube
                exact mul_le_mul ha' (hb (n - j)) (abs_nonneg _) (by positivity)
            _ ≤ ∑ j ∈ Finset.range (n + 1),
                  (8 * A / ((n + 1 : ℕ) : ℝ) ^ 3) * (B / ((n - j + 1 : ℕ) : ℝ) ^ 3) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
            _ = (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / ((n - j + 1 : ℕ) : ℝ) ^ 3) *
                  (8 * A * B / ((n + 1 : ℕ) : ℝ) ^ 3) := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
            _ = (∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 3) *
                  (8 * A * B / ((n + 1 : ℕ) : ℝ) ^ 3) := by
                congr 1; exact Finset.sum_range_reflect (fun i => (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 3) (n + 1)
            _ ≤ 2 * (8 * A * B / ((n + 1 : ℕ) : ℝ) ^ 3) :=
                mul_le_mul_of_nonneg_right (sum_inv_cube_le_two _) (by positivity)
            _ = 16 * A * B / ((n + 1 : ℕ) : ℝ) ^ 3 := by ring
    _ = 32 * A * B / ((n + 1 : ℕ) : ℝ) ^ 3 := by ring

theorem conv_B2 {a b : ℕ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ n, |a n| ≤ A / ((n + 1 : ℕ) : ℝ) ^ 2)
    (hb : ∀ n, |b n| ≤ B / ((n + 1 : ℕ) : ℝ) ^ 2) (n : ℕ) :
    |∑ j ∈ Finset.range (n + 1), a j * b (n - j)| ≤ 16 * A * B / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  calc |∑ j ∈ Finset.range (n + 1), a j * b (n - j)|
      ≤ ∑ j ∈ Finset.range (n + 1), |a j * b (n - j)| := Finset.abs_sum_le_sum_abs _ _
    _ = (∑ j ∈ (Finset.range (n + 1)).filter (fun j => j ≤ n / 2), |a j| * |b (n - j)|) +
        (∑ j ∈ (Finset.range (n + 1)).filter (fun j => ¬ j ≤ n / 2), |a j| * |b (n - j)|) := by
        simp_rw [abs_mul]
        exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ (8 * A * B / ((n + 1 : ℕ) : ℝ) ^ 2) + (8 * A * B / ((n + 1 : ℕ) : ℝ) ^ 2) := by
        apply add_le_add
        · calc ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j ≤ n / 2), |a j| * |b (n - j)|
              ≤ ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j ≤ n / 2),
                  (A / ((j + 1 : ℕ) : ℝ) ^ 2) * (4 * B / ((n + 1 : ℕ) : ℝ) ^ 2) := by
                apply Finset.sum_le_sum; intro j hj
                have hjle : j ≤ n / 2 := (Finset.mem_filter.1 hj).2
                have hhalf : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n - j + 1 : ℕ) : ℝ) := by
                  have : n + 1 ≤ 2 * (n - j + 1) := by omega
                  exact_mod_cast this
                have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((n - j + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
                have hb' : |b (n - j)| ≤ 4 * B / ((n + 1 : ℕ) : ℝ) ^ 2 := by
                  calc |b (n - j)| ≤ B / ((n - j + 1 : ℕ) : ℝ) ^ 2 := hb (n - j)
                    _ = 4 * B / (4 * ((n - j + 1 : ℕ) : ℝ) ^ 2) := by field_simp
                    _ ≤ 4 * B / ((n + 1 : ℕ) : ℝ) ^ 2 :=
                        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
                exact mul_le_mul (ha j) hb' (abs_nonneg _) (by positivity)
            _ ≤ ∑ j ∈ Finset.range (n + 1),
                  (A / ((j + 1 : ℕ) : ℝ) ^ 2) * (4 * B / ((n + 1 : ℕ) : ℝ) ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
            _ = (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) *
                  (4 * A * B / ((n + 1 : ℕ) : ℝ) ^ 2) := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
            _ ≤ 2 * (4 * A * B / ((n + 1 : ℕ) : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right (sum_inv_sq_le_two _) (by positivity)
            _ = 8 * A * B / ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
        · calc ∑ j ∈ (Finset.range (n + 1)).filter (fun j => ¬ j ≤ n / 2), |a j| * |b (n - j)|
              ≤ ∑ j ∈ (Finset.range (n + 1)).filter (fun j => ¬ j ≤ n / 2),
                  (4 * A / ((n + 1 : ℕ) : ℝ) ^ 2) * (B / ((n - j + 1 : ℕ) : ℝ) ^ 2) := by
                apply Finset.sum_le_sum; intro j hj
                have hjgt : ¬ j ≤ n / 2 := (Finset.mem_filter.1 hj).2
                have hhalf : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by
                  have : n + 1 ≤ 2 * (j + 1) := by omega
                  exact_mod_cast this
                have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((j + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
                have ha' : |a j| ≤ 4 * A / ((n + 1 : ℕ) : ℝ) ^ 2 := by
                  calc |a j| ≤ A / ((j + 1 : ℕ) : ℝ) ^ 2 := ha j
                    _ = 4 * A / (4 * ((j + 1 : ℕ) : ℝ) ^ 2) := by field_simp
                    _ ≤ 4 * A / ((n + 1 : ℕ) : ℝ) ^ 2 :=
                        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
                exact mul_le_mul ha' (hb (n - j)) (abs_nonneg _) (by positivity)
            _ ≤ ∑ j ∈ Finset.range (n + 1),
                  (4 * A / ((n + 1 : ℕ) : ℝ) ^ 2) * (B / ((n - j + 1 : ℕ) : ℝ) ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
            _ = (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / ((n - j + 1 : ℕ) : ℝ) ^ 2) *
                  (4 * A * B / ((n + 1 : ℕ) : ℝ) ^ 2) := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
            _ = (∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) *
                  (4 * A * B / ((n + 1 : ℕ) : ℝ) ^ 2) := by
                congr 1; exact Finset.sum_range_reflect (fun i => (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) (n + 1)
            _ ≤ 2 * (4 * A * B / ((n + 1 : ℕ) : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right (sum_inv_sq_le_two _) (by positivity)
            _ = 8 * A * B / ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
    _ = 16 * A * B / ((n + 1 : ℕ) : ℝ) ^ 2 := by ring

theorem pow_B3 {A : PowerSeries ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ n, |PowerSeries.coeff n A| ≤ M / ((n + 1 : ℕ) : ℝ) ^ 3) :
    ∀ r : ℕ, 1 ≤ r → ∀ n, |PowerSeries.coeff n (A ^ r)| ≤ (32 * M) ^ r / ((n + 1 : ℕ) : ℝ) ^ 3
  | 0, hr, _ => by omega
  | 1, _, n => by
    rw [pow_one, pow_one]
    calc |PowerSeries.coeff n A| ≤ M / ((n + 1 : ℕ) : ℝ) ^ 3 := hA n
      _ ≤ 32 * M / ((n + 1 : ℕ) : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
  | r + 2, _, n => by
    rw [pow_succ, coeff_mul_eq_sum_range]
    have ih := pow_B3 hM hA (r + 1) (by omega)
    calc |∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j (A ^ (r + 1)) * PowerSeries.coeff (n - j) A|
        ≤ 32 * (32 * M) ^ (r + 1) * M / ((n + 1 : ℕ) : ℝ) ^ 3 :=
          conv_B3 (by positivity) hM ih hA n
      _ = (32 * M) ^ (r + 2) / ((n + 1 : ℕ) : ℝ) ^ 3 := by ring

theorem pow_B2 {A : PowerSeries ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ n, |PowerSeries.coeff n A| ≤ M / ((n + 1 : ℕ) : ℝ) ^ 2) :
    ∀ r : ℕ, 1 ≤ r → ∀ n, |PowerSeries.coeff n (A ^ r)| ≤ (16 * M) ^ r / ((n + 1 : ℕ) : ℝ) ^ 2
  | 0, hr, _ => by omega
  | 1, _, n => by
    rw [pow_one, pow_one]
    calc |PowerSeries.coeff n A| ≤ M / ((n + 1 : ℕ) : ℝ) ^ 2 := hA n
      _ ≤ 16 * M / ((n + 1 : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
  | r + 2, _, n => by
    rw [pow_succ, coeff_mul_eq_sum_range]
    have ih := pow_B2 hM hA (r + 1) (by omega)
    calc |∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j (A ^ (r + 1)) * PowerSeries.coeff (n - j) A|
        ≤ 16 * (16 * M) ^ (r + 1) * M / ((n + 1 : ℕ) : ℝ) ^ 2 :=
          conv_B2 (by positivity) hM ih hA n
      _ = (16 * M) ^ (r + 2) / ((n + 1 : ℕ) : ℝ) ^ 2 := by ring

theorem pexp_B3 {A : PowerSeries ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ n, |PowerSeries.coeff n A| ≤ M / ((n + 1 : ℕ) : ℝ) ^ 3) (n : ℕ) :
    |PowerSeries.coeff n (pexp A)| ≤ Real.exp (32 * M) / ((n + 1 : ℕ) : ℝ) ^ 3 := by
  simp only [pexp, PowerSeries.coeff_mk]
  have hhas : HasSum (fun r : ℕ => (32 * M) ^ r / (r.factorial : ℝ)) (Real.exp (32 * M)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (32 * M)
  calc |∑ r ∈ Finset.range (n + 1), PowerSeries.coeff n (A ^ r) / (r.factorial : ℝ)|
      ≤ ∑ r ∈ Finset.range (n + 1), |PowerSeries.coeff n (A ^ r) / (r.factorial : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range (n + 1), ((32 * M) ^ r / (r.factorial : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ 3 := by
        apply Finset.sum_le_sum; intro r _
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (r.factorial : ℝ))]
        cases r with
        | zero =>
          rw [pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, div_one,
            PowerSeries.coeff_one]
          cases n <;> (simp; try positivity)
        | succ r' =>
          calc |PowerSeries.coeff n (A ^ (r' + 1))| / ((r' + 1).factorial : ℝ)
              ≤ ((32 * M) ^ (r' + 1) / ((n + 1 : ℕ) : ℝ) ^ 3) / ((r' + 1).factorial : ℝ) :=
                div_le_div_of_nonneg_right (pow_B3 hM hA (r' + 1) (by omega) n) (by positivity)
            _ = ((32 * M) ^ (r' + 1) / ((r' + 1).factorial : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ 3 := by ring
    _ = (∑ r ∈ Finset.range (n + 1), (32 * M) ^ r / (r.factorial : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ 3 := by
        rw [Finset.sum_div]
    _ ≤ Real.exp (32 * M) / ((n + 1 : ℕ) : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right
          (sum_le_hasSum (Finset.range (n + 1)) (fun _ _ => by positivity) hhas) (by positivity)

theorem pexp_B2 {A : PowerSeries ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ n, |PowerSeries.coeff n A| ≤ M / ((n + 1 : ℕ) : ℝ) ^ 2) (n : ℕ) :
    |PowerSeries.coeff n (pexp A)| ≤ Real.exp (16 * M) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  simp only [pexp, PowerSeries.coeff_mk]
  have hhas : HasSum (fun r : ℕ => (16 * M) ^ r / (r.factorial : ℝ)) (Real.exp (16 * M)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (16 * M)
  calc |∑ r ∈ Finset.range (n + 1), PowerSeries.coeff n (A ^ r) / (r.factorial : ℝ)|
      ≤ ∑ r ∈ Finset.range (n + 1), |PowerSeries.coeff n (A ^ r) / (r.factorial : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range (n + 1), ((16 * M) ^ r / (r.factorial : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
        apply Finset.sum_le_sum; intro r _
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (r.factorial : ℝ))]
        cases r with
        | zero =>
          rw [pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, div_one,
            PowerSeries.coeff_one]
          cases n <;> (simp; try positivity)
        | succ r' =>
          calc |PowerSeries.coeff n (A ^ (r' + 1))| / ((r' + 1).factorial : ℝ)
              ≤ ((16 * M) ^ (r' + 1) / ((n + 1 : ℕ) : ℝ) ^ 2) / ((r' + 1).factorial : ℝ) :=
                div_le_div_of_nonneg_right (pow_B2 hM hA (r' + 1) (by omega) n) (by positivity)
            _ = ((16 * M) ^ (r' + 1) / ((r' + 1).factorial : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
    _ = (∑ r ∈ Finset.range (n + 1), (16 * M) ^ r / (r.factorial : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Finset.sum_div]
    _ ≤ Real.exp (16 * M) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right
          (sum_le_hasSum (Finset.range (n + 1)) (fun _ _ => by positivity) hhas) (by positivity)

theorem summable_of_B2 {a : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ n, |a n| ≤ M / ((n + 1 : ℕ) : ℝ) ^ 2) :
    Summable (fun n => |a n|) ∧ Summable a := by
  have hsum_abs : Summable (fun n => |a n|) := by
    refine summable_of_sum_range_le (fun _ => abs_nonneg _) (c := 2 * M) fun N => ?_
    calc ∑ j ∈ Finset.range N, |a j|
        ≤ ∑ j ∈ Finset.range N, M / ((j + 1 : ℕ) : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ => ha j
      _ = (∑ j ∈ Finset.range N, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) * M := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ 2 * M := mul_le_mul_of_nonneg_right (sum_inv_sq_le_two N) hM
  exact ⟨hsum_abs, hsum_abs.of_abs⟩

theorem summable_of_B2_sign {a : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ n, |a n| ≤ M / ((n + 1 : ℕ) : ℝ) ^ 2) (t : ℝ) (ht : |t| ≤ 1) :
    Summable (fun n => |a n * t ^ n|) ∧ Summable (fun n => a n * t ^ n) := by
  refine summable_of_B2 hM fun n => ?_
  rw [abs_mul, abs_pow]
  calc |a n| * |t| ^ n ≤ |a n| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg t) ht) (abs_nonneg _)
    _ = |a n| := mul_one _
    _ ≤ M / ((n + 1 : ℕ) : ℝ) ^ 2 := ha n

theorem abs_tsum_le {f : ℕ → ℝ} (hf : Summable (fun n => |f n|)) :
    |∑' n, f n| ≤ ∑' n, |f n| :=
  le_of_tendsto_of_tendsto hf.of_abs.hasSum.tendsto_sum_nat.abs hf.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N => Finset.abs_sum_le_sum_abs f (Finset.range N))

/-- Elementary Cauchy product for absolutely summable series on `ℕ`. -/
theorem tendsto_cauchy_product {a b : ℕ → ℝ}
    (ha : Summable (fun n => |a n|)) (hb : Summable (fun n => |b n|)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1), a j * b (n - j))
      atTop (𝓝 ((∑' i, a i) * (∑' j, b j))) := by
  have ha' : Summable a := ha.of_abs
  have hb' : Summable b := hb.of_abs
  have hprod : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, a i) * (∑ j ∈ Finset.range N, b j))
      atTop (𝓝 ((∑' i, a i) * (∑' j, b j))) :=
    ha'.hasSum.tendsto_sum_nat.mul hb'.hasSum.tendsto_sum_nat
  -- Show difference tends to 0
  have hdiff : Tendsto (fun N : ℕ =>
      (∑ i ∈ Finset.range N, a i) * (∑ j ∈ Finset.range N, b j) -
        ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1), a j * b (n - j)) atTop (𝓝 0) := by
    let Sa := ∑' i, |a i|
    let Sb := ∑' j, |b j|
    have htail_a : Tendsto (fun N : ℕ => ∑ i ∈ Finset.Ico (N / 2) N, |a i|) atTop (𝓝 0) := by
      have h1 := ha.hasSum.tendsto_sum_nat
      have h2 := h1.comp (Filter.tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩ :
        Tendsto (fun N : ℕ => N / 2) atTop atTop)
      have hsub := h1.sub h2
      rw [sub_self] at hsub
      refine hsub.congr fun N => ?_
      dsimp only [Function.comp_apply]
      have hsp : ∑ i ∈ Finset.range N, |a i| =
          (∑ i ∈ Finset.range (N / 2), |a i|) + ∑ i ∈ Finset.Ico (N / 2) N, |a i| := by
        rw [← Finset.sum_union (Finset.disjoint_left.2 fun x hx1 hx2 => by
          rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      linarith
    have htail_b : Tendsto (fun N : ℕ => ∑ j ∈ Finset.Ico (N / 2) N, |b j|) atTop (𝓝 0) := by
      have h1 := hb.hasSum.tendsto_sum_nat
      have h2 := h1.comp (Filter.tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩ :
        Tendsto (fun N : ℕ => N / 2) atTop atTop)
      have hsub := h1.sub h2
      rw [sub_self] at hsub
      refine hsub.congr fun N => ?_
      dsimp only [Function.comp_apply]
      have hsp : ∑ j ∈ Finset.range N, |b j| =
          (∑ j ∈ Finset.range (N / 2), |b j|) + ∑ j ∈ Finset.Ico (N / 2) N, |b j| := by
        rw [← Finset.sum_union (Finset.disjoint_left.2 fun x hx1 hx2 => by
          rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      linarith
    have hbound_lim : Tendsto (fun N : ℕ =>
        (∑ i ∈ Finset.Ico (N / 2) N, |a i|) * Sb + Sa * (∑ j ∈ Finset.Ico (N / 2) N, |b j|))
        atTop (𝓝 0) := by
      simpa using (htail_a.mul_const Sb).add (htail_b.const_mul Sa)
    refine squeeze_zero_norm (fun N => ?_) hbound_lim
    rw [Real.norm_eq_abs]
    -- Express the difference as sum over (i, j) ∈ range N × range N with N ≤ i + j
    have hrew_prod : (∑ i ∈ Finset.range N, a i) * (∑ j ∈ Finset.range N, b j) =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N, a p.1 * b p.2 := by
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
    have hrew_tri : (∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1), a j * b (n - j)) =
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N), a p.1 * b p.2 := by
      have hsig : (∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1), a j * b (n - j)) =
          ∑ q ∈ (Finset.range N).sigma (fun n => Finset.range (n + 1)), a q.2 * b (q.1 - q.2) :=
        (Finset.sum_sigma (Finset.range N) (fun n => Finset.range (n + 1)) (fun q => a q.2 * b (q.1 - q.2))).symm
      rw [hsig]
      refine Finset.sum_bij (fun q _ => (q.2, q.1 - q.2)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro q hq
        rcases Finset.mem_sigma.1 hq with ⟨hn, hj⟩
        rw [Finset.mem_range] at hn hj
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      · intro q₁ hq₁ q₂ hq₂ heq
        rcases Finset.mem_sigma.1 hq₁ with ⟨_, hj₁⟩
        rcases Finset.mem_sigma.1 hq₂ with ⟨_, hj₂⟩
        rw [Finset.mem_range] at hj₁ hj₂
        have h1 : q₁.2 = q₂.2 := congrArg Prod.fst heq
        have h2 : q₁.1 - q₁.2 = q₂.1 - q₂.2 := congrArg Prod.snd heq
        cases q₁; cases q₂; dsimp at h1 h2 hj₁ hj₂; congr 1; omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        exact ⟨⟨p.1 + p.2, p.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 (by dsimp; omega), Finset.mem_range.2 (by dsimp; omega)⟩,
          Prod.ext rfl (by dsimp; omega)⟩
    have hdiff_eq : (∑ i ∈ Finset.range N, a i) * (∑ j ∈ Finset.range N, b j) -
        ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1), a j * b (n - j) =
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ p.1 + p.2 < N), a p.1 * b p.2 := by
      rw [hrew_prod, hrew_tri, ← Finset.sum_filter_add_sum_filter_not (Finset.range N ×ˢ Finset.range N)
        (fun p => p.1 + p.2 < N)]
      ring
    rw [hdiff_eq]
    calc |∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ p.1 + p.2 < N), a p.1 * b p.2|
        ≤ ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ p.1 + p.2 < N), |a p.1| * |b p.2| := by
          exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _))
      _ ≤ ∑ p ∈ (Finset.Ico (N / 2) N ×ˢ Finset.range N) ∪ (Finset.range N ×ˢ Finset.Ico (N / 2) N),
            |a p.1| * |b p.2| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
            Finset.mem_Ico] at hp ⊢
          omega
      _ ≤ (∑ p ∈ Finset.Ico (N / 2) N ×ˢ Finset.range N, |a p.1| * |b p.2|) +
          (∑ p ∈ Finset.range N ×ˢ Finset.Ico (N / 2) N, |a p.1| * |b p.2|) := by
          have hui := Finset.sum_union_inter
            (s₁ := Finset.Ico (N / 2) N ×ˢ Finset.range N)
            (s₂ := Finset.range N ×ˢ Finset.Ico (N / 2) N)
            (f := fun p : ℕ × ℕ => |a p.1| * |b p.2|)
          have hnn : 0 ≤ ∑ p ∈ (Finset.Ico (N / 2) N ×ˢ Finset.range N) ∩ (Finset.range N ×ˢ Finset.Ico (N / 2) N),
              |a p.1| * |b p.2| := Finset.sum_nonneg fun _ _ => by positivity
          linarith
      _ = (∑ i ∈ Finset.Ico (N / 2) N, |a i|) * (∑ j ∈ Finset.range N, |b j|) +
          (∑ i ∈ Finset.range N, |a i|) * (∑ j ∈ Finset.Ico (N / 2) N, |b j|) := by
          rw [Finset.sum_product, Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
          congr 1 <;> (apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum])
      _ ≤ (∑ i ∈ Finset.Ico (N / 2) N, |a i|) * Sb + Sa * (∑ j ∈ Finset.Ico (N / 2) N, |b j|) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left
              (sum_le_hasSum (Finset.range N) (fun _ _ => abs_nonneg _) hb.hasSum)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          · exact mul_le_mul_of_nonneg_right
              (sum_le_hasSum (Finset.range N) (fun _ _ => abs_nonneg _) ha.hasSum)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hfin := hprod.sub hdiff
  rw [sub_zero] at hfin
  refine hfin.congr fun N => by ring

theorem tsum_mul_eval {A B : PowerSeries ℝ} {MA MB : ℝ} (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (hA : ∀ n, |PowerSeries.coeff n A| ≤ MA / ((n + 1 : ℕ) : ℝ) ^ 2)
    (hB : ∀ n, |PowerSeries.coeff n B| ≤ MB / ((n + 1 : ℕ) : ℝ) ^ 2)
    (t : ℝ) (ht : |t| ≤ 1) :
    (∑' n, PowerSeries.coeff n (A * B) * t ^ n) =
      (∑' n, PowerSeries.coeff n A * t ^ n) * (∑' n, PowerSeries.coeff n B * t ^ n) := by
  have hsA := summable_of_B2_sign hMA hA t ht
  have hsB := summable_of_B2_sign hMB hB t ht
  have hsAB := summable_of_B2_sign (a := fun n => PowerSeries.coeff n (A * B)) (by positivity : 0 ≤ 16 * MA * MB)
    (fun n => by rw [coeff_mul_eq_sum_range]; exact conv_B2 hMA hMB hA hB n) t ht
  have h1 := hsAB.2.hasSum.tendsto_sum_nat
  have h2 := tendsto_cauchy_product hsA.1 hsB.1
  have h2' : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, PowerSeries.coeff n (A * B) * t ^ n)
      atTop (𝓝 ((∑' i, PowerSeries.coeff i A * t ^ i) * (∑' j, PowerSeries.coeff j B * t ^ j))) := by
    refine h2.congr fun N => ?_
    apply Finset.sum_congr rfl; intro n _
    rw [coeff_mul_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j hj
    have hjn : j ≤ n := by have := Finset.mem_range.1 hj; omega
    rw [show t ^ n = t ^ j * t ^ (n - j) by rw [← pow_add, Nat.add_sub_of_le hjn]]
    ring
  exact tendsto_nhds_unique h1 h2'

theorem tsum_pow_eval {A : PowerSeries ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ n, |PowerSeries.coeff n A| ≤ M / ((n + 1 : ℕ) : ℝ) ^ 2)
    (t : ℝ) (ht : |t| ≤ 1) :
    ∀ r : ℕ, (∑' n, PowerSeries.coeff n (A ^ r) * t ^ n) = (∑' n, PowerSeries.coeff n A * t ^ n) ^ r
  | 0 => by
    rw [pow_zero, pow_zero]
    have h : (fun n => PowerSeries.coeff n (1 : PowerSeries ℝ) * t ^ n) = fun n => if n = 0 then 1 else 0 := by
      funext n; rw [PowerSeries.coeff_one]; cases n <;> simp
    rw [h, tsum_ite_eq]
  | 1 => by simp
  | r + 2 => by
    rw [pow_succ A (r + 1), pow_succ _ (r + 1), ← tsum_pow_eval hM hA t ht (r + 1)]
    exact tsum_mul_eval (by positivity) hM (pow_B2 hM hA (r + 1) (by omega)) hA t ht

theorem tsum_pexp_eval {A : PowerSeries ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h0 : PowerSeries.constantCoeff A = 0)
    (hA : ∀ n, |PowerSeries.coeff n A| ≤ M / ((n + 1 : ℕ) : ℝ) ^ 2)
    (t : ℝ) (ht : |t| ≤ 1) :
    (∑' n, PowerSeries.coeff n (pexp A) * t ^ n) =
      Real.exp (∑' n, PowerSeries.coeff n A * t ^ n) := by
  let S := ∑' n, PowerSeries.coeff n A * t ^ n
  have hsExp : Summable (fun n => PowerSeries.coeff n (pexp A) * t ^ n) :=
    (summable_of_B2_sign (by positivity) (pexp_B2 hM hA) t ht).2
  have h1 := hsExp.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, PowerSeries.coeff n (pexp A) * t ^ n)
      atTop (𝓝 (Real.exp S)) := by
    let C := 16 * M
    have hhasS : HasSum (fun r : ℕ => S ^ r / (r.factorial : ℝ)) (Real.exp S) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp S
    have hhasC : HasSum (fun r : ℕ => C ^ r / (r.factorial : ℝ)) (Real.exp C) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp C
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.1 hhasS.tendsto_sum_nat (ε / 3) (by positivity)
    obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.1 hhasC.tendsto_sum_nat (ε / 6) (by positivity)
    let R := max R₁ (max R₂ 1)
    have hS_close : |(∑ r ∈ Finset.range R, S ^ r / (r.factorial : ℝ)) - Real.exp S| < ε / 3 := by
      simpa [Real.dist_eq] using hR₁ R (le_max_left _ _)
    have hC_tail : ∀ K : ℕ, R ≤ K → ∑ r ∈ Finset.Ico R K, C ^ r / (r.factorial : ℝ) < ε / 6 := by
      intro K hRK
      have hle : ∑ r ∈ Finset.range K, C ^ r / (r.factorial : ℝ) ≤ Real.exp C :=
        sum_le_hasSum _ (fun _ _ => by positivity) hhasC
      have hcl : Real.exp C - ∑ r ∈ Finset.range R, C ^ r / (r.factorial : ℝ) < ε / 6 := by
        have hnn : 0 ≤ Real.exp C - ∑ r ∈ Finset.range R, C ^ r / (r.factorial : ℝ) :=
          sub_nonneg.2 (sum_le_hasSum _ (fun _ _ => by positivity) hhasC)
        have hcl' : |Real.exp C - ∑ r ∈ Finset.range R, C ^ r / (r.factorial : ℝ)| < ε / 6 := by
          simpa [Real.dist_eq, abs_sub_comm] using hR₂ R (le_trans (le_max_left _ _) (le_max_right _ _))
        rwa [abs_of_nonneg hnn] at hcl'
      have hsp : ∑ r ∈ Finset.range K, C ^ r / (r.factorial : ℝ) =
          (∑ r ∈ Finset.range R, C ^ r / (r.factorial : ℝ)) +
            ∑ r ∈ Finset.Ico R K, C ^ r / (r.factorial : ℝ) := by
        rw [← Finset.sum_union (Finset.disjoint_left.2 fun x hx1 hx2 => by
          rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      linarith
    -- Finite sum over r < R of partial sums over n < N converges to ∑_{r<R} S^r / r!
    have hPref : Tendsto (fun N : ℕ =>
        ∑ r ∈ Finset.range R, (∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n) / (r.factorial : ℝ))
        atTop (𝓝 (∑ r ∈ Finset.range R, S ^ r / (r.factorial : ℝ))) := by
      refine tendsto_finsetSum _ fun r _ => ?_
      have hsr : Summable (fun n => PowerSeries.coeff n (A ^ r) * t ^ n) := by
        cases r with
        | zero =>
          refine (summable_of_B2_sign zero_le_one (fun n => ?_) t ht).2
          rw [pow_zero, PowerSeries.coeff_one]; cases n <;> (simp; try positivity)
        | succ r' =>
          exact (summable_of_B2_sign (by positivity) (pow_B2 hM hA (r' + 1) (by omega)) t ht).2
      have hlim := hsr.hasSum.tendsto_sum_nat.div_const (r.factorial : ℝ)
      rwa [tsum_pow_eval hM hA t ht r] at hlim
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hPref (ε / 3) (by positivity)
    refine ⟨max N₀ R, fun N hN => ?_⟩
    have hNR : R ≤ N := le_trans (le_max_right _ _) hN
    have hNN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    -- Rewrite ∑_{n<N} coeff n (pexp A) t^n = ∑_{r<N} (∑_{n<N} coeff n (A^r) t^n) / r!
    have hswap : (∑ n ∈ Finset.range N, PowerSeries.coeff n (pexp A) * t ^ n) =
        ∑ r ∈ Finset.range N, (∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n) / (r.factorial : ℝ) := by
      have h1' : ∀ n ∈ Finset.range N,
          PowerSeries.coeff n (pexp A) * t ^ n =
          ∑ r ∈ Finset.range N, (PowerSeries.coeff n (A ^ r) * t ^ n) / (r.factorial : ℝ) := by
        intro n hn
        have hnN : n ≤ N - 1 := by have := Finset.mem_range.1 hn; omega
        have hN1 : N - 1 + 1 = N := by have := Finset.mem_range.1 hn; omega
        rw [coeff_pexp_eq_sum_range_of_ge h0 n (N - 1) hnN, hN1, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r _; ring
      rw [Finset.sum_congr rfl h1', Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.sum_div]
    have hsplit : (∑ r ∈ Finset.range N, (∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n) / (r.factorial : ℝ)) =
        (∑ r ∈ Finset.range R, (∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n) / (r.factorial : ℝ)) +
        (∑ r ∈ Finset.Ico R N, (∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n) / (r.factorial : ℝ)) := by
      rw [← Finset.sum_union (Finset.disjoint_left.2 fun x hx1 hx2 => by
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have htail_est : |∑ r ∈ Finset.Ico R N,
        (∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n) / (r.factorial : ℝ)| < ε / 3 := by
      calc |∑ r ∈ Finset.Ico R N, (∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n) / (r.factorial : ℝ)|
          ≤ ∑ r ∈ Finset.Ico R N, |(∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n) / (r.factorial : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.Ico R N, 2 * (C ^ r / (r.factorial : ℝ)) := by
            apply Finset.sum_le_sum; intro r hr
            have hr1 : 1 ≤ r := by
              have h1 := (Finset.mem_Ico.1 hr).1
              have h2 : 1 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
              omega
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (r.factorial : ℝ))]
            have hnum : |∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n| ≤ 2 * C ^ r := by
              calc |∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n|
                  ≤ ∑ n ∈ Finset.range N, |PowerSeries.coeff n (A ^ r)| * |t| ^ n :=
                    (Finset.abs_sum_le_sum_abs _ _).trans
                      (le_of_eq (Finset.sum_congr rfl fun _ _ => by rw [abs_mul, abs_pow]))
                _ ≤ ∑ n ∈ Finset.range N, C ^ r / ((n + 1 : ℕ) : ℝ) ^ 2 := by
                    apply Finset.sum_le_sum; intro n _
                    calc |PowerSeries.coeff n (A ^ r)| * |t| ^ n
                        ≤ |PowerSeries.coeff n (A ^ r)| * 1 :=
                          mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg t) ht) (abs_nonneg _)
                      _ = |PowerSeries.coeff n (A ^ r)| := mul_one _
                      _ ≤ C ^ r / ((n + 1 : ℕ) : ℝ) ^ 2 := pow_B2 hM hA r hr1 n
                _ = (∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) * C ^ r := by
                    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro n _; ring
                _ ≤ 2 * C ^ r := mul_le_mul_of_nonneg_right (sum_inv_sq_le_two N) (by positivity)
            calc |∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n| / (r.factorial : ℝ)
                ≤ (2 * C ^ r) / (r.factorial : ℝ) := div_le_div_of_nonneg_right hnum (by positivity)
              _ = 2 * (C ^ r / (r.factorial : ℝ)) := by ring
        _ = 2 * ∑ r ∈ Finset.Ico R N, C ^ r / (r.factorial : ℝ) := (Finset.mul_sum _ _ _).symm
        _ < 2 * (ε / 6) := mul_lt_mul_of_pos_left (hC_tail N hNR) (by norm_num)
        _ = ε / 3 := by ring
    have hpref_close : |(∑ r ∈ Finset.range R,
        (∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n) / (r.factorial : ℝ)) -
        ∑ r ∈ Finset.range R, S ^ r / (r.factorial : ℝ)| < ε / 3 := by
      simpa [Real.dist_eq] using hN₀ N hNN0
    rw [Real.dist_eq, hswap, hsplit]
    have htri := abs_add_le
      (((∑ r ∈ Finset.range R, (∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n) / (r.factorial : ℝ)) -
        ∑ r ∈ Finset.range R, S ^ r / (r.factorial : ℝ)) +
        ((∑ r ∈ Finset.range R, S ^ r / (r.factorial : ℝ)) - Real.exp S))
      (∑ r ∈ Finset.Ico R N, (∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n) / (r.factorial : ℝ))
    have htri2 := abs_add_le
      ((∑ r ∈ Finset.range R, (∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n) / (r.factorial : ℝ)) -
        ∑ r ∈ Finset.range R, S ^ r / (r.factorial : ℝ))
      ((∑ r ∈ Finset.range R, S ^ r / (r.factorial : ℝ)) - Real.exp S)
    have hrew : (∑ r ∈ Finset.range R, (∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n) / (r.factorial : ℝ)) +
        (∑ r ∈ Finset.Ico R N, (∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n) / (r.factorial : ℝ)) -
        Real.exp S =
      (((∑ r ∈ Finset.range R, (∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n) / (r.factorial : ℝ)) -
        ∑ r ∈ Finset.range R, S ^ r / (r.factorial : ℝ)) +
        ((∑ r ∈ Finset.range R, S ^ r / (r.factorial : ℝ)) - Real.exp S)) +
      (∑ r ∈ Finset.Ico R N, (∑ n ∈ Finset.range N, PowerSeries.coeff n (A ^ r) * t ^ n) / (r.factorial : ℝ)) := by ring
    rw [hrew]; linarith
  exact tendsto_nhds_unique h1 h2

/-! ### 3. `B₃` bounds on `U` and `P`, and exact evaluation `P(-1) * exp(W(1)) = 1` -/

theorem pow_two_ge_pow_four (m : ℕ) (hm : 5 ≤ m) : m ^ 4 ≤ 200 * 2 ^ (m - 3) := by
  -- Check m = 5..8 explicitly, then induct for m ≥ 8 using (m+1)^4 ≤ 2 * m^4
  have hge8 : ∀ k : ℕ, 8 ≤ k → k ^ 4 ≤ 200 * 2 ^ (k - 3) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hstep : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
        have h1 : 8 * k ^ 3 ≤ k ^ 4 := by
          calc 8 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right _ hk
            _ = k ^ 4 := by ring
        have h2 : 8 * k ^ 2 ≤ k ^ 3 := by
          calc 8 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk
            _ = k ^ 3 := by ring
        have h3 : 8 * k ≤ k ^ 2 := by nlinarith
        nlinarith
      have hpow : 2 ^ (k + 1 - 3) = 2 * 2 ^ (k - 3) := by
        rw [show k + 1 - 3 = (k - 3) + 1 by omega, pow_succ']
      rw [hpow]; linarith
  by_cases h8 : 8 ≤ m
  · exact hge8 m h8
  · interval_cases m <;> norm_num

theorem U_B3 (n : ℕ) : |PowerSeries.coeff n U| ≤ 840 / ((n + 1 : ℕ) : ℝ) ^ 3 := by
  simp only [U, PowerSeries.coeff_mk]
  have hnn : 0 ≤ ∑ k ∈ (Finset.Icc 2 n).filter (fun k => k ∣ n ∧ 3 ≤ n / k),
      (1 : ℝ) / (((n / k : ℕ) : ℝ) * (k : ℝ) ^ (n / k)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [abs_of_nonneg hnn]
  by_cases hn6 : n < 6
  · have hemp : (Finset.Icc 2 n).filter (fun k => k ∣ n ∧ 3 ≤ n / k) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hk2, _⟩, ⟨q, hq⟩, hdiv⟩
      have : n / k = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
      nlinarith
    rw [hemp, Finset.sum_empty]; positivity
  · push Not at hn6
    -- Reindex by m = n / k (so 3 ≤ m ≤ n, m | n, k = n / m ≥ 2)
    have hsum_le : (∑ k ∈ (Finset.Icc 2 n).filter (fun k => k ∣ n ∧ 3 ≤ n / k),
        (1 : ℝ) / (((n / k : ℕ) : ℝ) * (k : ℝ) ^ (n / k))) ≤ 420 / (n : ℝ) ^ 3 := by
      -- Map k ↦ n / k into Finset.Icc 3 n
      have hmap : (∑ k ∈ (Finset.Icc 2 n).filter (fun k => k ∣ n ∧ 3 ≤ n / k),
          (1 : ℝ) / (((n / k : ℕ) : ℝ) * (k : ℝ) ^ (n / k))) ≤
          (9 / (n : ℝ) ^ 3) + (11 / (n : ℝ) ^ 3) +
            ∑ m ∈ Finset.Icc 5 n, (200 : ℝ) / ((m : ℝ) ^ 2 * (n : ℝ) ^ 3) := by
        let S := (Finset.Icc 2 n).filter (fun k => k ∣ n ∧ 3 ≤ n / k)
        let S3 := S.filter (fun k => n / k = 3)
        let S4 := S.filter (fun k => n / k = 4)
        let S5 := S.filter (fun k => 5 ≤ n / k)
        have hpart : ∑ k ∈ S, (1 : ℝ) / (((n / k : ℕ) : ℝ) * (k : ℝ) ^ (n / k)) =
            (∑ k ∈ S3, (1 : ℝ) / (((n / k : ℕ) : ℝ) * (k : ℝ) ^ (n / k))) +
            (∑ k ∈ S4, (1 : ℝ) / (((n / k : ℕ) : ℝ) * (k : ℝ) ^ (n / k))) +
            (∑ k ∈ S5, (1 : ℝ) / (((n / k : ℕ) : ℝ) * (k : ℝ) ^ (n / k))) := by
          have hd1 : Disjoint S3 S4 := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
          have hd2 : Disjoint (S3 ∪ S4) S5 := by
            rw [Finset.disjoint_left]; intro k hk1 hk2
            simp only [S3, S4, S5, Finset.mem_union, Finset.mem_filter] at hk1 hk2; omega
          rw [← Finset.sum_union hd1, ← Finset.sum_union hd2]
          congr 1; ext k
          simp only [S3, S4, S5, S, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hk; have := hk.2.2; by_cases h3 : n / k = 3
            · left; left; exact ⟨hk, h3⟩
            · by_cases h4 : n / k = 4
              · left; right; exact ⟨hk, h4⟩
              · right; exact ⟨hk, by omega⟩
          · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
        rw [hpart]
        apply add_le_add
        · apply add_le_add
          · -- S3 has at most 1 element k = n / 3, giving 9 / n^3
            have hcard : S3.card ≤ 1 := Finset.card_le_one.2 fun k₁ hk₁ k₂ hk₂ => by
              simp only [S3, S, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
              rcases hk₁.1.2.1 with ⟨q₁, hq₁⟩; rcases hk₂.1.2.1 with ⟨q₂, hq₂⟩
              have h1 : q₁ = 3 := by
                have hd : n / k₁ = q₁ := by rw [hq₁, Nat.mul_div_cancel_left q₁ (by omega)]
                omega
              have h2 : q₂ = 3 := by
                have hd : n / k₂ = q₂ := by rw [hq₂, Nat.mul_div_cancel_left q₂ (by omega)]
                omega
              subst h1; subst h2; omega
            calc ∑ k ∈ S3, (1 : ℝ) / (((n / k : ℕ) : ℝ) * (k : ℝ) ^ (n / k))
                ≤ ∑ _k ∈ S3, 9 / (n : ℝ) ^ 3 := by
                  apply Finset.sum_le_sum; intro k hk
                  simp only [S3, S, Finset.mem_filter, Finset.mem_Icc] at hk
                  rcases hk.1.2.1 with ⟨q, hq⟩
                  have hq3 : q = 3 := by
                    have : n / k = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
                    omega
                  subst hq3
                  rw [hk.2]
                  have hn3 : (n : ℝ) = 3 * (k : ℝ) := by exact_mod_cast (by omega : n = 3 * k)
                  rw [hn3]; field_simp; ring_nf; rfl
              _ = (S3.card : ℝ) * (9 / (n : ℝ) ^ 3) := by simp
              _ ≤ 1 * (9 / (n : ℝ) ^ 3) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
              _ = 9 / (n : ℝ) ^ 3 := one_mul _
          · -- S4 has at most 1 element k = n / 4, giving 64 / n^4 ≤ 11 / n^3
            have hcard : S4.card ≤ 1 := Finset.card_le_one.2 fun k₁ hk₁ k₂ hk₂ => by
              simp only [S4, S, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
              rcases hk₁.1.2.1 with ⟨q₁, hq₁⟩; rcases hk₂.1.2.1 with ⟨q₂, hq₂⟩
              have h1 : q₁ = 4 := by
                have hd : n / k₁ = q₁ := by rw [hq₁, Nat.mul_div_cancel_left q₁ (by omega)]
                omega
              have h2 : q₂ = 4 := by
                have hd : n / k₂ = q₂ := by rw [hq₂, Nat.mul_div_cancel_left q₂ (by omega)]
                omega
              subst h1; subst h2; omega
            calc ∑ k ∈ S4, (1 : ℝ) / (((n / k : ℕ) : ℝ) * (k : ℝ) ^ (n / k))
                ≤ ∑ _k ∈ S4, 11 / (n : ℝ) ^ 3 := by
                  apply Finset.sum_le_sum; intro k hk
                  simp only [S4, S, Finset.mem_filter, Finset.mem_Icc] at hk
                  rcases hk.1.2.1 with ⟨q, hq⟩
                  have hq4 : q = 4 := by
                    have : n / k = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
                    omega
                  subst hq4
                  rw [hk.2]
                  have hn4 : (n : ℝ) = 4 * (k : ℝ) := by exact_mod_cast (by omega : n = 4 * k)
                  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1.1.1
                  rw [hn4]
                  have hne : (k : ℝ) ≠ 0 := by positivity
                  have hrew1 : (1 : ℝ) / ((4 : ℕ) * (k : ℝ) ^ 4) = 1 / (4 * (k : ℝ) ^ 4) := by norm_num
                  have hrew2 : 11 / (4 * (k : ℝ)) ^ 3 = 11 / (64 * (k : ℝ) ^ 3) := by ring
                  rw [hrew1, hrew2]
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith [pow_pos (by positivity : (0 : ℝ) < (k : ℝ)) 3]
              _ = (S4.card : ℝ) * (11 / (n : ℝ) ^ 3) := by simp
              _ ≤ 1 * (11 / (n : ℝ) ^ 3) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
              _ = 11 / (n : ℝ) ^ 3 := one_mul _
        · -- S5: map k ↦ n / k injectively into Finset.Icc 5 n
          calc ∑ k ∈ S5, (1 : ℝ) / (((n / k : ℕ) : ℝ) * (k : ℝ) ^ (n / k))
              ≤ ∑ k ∈ S5, (200 : ℝ) / (((n / k : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 3) := by
                apply Finset.sum_le_sum; intro k hk
                simp only [S5, S, Finset.mem_filter, Finset.mem_Icc] at hk
                set m := n / k
                have hm5 : 5 ≤ m := hk.2
                have hmpos : 0 < m := by omega
                have hnpos : 0 < n := by omega
                have hkpos : 0 < k := by omega
                have hkm : k * m = n := Nat.mul_div_cancel' hk.1.2.1
                have h2m : m ^ 4 ≤ 200 * 2 ^ (m - 3) := pow_two_ge_pow_four m hm5
                have hkm_pow : 2 ^ (m - 3) ≤ k ^ (m - 3) := Nat.pow_le_pow_left hk.1.1.1 _
                have hnat : m ^ 2 * n ^ 3 ≤ 200 * (m * k ^ m) := by
                  have hkpow : k ^ m = k ^ 3 * k ^ (m - 3) := by
                    rw [← pow_add, show 3 + (m - 3) = m by omega]
                  rw [hkpow, ← hkm]
                  calc m ^ 2 * (k * m) ^ 3 = k ^ 3 * m * m ^ 4 := by ring
                    _ ≤ k ^ 3 * m * (200 * 2 ^ (m - 3)) := Nat.mul_le_mul_left _ h2m
                    _ ≤ k ^ 3 * m * (200 * k ^ (m - 3)) :=
                        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hkm_pow)
                    _ = 200 * (m * (k ^ 3 * k ^ (m - 3))) := by ring
                have hreal : (m : ℝ) ^ 2 * (n : ℝ) ^ 3 ≤ 200 * ((m : ℝ) * (k : ℝ) ^ m) := by
                  exact_mod_cast hnat
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                linarith
            _ = ∑ m ∈ S5.image (fun k => n / k), (200 : ℝ) / ((m : ℝ) ^ 2 * (n : ℝ) ^ 3) := by
                symm
                refine Finset.sum_image fun k₁ hk₁ k₂ hk₂ heq => ?_
                have h1' := Finset.mem_filter.1 (show k₁ ∈ S5 from hk₁)
                have h2' := Finset.mem_filter.1 (show k₂ ∈ S5 from hk₂)
                have hd1 := (Finset.mem_filter.1 h1'.1).2.1
                have hd2 := (Finset.mem_filter.1 h2'.1).2.1
                have h52 : 5 ≤ n / k₂ := h2'.2
                have h1 : k₁ * (n / k₁) = n := Nat.mul_div_cancel' hd1
                have h2 : k₂ * (n / k₂) = n := Nat.mul_div_cancel' hd2
                rw [heq] at h1
                exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n / k₂) (h1.trans h2.symm)
            _ ≤ ∑ m ∈ Finset.Icc 5 n, (200 : ℝ) / ((m : ℝ) ^ 2 * (n : ℝ) ^ 3) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                intro m hm
                rcases Finset.mem_image.1 hm with ⟨k, hk, rfl⟩
                simp only [S5, S, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
                exact ⟨hk.2, Nat.div_le_self n k⟩
      calc ∑ k ∈ (Finset.Icc 2 n).filter (fun k => k ∣ n ∧ 3 ≤ n / k),
              (1 : ℝ) / (((n / k : ℕ) : ℝ) * (k : ℝ) ^ (n / k))
          ≤ 9 / (n : ℝ) ^ 3 + 11 / (n : ℝ) ^ 3 +
              ∑ m ∈ Finset.Icc 5 n, (200 : ℝ) / ((m : ℝ) ^ 2 * (n : ℝ) ^ 3) := hmap
        _ = 20 / (n : ℝ) ^ 3 + (200 / (n : ℝ) ^ 3) * ∑ m ∈ Finset.Icc 5 n, (1 : ℝ) / (m : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; ring_nf
        _ ≤ 20 / (n : ℝ) ^ 3 + (200 / (n : ℝ) ^ 3) * 2 := by
            apply add_le_add le_rfl
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            calc ∑ m ∈ Finset.Icc 5 n, (1 : ℝ) / (m : ℝ) ^ 2
                ≤ ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (fun m hm => Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 hm).1; omega, (Finset.mem_Icc.1 hm).2⟩)
                    (fun _ _ _ => by positivity)
              _ = ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
                  refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
                  · intro m hm; rw [Finset.mem_range]; have := Finset.mem_Icc.1 hm; omega
                  · intro m₁ hm₁ m₂ hm₂ h; have := Finset.mem_Icc.1 hm₁; have := Finset.mem_Icc.1 hm₂; omega
                  · intro j hj; rw [Finset.mem_range] at hj
                    exact ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
                  · intro m hm; have := (Finset.mem_Icc.1 hm).1; congr 2; exact_mod_cast (by omega : m = m - 1 + 1)
              _ ≤ 2 := sum_inv_sq_le_two n
        _ = 420 / (n : ℝ) ^ 3 := by ring
    -- Since n ≥ 6, (n + 1)^3 ≤ 2 * n^3
    have hcube : ((n + 1 : ℕ) : ℝ) ^ 3 ≤ 2 * (n : ℝ) ^ 3 := by
      have hn_r : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
      push_cast; nlinarith [sq_nonneg (n : ℝ)]
    calc ∑ k ∈ (Finset.Icc 2 n).filter (fun k => k ∣ n ∧ 3 ≤ n / k),
            (1 : ℝ) / (((n / k : ℕ) : ℝ) * (k : ℝ) ^ (n / k))
        ≤ 420 / (n : ℝ) ^ 3 := hsum_le
      _ = 840 / (2 * (n : ℝ) ^ 3) := by ring
      _ ≤ 840 / ((n + 1 : ℕ) : ℝ) ^ 3 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hcube

theorem exp_B3 (n : ℕ) :
    |PowerSeries.coeff n (PowerSeries.exp ℝ)| ≤ 27 / ((n + 1 : ℕ) : ℝ) ^ 3 := by
  rw [PowerSeries.coeff_exp]
  simp only [map_div₀, map_one, map_natCast, abs_div, abs_one, abs_of_pos (by positivity : (0 : ℝ) < (n.factorial : ℝ))]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hnat : (n + 1) ^ 3 ≤ 27 * n.factorial := by
    have hge4 : ∀ k : ℕ, 4 ≤ k → (k + 1) ^ 3 ≤ 27 * k.factorial := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num [Nat.factorial]
      | succ k hk ih =>
        rw [Nat.factorial_succ]
        have hstep : (k + 2) ^ 3 ≤ (k + 1) * (k + 1) ^ 3 := by
          have hk2 : k ^ 2 ≤ k ^ 3 := by nlinarith
          nlinarith [sq_nonneg k]
        calc (k + 1 + 1) ^ 3 = (k + 2) ^ 3 := rfl
          _ ≤ (k + 1) * (k + 1) ^ 3 := hstep
          _ ≤ (k + 1) * (27 * k.factorial) := Nat.mul_le_mul_left _ ih
          _ = 27 * ((k + 1) * k.factorial) := by ring
    by_cases h4 : 4 ≤ n
    · exact hge4 n h4
    · interval_cases n <;> norm_num [Nat.factorial]
  exact_mod_cast hnat

theorem one_sub_X_sq_B3 (n : ℕ) :
    |PowerSeries.coeff n ((1 - PowerSeries.X : PowerSeries ℝ) ^ 2)| ≤ 27 / ((n + 1 : ℕ) : ℝ) ^ 3 := by
  have hsq : (1 - PowerSeries.X : PowerSeries ℝ) ^ 2 =
      1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 := by ring
  rw [hsq]
  simp only [map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  have h2X : PowerSeries.coeff n (2 * (PowerSeries.X : PowerSeries ℝ)) = 2 * if n = 1 then 1 else 0 := by
    rw [show (2 : PowerSeries ℝ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  rw [h2X]
  rcases n with _ | _ | _ | n'
  · norm_num
  · norm_num
  · norm_num
  · simp only [show n' + 1 + 1 + 1 ≠ 0 by omega, show n' + 1 + 1 + 1 ≠ 1 by omega,
      show n' + 1 + 1 + 1 ≠ 2 by omega, ↓reduceIte, mul_zero, sub_self, add_zero, abs_zero]
    positivity

theorem P_B3 : ∃ C_P : ℝ, 0 < C_P ∧ ∀ n, |PowerSeries.coeff n P| ≤ C_P / ((n + 1 : ℕ) : ℝ) ^ 3 := by
  have hE3 : ∀ n, |PowerSeries.coeff n E3| ≤ Real.exp (32 * 840) / ((n + 1 : ℕ) : ℝ) ^ 3 := by
    intro n
    exact pexp_B3 (by norm_num : (0 : ℝ) ≤ 840) (fun m => by rw [map_neg, abs_neg]; exact U_B3 m) n
  have h12 : ∀ n, |PowerSeries.coeff n ((1 - PowerSeries.X : PowerSeries ℝ) ^ 2 * PowerSeries.exp ℝ)| ≤
      (32 * 27 * 27) / ((n + 1 : ℕ) : ℝ) ^ 3 := fun n => by
    rw [coeff_mul_eq_sum_range]
    exact conv_B3 (by norm_num) (by norm_num) one_sub_X_sq_B3 exp_B3 n
  refine ⟨32 * (32 * 27 * 27) * Real.exp (32 * 840), by positivity, fun n => ?_⟩
  dsimp [P]
  rw [coeff_mul_eq_sum_range]
  exact conv_B3 (by positivity) (by positivity) h12 hE3 n

theorem B3_to_B2 {a : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ n, |a n| ≤ M / ((n + 1 : ℕ) : ℝ) ^ 3) (n : ℕ) :
    |a n| ≤ M / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  calc |a n| ≤ M / ((n + 1 : ℕ) : ℝ) ^ 3 := ha n
    _ ≤ M / ((n + 1 : ℕ) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hM (by positivity) (by
          have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          nlinarith)

theorem tsum_one_sub_X_sq (t : ℝ) :
    (∑' n, PowerSeries.coeff n ((1 - PowerSeries.X : PowerSeries ℝ) ^ 2) * t ^ n) = (1 - t) ^ 2 := by
  have hsq : (1 - PowerSeries.X : PowerSeries ℝ) ^ 2 =
      1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 := by ring
  rw [hsq]
  have hsupp : ∀ n, n ∉ Finset.range 3 →
      PowerSeries.coeff n (1 - 2 * PowerSeries.X + (PowerSeries.X : PowerSeries ℝ) ^ 2) * t ^ n = 0 := by
    intro n hn
    rw [Finset.mem_range] at hn
    simp only [map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    have h2X : PowerSeries.coeff n (2 * (PowerSeries.X : PowerSeries ℝ)) = 2 * if n = 1 then 1 else 0 := by
      rw [show (2 : PowerSeries ℝ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    rw [h2X, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  rw [tsum_eq_sum hsupp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  have h2X : ∀ m, PowerSeries.coeff m (2 * (PowerSeries.X : PowerSeries ℝ)) = 2 * if m = 1 then 1 else 0 := fun m => by
    rw [show (2 : PowerSeries ℝ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  simp only [map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, h2X]
  norm_num; ring

theorem tsum_exp_eval (t : ℝ) :
    (∑' n, PowerSeries.coeff n (PowerSeries.exp ℝ) * t ^ n) = Real.exp t := by
  have hhas : HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t
  rw [← hhas.tsum_eq]
  congr 1; funext n
  rw [PowerSeries.coeff_exp]
  simp only [map_div₀, map_one, map_natCast]
  ring

theorem P_eval_one : (∑' n, PowerSeries.coeff n P) = 0 := by
  have h1 : (∑' n, PowerSeries.coeff n P) = ∑' n, PowerSeries.coeff n P * (1 : ℝ) ^ n := by
    congr 1; funext n; simp
  rw [h1]
  have hE3 : ∀ n, |PowerSeries.coeff n E3| ≤ Real.exp (32 * 840) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    fun n => B3_to_B2 (by positivity)
      (pexp_B3 (by norm_num : (0 : ℝ) ≤ 840) (fun m => by rw [map_neg, abs_neg]; exact U_B3 m)) n
  have h12_B3 : ∀ m, |PowerSeries.coeff m ((1 - PowerSeries.X : PowerSeries ℝ) ^ 2 * PowerSeries.exp ℝ)| ≤
      (32 * 27 * 27 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 3 := fun m => by
    rw [coeff_mul_eq_sum_range]; exact conv_B3 (by norm_num) (by norm_num) one_sub_X_sq_B3 exp_B3 m
  have h12 : ∀ n, |PowerSeries.coeff n ((1 - PowerSeries.X : PowerSeries ℝ) ^ 2 * PowerSeries.exp ℝ)| ≤
      (32 * 27 * 27 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    fun n => B3_to_B2 (by positivity) h12_B3 n
  dsimp [P]
  rw [tsum_mul_eval (by positivity) (by positivity) h12 hE3 1 (by norm_num),
    tsum_mul_eval (by norm_num) (by norm_num)
      (fun n => B3_to_B2 (by norm_num) one_sub_X_sq_B3 n)
      (fun n => B3_to_B2 (by norm_num) exp_B3 n) 1 (by norm_num),
    tsum_one_sub_X_sq 1]
  simp

theorem P_eval_neg_one :
    (∑' n, PowerSeries.coeff n P * (-1 : ℝ) ^ n) =
      4 * Real.exp (-1 - ∑' n, PowerSeries.coeff n U * (-1 : ℝ) ^ n) := by
  have hE3_b : ∀ n, |PowerSeries.coeff n E3| ≤ Real.exp (32 * 840) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    fun n => B3_to_B2 (by positivity)
      (pexp_B3 (by norm_num : (0 : ℝ) ≤ 840) (fun m => by rw [map_neg, abs_neg]; exact U_B3 m)) n
  have h12_B3 : ∀ m, |PowerSeries.coeff m ((1 - PowerSeries.X : PowerSeries ℝ) ^ 2 * PowerSeries.exp ℝ)| ≤
      (32 * 27 * 27 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 3 := fun m => by
    rw [coeff_mul_eq_sum_range]; exact conv_B3 (by norm_num) (by norm_num) one_sub_X_sq_B3 exp_B3 m
  have h12 : ∀ n, |PowerSeries.coeff n ((1 - PowerSeries.X : PowerSeries ℝ) ^ 2 * PowerSeries.exp ℝ)| ≤
      (32 * 27 * 27 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    fun n => B3_to_B2 (by positivity) h12_B3 n
  have hE3_val : (∑' n, PowerSeries.coeff n E3 * (-1 : ℝ) ^ n) =
      Real.exp (-(∑' n, PowerSeries.coeff n U * (-1 : ℝ) ^ n)) := by
    dsimp [E3]
    rw [tsum_pexp_eval (by norm_num : (0 : ℝ) ≤ 840) (by simp [constantCoeff_U])
      (fun m => B3_to_B2 (a := fun k => PowerSeries.coeff k (-U)) (by norm_num)
        (fun k => by rw [map_neg, abs_neg]; exact U_B3 k) m) (-1) (by norm_num)]
    congr 1
    rw [← tsum_neg]
    congr 1; funext n; rw [map_neg]; ring
  dsimp [P]
  rw [tsum_mul_eval (by positivity) (by positivity) h12 hE3_b (-1) (by norm_num),
    tsum_mul_eval (by norm_num) (by norm_num)
      (fun n => B3_to_B2 (by norm_num) one_sub_X_sq_B3 n)
      (fun n => B3_to_B2 (by norm_num) exp_B3 n) (-1) (by norm_num),
    tsum_one_sub_X_sq (-1), tsum_exp_eval (-1), hE3_val]
  rw [show (1 - (-1 : ℝ)) ^ 2 = 4 by norm_num, mul_assoc, ← Real.exp_add, sub_eq_add_neg]

theorem tendsto_alt_harmonic :
    Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc 1 (2 * M), (-1 : ℝ) ^ (k + 1) / (k : ℝ))
      atTop (𝓝 (Real.log 2)) := by
  have hrew : ∀ M : ℕ,
      (∑ k ∈ Finset.Icc 1 (2 * M), (-1 : ℝ) ^ (k + 1) / (k : ℝ)) =
        ∑ j ∈ Finset.Icc (M + 1) (2 * M), (1 : ℝ) / (j : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have h1 : Finset.Icc 1 (2 * (M + 1)) =
          insert (2 * M + 2) (insert (2 * M + 1) (Finset.Icc 1 (2 * M))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
      by_cases hM0 : M = 0
      · subst hM0; norm_num
      · have h2 : Finset.Icc (M + 2) (2 * (M + 1)) =
            insert (2 * M + 2) (insert (2 * M + 1) ((Finset.Icc (M + 1) (2 * M)).erase (M + 1))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_erase]; omega
        have hm : M + 1 ∈ Finset.Icc (M + 1) (2 * M) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
        rw [h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hsum_er := Finset.add_sum_erase (Finset.Icc (M + 1) (2 * M)) (fun j => (1 : ℝ) / (j : ℝ)) hm
        have hp1 : (-1 : ℝ) ^ (2 * M + 2 + 1) = -1 := by
          rw [show 2 * M + 2 + 1 = 2 * (M + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
        have hp2 : (-1 : ℝ) ^ (2 * M + 1 + 1) = 1 := by
          rw [show 2 * M + 1 + 1 = 2 * (M + 1) by omega, pow_mul]; norm_num
        rw [hp1, hp2, ← hsum_er]
        have hcast : ((2 * M + 2 : ℕ) : ℝ) = 2 * ((M + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]; ring
  have hlo : ∀ M : ℕ, 1 ≤ M →
      Real.log (((2 * M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) ≤
        ∑ j ∈ Finset.Icc (M + 1) (2 * M), (1 : ℝ) / (j : ℝ) := by
    intro M hM
    have htele : ∑ j ∈ Finset.Icc (M + 1) (2 * M), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) =
        Real.log ((2 * M + 1 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) := by
      have hbij : ∑ j ∈ Finset.Icc (M + 1) (2 * M), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) =
          ∑ i ∈ Finset.range M, (Real.log ((M + 1 + (i + 1) : ℕ) : ℝ) - Real.log ((M + 1 + i : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun j _ => j - (M + 1)) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range]; have := Finset.mem_Icc.1 hj; omega
        · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_Icc.1 hj₁; have := Finset.mem_Icc.1 hj₂; omega
        · intro i hi; rw [Finset.mem_range] at hi
          exact ⟨M + 1 + i, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; have := (Finset.mem_Icc.1 hj).1
          congr 2 <;> exact_mod_cast (by omega)
      rw [hbij, Finset.sum_range_sub (fun i => Real.log ((M + 1 + i : ℕ) : ℝ))]
      simp only [add_zero]
      congr 2; exact_mod_cast (by omega : M + 1 + M = 2 * M + 1)
    rw [Real.log_div (by positivity) (by positivity), ← htele]
    apply Finset.sum_le_sum; intro j hj
    have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.1 hj).1; omega
    rw [← Real.log_div (by positivity) (by positivity)]
    calc Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))
        ≤ ((j + 1 : ℕ) : ℝ) / (j : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / (j : ℝ) := by push_cast; field_simp; ring
  have hhi : ∀ M : ℕ, 1 ≤ M →
      ∑ j ∈ Finset.Icc (M + 1) (2 * M), (1 : ℝ) / (j : ℝ) ≤ Real.log 2 := by
    intro M hM
    have htele : ∑ j ∈ Finset.Icc (M + 1) (2 * M), (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ)) =
        Real.log ((2 * M : ℕ) : ℝ) - Real.log (M : ℝ) := by
      have hbij : ∑ j ∈ Finset.Icc (M + 1) (2 * M), (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ)) =
          ∑ i ∈ Finset.range M, (Real.log ((M + (i + 1) : ℕ) : ℝ) - Real.log ((M + i : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun j _ => j - (M + 1)) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range]; have := Finset.mem_Icc.1 hj; omega
        · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_Icc.1 hj₁; have := Finset.mem_Icc.1 hj₂; omega
        · intro i hi; rw [Finset.mem_range] at hi
          exact ⟨M + 1 + i, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; have := (Finset.mem_Icc.1 hj).1
          congr 2 <;> exact_mod_cast (by omega)
      rw [hbij, Finset.sum_range_sub (fun i => Real.log ((M + i : ℕ) : ℝ))]
      simp only [add_zero]
      congr 2; exact_mod_cast (by omega : M + M = 2 * M)
    have hlog2 : Real.log 2 = Real.log ((2 * M : ℕ) : ℝ) - Real.log (M : ℝ) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; push_cast; field_simp
    rw [hlog2, ← htele]
    apply Finset.sum_le_sum; intro j hj
    have hj2 : 2 ≤ j := by have := (Finset.mem_Icc.1 hj).1; omega
    have hjp : 0 < j - 1 := by omega
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((j - 1 : ℕ) : ℝ) / (j : ℝ) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h1
    have hsub : ((j - 1 : ℕ) : ℝ) / (j : ℝ) - 1 = -(1 / (j : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]; field_simp; ring
    linarith
  have hlo_lim : Tendsto (fun M : ℕ => Real.log (((2 * M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)))
      atTop (𝓝 (Real.log 2)) := by
    refine (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp ?_
    have hdiv : ∀ᶠ M : ℕ in atTop,
        ((2 * M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) = (2 + 1 / (M : ℝ)) / (1 + 1 / (M : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with M hM
      have hM0 : (M : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    have hnum : Tendsto (fun M : ℕ => (2 : ℝ) + 1 / (M : ℝ)) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hden : Tendsto (fun M : ℕ => (1 : ℝ) + 1 / (M : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hq := hnum.div hden one_ne_zero
    rw [div_one] at hq
    exact hq.congr' (hdiv.mono fun _ h => h.symm)
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_).congr
    (fun M => (hrew M).symm)
  · filter_upwards [eventually_ge_atTop 1] with M hM; exact hlo M hM
  · filter_upwards [eventually_ge_atTop 1] with M hM; exact hhi M hM

theorem prod_telescope (M : ℕ) :
    ∏ k ∈ Finset.Icc 1 (2 * M), (1 - (-1 : ℝ) ^ k / (k : ℝ)) = 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : Finset.Icc 1 (2 * (M + 1)) =
        insert (2 * M + 2) (insert (2 * M + 1) (Finset.Icc 1 (2 * M))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.prod_insert (by simp), Finset.prod_insert (by simp), ih, mul_one]
    have hp1 : (-1 : ℝ) ^ (2 * M + 2) = 1 := by
      rw [show 2 * M + 2 = 2 * (M + 1) by omega, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (2 * M + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hp1, hp2]
    have hne1 : ((2 * M + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : ((2 * M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring

noncomputable def tailLog (k : ℕ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ (k * (m + 3)) / (((m + 3 : ℕ) : ℝ) * (k : ℝ) ^ (m + 3))

theorem tailLog_bound (k : ℕ) (hk : 2 ≤ k) (R : ℕ) :
    |tailLog k - ∑ m ∈ Finset.range R, (-1 : ℝ) ^ (k * (m + 3)) / (((m + 3 : ℕ) : ℝ) * (k : ℝ) ^ (m + 3))| ≤
      (1 : ℝ) / ((k : ℝ) ^ (R + 2)) := by
  dsimp [tailLog]
  have hgeom : Summable (fun m : ℕ => (1 / (k : ℝ)) ^ m) :=
    summable_geometric_of_lt_one (by positivity) (by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < k))
  have hterm_le : ∀ m : ℕ,
      |(-1 : ℝ) ^ (k * (m + 3)) / (((m + 3 : ℕ) : ℝ) * (k : ℝ) ^ (m + 3))| ≤
        ((1 / (k : ℝ)) ^ 3) * (1 / (k : ℝ)) ^ m := by
    intro m
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
    rw [div_pow, div_pow, one_pow, one_pow, div_mul_div_comm, one_mul, ← pow_add, add_comm 3 m]
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    have : (1 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 3)
    nlinarith [pow_pos (by positivity : (0 : ℝ) < (k : ℝ)) (m + 3)]
  have hsum_abs : Summable (fun m : ℕ => |(-1 : ℝ) ^ (k * (m + 3)) / (((m + 3 : ℕ) : ℝ) * (k : ℝ) ^ (m + 3))|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le (hgeom.mul_left _)
  have hdiff_tsum : (∑' m : ℕ, (-1 : ℝ) ^ (k * (m + 3)) / (((m + 3 : ℕ) : ℝ) * (k : ℝ) ^ (m + 3))) -
      ∑ m ∈ Finset.range R, (-1 : ℝ) ^ (k * (m + 3)) / (((m + 3 : ℕ) : ℝ) * (k : ℝ) ^ (m + 3)) =
      ∑' m : ℕ, (-1 : ℝ) ^ (k * (m + R + 3)) / (((m + R + 3 : ℕ) : ℝ) * (k : ℝ) ^ (m + R + 3)) := by
    have h := hsum_abs.of_abs.sum_add_tsum_nat_add R
    have hrew : (fun m : ℕ => (-1 : ℝ) ^ (k * (m + R + 3)) / (((m + R + 3 : ℕ) : ℝ) * (k : ℝ) ^ (m + R + 3))) =
        fun m => (-1 : ℝ) ^ (k * ((m + R) + 3)) / ((((m + R) + 3 : ℕ) : ℝ) * (k : ℝ) ^ ((m + R) + 3)) := rfl
    rw [hrew]; linarith
  rw [hdiff_tsum]
  have hshift_abs : Summable (fun m : ℕ =>
      |(-1 : ℝ) ^ (k * (m + R + 3)) / (((m + R + 3 : ℕ) : ℝ) * (k : ℝ) ^ (m + R + 3))|) :=
    (summable_nat_add_iff R).2 hsum_abs
  have hbound_g : Summable (fun m : ℕ => ((1 / (k : ℝ)) ^ (R + 3)) * (1 / (k : ℝ)) ^ m) :=
    hgeom.mul_left _
  calc |∑' m : ℕ, (-1 : ℝ) ^ (k * (m + R + 3)) / (((m + R + 3 : ℕ) : ℝ) * (k : ℝ) ^ (m + R + 3))|
      ≤ ∑' m : ℕ, |(-1 : ℝ) ^ (k * (m + R + 3)) / (((m + R + 3 : ℕ) : ℝ) * (k : ℝ) ^ (m + R + 3))| :=
        abs_tsum_le hshift_abs
    _ ≤ ∑' m : ℕ, ((1 / (k : ℝ)) ^ (R + 3)) * (1 / (k : ℝ)) ^ m := by
        refine hshift_abs.tsum_le_tsum (fun m => ?_) hbound_g
        have h := hterm_le (m + R)
        calc |(-1 : ℝ) ^ (k * (m + R + 3)) / (((m + R + 3 : ℕ) : ℝ) * (k : ℝ) ^ (m + R + 3))|
            ≤ (1 / (k : ℝ)) ^ 3 * (1 / (k : ℝ)) ^ (m + R) := h
          _ = (1 / (k : ℝ)) ^ (R + 3) * (1 / (k : ℝ)) ^ m := by rw [pow_add, pow_add]; ring
    _ = (1 / (k : ℝ)) ^ (R + 3) * (1 - 1 / (k : ℝ))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
          (by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < k))]
    _ ≤ 1 / (k : ℝ) ^ (R + 2) := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hksub : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        have h1 : (1 - 1 / (k : ℝ))⁻¹ = (k : ℝ) / ((k : ℝ) - 1) := by field_simp
        rw [h1, div_pow, one_pow, pow_succ, div_mul_div_comm, one_mul]
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have h1' : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith
        have hprod : (k : ℝ) * (k : ℝ) ^ (R + 2) * 1 ≤ (k : ℝ) * (k : ℝ) ^ (R + 2) * ((k : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left h1' (by positivity)
        linarith

theorem U_partial_sum_as_km (M : ℕ) :
    (∑ n ∈ Finset.range (2 * M + 1), PowerSeries.coeff n U * (-1 : ℝ) ^ n) =
      ∑ k ∈ Finset.Icc 2 (2 * M),
        ∑ m ∈ Finset.range ((2 * M) / k - 2),
          (-1 : ℝ) ^ (k * (m + 3)) / (((m + 3 : ℕ) : ℝ) * (k : ℝ) ^ (m + 3)) := by
  let g (n k : ℕ) : ℝ :=
    if k ∣ n ∧ 3 ≤ n / k then (-1 : ℝ) ^ n / (((n / k : ℕ) : ℝ) * (k : ℝ) ^ (n / k)) else 0
  have hLHS : (∑ n ∈ Finset.range (2 * M + 1), PowerSeries.coeff n U * (-1 : ℝ) ^ n) =
      ∑ n ∈ Finset.range (2 * M + 1), ∑ k ∈ Finset.Icc 2 (2 * M), g n k := by
    apply Finset.sum_congr rfl; intro n hn
    have hnle : n ≤ 2 * M := by have := Finset.mem_range.1 hn; omega
    simp only [U, PowerSeries.coeff_mk, Finset.sum_mul]
    rw [← Finset.sum_filter]
    have hset : (Finset.Icc 2 (2 * M)).filter (fun k => k ∣ n ∧ 3 ≤ n / k) =
        (Finset.Icc 2 n).filter (fun k => k ∣ n ∧ 3 ≤ n / k) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hk2, _⟩, hdvd, hdiv⟩
        have hklen : k ≤ n := by
          rcases hdvd with ⟨q, hq⟩
          have hq3 : 3 ≤ q := by
            have : n / k = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
            omega
          nlinarith
        exact ⟨⟨hk2, hklen⟩, hdvd, hdiv⟩
      · rintro ⟨⟨hk2, hklen⟩, hdvd, hdiv⟩
        exact ⟨⟨hk2, by omega⟩, hdvd, hdiv⟩
    rw [hset]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hLHS, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k hk
  have hkI := Finset.mem_Icc.1 hk
  have hkpos : 0 < k := by omega
  dsimp only [g]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun m _ => k * (m + 3)) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_range] at hm
    have hle : k * (m + 3) ≤ 2 * M := by
      have h1 : m + 3 ≤ (2 * M) / k := by omega
      calc k * (m + 3) ≤ k * ((2 * M) / k) := Nat.mul_le_mul_left _ h1
        _ ≤ 2 * M := Nat.mul_div_le (2 * M) k
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), dvd_mul_right _ _,
      by rw [Nat.mul_div_cancel_left _ hkpos]; omega⟩
  · intro m₁ _ m₂ _ heq
    have := Nat.eq_of_mul_eq_mul_left hkpos heq
    omega
  · intro n hn
    rcases Finset.mem_filter.1 hn with ⟨hnr, hdvd, hdiv⟩
    rw [Finset.mem_range] at hnr
    have hqle : n / k ≤ (2 * M) / k := Nat.div_le_div_right (by omega)
    refine ⟨n / k - 3, Finset.mem_range.2 (by omega), ?_⟩
    rw [show n / k - 3 + 3 = n / k by omega, Nat.mul_div_cancel' hdvd]
  · intro m _
    rw [Nat.mul_div_cancel_left _ hkpos]

theorem tendsto_sum_tailLog :
    Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc 2 (2 * M), tailLog k)
      atTop (𝓝 (∑' n, PowerSeries.coeff n U * (-1 : ℝ) ^ n)) := by
  have hsU := summable_of_B2_sign (by norm_num : (0 : ℝ) ≤ 840)
    (fun n => B3_to_B2 (by norm_num) U_B3 n) (-1) (by norm_num)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hUlim := hsU.2.hasSum.tendsto_sum_nat
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hUlim (ε / 3) (by positivity)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (18 / ε)
  let N := max N₁ (max K₀ 6)
  refine ⟨N, fun M hM => ?_⟩
  have hM6 : 6 ≤ M := by omega
  have hMpos_nat : 0 < M := by omega
  have hU_close : |(∑ n ∈ Finset.range (2 * M + 1), PowerSeries.coeff n U * (-1 : ℝ) ^ n) -
      ∑' n, PowerSeries.coeff n U * (-1 : ℝ) ^ n| < ε / 3 := by
    have h1 := hN₁ (2 * M + 1) (by omega)
    simpa [Real.dist_eq] using h1
  have hdiff_small : |(∑ k ∈ Finset.Icc 2 (2 * M), tailLog k) -
      ∑ n ∈ Finset.range (2 * M + 1), PowerSeries.coeff n U * (-1 : ℝ) ^ n| < 2 * ε / 3 := by
    rw [U_partial_sum_as_km M, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.Icc 2 (2 * M), (tailLog k -
            ∑ m ∈ Finset.range ((2 * M) / k - 2),
              (-1 : ℝ) ^ (k * (m + 3)) / (((m + 3 : ℕ) : ℝ) * (k : ℝ) ^ (m + 3)))|
        ≤ ∑ k ∈ Finset.Icc 2 (2 * M), |tailLog k -
            ∑ m ∈ Finset.range ((2 * M) / k - 2),
              (-1 : ℝ) ^ (k * (m + 3)) / (((m + 3 : ℕ) : ℝ) * (k : ℝ) ^ (m + 3))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 2 (2 * M), (1 : ℝ) / (k : ℝ) ^ ((2 * M) / k - 2 + 2) :=
          Finset.sum_le_sum fun k hk => tailLog_bound k (Finset.mem_Icc.1 hk).1 _
      _ ≤ (12 : ℝ) / (M : ℝ) := by
          let I := Finset.Icc 2 (2 * M)
          have hpow2 : ∀ e : ℕ, 4 ≤ e → e ≤ 2 * 2 ^ (e - 3) := by
            intro e he
            induction e, he using Nat.le_induction with
            | base => norm_num
            | succ e he ih =>
              rw [show e + 1 - 3 = (e - 3) + 1 by omega, pow_succ']
              omega
          have hpart1 : ∑ k ∈ I.filter (fun k => 4 ≤ (2 * M) / k),
              (1 : ℝ) / (k : ℝ) ^ ((2 * M) / k - 2 + 2) ≤ 4 / (M : ℝ) := by
            calc ∑ k ∈ I.filter (fun k => 4 ≤ (2 * M) / k),
                    (1 : ℝ) / (k : ℝ) ^ ((2 * M) / k - 2 + 2)
                ≤ ∑ k ∈ I.filter (fun k => 4 ≤ (2 * M) / k),
                    (2 : ℝ) / ((M : ℝ) * (k : ℝ) ^ 2) := by
                  apply Finset.sum_le_sum; intro k hk
                  have hkI := Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1
                  have hkpos : 0 < k := by omega
                  have he4 : 4 ≤ (2 * M) / k := (Finset.mem_filter.1 hk).2
                  set e := (2 * M) / k
                  have he_eq : e - 2 + 2 = e := by omega
                  rw [he_eq]
                  have hke : M ≤ k * e := by
                    have h1 : k * e + (2 * M) % k = 2 * M := Nat.div_add_mod (2 * M) k
                    have h2 : (2 * M) % k < k := Nat.mod_lt _ hkpos
                    have h3 : 4 * k ≤ 2 * M := by
                      calc 4 * k ≤ e * k := Nat.mul_le_mul_right k he4
                        _ = k * e := mul_comm _ _
                        _ ≤ 2 * M := Nat.mul_div_le (2 * M) k
                    omega
                  have hpow_nat : M * k ^ 2 ≤ 2 * k ^ e := by
                    have hke_pow : k ^ e = k ^ 2 * (k * k ^ (e - 3)) := by
                      rw [← pow_succ', ← pow_add, show 2 + (e - 3 + 1) = e by omega]
                    rw [hke_pow]
                    have h2k : 2 ^ (e - 3) ≤ k ^ (e - 3) := Nat.pow_le_pow_left hkI.1 _
                    have h2e := hpow2 e he4
                    calc M * k ^ 2 ≤ (k * e) * k ^ 2 := Nat.mul_le_mul_right _ hke
                      _ = k ^ 2 * (k * e) := by ring
                      _ ≤ k ^ 2 * (k * (2 * 2 ^ (e - 3))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2e)
                      _ ≤ k ^ 2 * (k * (2 * k ^ (e - 3))) :=
                          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2k))
                      _ = 2 * (k ^ 2 * (k * k ^ (e - 3))) := by ring
                  have hpow_r : (M : ℝ) * (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ e := by exact_mod_cast hpow_nat
                  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
                  exact hpow_r
              _ ≤ ∑ k ∈ I, (2 : ℝ) / ((M : ℝ) * (k : ℝ) ^ 2) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
              _ = (2 / (M : ℝ)) * ∑ k ∈ I, (1 : ℝ) / (k : ℝ) ^ 2 := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
              _ ≤ (2 / (M : ℝ)) * 2 := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  calc ∑ k ∈ I, (1 : ℝ) / (k : ℝ) ^ 2
                      ≤ ∑ k ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (k : ℝ) ^ 2 :=
                        Finset.sum_le_sum_of_subset_of_nonneg
                          (fun k hk => Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 hk).1; omega, (Finset.mem_Icc.1 hk).2⟩)
                          (fun _ _ _ => by positivity)
                    _ = ∑ j ∈ Finset.range (2 * M), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
                        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
                        · intro k hk; rw [Finset.mem_range]; have := Finset.mem_Icc.1 hk; omega
                        · intro k₁ hk₁ k₂ hk₂ h; have := Finset.mem_Icc.1 hk₁; have := Finset.mem_Icc.1 hk₂; omega
                        · intro j hj; rw [Finset.mem_range] at hj
                          exact ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
                        · intro k hk; have := (Finset.mem_Icc.1 hk).1; congr 2; exact_mod_cast (by omega : k = k - 1 + 1)
                    _ ≤ 2 := sum_inv_sq_le_two (2 * M)
              _ = 4 / (M : ℝ) := by ring
          have hpart2 : ∑ k ∈ I.filter (fun k => ¬ 4 ≤ (2 * M) / k),
              (1 : ℝ) / (k : ℝ) ^ ((2 * M) / k - 2 + 2) ≤ 8 / (M : ℝ) := by
            calc ∑ k ∈ I.filter (fun k => ¬ 4 ≤ (2 * M) / k),
                    (1 : ℝ) / (k : ℝ) ^ ((2 * M) / k - 2 + 2)
                ≤ ∑ _k ∈ I.filter (fun k => ¬ 4 ≤ (2 * M) / k), (4 : ℝ) / ((M : ℝ) ^ 2) := by
                  apply Finset.sum_le_sum; intro k hk
                  have hkI := Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1
                  have hkpos : 0 < k := by omega
                  have hlt4 : (2 * M) / k < 4 := by have := (Finset.mem_filter.1 hk).2; omega
                  have hM_le : M ≤ 2 * k := by
                    have h1 : 2 * M < 4 * k := (Nat.div_lt_iff_lt_mul hkpos).1 hlt4
                    omega
                  have hM_r : (M : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hM_le
                  have hsq : (M : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
                  have hpow_ge : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ ((2 * M) / k - 2 + 2) :=
                    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ k)) (by omega)
                  calc (1 : ℝ) / (k : ℝ) ^ ((2 * M) / k - 2 + 2)
                      ≤ 1 / (k : ℝ) ^ 2 := div_le_div_of_nonneg_left zero_le_one (by positivity) hpow_ge
                    _ = 4 / (4 * (k : ℝ) ^ 2) := by field_simp
                    _ ≤ 4 / (M : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
              _ = ((I.filter (fun k => ¬ 4 ≤ (2 * M) / k)).card : ℝ) * (4 / (M : ℝ) ^ 2) := by simp
              _ ≤ (2 * (M : ℝ)) * (4 / (M : ℝ) ^ 2) := by
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  have hc : (I.filter (fun k => ¬ 4 ≤ (2 * M) / k)).card ≤ 2 * M := by
                    calc (I.filter (fun k => ¬ 4 ≤ (2 * M) / k)).card ≤ I.card := Finset.card_filter_le _ _
                      _ ≤ (Finset.Icc 1 (2 * M)).card := Finset.card_le_card (fun x hx => by
                          have := Finset.mem_Icc.1 hx; exact Finset.mem_Icc.2 ⟨by omega, this.2⟩)
                      _ = 2 * M := by simp
                  exact_mod_cast hc
              _ = 8 / (M : ℝ) := by
                  have hM0 : (M : ℝ) ≠ 0 := by positivity
                  field_simp; ring
          calc ∑ k ∈ I, (1 : ℝ) / (k : ℝ) ^ ((2 * M) / k - 2 + 2)
              = (∑ k ∈ I.filter (fun k => 4 ≤ (2 * M) / k), (1 : ℝ) / (k : ℝ) ^ ((2 * M) / k - 2 + 2)) +
                (∑ k ∈ I.filter (fun k => ¬ 4 ≤ (2 * M) / k), (1 : ℝ) / (k : ℝ) ^ ((2 * M) / k - 2 + 2)) :=
                (Finset.sum_filter_add_sum_filter_not I (fun k => 4 ≤ (2 * M) / k) _).symm
            _ ≤ 4 / (M : ℝ) + 8 / (M : ℝ) := add_le_add hpart1 hpart2
            _ = 12 / (M : ℝ) := by ring
      _ < 2 * ε / 3 := by
          have hK0_r : 18 / ε < (K₀ : ℝ) := hK₀
          have hM_r : (K₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : K₀ ≤ M)
          have hgt : 18 / ε < (M : ℝ) := lt_of_lt_of_le hK0_r hM_r
          have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
          rw [div_lt_iff₀ hε] at hgt
          rw [div_lt_iff₀ hMpos]
          linarith
  rw [Real.dist_eq]
  have htri := abs_add_le
    ((∑ k ∈ Finset.Icc 2 (2 * M), tailLog k) - ∑ n ∈ Finset.range (2 * M + 1), PowerSeries.coeff n U * (-1 : ℝ) ^ n)
    ((∑ n ∈ Finset.range (2 * M + 1), PowerSeries.coeff n U * (-1 : ℝ) ^ n) - ∑' n, PowerSeries.coeff n U * (-1 : ℝ) ^ n)
  have hrew : (∑ k ∈ Finset.Icc 2 (2 * M), tailLog k) - ∑' n, PowerSeries.coeff n U * (-1 : ℝ) ^ n =
    ((∑ k ∈ Finset.Icc 2 (2 * M), tailLog k) - ∑ n ∈ Finset.range (2 * M + 1), PowerSeries.coeff n U * (-1 : ℝ) ^ n) +
    ((∑ n ∈ Finset.range (2 * M + 1), PowerSeries.coeff n U * (-1 : ℝ) ^ n) - ∑' n, PowerSeries.coeff n U * (-1 : ℝ) ^ n) := by ring
  rw [hrew]; linarith

theorem eval_identity :
    4 * Real.exp (-1 + (∑' k, PowerSeries.coeff k W) - (∑' n, PowerSeries.coeff n U * (-1 : ℝ) ^ n)) = 1 := by
  have hlog_k : ∀ k : ℕ, 2 ≤ k →
      Real.log (1 - (-1 : ℝ) ^ k / (k : ℝ)) =
        -((-1 : ℝ) ^ k / (k : ℝ)) - 1 / (2 * (k : ℝ) ^ 2) - tailLog k := by
    intro k hk
    have habs : |(-1 : ℝ) ^ k / (k : ℝ)| < 1 := by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ))]
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < k)
    have hhas := Real.hasSum_pow_div_log_of_abs_lt_one habs
    have hterm : ∀ n : ℕ, ((-1 : ℝ) ^ k / (k : ℝ)) ^ (n + 1) / ((n : ℝ) + 1) =
        (-1 : ℝ) ^ (k * (n + 1)) / (((n + 1 : ℕ) : ℝ) * (k : ℝ) ^ (n + 1)) := by
      intro n
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [div_pow, ← pow_mul, Nat.cast_add, Nat.cast_one]; field_simp
    have hhas' : HasSum (fun n : ℕ => (-1 : ℝ) ^ (k * (n + 1)) / (((n + 1 : ℕ) : ℝ) * (k : ℝ) ^ (n + 1)))
        (-Real.log (1 - (-1 : ℝ) ^ k / (k : ℝ))) := by
      simpa only [hterm] using hhas
    have hshift1 := (hasSum_nat_add_iff' 2).2 hhas'
    have h01 : ∑ i ∈ Finset.range 2,
        (-1 : ℝ) ^ (k * (i + 1)) / (((i + 1 : ℕ) : ℝ) * (k : ℝ) ^ (i + 1)) =
        (-1 : ℝ) ^ k / (k : ℝ) + 1 / (2 * (k : ℝ) ^ 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hsq : (-1 : ℝ) ^ (k * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
      simp only [hsq]; norm_num
    have htail_eq : tailLog k =
        -Real.log (1 - (-1 : ℝ) ^ k / (k : ℝ)) - ((-1 : ℝ) ^ k / (k : ℝ) + 1 / (2 * (k : ℝ) ^ 2)) := by
      rw [← h01]
      exact hshift1.tsum_eq
    linarith
  have hsum_log : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.Icc 2 (2 * M), Real.log (1 - (-1 : ℝ) ^ k / (k : ℝ)) = -Real.log 2 := by
    intro M hM
    have hpos : ∀ k ∈ Finset.Icc 2 (2 * M), (0 : ℝ) < 1 - (-1 : ℝ) ^ k / (k : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.1 hk).1
      have habs : |(-1 : ℝ) ^ k / (k : ℝ)| ≤ 1 / 2 := by
        rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ))]
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hk2)
      linarith [(abs_le.1 habs).2]
    rw [← Real.log_prod (fun k hk => ne_of_gt (hpos k hk))]
    have hprod := prod_telescope M
    have hIcc : Finset.Icc 1 (2 * M) = insert 1 (Finset.Icc 2 (2 * M)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)] at hprod
    have hf1 : (1 : ℝ) - (-1 : ℝ) ^ 1 / ((1 : ℕ) : ℝ) = 2 := by norm_num
    rw [hf1] at hprod
    have hval : ∏ k ∈ Finset.Icc 2 (2 * M), (1 - (-1 : ℝ) ^ k / (k : ℝ)) = 1 / 2 := by linarith
    rw [hval, one_div, Real.log_inv]
  have hP1 : Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc 2 (2 * M), -((-1 : ℝ) ^ k / (k : ℝ)))
      atTop (𝓝 (Real.log 2 - 1)) := by
    have h1 := tendsto_alt_harmonic.sub_const (1 : ℝ)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hIcc : Finset.Icc 1 (2 * M) = insert 1 (Finset.Icc 2 (2 * M)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hrest : ∑ k ∈ Finset.Icc 2 (2 * M), (-1 : ℝ) ^ (k + 1) / (k : ℝ) =
        ∑ k ∈ Finset.Icc 2 (2 * M), -((-1 : ℝ) ^ k / (k : ℝ)) := by
      apply Finset.sum_congr rfl; intro k _; rw [pow_succ]; ring
    rw [hrest]; norm_num
  have hP2 : Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc 2 (2 * M), -(1 : ℝ) / (2 * (k : ℝ) ^ 2))
      atTop (𝓝 (∑' k, PowerSeries.coeff k W)) := by
    have hW_B2 : ∀ k, |PowerSeries.coeff k W| ≤ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      intro k; simp only [W, PowerSeries.coeff_mk]
      split_ifs with hk
      · rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ) ^ 2)]
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        push_cast; nlinarith
      · rw [abs_zero]; positivity
    have hsW := (summable_of_B2 (by norm_num) hW_B2).2
    have hlim := hsW.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun M hM => by omega⟩ :
        Tendsto (fun M : ℕ => 2 * M + 1) atTop atTop)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    dsimp only [Function.comp_apply]
    have hsplit : Finset.range (2 * M + 1) = insert 0 (insert 1 (Finset.Icc 2 (2 * M))) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [W, PowerSeries.coeff_mk]
    norm_num
    apply Finset.sum_congr rfl; intro k hk
    rw [if_pos (Finset.mem_Icc.1 hk).1]
  have hLimRHS := (hP1.add hP2).sub tendsto_sum_tailLog
  have hEq : ∀ᶠ M : ℕ in atTop,
      ((∑ k ∈ Finset.Icc 2 (2 * M), -((-1 : ℝ) ^ k / (k : ℝ))) +
        ∑ k ∈ Finset.Icc 2 (2 * M), -(1 : ℝ) / (2 * (k : ℝ) ^ 2)) -
        ∑ k ∈ Finset.Icc 2 (2 * M), tailLog k = -Real.log 2 := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← hsum_log M hM]
    apply Finset.sum_congr rfl; intro k hk
    rw [hlog_k k (Finset.mem_Icc.1 hk).1]; ring
  have hId : (Real.log 2 - 1) + (∑' k, PowerSeries.coeff k W) -
      (∑' n, PowerSeries.coeff n U * (-1 : ℝ) ^ n) = -Real.log 2 :=
    tendsto_nhds_unique hLimRHS (tendsto_const_nhds.congr' (hEq.mono fun _ h => h.symm))
  have hExpArg : -1 + (∑' k, PowerSeries.coeff k W) -
      (∑' n, PowerSeries.coeff n U * (-1 : ℝ) ^ n) = -(2 * Real.log 2) := by linarith
  rw [hExpArg, Real.exp_neg, show (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by norm_num)]
  norm_num

/-! ### 4. `B₂` asymptotics for `pexp W` and final convolution `F = P * E₂` -/

theorem tendsto_conv_B2_pref {a b : ℕ → ℝ} {β : ℝ} (M : ℕ)
    (hLb : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * b n) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ∑ j ∈ Finset.range M, a j * b (n - j))
      atTop (𝓝 ((∑ j ∈ Finset.range M, a j) * β)) := by
  rw [Finset.sum_mul]
  have h1 : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range M, a j * ((n : ℝ) ^ 2 * b (n - j)))
      atTop (𝓝 (∑ j ∈ Finset.range M, a j * β)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    refine Tendsto.const_mul (a j) ?_
    have hshift : Tendsto (fun n : ℕ => ((n - j : ℕ) : ℝ) ^ 2 * b (n - j)) atTop (𝓝 β) :=
      hLb.comp (Filter.tendsto_atTop_atTop.2 fun k => ⟨k + j, fun n hn => by omega⟩)
    have hrat : Tendsto (fun n : ℕ => ((n : ℝ) / ((n - j : ℕ) : ℝ)) ^ 2) atTop (𝓝 1) := by
      have h1' : Tendsto (fun n : ℕ => (n : ℝ) / ((n - j : ℕ) : ℝ)) atTop (𝓝 1) := by
        have heq : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((n - j : ℕ) : ℝ) = 1 / (1 - (j : ℝ) / (n : ℝ)) := by
          filter_upwards [eventually_ge_atTop (j + 1)] with n hn
          have hnpos : 0 < n := by omega
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          have hnj : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
          rw [hnj]; field_simp
        have hden : Tendsto (fun n : ℕ => (1 : ℝ) - (j : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        have hq := (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
        rw [div_one] at hq
        exact hq.congr' (heq.mono fun _ h => h.symm)
      simpa using h1'.pow 2
    have hmul := hrat.mul hshift
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (j + 1)] with n hn
    have hnjpos : 0 < n - j := by omega
    have hnj0 : ((n - j : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  refine h1.congr fun n => ?_
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

theorem tendsto_conv_B2 {a b : ℕ → ℝ} {A B α β Sa Sb : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ n, |a n| ≤ A / ((n + 1 : ℕ) : ℝ) ^ 2)
    (hb : ∀ n, |b n| ≤ B / ((n + 1 : ℕ) : ℝ) ^ 2)
    (hSa : HasSum a Sa) (hSb : HasSum b Sb)
    (hLa : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * a n) atTop (𝓝 α))
    (hLb : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * b n) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ∑ j ∈ Finset.range (n + 1), a j * b (n - j))
      atTop (𝓝 (Sa * β + Sb * α)) := by
  have hsa_abs := (summable_of_B2 hA ha).1
  have hsb_abs := (summable_of_B2 hB hb).1
  rw [Metric.tendsto_atTop]
  intro ε hε
  let D : ℝ := 1 + |α| + |β| + 4 * A + 4 * B
  have hD : 0 < D := by positivity
  -- Choose M so tails of |a| and |b| past M are < ε / (6 * D)
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.1 hsa_abs.hasSum.tendsto_sum_nat (ε / (6 * D)) (by positivity)
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.1 hsb_abs.hasSum.tendsto_sum_nat (ε / (6 * D)) (by positivity)
  let M := max M₁ M₂
  have hta : ∀ K : ℕ, M ≤ K → ∑ j ∈ Finset.Ico M K, |a j| < ε / (6 * D) := by
    intro K hMK
    have hle : ∑ j ∈ Finset.range K, |a j| ≤ ∑' j, |a j| := sum_le_hasSum _ (fun _ _ => abs_nonneg _) hsa_abs.hasSum
    have hcl : (∑' j, |a j|) - ∑ j ∈ Finset.range M, |a j| < ε / (6 * D) := by
      have hnn : 0 ≤ (∑' j, |a j|) - ∑ j ∈ Finset.range M, |a j| :=
        sub_nonneg.2 (sum_le_hasSum _ (fun _ _ => abs_nonneg _) hsa_abs.hasSum)
      have hcl' : |((∑' j, |a j|) - ∑ j ∈ Finset.range M, |a j|)| < ε / (6 * D) := by
        simpa [Real.dist_eq, abs_sub_comm] using hM₁ M (le_max_left _ _)
      rwa [abs_of_nonneg hnn] at hcl'
    have hsp : ∑ j ∈ Finset.range K, |a j| =
        (∑ j ∈ Finset.range M, |a j|) + ∑ j ∈ Finset.Ico M K, |a j| := by
      rw [← Finset.sum_union (Finset.disjoint_left.2 fun x hx1 hx2 => by
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    linarith
  have htb : ∀ K : ℕ, M ≤ K → ∑ j ∈ Finset.Ico M K, |b j| < ε / (6 * D) := by
    intro K hMK
    have hle : ∑ j ∈ Finset.range K, |b j| ≤ ∑' j, |b j| := sum_le_hasSum _ (fun _ _ => abs_nonneg _) hsb_abs.hasSum
    have hcl : (∑' j, |b j|) - ∑ j ∈ Finset.range M, |b j| < ε / (6 * D) := by
      have hnn : 0 ≤ (∑' j, |b j|) - ∑ j ∈ Finset.range M, |b j| :=
        sub_nonneg.2 (sum_le_hasSum _ (fun _ _ => abs_nonneg _) hsb_abs.hasSum)
      have hcl' : |((∑' j, |b j|) - ∑ j ∈ Finset.range M, |b j|)| < ε / (6 * D) := by
        simpa [Real.dist_eq, abs_sub_comm] using hM₂ M (le_max_right _ _)
      rwa [abs_of_nonneg hnn] at hcl'
    have hsp : ∑ j ∈ Finset.range K, |b j| =
        (∑ j ∈ Finset.range M, |b j|) + ∑ j ∈ Finset.Ico M K, |b j| := by
      rw [← Finset.sum_union (Finset.disjoint_left.2 fun x hx1 hx2 => by
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    linarith
  have hSa_diff : |(∑ j ∈ Finset.range M, a j) - Sa| ≤ ε / (6 * D) := by
    have h1 : Sa - ∑ j ∈ Finset.range M, a j = ∑' j, a (j + M) := by
      have := hSa.tsum_eq
      have hsp := (summable_of_B2 hA ha).2.sum_add_tsum_nat_add M
      linarith
    rw [abs_sub_comm, h1]
    have hsh : Summable (fun j => |a (j + M)|) := (summable_nat_add_iff (f := fun j => |a j|) M).2 hsa_abs
    calc |∑' j, a (j + M)| ≤ ∑' j, |a (j + M)| := abs_tsum_le hsh
      _ = (∑' j, |a j|) - ∑ j ∈ Finset.range M, |a j| := by
          have := hsa_abs.sum_add_tsum_nat_add M; linarith
      _ ≤ ε / (6 * D) := by
          have hnn : 0 ≤ (∑' j, |a j|) - ∑ j ∈ Finset.range M, |a j| :=
            sub_nonneg.2 (sum_le_hasSum _ (fun _ _ => abs_nonneg _) hsa_abs.hasSum)
          have hcl' : |((∑' j, |a j|) - ∑ j ∈ Finset.range M, |a j|)| < ε / (6 * D) := by
            simpa [Real.dist_eq, abs_sub_comm] using hM₁ M (le_max_left _ _)
          linarith [abs_of_nonneg hnn]
  have hSb_diff : |(∑ j ∈ Finset.range M, b j) - Sb| ≤ ε / (6 * D) := by
    have h1 : Sb - ∑ j ∈ Finset.range M, b j = ∑' j, b (j + M) := by
      have := hSb.tsum_eq
      have hsp := (summable_of_B2 hB hb).2.sum_add_tsum_nat_add M
      linarith
    rw [abs_sub_comm, h1]
    have hsh : Summable (fun j => |b (j + M)|) := (summable_nat_add_iff (f := fun j => |b j|) M).2 hsb_abs
    calc |∑' j, b (j + M)| ≤ ∑' j, |b (j + M)| := abs_tsum_le hsh
      _ = (∑' j, |b j|) - ∑ j ∈ Finset.range M, |b j| := by
          have := hsb_abs.sum_add_tsum_nat_add M; linarith
      _ ≤ ε / (6 * D) := by
          have hnn : 0 ≤ (∑' j, |b j|) - ∑ j ∈ Finset.range M, |b j| :=
            sub_nonneg.2 (sum_le_hasSum _ (fun _ _ => abs_nonneg _) hsb_abs.hasSum)
          have hcl' : |((∑' j, |b j|) - ∑ j ∈ Finset.range M, |b j|)| < ε / (6 * D) := by
            simpa [Real.dist_eq, abs_sub_comm] using hM₂ M (le_max_right _ _)
          linarith [abs_of_nonneg hnn]
  -- Left and right finite blocks converge to (∑_{j<M} a j)*β and (∑_{i<M} b i)*α
  have hL_left : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ∑ j ∈ Finset.range M, a j * b (n - j))
      atTop (𝓝 ((∑ j ∈ Finset.range M, a j) * β)) := tendsto_conv_B2_pref M hLb
  have hL_right : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ∑ i ∈ Finset.range M, a (n - i) * b i)
      atTop (𝓝 ((∑ i ∈ Finset.range M, b i) * α)) := by
    refine (tendsto_conv_B2_pref (a := b) (b := a) M hLa).congr fun n => ?_
    congr 1; apply Finset.sum_congr rfl; intro i _; ring
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hL_left (ε / 6) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hL_right (ε / 6) (by positivity)
  refine ⟨max (2 * M + 1) (max N₁ N₂), fun n hn => ?_⟩
  have hn2M : 2 * M + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnN2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  -- Split range (n + 1) into [0, M), [M, n + 1 - M), [n + 1 - M, n + 1)
  have hsplit_sum : (∑ j ∈ Finset.range (n + 1), a j * b (n - j)) =
      (∑ j ∈ Finset.range M, a j * b (n - j)) +
      (∑ j ∈ Finset.Ico M (n + 1 - M), a j * b (n - j)) +
      (∑ i ∈ Finset.range M, a (n - i) * b i) := by
    have hright : (∑ j ∈ Finset.Ico (n + 1 - M) (n + 1), a j * b (n - j)) =
        ∑ i ∈ Finset.range M, a (n - i) * b i := by
      refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨n - i, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Ico] at hj; congr 2; omega
    rw [← hright]
    have hd1 : Disjoint (Finset.range M) (Finset.Ico M (n + 1 - M)) :=
      Finset.disjoint_left.2 fun x hx1 hx2 => by rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
    have hd2 : Disjoint (Finset.range M ∪ Finset.Ico M (n + 1 - M)) (Finset.Ico (n + 1 - M) (n + 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    rw [← Finset.sum_union hd1, ← Finset.sum_union hd2]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  -- Bound middle term
  have hnpos : 0 < n := by omega
  have hmid : |(n : ℝ) ^ 2 * ∑ j ∈ Finset.Ico M (n + 1 - M), a j * b (n - j)| ≤
      4 * B * (ε / (6 * D)) + 4 * A * (ε / (6 * D)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
    calc (n : ℝ) ^ 2 * |∑ j ∈ Finset.Ico M (n + 1 - M), a j * b (n - j)|
        ≤ (n : ℝ) ^ 2 * ∑ j ∈ Finset.Ico M (n + 1 - M), |a j| * |b (n - j)| := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _))
      _ = (n : ℝ) ^ 2 * (∑ j ∈ (Finset.Ico M (n + 1 - M)).filter (fun j => j ≤ n / 2), |a j| * |b (n - j)|) +
          (n : ℝ) ^ 2 * (∑ j ∈ (Finset.Ico M (n + 1 - M)).filter (fun j => ¬ j ≤ n / 2), |a j| * |b (n - j)|) := by
          rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
      _ ≤ 4 * B * (ε / (6 * D)) + 4 * A * (ε / (6 * D)) := by
          apply add_le_add
          · calc (n : ℝ) ^ 2 * ∑ j ∈ (Finset.Ico M (n + 1 - M)).filter (fun j => j ≤ n / 2), |a j| * |b (n - j)|
                ≤ (n : ℝ) ^ 2 * ∑ j ∈ (Finset.Ico M (n + 1 - M)).filter (fun j => j ≤ n / 2),
                    |a j| * (4 * B / (n : ℝ) ^ 2) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  apply Finset.sum_le_sum; intro j hj
                  have hjle : j ≤ n / 2 := (Finset.mem_filter.1 hj).2
                  have hsq : (n : ℝ) ^ 2 ≤ 4 * ((n - j + 1 : ℕ) : ℝ) ^ 2 := by
                    have : n ≤ 2 * (n - j + 1) := by omega
                    have hr : (n : ℝ) ≤ 2 * ((n - j + 1 : ℕ) : ℝ) := by exact_mod_cast this
                    nlinarith
                  have hb' : |b (n - j)| ≤ 4 * B / (n : ℝ) ^ 2 := by
                    calc |b (n - j)| ≤ B / ((n - j + 1 : ℕ) : ℝ) ^ 2 := hb (n - j)
                      _ = 4 * B / (4 * ((n - j + 1 : ℕ) : ℝ) ^ 2) := by field_simp
                      _ ≤ 4 * B / (n : ℝ) ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
                  exact mul_le_mul_of_nonneg_left hb' (abs_nonneg _)
              _ = 4 * B * ∑ j ∈ (Finset.Ico M (n + 1 - M)).filter (fun j => j ≤ n / 2), |a j| := by
                  rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
                  have hn0 : (n : ℝ) ≠ 0 := by positivity
                  field_simp
              _ ≤ 4 * B * ∑ j ∈ Finset.Ico M (n + 1), |a j| := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
                  intro j hj; have h1 := (Finset.mem_filter.1 hj).1
                  rw [Finset.mem_Ico] at h1 ⊢; omega
              _ ≤ 4 * B * (ε / (6 * D)) :=
                  mul_le_mul_of_nonneg_left (le_of_lt (hta (n + 1) (by omega))) (by positivity)
          · calc (n : ℝ) ^ 2 * ∑ j ∈ (Finset.Ico M (n + 1 - M)).filter (fun j => ¬ j ≤ n / 2), |a j| * |b (n - j)|
                ≤ (n : ℝ) ^ 2 * ∑ j ∈ (Finset.Ico M (n + 1 - M)).filter (fun j => ¬ j ≤ n / 2),
                    (4 * A / (n : ℝ) ^ 2) * |b (n - j)| := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  apply Finset.sum_le_sum; intro j hj
                  have hjgt : ¬ j ≤ n / 2 := (Finset.mem_filter.1 hj).2
                  have hsq : (n : ℝ) ^ 2 ≤ 4 * ((j + 1 : ℕ) : ℝ) ^ 2 := by
                    have : n ≤ 2 * (j + 1) := by omega
                    have hr : (n : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast this
                    nlinarith
                  have ha' : |a j| ≤ 4 * A / (n : ℝ) ^ 2 := by
                    calc |a j| ≤ A / ((j + 1 : ℕ) : ℝ) ^ 2 := ha j
                      _ = 4 * A / (4 * ((j + 1 : ℕ) : ℝ) ^ 2) := by field_simp
                      _ ≤ 4 * A / (n : ℝ) ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
                  exact mul_le_mul_of_nonneg_right ha' (abs_nonneg _)
              _ = 4 * A * ∑ j ∈ (Finset.Ico M (n + 1 - M)).filter (fun j => ¬ j ≤ n / 2), |b (n - j)| := by
                  rw [← Finset.mul_sum, ← mul_assoc]; congr 1
                  have hn0 : (n : ℝ) ≠ 0 := by positivity
                  field_simp
              _ ≤ 4 * A * ∑ i ∈ Finset.Ico M (n + 1), |b i| := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  have hbij : (∑ j ∈ (Finset.Ico M (n + 1 - M)).filter (fun j => ¬ j ≤ n / 2), |b (n - j)|) =
                      ∑ i ∈ ((Finset.Ico M (n + 1 - M)).filter (fun j => ¬ j ≤ n / 2)).image (fun j => n - j), |b i| := by
                    symm
                    refine Finset.sum_image fun j₁ hj₁ j₂ hj₂ h => ?_
                    have h1 := Finset.mem_Ico.1 (Finset.mem_filter.1 hj₁).1
                    have h2 := Finset.mem_Ico.1 (Finset.mem_filter.1 hj₂).1
                    omega
                  rw [hbij]
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
                  intro i hi; rcases Finset.mem_image.1 hi with ⟨j, hj, rfl⟩
                  have h1 := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1
                  exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
              _ ≤ 4 * A * (ε / (6 * D)) :=
                  mul_le_mul_of_nonneg_left (le_of_lt (htb (n + 1) (by omega))) (by positivity)
  -- Wait: avoid strict < when A = 0 by adding ε / 6 slack!
  rw [Real.dist_eq, hsplit_sum, mul_add, mul_add]
  have h1 : |(n : ℝ) ^ 2 * ∑ j ∈ Finset.range M, a j * b (n - j) - (∑ j ∈ Finset.range M, a j) * β| < ε / 6 := by
    simpa [Real.dist_eq] using hN₁ n hnN1
  have h2 : |(n : ℝ) ^ 2 * ∑ i ∈ Finset.range M, a (n - i) * b i - (∑ i ∈ Finset.range M, b i) * α| < ε / 6 := by
    simpa [Real.dist_eq] using hN₂ n hnN2
  have h3 : |(∑ j ∈ Finset.range M, a j) * β - Sa * β| ≤ |β| * (ε / (6 * D)) := by
    rw [← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hSa_diff (abs_nonneg β)
  have h4 : |(∑ i ∈ Finset.range M, b i) * α - Sb * α| ≤ |α| * (ε / (6 * D)) := by
    rw [← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hSb_diff (abs_nonneg α)
  have hD_le : (|β| + |α| + 4 * B + 4 * A) * (ε / (6 * D)) < ε / 6 := by
    have hlt : |β| + |α| + 4 * B + 4 * A < D := by dsimp [D]; linarith
    calc (|β| + |α| + 4 * B + 4 * A) * (ε / (6 * D))
        < D * (ε / (6 * D)) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = ε / 6 := by field_simp
  have htri : |((n : ℝ) ^ 2 * ∑ j ∈ Finset.range M, a j * b (n - j) +
      (n : ℝ) ^ 2 * ∑ j ∈ Finset.Ico M (n + 1 - M), a j * b (n - j) +
      (n : ℝ) ^ 2 * ∑ i ∈ Finset.range M, a (n - i) * b i) - (Sa * β + Sb * α)| ≤
      |(n : ℝ) ^ 2 * ∑ j ∈ Finset.range M, a j * b (n - j) - (∑ j ∈ Finset.range M, a j) * β| +
      |(∑ j ∈ Finset.range M, a j) * β - Sa * β| +
      |(n : ℝ) ^ 2 * ∑ i ∈ Finset.range M, a (n - i) * b i - (∑ i ∈ Finset.range M, b i) * α| +
      |(∑ i ∈ Finset.range M, b i) * α - Sb * α| +
      |(n : ℝ) ^ 2 * ∑ j ∈ Finset.Ico M (n + 1 - M), a j * b (n - j)| := by
    have hrew : ((n : ℝ) ^ 2 * ∑ j ∈ Finset.range M, a j * b (n - j) +
        (n : ℝ) ^ 2 * ∑ j ∈ Finset.Ico M (n + 1 - M), a j * b (n - j) +
        (n : ℝ) ^ 2 * ∑ i ∈ Finset.range M, a (n - i) * b i) - (Sa * β + Sb * α) =
      (((n : ℝ) ^ 2 * ∑ j ∈ Finset.range M, a j * b (n - j) - (∑ j ∈ Finset.range M, a j) * β) +
       ((∑ j ∈ Finset.range M, a j) * β - Sa * β)) +
      (((n : ℝ) ^ 2 * ∑ i ∈ Finset.range M, a (n - i) * b i - (∑ i ∈ Finset.range M, b i) * α) +
       ((∑ i ∈ Finset.range M, b i) * α - Sb * α)) +
      ((n : ℝ) ^ 2 * ∑ j ∈ Finset.Ico M (n + 1 - M), a j * b (n - j)) := by ring
    rw [hrew]
    linarith [abs_add_le
      ((((n : ℝ) ^ 2 * ∑ j ∈ Finset.range M, a j * b (n - j) - (∑ j ∈ Finset.range M, a j) * β) +
       ((∑ j ∈ Finset.range M, a j) * β - Sa * β)) +
      (((n : ℝ) ^ 2 * ∑ i ∈ Finset.range M, a (n - i) * b i - (∑ i ∈ Finset.range M, b i) * α) +
       ((∑ i ∈ Finset.range M, b i) * α - Sb * α)))
      ((n : ℝ) ^ 2 * ∑ j ∈ Finset.Ico M (n + 1 - M), a j * b (n - j)),
      abs_add_le
      (((n : ℝ) ^ 2 * ∑ j ∈ Finset.range M, a j * b (n - j) - (∑ j ∈ Finset.range M, a j) * β) +
       ((∑ j ∈ Finset.range M, a j) * β - Sa * β))
      (((n : ℝ) ^ 2 * ∑ i ∈ Finset.range M, a (n - i) * b i - (∑ i ∈ Finset.range M, b i) * α) +
       ((∑ i ∈ Finset.range M, b i) * α - Sb * α)),
      abs_add_le
      ((n : ℝ) ^ 2 * ∑ j ∈ Finset.range M, a j * b (n - j) - (∑ j ∈ Finset.range M, a j) * β)
      ((∑ j ∈ Finset.range M, a j) * β - Sa * β),
      abs_add_le
      ((n : ℝ) ^ 2 * ∑ i ∈ Finset.range M, a (n - i) * b i - (∑ i ∈ Finset.range M, b i) * α)
      ((∑ i ∈ Finset.range M, b i) * α - Sb * α)]
  linarith

theorem W_B2 (k : ℕ) : |PowerSeries.coeff k W| ≤ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
  simp only [W, PowerSeries.coeff_mk]
  split_ifs with hk
  · rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ) ^ 2)]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; nlinarith
  · rw [abs_zero]; positivity

theorem tendsto_W_pow (r : ℕ) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ 2 * PowerSeries.coeff k (W ^ r))
      atTop (𝓝 ((r : ℝ) * (∑' j, PowerSeries.coeff j W) ^ (r - 1) * (-(1 : ℝ) / 2))) := by
  induction r with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [PowerSeries.coeff_one, if_neg (by omega), mul_zero]
  | succ r ih =>
    cases r with
    | zero =>
      simp only [zero_add, pow_one, Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with k hk
      simp only [W, PowerSeries.coeff_mk, if_pos hk]
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      field_simp
    | succ r' =>
      have hsW := (summable_of_B2 (by norm_num) W_B2).2
      have hsWr := (summable_of_B2 (by positivity) (pow_B2 (by norm_num) W_B2 (r' + 1) (by omega))).2
      have hSWr : HasSum (fun k => PowerSeries.coeff k (W ^ (r' + 1)))
          ((∑' j, PowerSeries.coeff j W) ^ (r' + 1)) := by
        have h := tsum_pow_eval (by norm_num) W_B2 1 (by norm_num) (r' + 1)
        simp only [one_pow, mul_one] at h
        rw [← h]; exact hsWr.hasSum
      have hLW : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 * PowerSeries.coeff k W) atTop (𝓝 (-(1 : ℝ) / 2)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with k hk
        simp only [W, PowerSeries.coeff_mk, if_pos hk]
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp
      have hconv := tendsto_conv_B2 (by positivity) (by norm_num)
        (pow_B2 (by norm_num) W_B2 (r' + 1) (by omega)) W_B2 hSWr hsW.hasSum ih hLW
      have htarget : (∑' j, PowerSeries.coeff j W) ^ (r' + 1) * (-(1 : ℝ) / 2) +
          (∑' j, PowerSeries.coeff j W) * (((r' + 1 : ℕ) : ℝ) * (∑' j, PowerSeries.coeff j W) ^ (r' + 1 - 1) * (-(1 : ℝ) / 2)) =
          ((r' + 2 : ℕ) : ℝ) * (∑' j, PowerSeries.coeff j W) ^ (r' + 1) * (-(1 : ℝ) / 2) := by
        rw [Nat.add_sub_cancel, pow_succ']
        push_cast; ring
      rw [htarget] at hconv
      refine hconv.congr fun k => ?_
      rw [pow_succ W (r' + 1), coeff_mul_eq_sum_range]

theorem tendsto_pexp_W :
    Tendsto (fun k : ℕ => (k : ℝ) ^ 2 * PowerSeries.coeff k (pexp W))
      atTop (𝓝 (-(1 : ℝ) / 2 * Real.exp (∑' j, PowerSeries.coeff j W))) := by
  let S := ∑' j, PowerSeries.coeff j W
  have hhasExp : HasSum (fun r : ℕ => S ^ r / (r.factorial : ℝ)) (Real.exp S) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp S
  have hhasL : HasSum (fun r : ℕ => (r : ℝ) * S ^ (r - 1) * (-(1 : ℝ) / 2) / (r.factorial : ℝ))
      (-(1 : ℝ) / 2 * Real.exp S) := by
    have hshift : HasSum (fun r : ℕ => (-(1 : ℝ) / 2) * (S ^ r / (r.factorial : ℝ)))
        (-(1 : ℝ) / 2 * Real.exp S) := hhasExp.mul_left _
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    refine hshift.congr_fun fun r => ?_
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne : ((r : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hhasM : HasSum (fun r : ℕ => (32 : ℝ) ^ r / (r.factorial : ℝ)) (Real.exp 32) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp 32
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.1 hhasL.tendsto_sum_nat (ε / 3) (by positivity)
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.1 hhasM.tendsto_sum_nat (ε / 3) (by positivity)
  let R := max R₁ (max R₂ 1)
  have hL_close : |(∑ r ∈ Finset.range R, (r : ℝ) * S ^ (r - 1) * (-(1 : ℝ) / 2) / (r.factorial : ℝ)) -
      (-(1 : ℝ) / 2 * Real.exp S)| < ε / 3 := by
    simpa [Real.dist_eq] using hR₁ R (le_max_left _ _)
  have hM_tail : ∀ K : ℕ, R ≤ K → ∑ r ∈ Finset.Ico R K, (32 : ℝ) ^ r / (r.factorial : ℝ) < ε / 3 := by
    intro K hRK
    have hle : ∑ r ∈ Finset.range K, (32 : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp 32 :=
      sum_le_hasSum _ (fun _ _ => by positivity) hhasM
    have hcl : Real.exp 32 - ∑ r ∈ Finset.range R, (32 : ℝ) ^ r / (r.factorial : ℝ) < ε / 3 := by
      have hnn : 0 ≤ Real.exp 32 - ∑ r ∈ Finset.range R, (32 : ℝ) ^ r / (r.factorial : ℝ) :=
        sub_nonneg.2 (sum_le_hasSum _ (fun _ _ => by positivity) hhasM)
      have hcl' : |Real.exp 32 - ∑ r ∈ Finset.range R, (32 : ℝ) ^ r / (r.factorial : ℝ)| < ε / 3 := by
        simpa [Real.dist_eq, abs_sub_comm] using hR₂ R (le_trans (le_max_left _ _) (le_max_right _ _))
      rwa [abs_of_nonneg hnn] at hcl'
    have hsp : ∑ r ∈ Finset.range K, (32 : ℝ) ^ r / (r.factorial : ℝ) =
        (∑ r ∈ Finset.range R, (32 : ℝ) ^ r / (r.factorial : ℝ)) +
          ∑ r ∈ Finset.Ico R K, (32 : ℝ) ^ r / (r.factorial : ℝ) := by
      rw [← Finset.sum_union (Finset.disjoint_left.2 fun x hx1 hx2 => by
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    linarith
  have hPref : Tendsto (fun k : ℕ => ∑ r ∈ Finset.range R, (k : ℝ) ^ 2 * PowerSeries.coeff k (W ^ r) / (r.factorial : ℝ))
      atTop (𝓝 (∑ r ∈ Finset.range R, (r : ℝ) * S ^ (r - 1) * (-(1 : ℝ) / 2) / (r.factorial : ℝ))) :=
    tendsto_finsetSum _ fun r _ => (tendsto_W_pow r).div_const _
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hPref (ε / 3) (by positivity)
  refine ⟨max K₀ R, fun k hk => ?_⟩
  have hkR : R ≤ k := le_trans (le_max_right _ _) hk
  have hkK0 : K₀ ≤ k := le_trans (le_max_left _ _) hk
  have hsplit : (k : ℝ) ^ 2 * PowerSeries.coeff k (pexp W) =
      (∑ r ∈ Finset.range R, (k : ℝ) ^ 2 * PowerSeries.coeff k (W ^ r) / (r.factorial : ℝ)) +
      (∑ r ∈ Finset.Ico R (k + 1), (k : ℝ) ^ 2 * PowerSeries.coeff k (W ^ r) / (r.factorial : ℝ)) := by
    simp only [pexp, PowerSeries.coeff_mk, Finset.mul_sum]
    have hrew : ∀ r, (k : ℝ) ^ 2 * (PowerSeries.coeff k (W ^ r) / (r.factorial : ℝ)) =
        (k : ℝ) ^ 2 * PowerSeries.coeff k (W ^ r) / (r.factorial : ℝ) := fun _ => by ring
    simp_rw [hrew]
    rw [← Finset.sum_union (Finset.disjoint_left.2 fun x hx1 hx2 => by
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have htail : |∑ r ∈ Finset.Ico R (k + 1), (k : ℝ) ^ 2 * PowerSeries.coeff k (W ^ r) / (r.factorial : ℝ)| < ε / 3 := by
    calc |∑ r ∈ Finset.Ico R (k + 1), (k : ℝ) ^ 2 * PowerSeries.coeff k (W ^ r) / (r.factorial : ℝ)|
        ≤ ∑ r ∈ Finset.Ico R (k + 1), |(k : ℝ) ^ 2 * PowerSeries.coeff k (W ^ r) / (r.factorial : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.Ico R (k + 1), (32 : ℝ) ^ r / (r.factorial : ℝ) := by
          apply Finset.sum_le_sum; intro r hr
          have hr1 : 1 ≤ r := by
            have := (Finset.mem_Ico.1 hr).1; have : 1 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _); omega
          rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2),
            abs_of_pos (by positivity : (0 : ℝ) < (r.factorial : ℝ))]
          have h1 := pow_B2 (by norm_num) W_B2 r hr1 k
          rw [show (16 : ℝ) * 2 = 32 by norm_num] at h1
          have hsq : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            push_cast; nlinarith
          have h2 : (k : ℝ) ^ 2 * |PowerSeries.coeff k (W ^ r)| ≤ (32 : ℝ) ^ r := by
            calc (k : ℝ) ^ 2 * |PowerSeries.coeff k (W ^ r)|
                ≤ (k : ℝ) ^ 2 * ((32 : ℝ) ^ r / ((k + 1 : ℕ) : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = ((k : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) * (32 : ℝ) ^ r := by ring
              _ ≤ 1 * (32 : ℝ) ^ r :=
                  mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 hsq) (by positivity)
              _ = (32 : ℝ) ^ r := one_mul _
          exact div_le_div_of_nonneg_right h2 (by positivity)
      _ < ε / 3 := hM_tail (k + 1) (by omega)
  have hpref_close : |(∑ r ∈ Finset.range R, (k : ℝ) ^ 2 * PowerSeries.coeff k (W ^ r) / (r.factorial : ℝ)) -
      ∑ r ∈ Finset.range R, (r : ℝ) * S ^ (r - 1) * (-(1 : ℝ) / 2) / (r.factorial : ℝ)| < ε / 3 := by
    simpa [Real.dist_eq] using hK₀ k hkK0
  rw [Real.dist_eq, hsplit]
  have hrew : (∑ r ∈ Finset.range R, (k : ℝ) ^ 2 * PowerSeries.coeff k (W ^ r) / (r.factorial : ℝ)) +
      (∑ r ∈ Finset.Ico R (k + 1), (k : ℝ) ^ 2 * PowerSeries.coeff k (W ^ r) / (r.factorial : ℝ)) -
      (-(1 : ℝ) / 2 * Real.exp S) =
    (((∑ r ∈ Finset.range R, (k : ℝ) ^ 2 * PowerSeries.coeff k (W ^ r) / (r.factorial : ℝ)) -
      ∑ r ∈ Finset.range R, (r : ℝ) * S ^ (r - 1) * (-(1 : ℝ) / 2) / (r.factorial : ℝ)) +
     ((∑ r ∈ Finset.range R, (r : ℝ) * S ^ (r - 1) * (-(1 : ℝ) / 2) / (r.factorial : ℝ)) -
      (-(1 : ℝ) / 2 * Real.exp S))) +
    (∑ r ∈ Finset.Ico R (k + 1), (k : ℝ) ^ 2 * PowerSeries.coeff k (W ^ r) / (r.factorial : ℝ)) := by ring
  rw [hrew]
  linarith [abs_add_le
    (((∑ r ∈ Finset.range R, (k : ℝ) ^ 2 * PowerSeries.coeff k (W ^ r) / (r.factorial : ℝ)) -
      ∑ r ∈ Finset.range R, (r : ℝ) * S ^ (r - 1) * (-(1 : ℝ) / 2) / (r.factorial : ℝ)) +
     ((∑ r ∈ Finset.range R, (r : ℝ) * S ^ (r - 1) * (-(1 : ℝ) / 2) / (r.factorial : ℝ)) -
      (-(1 : ℝ) / 2 * Real.exp S)))
    (∑ r ∈ Finset.Ico R (k + 1), (k : ℝ) ^ 2 * PowerSeries.coeff k (W ^ r) / (r.factorial : ℝ)),
    abs_add_le
    ((∑ r ∈ Finset.range R, (k : ℝ) ^ 2 * PowerSeries.coeff k (W ^ r) / (r.factorial : ℝ)) -
      ∑ r ∈ Finset.range R, (r : ℝ) * S ^ (r - 1) * (-(1 : ℝ) / 2) / (r.factorial : ℝ))
    ((∑ r ∈ Finset.range R, (r : ℝ) * S ^ (r - 1) * (-(1 : ℝ) / 2) / (r.factorial : ℝ)) -
      (-(1 : ℝ) / 2 * Real.exp S))]

theorem E2_B2 (n : ℕ) : |PowerSeries.coeff n E2| ≤ 4 * Real.exp 32 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  dsimp [E2]
  rw [coeff_substSq]
  split_ifs with hn
  · have h := pexp_B2 (by norm_num) W_B2 (n / 2)
    rw [show (16 : ℝ) * 2 = 32 by norm_num] at h
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((n / 2 + 1 : ℕ) : ℝ) ^ 2 := by
      have : n + 1 ≤ 2 * (n / 2 + 1) := by omega
      have hr : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
      nlinarith
    calc |PowerSeries.coeff (n / 2) (pexp W)|
        ≤ Real.exp 32 / ((n / 2 + 1 : ℕ) : ℝ) ^ 2 := h
      _ = 4 * Real.exp 32 / (4 * ((n / 2 + 1 : ℕ) : ℝ) ^ 2) := by field_simp
      _ ≤ 4 * Real.exp 32 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  · rw [abs_zero]; positivity

theorem tendsto_F_coeff_pref (b M : ℕ) (hb : b < 2) :
    Tendsto (fun m : ℕ =>
        (-1 : ℝ) ^ (2 * m + b) * ((2 * m + b : ℕ) : ℝ) ^ 2 *
          ∑ j ∈ Finset.range M, PowerSeries.coeff j P * PowerSeries.coeff (2 * m + b - j) E2)
      atTop (𝓝 ((-1 : ℝ) ^ b * (-2 * Real.exp (∑' j, PowerSeries.coeff j W)) *
        ∑ j ∈ Finset.range M, if j % 2 = b then PowerSeries.coeff j P else 0)) := by
  let L2 : ℝ := -2 * Real.exp (∑' j, PowerSeries.coeff j W)
  have h1 : Tendsto (fun m : ℕ =>
      ∑ j ∈ Finset.range M, (-1 : ℝ) ^ b * PowerSeries.coeff j P *
        (((2 * m + b : ℕ) : ℝ) ^ 2 * PowerSeries.coeff (2 * m + b - j) E2))
      atTop (𝓝 (∑ j ∈ Finset.range M, (-1 : ℝ) ^ b * PowerSeries.coeff j P *
        (if j % 2 = b then L2 else 0))) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    refine Tendsto.const_mul _ ?_
    by_cases hj : j % 2 = b
    · rw [if_pos hj]
      have hq_lim : Tendsto (fun m : ℕ => ((2 * m + b - j) / 2 : ℕ)) atTop atTop :=
        Filter.tendsto_atTop_atTop.2 fun K => ⟨K + j + 1, fun m hm => by omega⟩
      have hW_lim := (tendsto_pexp_W.comp hq_lim).const_mul (4 : ℝ)
      have h4val : (4 : ℝ) * (-(1 : ℝ) / 2 * Real.exp (∑' i, PowerSeries.coeff i W)) = L2 := by
        dsimp [L2]; ring
      rw [h4val] at hW_lim
      have hrat : Tendsto (fun m : ℕ => (((2 * m + b : ℕ) : ℝ) / ((2 * ((2 * m + b - j) / 2) : ℕ) : ℝ)) ^ 2)
          atTop (𝓝 1) := by
        have h1' : Tendsto (fun m : ℕ => ((2 * m + b : ℕ) : ℝ) / ((2 * ((2 * m + b - j) / 2) : ℕ) : ℝ))
            atTop (𝓝 1) := by
          have heq : ∀ᶠ m : ℕ in atTop,
              ((2 * m + b : ℕ) : ℝ) / ((2 * ((2 * m + b - j) / 2) : ℕ) : ℝ) =
              (1 + (b : ℝ) / (2 * (m : ℝ))) / (1 + ((b : ℝ) - (j : ℝ)) / (2 * (m : ℝ))) := by
            filter_upwards [eventually_ge_atTop (j + 1)] with m hm
            have h2q : 2 * ((2 * m + b - j) / 2) = 2 * m + b - j := by omega
            rw [h2q, Nat.cast_sub (by omega)]
            have hmpos : 0 < m := by omega
            have hm0 : (m : ℝ) ≠ 0 := by positivity
            push_cast; field_simp; ring
          have hnum : Tendsto (fun m : ℕ => (1 : ℝ) + (b : ℝ) / (2 * (m : ℝ))) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
              (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
          have hden : Tendsto (fun m : ℕ => (1 : ℝ) + ((b : ℝ) - (j : ℝ)) / (2 * (m : ℝ))) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
              (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
          have hq := hnum.div hden one_ne_zero
          rw [div_one] at hq
          exact hq.congr' (heq.mono fun _ h => h.symm)
        simpa using h1'.pow 2
      have hmul := hrat.mul hW_lim
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop (j + 1)] with m hm
      have hev : (2 * m + b - j) % 2 = 0 := by omega
      dsimp [E2]; rw [coeff_substSq, if_pos hev]
      have hqpos : 0 < (2 * m + b - j) / 2 := by omega
      have hpos : (0 : ℝ) < (((2 * m + b - j) / 2 : ℕ) : ℝ) := by exact_mod_cast hqpos
      push_cast; field_simp; ring
    · rw [if_neg hj]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (j + 1)] with m hm
      have hodd : (2 * m + b - j) % 2 ≠ 0 := by omega
      dsimp [E2]; rw [coeff_substSq, if_neg hodd, mul_zero]
  have htarget : (∑ j ∈ Finset.range M, (-1 : ℝ) ^ b * PowerSeries.coeff j P *
      (if j % 2 = b then L2 else 0)) =
      (-1 : ℝ) ^ b * L2 * ∑ j ∈ Finset.range M, if j % 2 = b then PowerSeries.coeff j P else 0 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
  rw [htarget] at h1
  refine h1.congr fun m => ?_
  have hsign : (-1 : ℝ) ^ (2 * m + b) = (-1 : ℝ) ^ b := by
    rw [pow_add, pow_mul]; norm_num
  rw [hsign, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

theorem tendsto_F_coeff :
    Tendsto (fun n : ℕ => (-1 : ℝ) ^ n * (n : ℝ) ^ 2 * PowerSeries.coeff n F) atTop (𝓝 (-1)) := by
  obtain ⟨C_P, hCP_pos, hCP⟩ := P_B3
  let C2 : ℝ := 4 * Real.exp 32
  let L2 : ℝ := -2 * Real.exp (∑' j, PowerSeries.coeff j W)
  have hP_B2 : ∀ n, |PowerSeries.coeff n P| ≤ C_P / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    fun n => B3_to_B2 (le_of_lt hCP_pos) hCP n
  have hsP := summable_of_B2 (le_of_lt hCP_pos) hP_B2
  have hsP_neg := summable_of_B2_sign (le_of_lt hCP_pos) hP_B2 (-1) (by norm_num)
  have hsE2 := summable_of_B2 (by positivity : 0 ≤ C2) E2_B2
  have hP_eval_id : (∑' j, PowerSeries.coeff j P * (-1 : ℝ) ^ j) * Real.exp (∑' k, PowerSeries.coeff k W) = 1 := by
    rw [P_eval_neg_one, mul_assoc, ← Real.exp_add]
    have harg : -1 - (∑' n, PowerSeries.coeff n U * (-1 : ℝ) ^ n) + (∑' k, PowerSeries.coeff k W) =
        -1 + (∑' k, PowerSeries.coeff k W) - (∑' n, PowerSeries.coeff n U * (-1 : ℝ) ^ n) := by ring
    rw [harg]
    exact eval_identity
  -- Parity-split limit of n^2 * E2[n - j]:
  --   (-1)^n * (n^2 * E2[n - j]) = if (n - j) % 2 = 0 then (-1)^j * n^2 * coeff ((n-j)/2) (pexp W) else 0
  -- Even better: split into even n and odd n!
  have hEvenOdd : ∀ b : ℕ, b < 2 →
      Tendsto (fun m : ℕ => (-1 : ℝ) ^ (2 * m + b) * ((2 * m + b : ℕ) : ℝ) ^ 2 * PowerSeries.coeff (2 * m + b) F)
        atTop (𝓝 (-1)) := by
    intro b hb
    -- Notice: (-1)^(2m+b) * ∑_{j: j % 2 = b} P_j = (P(1) + (-1)^b P(-1)) / 2 * (-1)^b = P(-1) / 2!
    have hsum_par : ∑' j, (if j % 2 = b then PowerSeries.coeff j P else 0) =
        (-1 : ℝ) ^ b * (∑' j, PowerSeries.coeff j P * (-1 : ℝ) ^ j) / 2 := by
      have hterm : ∀ j : ℕ, (if j % 2 = b then PowerSeries.coeff j P else 0) =
          (PowerSeries.coeff j P + (-1 : ℝ) ^ b * (PowerSeries.coeff j P * (-1 : ℝ) ^ j)) / 2 := by
        intro j
        have hpar : (-1 : ℝ) ^ b * (-1 : ℝ) ^ j = if j % 2 = b then 1 else -1 := by
          interval_cases b
          · rw [pow_zero, one_mul]
            by_cases hj : j % 2 = 0
            · rw [if_pos hj, show j = 2 * (j / 2) by omega, pow_mul]; norm_num
            · rw [if_neg hj, show j = 2 * (j / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
          · rw [pow_one]
            by_cases hj : j % 2 = 1
            · rw [if_pos hj, show j = 2 * (j / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
            · rw [if_neg hj, show j = 2 * (j / 2) by omega, pow_mul]; norm_num
        split_ifs with h
        · rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ b), mul_assoc, hpar, if_pos h]; ring
        · rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ b), mul_assoc, hpar, if_neg h]; ring
      simp_rw [hterm]
      rw [tsum_div_const, hsP.2.tsum_add (hsP_neg.2.mul_left _), tsum_mul_left, P_eval_one, zero_add]
    have hLimVal : (-1 : ℝ) ^ b * L2 * (∑' j, if j % 2 = b then PowerSeries.coeff j P else 0) = -1 := by
      rw [hsum_par]
      have hsq : (-1 : ℝ) ^ b * (-1 : ℝ) ^ b = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      dsimp [L2]
      calc (-1 : ℝ) ^ b * (-2 * Real.exp (∑' j, PowerSeries.coeff j W)) *
            ((-1 : ℝ) ^ b * (∑' j, PowerSeries.coeff j P * (-1 : ℝ) ^ j) / 2)
          = -(((-1 : ℝ) ^ b * (-1 : ℝ) ^ b) *
              ((∑' j, PowerSeries.coeff j P * (-1 : ℝ) ^ j) * Real.exp (∑' j, PowerSeries.coeff j W))) := by ring
        _ = -(1 * 1) := by rw [hsq, hP_eval_id]
        _ = -1 := by ring
    -- Prove convergence via ε/4 truncation at M!
    rw [Metric.tendsto_atTop]
    intro ε hε
    let D : ℝ := 1 + |L2| + 4 * C2
    have hD : 0 < D := by positivity
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hsP.1.hasSum.tendsto_sum_nat (ε / (4 * D)) (by positivity)
    have hP_tail : ∀ K : ℕ, M ≤ K → ∑ j ∈ Finset.Ico M K, |PowerSeries.coeff j P| < ε / (4 * D) := by
      intro K hMK
      have hle : ∑ j ∈ Finset.range K, |PowerSeries.coeff j P| ≤ ∑' j, |PowerSeries.coeff j P| :=
        sum_le_hasSum _ (fun _ _ => abs_nonneg _) hsP.1.hasSum
      have hcl : (∑' j, |PowerSeries.coeff j P|) - ∑ j ∈ Finset.range M, |PowerSeries.coeff j P| < ε / (4 * D) := by
        have hnn : 0 ≤ (∑' j, |PowerSeries.coeff j P|) - ∑ j ∈ Finset.range M, |PowerSeries.coeff j P| :=
          sub_nonneg.2 (sum_le_hasSum _ (fun _ _ => abs_nonneg _) hsP.1.hasSum)
        have hcl' : |((∑' j, |PowerSeries.coeff j P|) - ∑ j ∈ Finset.range M, |PowerSeries.coeff j P|)| < ε / (4 * D) := by
          simpa [Real.dist_eq, abs_sub_comm] using hM M le_rfl
        rwa [abs_of_nonneg hnn] at hcl'
      have hsp : ∑ j ∈ Finset.range K, |PowerSeries.coeff j P| =
          (∑ j ∈ Finset.range M, |PowerSeries.coeff j P|) + ∑ j ∈ Finset.Ico M K, |PowerSeries.coeff j P| := by
        rw [← Finset.sum_union (Finset.disjoint_left.2 fun x hx1 hx2 => by
          rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      linarith
    have hP_par_diff : |(∑ j ∈ Finset.range M, if j % 2 = b then PowerSeries.coeff j P else 0) -
        ∑' j, (if j % 2 = b then PowerSeries.coeff j P else 0)| ≤ ε / (4 * D) := by
      have hsp : Summable (fun j => if j % 2 = b then PowerSeries.coeff j P else 0) :=
        Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
          (fun j => by split_ifs <;> simp [abs_nonneg]) hsP.1)
      have h1 : (∑' j, if j % 2 = b then PowerSeries.coeff j P else 0) -
          ∑ j ∈ Finset.range M, (if j % 2 = b then PowerSeries.coeff j P else 0) =
          ∑' j, if (j + M) % 2 = b then PowerSeries.coeff (j + M) P else 0 := by
        have := hsp.sum_add_tsum_nat_add M; linarith
      rw [abs_sub_comm, h1]
      have hsh_abs : Summable (fun j => |if (j + M) % 2 = b then PowerSeries.coeff (j + M) P else 0|) :=
        (summable_nat_add_iff (f := fun j => |if j % 2 = b then PowerSeries.coeff j P else 0|) M).2
          (Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
            (fun j => by split_ifs <;> simp [abs_nonneg]) hsP.1)
      have hsh_P : Summable (fun j => |PowerSeries.coeff (j + M) P|) :=
        (summable_nat_add_iff (f := fun j => |PowerSeries.coeff j P|) M).2 hsP.1
      calc |∑' j, if (j + M) % 2 = b then PowerSeries.coeff (j + M) P else 0|
          ≤ ∑' j, |if (j + M) % 2 = b then PowerSeries.coeff (j + M) P else 0| := abs_tsum_le hsh_abs
        _ ≤ ∑' j, |PowerSeries.coeff (j + M) P| :=
            hsh_abs.tsum_le_tsum (fun j => by split_ifs <;> simp [abs_nonneg]) hsh_P
        _ = (∑' j, |PowerSeries.coeff j P|) - ∑ j ∈ Finset.range M, |PowerSeries.coeff j P| := by
            have := hsP.1.sum_add_tsum_nat_add M; linarith
        _ ≤ ε / (4 * D) := by
            have hnn : 0 ≤ (∑' j, |PowerSeries.coeff j P|) - ∑ j ∈ Finset.range M, |PowerSeries.coeff j P| :=
              sub_nonneg.2 (sum_le_hasSum _ (fun _ _ => abs_nonneg _) hsP.1.hasSum)
            have hcl' : |((∑' j, |PowerSeries.coeff j P|) - ∑ j ∈ Finset.range M, |PowerSeries.coeff j P|)| < ε / (4 * D) := by
              simpa [Real.dist_eq, abs_sub_comm] using hM M le_rfl
            linarith [abs_of_nonneg hnn]
    -- Finite prefix limit for j < M
    have hPref := tendsto_F_coeff_pref b M hb
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.1 hPref (ε / 4) (by positivity)
    -- Also pick M₁ so that 8 * C_P * (2 * C2) / (2 * m + b + 1) < ε / 4
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt (64 * C_P * C2 / ε)
    refine ⟨max M₀ (max M₁ (M + 1)), fun m hm => ?_⟩
    set n := 2 * m + b
    have hM_le : M ≤ n := by have : M + 1 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm); omega
    have hmM0 : M₀ ≤ m := le_trans (le_max_left _ _) hm
    have hmM1 : M₁ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
    -- Split coeff n F = ∑_{j<M} + ∑_{j ∈ Ico M (n+1)}
    have hF_split : PowerSeries.coeff n F =
        (∑ j ∈ Finset.range M, PowerSeries.coeff j P * PowerSeries.coeff (n - j) E2) +
        (∑ j ∈ Finset.Ico M (n + 1), PowerSeries.coeff j P * PowerSeries.coeff (n - j) E2) := by
      dsimp [F]; rw [coeff_mul_eq_sum_range]
      rw [← Finset.sum_union (Finset.disjoint_left.2 fun x hx1 hx2 => by
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    -- Bound tail ∑_{j ∈ Ico M (n+1)} by splitting at j ≤ n/2 and j > n/2
    have hnpos : 0 < n := by have : M + 1 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm); omega
    have htail_est : |(-1 : ℝ) ^ n * (n : ℝ) ^ 2 *
        ∑ j ∈ Finset.Ico M (n + 1), PowerSeries.coeff j P * PowerSeries.coeff (n - j) E2| <
        4 * C2 * (ε / (4 * D)) + ε / 4 := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
      calc (n : ℝ) ^ 2 * |∑ j ∈ Finset.Ico M (n + 1), PowerSeries.coeff j P * PowerSeries.coeff (n - j) E2|
          ≤ (n : ℝ) ^ 2 * ∑ j ∈ Finset.Ico M (n + 1), |PowerSeries.coeff j P| * |PowerSeries.coeff (n - j) E2| := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (le_of_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _))
        _ = (n : ℝ) ^ 2 * (∑ j ∈ (Finset.Ico M (n + 1)).filter (fun j => j ≤ n / 2),
              |PowerSeries.coeff j P| * |PowerSeries.coeff (n - j) E2|) +
            (n : ℝ) ^ 2 * (∑ j ∈ (Finset.Ico M (n + 1)).filter (fun j => ¬ j ≤ n / 2),
              |PowerSeries.coeff j P| * |PowerSeries.coeff (n - j) E2|) := by
            rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
        _ < 4 * C2 * (ε / (4 * D)) + ε / 4 := by
            apply add_lt_add
            · calc (n : ℝ) ^ 2 * ∑ j ∈ (Finset.Ico M (n + 1)).filter (fun j => j ≤ n / 2),
                    |PowerSeries.coeff j P| * |PowerSeries.coeff (n - j) E2|
                  ≤ (n : ℝ) ^ 2 * ∑ j ∈ (Finset.Ico M (n + 1)).filter (fun j => j ≤ n / 2),
                      |PowerSeries.coeff j P| * (4 * C2 / (n : ℝ) ^ 2) := by
                    apply mul_le_mul_of_nonneg_left _ (by positivity)
                    apply Finset.sum_le_sum; intro j hj
                    have hjle : j ≤ n / 2 := (Finset.mem_filter.1 hj).2
                    have hsq : (n : ℝ) ^ 2 ≤ 4 * ((n - j + 1 : ℕ) : ℝ) ^ 2 := by
                      have : n ≤ 2 * (n - j + 1) := by omega
                      have hr : (n : ℝ) ≤ 2 * ((n - j + 1 : ℕ) : ℝ) := by exact_mod_cast this
                      nlinarith
                    have hE2' : |PowerSeries.coeff (n - j) E2| ≤ 4 * C2 / (n : ℝ) ^ 2 := by
                      calc |PowerSeries.coeff (n - j) E2| ≤ C2 / ((n - j + 1 : ℕ) : ℝ) ^ 2 := E2_B2 (n - j)
                        _ = 4 * C2 / (4 * ((n - j + 1 : ℕ) : ℝ) ^ 2) := by field_simp
                        _ ≤ 4 * C2 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
                    exact mul_le_mul_of_nonneg_left hE2' (abs_nonneg _)
                _ = 4 * C2 * ∑ j ∈ (Finset.Ico M (n + 1)).filter (fun j => j ≤ n / 2), |PowerSeries.coeff j P| := by
                    rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
                    have hn0 : (n : ℝ) ≠ 0 := by positivity
                    field_simp
                _ ≤ 4 * C2 * ∑ j ∈ Finset.Ico M (n + 1), |PowerSeries.coeff j P| :=
                    mul_le_mul_of_nonneg_left
                      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _))
                      (by positivity)
                _ < 4 * C2 * (ε / (4 * D)) :=
                    mul_lt_mul_of_pos_left (hP_tail (n + 1) (by omega)) (by positivity)
            · -- j > n / 2: |coeff j P| ≤ 8 * C_P / (n + 1)^3, so n^2 * sum ≤ 8 * C_P / (n + 1) * (2 * C2) < ε / 4!
              calc (n : ℝ) ^ 2 * ∑ j ∈ (Finset.Ico M (n + 1)).filter (fun j => ¬ j ≤ n / 2),
                    |PowerSeries.coeff j P| * |PowerSeries.coeff (n - j) E2|
                  ≤ (n : ℝ) ^ 2 * ∑ j ∈ (Finset.Ico M (n + 1)).filter (fun j => ¬ j ≤ n / 2),
                      (8 * C_P / ((n + 1 : ℕ) : ℝ) ^ 3) * |PowerSeries.coeff (n - j) E2| := by
                    apply mul_le_mul_of_nonneg_left _ (by positivity)
                    apply Finset.sum_le_sum; intro j hj
                    have hjgt : ¬ j ≤ n / 2 := (Finset.mem_filter.1 hj).2
                    have hhalf : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by
                      have hnat : n + 1 ≤ 2 * (j + 1) := by omega
                      exact_mod_cast hnat
                    have hcube : ((n + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * ((j + 1 : ℕ) : ℝ) ^ 3 := by
                      calc ((n + 1 : ℕ) : ℝ) ^ 3 ≤ (2 * ((j + 1 : ℕ) : ℝ)) ^ 3 :=
                            pow_le_pow_left₀ (by positivity) hhalf 3
                        _ = 8 * ((j + 1 : ℕ) : ℝ) ^ 3 := by ring
                    have hP' : |PowerSeries.coeff j P| ≤ 8 * C_P / ((n + 1 : ℕ) : ℝ) ^ 3 := by
                      calc |PowerSeries.coeff j P| ≤ C_P / ((j + 1 : ℕ) : ℝ) ^ 3 := hCP j
                        _ = 8 * C_P / (8 * ((j + 1 : ℕ) : ℝ) ^ 3) := by field_simp
                        _ ≤ 8 * C_P / ((n + 1 : ℕ) : ℝ) ^ 3 :=
                            div_le_div_of_nonneg_left (by positivity) (by positivity) hcube
                    exact mul_le_mul_of_nonneg_right hP' (abs_nonneg _)
                _ = ((n : ℝ) ^ 2 * (8 * C_P / ((n + 1 : ℕ) : ℝ) ^ 3)) *
                      ∑ j ∈ (Finset.Ico M (n + 1)).filter (fun j => ¬ j ≤ n / 2), |PowerSeries.coeff (n - j) E2| := by
                    rw [← Finset.mul_sum, ← mul_assoc]
                _ ≤ (8 * C_P / ((n + 1 : ℕ) : ℝ)) * (2 * C2) := by
                    apply mul_le_mul
                    · have hsq : (n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
                        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
                        push_cast; nlinarith
                      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
                      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
                      have h1 : (n : ℝ) ^ 2 * (8 * C_P * ((n + 1 : ℕ) : ℝ)) ≤
                          ((n + 1 : ℕ) : ℝ) ^ 2 * (8 * C_P * ((n + 1 : ℕ) : ℝ)) :=
                        mul_le_mul_of_nonneg_right hsq (by positivity)
                      linarith
                    · calc ∑ j ∈ (Finset.Ico M (n + 1)).filter (fun j => ¬ j ≤ n / 2), |PowerSeries.coeff (n - j) E2|
                          ≤ ∑ j ∈ Finset.range (n + 1), |PowerSeries.coeff (n - j) E2| :=
                            Finset.sum_le_sum_of_subset_of_nonneg
                              (fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1).2)
                              (fun _ _ _ => abs_nonneg _)
                        _ = ∑ i ∈ Finset.range (n + 1), |PowerSeries.coeff i E2| :=
                            Finset.sum_range_reflect (fun i => |PowerSeries.coeff i E2|) (n + 1)
                        _ ≤ ∑ i ∈ Finset.range (n + 1), C2 / ((i + 1 : ℕ) : ℝ) ^ 2 :=
                            Finset.sum_le_sum fun i _ => E2_B2 i
                        _ = (∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) * C2 := by
                            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
                        _ ≤ 2 * C2 := mul_le_mul_of_nonneg_right (sum_inv_sq_le_two _) (by positivity)
                    · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
                    · positivity
                _ = 16 * C_P * C2 / ((n + 1 : ℕ) : ℝ) := by ring
                _ < ε / 4 := by
                    have hM1_r : 64 * C_P * C2 / ε < (M₁ : ℝ) := hM₁
                    have hm_r : (M₁ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
                      exact_mod_cast (by omega : M₁ ≤ n + 1)
                    have hgt : 64 * C_P * C2 / ε < ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hM1_r hm_r
                    rw [div_lt_iff₀ (by positivity)] at hgt ⊢
                    linarith
    have hpref_close : |(-1 : ℝ) ^ n * (n : ℝ) ^ 2 *
        (∑ j ∈ Finset.range M, PowerSeries.coeff j P * PowerSeries.coeff (n - j) E2) -
        (-1 : ℝ) ^ b * L2 * ∑ j ∈ Finset.range M, if j % 2 = b then PowerSeries.coeff j P else 0| < ε / 4 := by
      simpa [Real.dist_eq, n, L2] using hM₀ m hmM0
    have hpar_close : |(-1 : ℝ) ^ b * L2 * (∑ j ∈ Finset.range M, if j % 2 = b then PowerSeries.coeff j P else 0) -
        (-1 : ℝ)| ≤ |L2| * (ε / (4 * D)) := by
      have hrew1 : (-1 : ℝ) ^ b * L2 * (∑ j ∈ Finset.range M, if j % 2 = b then PowerSeries.coeff j P else 0) - (-1 : ℝ) =
          (-1 : ℝ) ^ b * L2 * ((∑ j ∈ Finset.range M, if j % 2 = b then PowerSeries.coeff j P else 0) -
            ∑' j, if j % 2 = b then PowerSeries.coeff j P else 0) := by linarith [hLimVal]
      rw [hrew1, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left hP_par_diff (abs_nonneg L2)
    have hD_lt : (|L2| + 4 * C2) * (ε / (4 * D)) < ε / 4 := by
      have hlt : |L2| + 4 * C2 < D := by dsimp [D]; linarith
      calc (|L2| + 4 * C2) * (ε / (4 * D)) < D * (ε / (4 * D)) := mul_lt_mul_of_pos_right hlt (by positivity)
        _ = ε / 4 := by field_simp
    rw [Real.dist_eq, hF_split, mul_add]
    have hrew : ((-1 : ℝ) ^ n * (n : ℝ) ^ 2 * ∑ j ∈ Finset.range M, PowerSeries.coeff j P * PowerSeries.coeff (n - j) E2 +
        (-1 : ℝ) ^ n * (n : ℝ) ^ 2 * ∑ j ∈ Finset.Ico M (n + 1), PowerSeries.coeff j P * PowerSeries.coeff (n - j) E2) - (-1) =
      (((-1 : ℝ) ^ n * (n : ℝ) ^ 2 * ∑ j ∈ Finset.range M, PowerSeries.coeff j P * PowerSeries.coeff (n - j) E2 -
        (-1 : ℝ) ^ b * L2 * ∑ j ∈ Finset.range M, if j % 2 = b then PowerSeries.coeff j P else 0) +
       ((-1 : ℝ) ^ b * L2 * (∑ j ∈ Finset.range M, if j % 2 = b then PowerSeries.coeff j P else 0) - (-1 : ℝ))) +
      ((-1 : ℝ) ^ n * (n : ℝ) ^ 2 * ∑ j ∈ Finset.Ico M (n + 1), PowerSeries.coeff j P * PowerSeries.coeff (n - j) E2) := by ring
    rw [hrew]
    linarith [abs_add_le
      (((-1 : ℝ) ^ n * (n : ℝ) ^ 2 * ∑ j ∈ Finset.range M, PowerSeries.coeff j P * PowerSeries.coeff (n - j) E2 -
        (-1 : ℝ) ^ b * L2 * ∑ j ∈ Finset.range M, if j % 2 = b then PowerSeries.coeff j P else 0) +
       ((-1 : ℝ) ^ b * L2 * (∑ j ∈ Finset.range M, if j % 2 = b then PowerSeries.coeff j P else 0) - (-1 : ℝ)))
      ((-1 : ℝ) ^ n * (n : ℝ) ^ 2 * ∑ j ∈ Finset.Ico M (n + 1), PowerSeries.coeff j P * PowerSeries.coeff (n - j) E2),
      abs_add_le
      ((-1 : ℝ) ^ n * (n : ℝ) ^ 2 * ∑ j ∈ Finset.range M, PowerSeries.coeff j P * PowerSeries.coeff (n - j) E2 -
        (-1 : ℝ) ^ b * L2 * ∑ j ∈ Finset.range M, if j % 2 = b then PowerSeries.coeff j P else 0)
      ((-1 : ℝ) ^ b * L2 * (∑ j ∈ Finset.range M, if j % 2 = b then PowerSeries.coeff j P else 0) - (-1 : ℝ))]
  -- Combine even and odd subsequences!
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.1 (hEvenOdd 0 (by omega)) ε hε
  obtain ⟨M1, hM1⟩ := Metric.tendsto_atTop.1 (hEvenOdd 1 (by omega)) ε hε
  refine ⟨2 * max M0 M1 + 1, fun n hn => ?_⟩
  by_cases hev : n % 2 = 0
  · have h := hM0 (n / 2) (by omega)
    have hn_eq : 2 * (n / 2) + 0 = n := by omega
    simpa [hn_eq] using h
  · have h := hM1 (n / 2) (by omega)
    have hn_eq : 2 * (n / 2) + 1 = n := by omega
    simpa [hn_eq] using h

theorem main_proof :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => -(-1) ^ n * (n.factorial : ℝ) / (n : ℝ) ^ 2) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hneg := tendsto_F_coeff.neg
    rw [neg_neg] at hneg
    refine hneg.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Pi.div_apply, a_eq_fact_coeff_F n]
    have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hne1 : (n.factorial : ℝ) ≠ 0 := by positivity
    have hne2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
    have hne3 : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp
    rw [sq, hpow]; ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
    have h3 : -(-1 : ℝ) ^ n ≠ 0 := neg_ne_zero.2 (pow_ne_zero n (by norm_num))
    exact div_ne_zero (mul_ne_zero h3 h1) h2

end OMA.A292359Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a292359.main :=
  OMA.A292359Proof.main_proof
