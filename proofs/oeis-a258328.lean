import OMAStatements.S_oeis_a258328
import Mathlib
import Mathlib.Data.Int.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Tactic
import Mathlib.Topology.Instances.Rat

/- The signed Jacobi product average gives a periodic Euler product.
Its logarithmic derivative gives a divisor sum, whose local factors
classify the coefficients of both signs. -/

section

namespace OMA.A258328

open PowerSeries Finset
open scoped PowerSeries.WithPiTopology BigOperators Classical

/-- The centered Jacobi sum, with the term at index zero counted once. -/
noncomputable def q0 (Q A B : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  1 + (∑' j : ℕ, A ^ (j + 1) * Q ^ ((j + 1).choose 2)) +
    (∑' j : ℕ, B ^ (j + 1) * Q ^ ((j + 1).choose 2))

noncomputable def q1 (a b : ℕ) (u v : ℚ) : ℚ⟦X⟧ :=
  q0 (C u * X ^ b) (C v * X ^ a) (C (v⁻¹ * u) * X ^ (b - a))

def q2 (a b : ℕ) (u v : ℚ) (m i : ℕ) : ℚ :=
  if m = a * (i + 1) + b * (i + 1).choose 2
    then v ^ (i + 1) * u ^ ((i + 1).choose 2) else 0

theorem q3 (a b : ℕ) (u v : ℚ) (m i : ℕ) :
    coeff m ((C v * X ^ a) ^ (i + 1) * (C u * X ^ b) ^ ((i + 1).choose 2)) =
      q2 a b u v m i := by
  have h : (C v * X ^ a) ^ (i + 1) * (C u * X ^ b) ^ ((i + 1).choose 2) =
      C (v ^ (i + 1) * u ^ ((i + 1).choose 2)) *
        X ^ (a * (i + 1) + b * (i + 1).choose 2) := by
    simp only [mul_pow, ← map_pow, ← pow_mul, map_mul, pow_add]
    ring
  rw [h, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, q2]
  split <;> simp_all

theorem q4 {a b m i : ℕ} (ha : 0 < a) (hmi : m ≤ i)
    (u v : ℚ) : q2 a b u v m i = 0 := by
  have hl : i + 1 ≤ a * (i + 1) := Nat.le_mul_of_pos_left _ ha
  unfold q2
  apply if_neg
  omega

/-- Each coefficient of a centered branch has finite support in its index. -/
theorem q5 {f : ℕ → ℚ⟦X⟧}
    (hz : ∀ m i : ℕ, m ≤ i → coeff m (f i) = 0)
    (m L : ℕ) (hL : m ≤ L) :
    coeff m (∑' i, f i) = ∑ i ∈ range L, coeff m (f i) := by
  have hs (j K : ℕ) (hjK : j ≤ K) :
      HasSum (fun i : ℕ => coeff j (f i)) (∑ i ∈ range K, coeff j (f i)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    exact hz j i (hjK.trans (Nat.le_of_not_gt (fun h => hi (mem_range.mpr h))))
  have h : HasSum f (PowerSeries.mk (fun j => ∑ i ∈ range j, coeff j (f i))) := by
    apply (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff (f := f)).mpr
    intro j
    simpa only [PowerSeries.coeff_mk] using hs j j le_rfl
  rw [h.tsum_eq, PowerSeries.coeff_mk]
  exact (hs m m le_rfl).unique (hs m L hL)

theorem q6 {a b : ℕ} (ha : 0 < a) (hab : a < b) (u v : ℚ)
    (m L : ℕ) (hL : m ≤ L) :
    coeff m (q1 a b u v) =
      (if m = 0 then 1 else 0) +
        (∑ i ∈ range L, q2 a b u v m i) +
        (∑ i ∈ range L, q2 (b - a) b u (v⁻¹ * u) m i) := by
  have hba := Nat.sub_pos_of_lt hab
  rw [q1, q0, map_add, map_add, PowerSeries.coeff_one,
    q5 (fun j i hj => by
      rw [q3]
      exact q4 ha hj _ _) m L hL,
    q5 (fun j i hj => by
      rw [q3]
      exact q4 hba hj _ _) m L hL]
  simp only [q3]

theorem q7 (n : ℕ) : n + 2 * n.choose 2 = n ^ 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    nlinarith

theorem q8 (n : ℕ) : (2 * n).choose 2 = n + 4 * n.choose 2 := by
  have h := q7 n
  have h' := q7 (2 * n)
  nlinarith

theorem q9 (s m i : ℕ) :
    q2 s (2 * s) 1 1 m i = if m = s * (i + 1) ^ 2 then 1 else 0 := by
  have he : s * (i + 1) + (2 * s) * (i + 1).choose 2 = s * (i + 1) ^ 2 := by
    rw [← q7]
    ring
  simp [q2, he]

theorem q10 {s m L : ℕ} (hs : 0 < s) (hm : 0 < m) (hL : m ≤ L) :
    (∑ i ∈ range L, q2 s (2 * s) 1 1 m i) =
      if ∃ t : ℕ, m = s * t ^ 2 then 1 else 0 := by
  simp only [q9]
  by_cases h : ∃ t : ℕ, m = s * t ^ 2
  · rw [if_pos h]
    obtain ⟨t, ht⟩ := h
    have ht0 : 0 < t := by
      by_contra hn
      have hz : t = 0 := by omega
      simp [hz] at ht
      omega
    have htsq : t ≤ t ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ ht0
    have hmt : t ≤ L := by
      apply le_trans _ hL
      rw [ht]
      exact htsq.trans (Nat.le_mul_of_pos_left _ hs)
    refine (Finset.sum_eq_single (t - 1) ?_ ?_).trans ?_
    · intro i _ hi
      apply if_neg
      intro hi'
      have heq := mul_left_cancel₀ hs.ne' (hi'.symm.trans ht)
      have hit : i + 1 = t := by
        rcases lt_trichotomy (i + 1) t with h | h | h
        · have hl := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
          omega
        · exact h
        · have hl := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
          omega
      exact hi (by omega)
    · intro hnot
      exact (hnot (mem_range.mpr (by omega))).elim
    · rw [show t - 1 + 1 = t by omega, if_pos ht]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun hi => h ⟨i + 1, hi⟩)

/-- The square-specialized theta coefficients count the positive and
negative square roots and have a single constant term. -/
theorem q11 {s : ℕ} (hs : 0 < s) (m : ℕ) :
    coeff m (q1 s (2 * s) 1 1) =
      if m = 0 then 1 else if ∃ t : ℕ, m = s * t ^ 2 then 2 else 0 := by
  rw [q6 hs (by omega) 1 1 m m le_rfl,
    show 2 * s - s = s by omega, inv_one, mul_one]
  by_cases hm : m = 0
  · subst m
    simp
  · rw [q10 hs (Nat.pos_of_ne_zero hm) le_rfl]
    by_cases ht : ∃ t : ℕ, m = s * t ^ 2 <;> norm_num [hm, ht]

theorem q12 (f : ℕ → ℚ) (L : ℕ) :
    (∑ i ∈ range (2 * L), f i) = ∑ i ∈ range L, (f (2 * i) + f (2 * i + 1)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show 2 * (L + 1) = 2 * L + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

theorem q13 (n : ℕ) : (-1 : ℚ) ^ (2 * n) = 1 := by
  rw [pow_mul]
  norm_num

theorem q14 (n : ℕ) : (-1 : ℚ) ^ (4 * n) = 1 := by
  rw [pow_mul]
  norm_num

theorem q15 (a m i : ℕ) :
    q2 a 3 (-1) 1 m (2 * i) + q2 a 3 (-1) (-1) m (2 * i) = 0 := by
  have hsign : (-1 : ℚ) ^ (2 * i + 1) = -1 := by
    rw [pow_succ, q13, one_mul]
  simp only [q2, one_pow, one_mul, hsign, neg_one_mul]
  split <;> ring

theorem q16 (a m i : ℕ) :
    q2 a 3 (-1) 1 m (2 * i + 1) + q2 a 3 (-1) (-1) m (2 * i + 1) =
      2 * q2 (2 * a + 3) 12 1 (-1) m i := by
  have hidx : 2 * i + 1 + 1 = 2 * (i + 1) := by omega
  have hexp : a * (2 * (i + 1)) + 3 * ((i + 1) + 4 * (i + 1).choose 2) =
      (2 * a + 3) * (i + 1) + 12 * (i + 1).choose 2 := by ring
  simp only [q2, hidx, q8, hexp, one_pow, one_mul, q13,
    pow_add (-1 : ℚ) (i + 1) (4 * (i + 1).choose 2), q14, mul_one]
  split <;> ring

theorem q17 (a m L : ℕ) :
    (∑ i ∈ range (2 * L), q2 a 3 (-1) 1 m i) +
      (∑ i ∈ range (2 * L), q2 a 3 (-1) (-1) m i) =
      2 * ∑ i ∈ range L, q2 (2 * a + 3) 12 1 (-1) m i := by
  rw [← Finset.sum_add_distrib, q12, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [q15, q16, zero_add]

/-- Averaging the two signs keeps exactly the even centered indices. -/
theorem q18 :
    C (1 / 2 : ℚ) * (q1 1 3 (-1) 1 + q1 1 3 (-1) (-1)) =
      q1 5 12 1 (-1) := by
  ext m
  rw [PowerSeries.coeff_C_mul, map_add,
    q6 (by decide : 0 < 1) (by decide : 1 < 3) (-1) 1 m (2 * m) (by omega),
    q6 (by decide : 0 < 1) (by decide : 1 < 3) (-1) (-1) m (2 * m) (by omega),
    q6 (by decide : 0 < 5) (by decide : 5 < 12) 1 (-1) m m le_rfl]
  norm_num only [inv_one, one_mul, inv_neg, neg_mul, mul_neg, neg_neg,
    show (3 : ℕ) - 1 = 2 by decide, show (12 : ℕ) - 5 = 7 by decide]
  have h1 := q17 1 m m
  have h2 := q17 2 m m
  norm_num at h1 h2
  linarith

end OMA.A258328

end

section

namespace OMA.A258328

open PowerSeries

theorem q19 (m : ℕ) : (∃ t : ℕ, m = 1 * t ^ 2) ↔ IsSquare m := by
  simp [IsSquare, pow_two]

theorem q20 (m : ℕ) :
    (∃ t : ℕ, m = 3 * t ^ 2) ↔ 3 ∣ m ∧ IsSquare (m / 3) := by
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨t ^ 2, rfl⟩, ⟨t, ?_⟩⟩
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3), pow_two]
  · rintro ⟨hd, ⟨t, ht⟩⟩
    refine ⟨t, ?_⟩
    calc
      m = 3 * (m / 3) := (Nat.mul_div_cancel' hd).symm
      _ = 3 * t ^ 2 := by rw [ht, pow_two]

/-- The registered formal series is the average of the two square theta
series, including their constant terms. -/
theorem q21 :
    OMA.S_oeis_a258328.F =
      C (1 / 2 : ℚ) * (q1 1 2 1 1 + q1 3 6 1 1) := by
  ext m
  rw [OMA.S_oeis_a258328.F, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_add,
    (show coeff m (q1 1 2 1 1) = _ from
      q11 (s := 1) (by decide) m),
    (show coeff m (q1 3 6 1 1) = _ from
      q11 (s := 3) (by decide) m),
    q19, q20]
  by_cases hm : m = 0
  · norm_num [hm]
  · by_cases h1 : IsSquare m <;>
      by_cases h3 : 3 ∣ m ∧ IsSquare (m / 3) <;> norm_num [hm, h1, h3]

end OMA.A258328

end

section

namespace OMA.A258328

def q22 (d : ℕ) : ℤ :=
  if d % 12 = 1 ∨ d % 12 = 3 ∨ d % 12 = 9 ∨ d % 12 = 11 then 1
  else if d % 4 = 2 ∨ d % 12 = 0 then -1
  else 0

end OMA.A258328

end

section

namespace OMA.A258328

open PowerSeries Finset

noncomputable def q23 (d : ℕ) : ℚ⟦X⟧ :=
  if q22 d = 1 then (1 - X ^ d)⁻¹
  else if q22 d = -1 then 1 - X ^ d
  else 1

noncomputable def q24 (n : ℕ) : ℚ⟦X⟧ :=
  ∏ d ∈ Icc 1 n, q23 d

/-- Every coefficient up to the cutoff is given by the corresponding finite Euler product. -/
def q25 (f : ℚ⟦X⟧) : Prop :=
  ∀ n m : ℕ, m ≤ n → coeff m f = coeff m (q24 n)

noncomputable def q26 (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  X * derivative ℚ f * f⁻¹

theorem q27 : q26 1 = 0 := by
  simp [q26]

theorem q28 {f g : ℚ⟦X⟧} (hf : constantCoeff f ≠ 0)
    (hg : constantCoeff g ≠ 0) :
    q26 (f * g) = q26 f + q26 g := by
  unfold q26
  rw [Derivation.leibniz, PowerSeries.mul_inv_rev]
  simp only [smul_eq_mul]
  calc
    _ = (X * derivative ℚ f * f⁻¹) * (g * g⁻¹) +
        (X * derivative ℚ g * g⁻¹) * (f * f⁻¹) := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel f hf, PowerSeries.mul_inv_cancel g hg,
      mul_one, mul_one]

theorem q29 {f : ℚ⟦X⟧} (hf : constantCoeff f ≠ 0) :
    q26 f⁻¹ = -q26 f := by
  have hfInv : constantCoeff f⁻¹ ≠ 0 := by rw [constantCoeff_inv]; exact inv_ne_zero hf
  have h := q28 hf hfInv
  rw [PowerSeries.mul_inv_cancel f hf, q27] at h
  apply eq_neg_iff_add_eq_zero.mpr
  simpa [add_comm] using h.symm

noncomputable def q30 (d : ℕ) : ℚ⟦X⟧ :=
  mk fun n => if d ∣ n then 1 else 0

theorem q31 (d n : ℕ) :
    coeff n (q30 d) = if d ∣ n then 1 else 0 := by simp [q30]

theorem q32 {d : ℕ} (hd : 0 < d) :
    constantCoeff (1 - X ^ d : ℚ⟦X⟧) = 1 := by
  simp [zero_pow hd.ne']

theorem q33 {d n : ℕ} (hdn : d ≤ n) :
    d ∣ n - d ↔ d ∣ n := by
  constructor
  · intro h
    simpa [Nat.sub_add_cancel hdn] using Nat.dvd_add h (dvd_refl d)
  · intro h
    exact Nat.dvd_sub h (dvd_refl d)

theorem q34 {d : ℕ} (hd : 0 < d) :
    q30 d = (1 - X ^ d)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by rw [q32 hd]; norm_num)).2
  rw [mul_sub, mul_one]
  ext n
  rw [map_sub, q31, coeff_mul_X_pow', coeff_one]
  by_cases hn : d ≤ n
  · simp [hn, q31, q33 hn, show n ≠ 0 by omega]
  · have hzero : d ∣ n ↔ n = 0 := by
      constructor
      · intro hdvd
        by_contra hne
        exact hn (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd)
      · rintro rfl
        exact dvd_zero d
    simp [hn, hzero]

theorem q35 {d n : ℕ} (hn : 0 < n) :
    coeff n (X ^ d * q30 d) = if d ∣ n then 1 else 0 := by
  rw [coeff_X_pow_mul']
  by_cases hd : d ≤ n
  · simp [hd, q31, q33 hd]
  · have hnd : ¬ d ∣ n := fun h => hd (Nat.le_of_dvd hn h)
    simp [hd, hnd]

theorem q36 {d : ℕ} (hd : 0 < d) :
    q26 (1 - X ^ d : ℚ⟦X⟧) = -(C (d : ℚ) * (X ^ d * q30 d)) := by
  rw [q26, map_sub, derivative_one, zero_sub, derivative_pow,
    derivative_X, ← q34 hd]
  have hs : (X : ℚ⟦X⟧) ^ d = X * X ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [hs, map_natCast]
  ring

theorem q37 {d : ℕ} (hd : 0 < d) :
    constantCoeff (q23 d) = 1 := by
  unfold q23
  split_ifs <;> simp [q32 hd]

theorem q38 {d : ℕ} (hd : 0 < d) :
    q26 (q23 d) =
      C ((d : ℚ) * (q22 d : ℚ)) * (X ^ d * q30 d) := by
  unfold q23
  split_ifs with hp hm
  · rw [q29 (by rw [q32 hd]; norm_num),
      q36 hd, neg_neg, hp]
    simp
  · rw [q36 hd, hm]
    simp
  · have hw : q22 d = 0 := by
      unfold q22 at *
      split_ifs at * <;> simp_all
    rw [q27, hw]
    simp

theorem q39 (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d) :
    q26 (∏ d ∈ s, q23 d) = ∑ d ∈ s, q26 (q23 d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [q27]
  | @insert d s hd ih =>
    have hdpos := hs d (mem_insert_self d s)
    have hspos : ∀ i ∈ s, 0 < i := fun i hi => hs i (mem_insert_of_mem hi)
    rw [prod_insert hd, sum_insert hd, q28, ih hspos]
    · rw [q37 hdpos]
      norm_num
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i hi => by
        rw [q37 (hspos i hi)]
        norm_num

theorem q40 {f g : ℚ⟦X⟧} {n : ℕ}
    (h : ∀ i ≤ n, coeff i f = coeff i g) :
    ∀ i ≤ n, coeff i f⁻¹ = coeff i g⁻¹ := by
  have hconst : constantCoeff f = constantCoeff g := by
    simpa only [coeff_zero_eq_constantCoeff] using h 0 (Nat.zero_le n)
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [coeff_inv, coeff_inv, hconst]
    by_cases hi0 : i = 0
    · simp [hi0]
    simp only [if_neg hi0]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    split_ifs with hp₂
    · rw [h p.1 (by omega), ih p.2 hp₂ (by omega)]
    · rfl

theorem q41 (f : ℚ⟦X⟧) (n : ℕ) :
    coeff n (X * derivative ℚ f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    have hx := coeff_X_pow_mul (derivative ℚ f) 1 n
    rw [pow_one] at hx
    rw [hx, coeff_derivative]
    push_cast
    ring

theorem q42 {f g : ℚ⟦X⟧} {n : ℕ}
    (h : ∀ i ≤ n, coeff i f = coeff i g) :
    coeff n (q26 f) = coeff n (q26 g) := by
  unfold q26
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [q41, q41, h _ (by omega),
    q40 h _ (by omega)]

theorem q43
    (hF : q25 OMA.S_oeis_a258328.F) (n : ℕ) (hn : 0 < n) :
    OMA.S_oeis_a258328.a n =
      ∑ d ∈ n.divisors, (d : ℚ) * (q22 d : ℚ) := by
  change coeff n (q26 OMA.S_oeis_a258328.F) = _
  rw [q42 (hF n), q24, q39
    (Icc 1 n) (fun d hd => (mem_Icc.mp hd).1)]
  rw [map_sum]
  calc
    _ = ∑ d ∈ Icc 1 n, if d ∣ n then (d : ℚ) * (q22 d : ℚ) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [q38 (mem_Icc.mp hd).1, coeff_C_mul,
        q35 hn]
      split_ifs <;> simp
    _ = _ := by
      rw [← Finset.sum_filter]
      have hs : (Icc 1 n).filter (· ∣ n) = n.divisors := by
        ext d
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        refine ⟨fun hd => ⟨hd.2, by omega⟩,
          fun hd => ⟨⟨?_, Nat.le_of_dvd hn hd.1⟩, hd.1⟩⟩
        by_contra h
        have hd0 : d = 0 := by omega
        have hzero := hd.1
        simp [hd0, show n ≠ 0 by omega] at hzero
      rw [hs]

end OMA.A258328

end

section

namespace OMA.A258328

open PowerSeries Finset Filter
open scoped PowerSeries.WithPiTopology Topology

/-- A progression of linear Euler factors. -/
noncomputable def progression (r s : ℕ) (c : ℚ) : ℚ⟦X⟧ :=
  ∏' i : ℕ, (1 + C c * X ^ (r + s * i))

theorem q44 (c : ℕ → ℚ) (e : ℕ → ℕ) (he : Tendsto e atTop atTop) :
    Multipliable (fun i => (1 : ℚ⟦X⟧) + C (c i) * X ^ (e i)) := by
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro d
  filter_upwards [he.eventually (eventually_gt_atTop d)] with i hi
  apply lt_of_lt_of_le (show (d : ℕ∞) < (e i : ℕ∞) by exact_mod_cast hi)
  calc
    (e i : ℕ∞) = (X ^ (e i) : ℚ⟦X⟧).order := (order_X_pow _).symm
    _ ≤ (C (c i) * X ^ (e i) : ℚ⟦X⟧).order :=
      le_trans (le_add_of_nonneg_left zero_le) (le_order_mul _ _)

theorem q45 (r s : ℕ) (hs : 0 < s) :
    Tendsto (fun i : ℕ => r + s * i) atTop atTop := by
  apply (add_right_strictMono.comp (strictMono_mul_left_of_pos hs)).tendsto_atTop

theorem q46 (r s : ℕ) (c : ℚ) (hs : 0 < s) :
    Multipliable (fun i => (1 : ℚ⟦X⟧) + C c * X ^ (r + s * i)) :=
  q44 _ _ (q45 r s hs)

theorem q47 {R : Type*} [CommMonoid R]
    (b : ℕ) (f : ℕ → R) (l : ℕ) :
    (∏ i ∈ range (b * l), f i) =
      ∏ j ∈ range b, ∏ i ∈ range l, f (b * i + j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ, prod_range_add, ih]
    simp_rw [prod_range_succ _ l, prod_mul_distrib]

theorem q48 (b : ℕ) (hb : 0 < b) (f : ℕ → ℚ⟦X⟧)
    (h : Multipliable f)
    (hparts : ∀ j ∈ range b, Multipliable (fun i : ℕ => f (b * i + j))) :
    (∏' i : ℕ, f i) = ∏ j ∈ range b, ∏' i : ℕ, f (b * i + j) := by
  have hleft := h.tendsto_prod_tprod_nat.comp ((strictMono_mul_left_of_pos hb).tendsto_atTop)
  have hright : Tendsto (fun l : ℕ => ∏ j ∈ range b, ∏ i ∈ range l, f (b * i + j))
      atTop (𝓝 (∏ j ∈ range b, ∏' i : ℕ, f (b * i + j))) :=
    tendsto_finsetProd _ (fun j hj => (hparts j hj).tendsto_prod_tprod_nat)
  apply tendsto_nhds_unique _ hright
  exact hleft.congr (fun l => q47 b f l)

theorem q49 (r s b : ℕ) (hs : 0 < s) (hb : 0 < b) (c : ℚ) :
    progression r s c = ∏ j ∈ range b, progression (r + s * j) (s * b) c := by
  unfold progression
  rw [q48 b hb _ (q46 r s c hs)]
  · apply prod_congr rfl
    intro j _
    congr 1
    funext i
    congr 3
    ring
  · intro j _
    have hm := q46 (r+s*j) (s*b) c (Nat.mul_pos hs hb)
    convert hm using 1
    funext i
    congr 3
    ring

theorem q50 (r s : ℕ) (hs : 0 < s) (c : ℚ) :
    progression r s c = progression r (2 * s) c * progression (r + s) (2 * s) c := by
  rw [q49 r s 2 hs (by decide)]
  rw [Finset.prod_range_succ _ 1, Finset.prod_range_one, show s*2=2*s by omega]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one]

theorem q51 (r s : ℕ) (hs : 0 < s) (c : ℚ) :
    progression r s c = progression r (3 * s) c * progression (r + s) (3 * s) c *
      progression (r + 2 * s) (3 * s) c := by
  rw [q49 r s 3 hs (by decide)]
  rw [Finset.prod_range_succ _ 2, Finset.prod_range_succ _ 1, Finset.prod_range_one,
    show s*3=3*s by omega]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.mul_comm s 2]

theorem q52 (r s : ℕ) (hs : 0 < s) :
    progression r s 1 * progression r s (-1) = progression (2*r) (2*s) (-1) := by
  unfold progression
  rw [← (q46 r s 1 hs).tprod_mul
    (q46 r s (-1) hs)]
  congr 1
  funext i
  have he : 2*r + 2*s*i = (r+s*i) + (r+s*i) := by ring
  simp only [map_one, map_neg, one_mul, neg_mul, he, pow_add]
  ring

theorem q53 {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℚ) :
    constantCoeff (progression r s c) = 1 := by
  unfold progression
  rw [(q46 r s c hs).map_tprod _
    (WithPiTopology.continuous_constantCoeff ℚ)]
  have h (i : ℕ) : (0 : ℚ) ^ (r+s*i) = 0 := zero_pow (by omega)
  simp [h]

theorem q54 {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℚ) :
    progression r s c ≠ 0 := by
  intro hz
  have h := q53 hr hs c
  rw [hz, map_zero] at h
  exact zero_ne_one h

end OMA.A258328

end

section

namespace OMA.A258328

open PowerSeries Finset Filter
open scoped PowerSeries.WithPiTopology Topology

noncomputable def atom (r : ℕ) (c : ℚ) : ℚ⟦X⟧ :=
  1 + C c * X ^ r

noncomputable def q55 (a b : ℕ) (u v : ℚ) (i : ℕ) : ℚ⟦X⟧ :=
  atom (b * (i + 1)) (-u ^ (i + 1)) *
    atom (a + b * i) (v * u ^ i) *
    atom (b - a + b * i) (v⁻¹ * u ^ (i + 1))

theorem q56 (r s : ℕ) (hs : 0 < s) (c : ℕ → ℚ) :
    Multipliable (fun i => atom (r+s*i) (c i)) :=
  q44 _ _ (q45 r s hs)

theorem q57 (a b t j : ℕ)
    (hb : 0 < b) (ht : 0 < t) (u v : ℚ) :
    Multipliable (fun i => q55 a b u v (t*i+j)) := by
  have hbt : 0 < b*t := Nat.mul_pos hb ht
  have h₁ := q56 (b*(j+1)) (b*t) hbt
    (fun i => -u^(t*i+j+1))
  have h₂ := q56 (a+b*j) (b*t) hbt
    (fun i => v*u^(t*i+j))
  have h₃ := q56 (b-a+b*j) (b*t) hbt
    (fun i => v⁻¹*u^(t*i+j+1))
  convert (h₁.mul h₂).mul h₃ using 1
  funext i
  have e₁ : b*(t*i+j+1) = b*(j+1)+(b*t)*i := by ring
  have e₂ : a+b*(t*i+j) = (a+b*j)+(b*t)*i := by ring
  have e₃ : b-a+b*(t*i+j) = (b-a+b*j)+(b*t)*i := by ring
  simp only [q55, e₁, e₂, e₃]

theorem q58 (a b : ℕ) (hb : 0 < b) (u v : ℚ) :
    Multipliable (q55 a b u v) := by
  simpa only [one_mul, add_zero] using
    q57 a b 1 0 hb (by decide) u v

theorem q59 (r s t b : ℕ) (hb : 0 < b) (x y z : ℚ) :
    (∏' i : ℕ, atom (r+b*i) x * atom (s+b*i) y * atom (t+b*i) z) =
    progression r b x * progression s b y * progression t b z := by
  have hr := q46 r b x hb
  have hs := q46 s b y hb
  have ht := q46 t b z hb
  exact ((hr.mul hs).tprod_mul ht).trans (congrArg (· * progression t b z)
    (hr.tprod_mul hs))

theorem q60 (i : ℕ) : (-1 : ℚ)^(2*i) = 1 := by
  rw [pow_mul]
  norm_num

theorem q61 (i : ℕ) : (-1 : ℚ)^(2*i+1) = -1 := by
  rw [pow_succ, q60]
  norm_num

theorem q62 :
    (∏' i : ℕ, q55 1 2 1 1 i) =
      progression 2 2 (-1) * progression 1 2 1 * progression 1 2 1 := by
  simp only [q55, one_pow, one_mul, inv_one]
  simp only [show ∀ i : ℕ, 2*(i+1) = 2+2*i by omega]
  exact q59 2 1 1 2 (by decide) (-1) 1 1

theorem q63 :
    (∏' i : ℕ, q55 3 6 1 1 i) =
      progression 6 6 (-1) * progression 3 6 1 * progression 3 6 1 := by
  simp only [q55, one_pow, one_mul, inv_one]
  simp only [show ∀ i : ℕ, 6*(i+1) = 6+6*i by omega]
  exact q59 6 3 3 6 (by decide) (-1) 1 1

theorem q64 :
    (∏' i : ℕ, q55 5 12 1 (-1) i) =
      progression 12 12 (-1) * progression 5 12 (-1) * progression 7 12 (-1) := by
  simp only [q55, one_pow, mul_one, inv_neg, inv_one]
  simp only [show ∀ i : ℕ, 12*(i+1) = 12+12*i by omega]
  exact q59 12 5 7 12 (by decide) (-1) (-1) (-1)

theorem q65 (v : ℚ) :
    (∏' i : ℕ, q55 1 3 (-1) v i) =
      (∏' i : ℕ, q55 1 3 (-1) v (2*i)) *
      (∏' i : ℕ, q55 1 3 (-1) v (2*i+1)) := by
  rw [q48 2 (by decide) _ (q58 1 3 (by decide) (-1) v)]
  · simp [prod_range_succ]
  · intro j _
    exact q57 1 3 2 j (by decide) (by decide) (-1) v

theorem q66 (v : ℚ) (i : ℕ) :
    q55 1 3 (-1) v (2*i) =
      atom (3+6*i) 1 * atom (1+6*i) v * atom (2+6*i) (-v⁻¹) := by
  have e₁ : 3*(2*i+1) = 3+6*i := by omega
  have e₂ : 1+3*(2*i) = 1+6*i := by omega
  have e₃ : 3-1+3*(2*i) = 2+6*i := by omega
  simp [q55, q61, e₁, e₂, e₃]

theorem q67 (v : ℚ) (i : ℕ) :
    q55 1 3 (-1) v (2*i+1) =
      atom (6+6*i) (-1) * atom (4+6*i) (-v) * atom (5+6*i) v⁻¹ := by
  have h : 2*i+1+1 = 2*(i+1) := by omega
  have e₁ : 3*(2*(i+1)) = 6+6*i := by omega
  have e₂ : 1+3*(2*i+1) = 4+6*i := by omega
  have e₃ : 3-1+3*(2*i+1) = 5+6*i := by omega
  simp only [q55, e₁, e₂, e₃, h, q60, q61, mul_one, mul_neg]

theorem q68 :
    (∏' i : ℕ, q55 1 3 (-1) 1 i) =
      progression 1 2 1 * progression 2 2 (-1) := by
  rw [q65, show (fun i : ℕ => q55 1 3 (-1) 1 (2*i)) =
    (fun i : ℕ => atom (3+6*i) 1 * atom (1+6*i) 1 * atom (2+6*i) (-1)) from
      funext fun i => by simpa using q66 1 i,
    show (fun i : ℕ => q55 1 3 (-1) 1 (2*i+1)) =
    (fun i : ℕ => atom (6+6*i) (-1) * atom (4+6*i) (-1) * atom (5+6*i) 1) from
      funext fun i => by simpa using q67 1 i,
    q59 _ _ _ 6 (by decide), q59 _ _ _ 6 (by decide)]
  rw [q51 1 2 (by decide) 1,
    q51 2 2 (by decide) (-1)]
  norm_num
  ac_rfl

theorem q69 :
    progression 1 2 1 * (∏' i : ℕ, q55 1 3 (-1) (-1) i) =
      progression 6 6 (-1) * progression 3 6 1 * progression 3 6 1 := by
  rw [q65, show (fun i : ℕ => q55 1 3 (-1) (-1) (2*i)) =
    (fun i : ℕ => atom (3+6*i) 1 * atom (1+6*i) (-1) * atom (2+6*i) 1) from
      funext fun i => by simpa using q66 (-1) i,
    show (fun i : ℕ => q55 1 3 (-1) (-1) (2*i+1)) =
    (fun i : ℕ => atom (6+6*i) (-1) * atom (4+6*i) 1 * atom (5+6*i) (-1)) from
      funext fun i => by simpa using q67 (-1) i,
    q59 _ _ _ 6 (by decide), q59 _ _ _ 6 (by decide)]
  rw [q51 1 2 (by decide) 1]
  set A := progression 1 6 1
  set B := progression 3 6 1
  set C' := progression 5 6 1
  set T := progression 6 6 (-1)
  have hh : progression 2 12 (-1) * progression 10 12 (-1) *
      (progression 2 6 1 * progression 4 6 1) = 1 := by
    apply mul_right_cancel₀
      (mul_ne_zero (q54 (r := 4) (s := 12) (by decide) (by decide) (-1))
        (q54 (r := 8) (s := 12) (by decide) (by decide) (-1)))
    calc
      _ = (progression 2 6 1 * (progression 2 12 (-1) * progression 8 12 (-1))) *
          (progression 4 6 1 * (progression 4 12 (-1) * progression 10 12 (-1))) := by ac_rfl
      _ = (progression 2 6 1 * progression 2 6 (-1)) *
          (progression 4 6 1 * progression 4 6 (-1)) := by
        rw [← q50 2 6 (by decide) (-1),
          ← q50 4 6 (by decide) (-1)]
      _ = _ := by
        rw [q52 2 6 (by decide), q52 4 6 (by decide)]
        simp
  calc
    _ = T * B * B * ((A * progression 1 6 (-1)) *
        (C' * progression 5 6 (-1)) *
        (progression 2 6 1 * progression 4 6 1)) := by ac_rfl
    _ = _ := by
      dsimp only [A, C']
      rw [q52 1 6 (by decide), q52 5 6 (by decide)]
      rw [hh, mul_one]

theorem q70 (a b : ℕ) (u v : ℚ) :
    (C u * X^a : ℚ⟦X⟧) * (C v * X^b) = C (u*v) * X^(a+b) := by
  rw [map_mul, pow_add]
  ring

theorem q71 (a b : ℕ) (hb : 0 < b) (u v : ℚ) :
    let Q : ℚ⟦X⟧ := C u * X^b
    let A : ℚ⟦X⟧ := C v * X^a
    let B : ℚ⟦X⟧ := C (v⁻¹*u) * X^(b-a)
    (tprod (fun i : ℕ => 1 - Q * Q ^ i)) *
      ((tprod (fun i : ℕ => 1 + A * Q ^ i)) *
        (tprod (fun i : ℕ => 1 + B * Q ^ i))) =
      tprod (q55 a b u v) := by
  dsimp only
  set Q : ℚ⟦X⟧ := C u * X^b
  have hpow (i : ℕ) : Q^i = C (u^i) * X^(b*i) := by
    dsimp only [Q]
    rw [mul_pow, map_pow, pow_mul]
  have first : (fun i : ℕ => 1-Q*Q^i) =
      fun i => atom (b*(i+1)) (-u^(i+1)) := by
    funext i
    rw [← pow_succ', hpow]
    simp [atom, sub_eq_add_neg, neg_mul]
  have second : (fun i : ℕ => 1+(C v*X^a)*Q^i) =
      fun i => atom (a+b*i) (v*u^i) := by
    funext i
    rw [hpow, q70]
    rfl
  have third : (fun i : ℕ => 1+(C (v⁻¹*u)*X^(b-a))*Q^i) =
      fun i => atom (b-a+b*i) (v⁻¹*u^(i+1)) := by
    funext i
    rw [hpow, q70]
    simp [atom, pow_succ', mul_assoc]
  have first' := tprod_congr (L := SummationFilter.unconditional ℕ) (congrFun first)
  have second' := tprod_congr (L := SummationFilter.unconditional ℕ) (congrFun second)
  have third' := tprod_congr (L := SummationFilter.unconditional ℕ) (congrFun third)
  rw [first', second', third', ← mul_assoc]
  have h₁ : Multipliable (fun i => atom (b*(i+1)) (-u^(i+1))) := by
    simpa only [mul_add, mul_one, add_comm] using
      q56 b b hb (fun i => -u^(i+1))
  have h₂ := q56 a b hb (fun i => v*u^i)
  have h₃ := q56 (b-a) b hb (fun i => v⁻¹*u^(i+1))
  rw [← h₁.tprod_mul h₂, ← (h₁.mul h₂).tprod_mul h₃]
  rfl

end OMA.A258328

end

section

namespace OMA.A258328

open PowerSeries Finset Filter
open scoped PowerSeries.WithPiTopology Topology

noncomputable def q72 (w : ℤ) (d : ℕ) : ℚ⟦X⟧ :=
  1 + C (if q22 d = w then (-1 : ℚ) else 0) * X ^ d

theorem q73 (w : ℤ) (b j : ℕ) (hb : 0 < b) :
    Multipliable (fun i => q72 w (b*i+j+1)) := by
  unfold q72
  apply q44
  simpa only [add_comm, add_left_comm, add_assoc] using q45 (j+1) b hb

theorem q74 (w : ℤ) :
    Multipliable (fun i => q72 w (i+1)) := by
  simpa only [one_mul, add_zero] using q73 w 1 0 (by decide)

theorem q75 (i j : ℕ) :
    q22 (12*i+j+1) = q22 (j+1) := by
  have h₁ : (12*i+j+1) % 12 = (j+1) % 12 := by omega
  have h₂ : (12*i+j+1) % 4 = (j+1) % 4 := by omega
  rw [q22, q22, h₁, h₂]

theorem q76 (w : ℤ) :
    (∏' i : ℕ, q72 w (i+1)) =
      ∏ j ∈ range 12, progression (j+1) 12 (if q22 (j+1) = w then -1 else 0) := by
  rw [q48 12 (by decide) _ (q74 w)]
  · apply Finset.prod_congr rfl
    intro j _
    unfold progression
    congr 1
    funext i
    unfold q72
    rw [q75, show 12*i+j+1 = j+1+12*i by omega]
  · intro j _
    exact q73 w 12 j (by decide)

theorem q77 (r b : ℕ) : progression r b 0 = 1 := by
  simp [progression]

theorem q78 :
    (∏' i : ℕ, q72 1 (i+1)) =
      progression 1 12 (-1) * progression 3 12 (-1) *
        progression 9 12 (-1) * progression 11 12 (-1) := by
  rw [q76]
  norm_num [prod_range_succ, q22, q77]

theorem q79 :
    (∏' i : ℕ, q72 (-1) (i+1)) =
      progression 2 12 (-1) * progression 6 12 (-1) *
        progression 10 12 (-1) * progression 12 12 (-1) := by
  rw [q76]
  norm_num [prod_range_succ, q22, q77]

theorem q80 {d : ℕ} (hd : 0 < d) :
    q23 d * q72 1 d = q72 (-1) d := by
  by_cases h₁ : q22 d = 1
  · have h₂ : q22 d ≠ -1 := by omega
    simp only [q23, q72, if_pos h₁, if_neg h₂, map_neg, map_one,
      one_mul, neg_mul, map_zero, zero_mul, add_zero]
    have hc : constantCoeff (1 - X ^ d : ℚ⟦X⟧) ≠ 0 := by simp [zero_pow hd.ne']
    simpa only [sub_eq_add_neg] using PowerSeries.inv_mul_cancel (1 - X ^ d) hc
  · by_cases h₂ : q22 d = -1
    · simp [q23, q72, h₂, sub_eq_add_neg]
    · simp [q23, q72, h₁, h₂]

/-- The theta product yields the periodic Euler factors by pairing opposite progressions. -/
theorem q81
    (hE : Multipliable (fun i : ℕ => q23 (i+1)))
    (hF : OMA.S_oeis_a258328.F = progression 1 2 1 *
      (∏' i : ℕ, q55 5 12 1 (-1) i)) :
    OMA.S_oeis_a258328.F = ∏' i : ℕ, q23 (i+1) := by
  have hodd : progression 1 2 (-1) =
      progression 1 12 (-1) * progression 3 12 (-1) *
      progression 5 12 (-1) * progression 7 12 (-1) *
      progression 9 12 (-1) * progression 11 12 (-1) := by
    rw [q49 1 2 6 (by decide) (by decide) (-1)]
    norm_num [prod_range_succ]
  have hmask : (∏' i : ℕ, q72 1 (i+1)) ≠ 0 := by
    rw [q78]
    exact mul_ne_zero (mul_ne_zero
      (mul_ne_zero (q54 (by decide) (by decide) _)
        (q54 (by decide) (by decide) _))
      (q54 (by decide) (by decide) _))
      (q54 (by decide) (by decide) _)
  apply mul_right_cancel₀ hmask
  calc
    OMA.S_oeis_a258328.F * (∏' i : ℕ, q72 1 (i+1)) =
        progression 1 2 1 * progression 1 2 (-1) * progression 12 12 (-1) := by
      rw [hF, q64, q78, hodd]
      ac_rfl
    _ = ∏' i : ℕ, q72 (-1) (i+1) := by
      rw [q52 1 2 (by decide),
        q51 2 4 (by decide) (-1), q79]
    _ = (∏' i : ℕ, q23 (i+1)) * (∏' i : ℕ, q72 1 (i+1)) := by
      rw [← hE.tprod_mul (q74 1)]
      congr 1
      funext i
      exact (q80 (Nat.succ_pos i)).symm

end OMA.A258328

end

section

namespace OMA.A258328

open PowerSeries Filter
open scoped PowerSeries.WithPiTopology Topology

section Truncation

variable {R : Type*} [CommRing R]

/-- Equality modulo X^n is determined by the coefficients of degree less than n. -/
theorem q82 {n : ℕ} {f g : R⟦X⟧}
    (h : ∀ i < n, coeff i f = coeff i g) :
    trunc n f = trunc n g := by
  ext i
  by_cases hi : i < n
  · simpa only [coeff_trunc, if_pos hi] using h i hi
  · simp only [coeff_trunc, if_neg hi]

theorem q83 {n i : ℕ} {f g : R⟦X⟧}
    (h : trunc n f = trunc n g) (hi : i < n) :
    coeff i f = coeff i g := by
  simpa only [coeff_trunc, if_pos hi] using congrArg (fun p : Polynomial R => p.coeff i) h

theorem q84 {n N : ℕ} {f g : R⟦X⟧}
    (h : trunc N f = trunc N g) (hn : n ≤ N) :
    trunc n f = trunc n g :=
  q82 (fun _ hi => q83 h (hi.trans_le hn))

theorem q85 {n : ℕ} {f₁ f₂ g₁ g₂ : R⟦X⟧}
    (hf : trunc n f₁ = trunc n f₂) (hg : trunc n g₁ = trunc n g₂) :
    trunc n (f₁ * g₁) = trunc n (f₂ * g₂) := by
  calc
    _ = trunc n (trunc n f₁ * trunc n g₁ : R⟦X⟧) := (trunc_trunc_mul_trunc f₁ g₁).symm
    _ = trunc n (trunc n f₂ * trunc n g₂ : R⟦X⟧) := by rw [hf, hg]
    _ = _ := trunc_trunc_mul_trunc f₂ g₂

/-- Multiplication by a unit does not alter equality modulo X^n. -/
theorem q86 {n : ℕ} {f g u : R⟦X⟧}
    (hu : IsUnit u) (h : trunc n (f * u) = trunc n (g * u)) :
    trunc n f = trunc n g := by
  obtain ⟨v, rfl⟩ := hu
  calc
    trunc n f = trunc n ((f * ↑v) * (↑(v⁻¹) : R⟦X⟧)) := by simp [mul_assoc]
    _ = trunc n ((g * ↑v) * (↑(v⁻¹) : R⟦X⟧)) := q85 h rfl
    _ = trunc n g := by simp [mul_assoc]

theorem q87 {n e : ℕ} (hn : n ≤ e) (f : R⟦X⟧) :
    trunc n (f * X ^ e) = 0 := by
  ext i
  by_cases hi : i < n
  · have he : ¬ e ≤ i := by omega
    simp only [coeff_trunc, if_pos hi, coeff_mul_X_pow', if_neg he, Polynomial.coeff_zero]
  · simp only [coeff_trunc, if_neg hi, Polynomial.coeff_zero]

theorem q88 {n e : ℕ} (hn : n ≤ e) (f : R⟦X⟧) :
    trunc n (1 - f * X ^ e) = trunc n (1 : R⟦X⟧) := by
  rw [map_sub, q87 hn, sub_zero]

/-- An arbitrary finite product can be computed with every factor truncated. -/
theorem q89 {ι : Type*} (n : ℕ) (S : Finset ι) {f g : ι → R⟦X⟧}
    (h : ∀ i ∈ S, trunc n (f i) = trunc n (g i)) :
    trunc n (∏ i ∈ S, f i) = trunc n (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact q85 (h i (Finset.mem_insert_self i S))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem q90 {ι : Type*} (n : ℕ) {T S : Finset ι} {f : ι → R⟦X⟧}
    (hTS : T ⊆ S) (h : ∀ i ∈ S, i ∉ T → trunc n (f i) = trunc n 1) :
    trunc n (∏ i ∈ S, f i) = trunc n (∏ i ∈ T, f i) := by
  classical
  let g : ι → R⟦X⟧ := fun i => if i ∈ T then f i else 1
  have hg : ∏ i ∈ T, g i = ∏ i ∈ S, g i :=
    Finset.prod_subset hTS (fun i _ hi => if_neg hi)
  calc
    _ = trunc n (∏ i ∈ S, g i) := by
      apply q89
      intro i hi
      by_cases hit : i ∈ T
      · simp [g, hit]
      · simpa only [g, if_neg hit] using h i hi hit
    _ = trunc n (∏ i ∈ T, g i) := by rw [hg]
    _ = _ := by
      apply congrArg (fun p : R⟦X⟧ => trunc n p)
      exact Finset.prod_congr rfl (fun i hi => if_pos hi)

end Truncation

section InfiniteProduct

variable {R : Type*} [CommRing R] [TopologicalSpace R]
variable {f : ℕ → R⟦X⟧}

/-- If the (i)-th factor agrees with 1 below degree (i + 1), the product has
the coefficientwise limit computed by the corresponding finite prefixes. -/
theorem q91
    (hf : ∀ i, trunc (i + 1) (f i) = trunc (i + 1) 1) :
    HasProd f (mk fun k => coeff k (∏ i ∈ Finset.range k, f i)) := by
  change Tendsto (fun s : Finset ℕ => ∏ i ∈ s, f i) atTop
    (𝓝 (mk fun k => coeff k (∏ i ∈ Finset.range k, f i)))
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro k
  rw [coeff_mk]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (Finset.range k)] with s hs
  have he := q90 (k + 1) (f := f) (show Finset.range k ⊆ s from hs)
    (fun i _ hi => q84 (hf i) (by
      simp only [Finset.mem_range, not_lt] at hi
      omega))
  exact (q83 he (Nat.lt_succ_self k)).symm

theorem q92
    (hf : ∀ i, trunc (i + 1) (f i) = trunc (i + 1) 1) : Multipliable f :=
  (q91 hf).multipliable

theorem q93 [T2Space R]
    (hf : ∀ i, trunc (i + 1) (f i) = trunc (i + 1) 1) {n m : ℕ} (hm : m ≤ n) :
    coeff m (∏' i, f i) = coeff m (∏ i ∈ Finset.range n, f i) := by
  rw [(q91 hf).tprod_eq, coeff_mk]
  symm
  apply q83 _ (Nat.lt_succ_self m)
  apply q90 (m + 1) (Finset.range_mono hm)
  intro i _ hi
  apply q84 (hf i)
  simp only [Finset.mem_range, not_lt] at hi
  omega

theorem q94 [T2Space R]
    (hf : ∀ i, trunc (i + 1) (f i) = trunc (i + 1) 1) (n : ℕ) :
    trunc n (∏' i, f i) = trunc n (∏ i ∈ Finset.range n, f i) :=
  q82 (fun _ hi => q93 hf hi.le)

end InfiniteProduct

end OMA.A258328

end

section

namespace OMA.A258328

open PowerSeries Finset
open scoped PowerSeries.WithPiTopology

theorem q95 (d : ℕ) (hd : 0 < d) :
    trunc d (q23 d) = trunc d (1 : ℚ⟦X⟧) := by
  have hbase : trunc d (1 - X^d : ℚ⟦X⟧) = trunc d (1 : ℚ⟦X⟧) := by
    simpa only [one_mul] using
      q88 (n := d) (e := d) le_rfl (1 : ℚ⟦X⟧)
  unfold q23
  split_ifs
  · have hc : constantCoeff (1 - X^d : ℚ⟦X⟧) ≠ 0 := by
      simp [zero_pow hd.ne']
    calc
      trunc d ((1 - X^d : ℚ⟦X⟧)⁻¹) = trunc d ((1 - X^d : ℚ⟦X⟧)⁻¹ * 1) := by
        rw [mul_one]
      _ = trunc d ((1 - X^d : ℚ⟦X⟧)⁻¹ * (1 - X^d)) :=
        q85 rfl hbase.symm
      _ = _ := by rw [PowerSeries.inv_mul_cancel _ hc]
  · exact hbase
  · rfl

theorem q96 : Multipliable (fun i : ℕ => q23 (i+1)) :=
  q92 (fun i => q95 (i+1) (Nat.zero_lt_succ i))

theorem q97 (n : ℕ) :
    (∏ i ∈ range n, q23 (i+1)) = q24 n := by
  induction n with
  | zero => simp [q24]
  | succ n ih =>
    rw [prod_range_succ, ih]
    unfold q24
    have hh : insert (n+1) (Icc 1 n) = Icc 1 (n+1) := by
      ext k
      simp only [mem_insert, mem_Icc]
      omega
    rw [← hh, prod_insert (by simp)]
    exact mul_comm _ _

theorem q98
    (hf : OMA.S_oeis_a258328.F = ∏' i : ℕ, q23 (i+1)) :
    q25 OMA.S_oeis_a258328.F := by
  intro n m hm
  rw [hf, ← q97]
  exact q93
    (fun i => q95 (i+1) (Nat.zero_lt_succ i)) hm

end OMA.A258328

end

section

namespace OMA.A258328

open Finset
open scoped BigOperators

/-- The twelve-periodic exponents of the Euler product. -/
def q99 (n : ℕ) : ℤ :=
  if Odd n then
    if n % 12 = 5 ∨ n % 12 = 7 then 0 else 1
  else
    if 4 ∣ n ∧ ¬ 3 ∣ n then 0 else -1

def q100 (d : ℕ) : ℤ := (d : ℤ) * q99 d

def q101 (n : ℕ) : ℤ := ∑ d ∈ n.divisors, q100 d

theorem q102 {d : ℕ} (hd : Odd d) : 0 ≤ q99 d ∧ q99 d ≤ 1 := by
  simp only [q99, if_pos hd]
  split <;> omega

theorem q103 {d : ℕ} (hd : ¬ Odd d) : q99 d ≤ 0 := by
  simp only [q99, if_neg hd]
  split <;> omega

theorem q104 {d : ℕ} (hd : Odd d) : q99 (2 * d) = -1 := by
  have hne : ¬ Odd (2 * d) := by simp [Nat.odd_iff]
  have h4 : ¬ 4 ∣ 2 * d := by
    intro h
    obtain ⟨k, hk⟩ := h
    rw [Nat.odd_iff] at hd
    omega
  simp [q99, hne, h4]

theorem q105 {d n : ℕ} (hd : Odd d) (hdn : d ∣ n) (he : 2 ∣ n) :
    2 * d ∣ n := by
  have hc : Nat.Coprime 2 d := by
    rw [Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero, Nat.odd_iff] at *
    omega
  exact hc.mul_dvd_of_dvd_of_dvd he hdn

/-- Pair each odd divisor of an even integer with its double. All remaining
even terms are nonpositive. -/
theorem q106 {n : ℕ} (hn : n ≠ 0) (he : 2 ∣ n) :
    q101 n ≤ -(∑ d ∈ n.divisors.filter Odd, (d : ℤ)) := by
  let S := n.divisors.filter Odd
  let T := n.divisors.filter fun d => ¬ Odd d
  let E := S.image fun d => 2 * d
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr (by
    intro d hS hT
    exact (Finset.mem_filter.mp hT).2 (Finset.mem_filter.mp hS).2)
  have hunion : S ∪ T = n.divisors := by
    ext d
    simp only [S, T, Finset.mem_union, Finset.mem_filter]
    tauto
  have hsub : E ⊆ T := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hj, hjodd⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hn⟩, ?_⟩
    · exact q105 hjodd (Nat.mem_divisors.mp hj).1 he
    · simp [Nat.odd_iff]
  have hTS : (∑ d ∈ T, q100 d) ≤ ∑ d ∈ E, q100 d := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => -q100 d) hsub
      (fun d hd _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (Int.natCast_nonneg d) (q103 (Finset.mem_filter.mp hd).2)))
    simp only [Finset.sum_neg_distrib, neg_le_neg_iff] at h
    exact h
  have hE : (∑ d ∈ E, q100 d) = ∑ d ∈ S, q100 (2 * d) := by
    exact Finset.sum_image (by
      intro a _ b _ hab
      change 2 * a = 2 * b at hab
      omega)
  have hpair : (∑ d ∈ S, (q100 d + q100 (2 * d))) ≤
      ∑ d ∈ S, -(d : ℤ) := by
    apply Finset.sum_le_sum
    intro d hd
    have ho := (Finset.mem_filter.mp hd).2
    have hw := mul_le_mul_of_nonneg_left (q102 ho).2 (Int.natCast_nonneg d)
    unfold q100
    rw [q104 ho, Nat.cast_mul]
    push_cast
    linarith
  have hsum : q101 n = (∑ d ∈ S, q100 d) + ∑ d ∈ T, q100 d := by
    rw [q101, ← hunion, Finset.sum_union hdisj]
  change q101 n ≤ -(∑ d ∈ S, (d : ℤ))
  rw [hsum]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hpair
  rw [hE] at hTS
  exact (add_le_add (le_refl _) hTS).trans hpair

theorem q107 {d n : ℕ} (hn : Odd n) (hd : d ∣ n) : Odd d := by
  obtain ⟨m, rfl⟩ := hd
  exact (Nat.odd_mul.mp hn).1

theorem q108 (n : ℕ) (hn : 0 < n)
    (h : ∀ d : ℕ, d ∣ n → Odd d → d = 1) : ∃ k : ℕ, n = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ho : Odd n
    · exact ⟨0, by simpa using h n dvd_rfl ho⟩
    have he : 2 ∣ n := by
      rw [Nat.odd_iff] at ho
      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    obtain ⟨m, hm⟩ := he
    have hm0 : 0 < m := by omega
    have hmn : m ∣ n := by rw [hm]; exact dvd_mul_left m 2
    obtain ⟨k, hk⟩ := ih m (by omega) hm0 (fun d hd => h d (hd.trans hmn))
    refine ⟨k + 1, ?_⟩
    rw [hm, hk, pow_succ, mul_comm]

theorem q109 {n : ℕ} (hn : 0 < n) (he : 2 ∣ n)
    (hv : q101 n = -1) : ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
  have hm := q106 hn.ne' he
  rw [hv] at hm
  have honeodd : ∀ d : ℕ, d ∣ n → Odd d → d = 1 := by
    intro d hd ho
    have hmem : d ∈ n.divisors.filter Odd :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩, ho⟩
    have hle := Finset.single_le_sum (f := fun e : ℕ => (e : ℤ))
      (fun e _ => Int.natCast_nonneg e) hmem
    have hd0 := Nat.pos_of_dvd_of_pos hd hn
    omega
  obtain ⟨k, hk⟩ := q108 n hn honeodd
  refine ⟨k, ?_, hk⟩
  by_contra hk0
  have : k = 0 := by omega
  subst k
  simp [hk] at he

theorem q110 (k : ℕ) (hk : 2 ≤ k) : q99 (2 ^ k) = 0 := by
  have h4 : 4 ∣ 2 ^ k := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ⟨(2 : ℕ) ^ t, by simp [pow_add]⟩
  have h3 : ¬ 3 ∣ 2 ^ k := fun h => by
    have hx := (by decide : Nat.Prime 3).dvd_of_dvd_pow h
    norm_num at hx
  have hn : ¬ Odd (2 ^ k) := by
    rw [Nat.odd_iff]
    obtain ⟨m, hm⟩ := h4
    omega
  simp [q99, hn, h4, h3]

theorem q111 (k : ℕ) (hk : 1 ≤ k) : q101 (2 ^ k) = -1 := by
  unfold q101
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · decide
    rw [Finset.sum_range_succ, ih (by omega), q100, q110 _ (by omega),
      mul_zero, add_zero]

theorem q112 {n : ℕ} (hn : n ≠ 0) (ho : Odd n) :
    1 ≤ q101 n := by
  have hmem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩
  have h := Finset.single_le_sum (f := q100)
    (fun d hd => mul_nonneg (Int.natCast_nonneg d)
      (q102 (q107 ho (Nat.mem_divisors.mp hd).1)).1) hmem
  have hone : q100 1 = 1 := by decide
  rwa [hone] at h

/-- The divisibility-oriented definition is the same period-twelve
q99 obtained from the Euler product. -/
theorem q113 (n : ℕ) : q99 n =
    if n % 12 = 1 ∨ n % 12 = 3 ∨ n % 12 = 9 ∨ n % 12 = 11 then 1
    else if n % 4 = 2 ∨ n % 12 = 0 then -1 else 0 := by
  have h2 := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 12)
  have h3 := Nat.mod_mod_of_dvd n (by decide : 3 ∣ 12)
  have h4 := Nat.mod_mod_of_dvd n (by decide : 4 ∣ 12)
  simp only [q99, Nat.odd_iff, Nat.dvd_iff_mod_eq_zero]
  rw [← h2, ← h3, ← h4]
  have hlt := Nat.mod_lt n (by decide : 0 < 12)
  generalize n % 12 = a at *
  interval_cases a <;> decide

theorem q114 {n : ℕ}
    (hn : 2 ≤ n) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ d : ℕ, 1 < d ∧ d ∣ n ∧ q99 d = 1 := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hpo := q107 ho hpn
  have hpw := q102 hpo
  by_cases hwp : q99 p = 1
  · exact ⟨p, hp.one_lt, hpn, hwp⟩
  have hpz : q99 p = 0 := by omega
  obtain ⟨m, hm⟩ := hpn
  have hm2 : 2 ≤ m := by
    by_contra h
    have hz : m = 0 ∨ m = 1 := by omega
    rcases hz with hz | hz
    · simp [hz] at hm
      omega
    · have hnp' : n = p := by simpa [hz] using hm
      apply hnp
      rwa [hnp']
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hqn : q ∣ n := by rw [hm]; exact hqm.trans (dvd_mul_left _ _)
  have hqo := q107 ho hqn
  have hqw := q102 hqo
  by_cases hwq : q99 q = 1
  · exact ⟨q, hq.one_lt, hqn, hwq⟩
  have hqz : q99 q = 0 := by omega
  have hpres : p % 12 = 5 ∨ p % 12 = 7 := by
    by_cases h : p % 12 = 5 ∨ p % 12 = 7
    · exact h
    · simp [q99, hpo, h] at hpz
  have hqres : q % 12 = 5 ∨ q % 12 = 7 := by
    by_cases h : q % 12 = 5 ∨ q % 12 = 7
    · exact h
    · simp [q99, hqo, h] at hqz
  have hpqres : (p * q) % 12 = 1 ∨ (p * q) % 12 = 11 := by
    rw [Nat.mul_mod]
    rcases hpres with h | h <;> rcases hqres with g | g <;> norm_num [h, g]
  have hpqo : Odd (p * q) := Nat.odd_mul.mpr ⟨hpo, hqo⟩
  have hpqw : q99 (p * q) = 1 := by
    rcases hpqres with h | h <;> simp [q99, hpqo, h]
  have hpq : p ≤ p * q := by
    simpa using Nat.mul_le_mul_left p (Nat.one_le_iff_ne_zero.mpr hq.ne_zero)
  refine ⟨p * q, hp.one_lt.trans_le hpq, ?_, hpqw⟩
  rw [hm]
  exact Nat.mul_dvd_mul_left p hqm

theorem q115 {n : ℕ}
    (hn : 2 ≤ n) (ho : Odd n) (hnp : ¬ n.Prime) : 1 < q101 n := by
  obtain ⟨d, hd, hdn, hw⟩ := q114 hn ho hnp
  have hn0 : n ≠ 0 := by omega
  have hsub : ({1, d} : Finset ℕ) ⊆ n.divisors := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩
    · obtain rfl := Finset.mem_singleton.mp hj
      exact Nat.mem_divisors.mpr ⟨hdn, hn0⟩
  have hbound := Finset.sum_le_sum_of_subset_of_nonneg (f := q100) hsub
    (fun j hj _ => mul_nonneg (Int.natCast_nonneg j)
      (q102 (q107 ho (Nat.mem_divisors.mp hj).1)).1)
  rw [Finset.sum_pair (Nat.ne_of_lt hd), show q100 1 = 1 by decide, q100, hw,
    mul_one] at hbound
  unfold q101
  omega

theorem q116 {n : ℕ} (hn : 1 ≤ n) :
    q101 n = -1 ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
  constructor
  · intro hval
    by_cases ho : Odd n
    · have hp := q112 (by omega : n ≠ 0) ho
      omega
    have he : 2 ∣ n := by
      rw [Nat.odd_iff] at ho
      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact q109 (by omega) he hval
  · rintro ⟨k, hk, rfl⟩
    exact q111 k hk

theorem q117 {n : ℕ} (hn : 2 ≤ n) :
    q101 n = 1 ↔ n.Prime ∧ (n % 12 = 5 ∨ n % 12 = 7) := by
  by_cases ho : Odd n
  · by_cases hp : n.Prime
    · have hd : n.divisors = {1, n} := by
        ext d
        simp [Nat.mem_divisors, Nat.dvd_prime hp, hp.ne_zero]
      rw [show q101 n = 1 + (n : ℤ) * q99 n by
        unfold q101
        rw [hd, Finset.sum_pair (Nat.ne_of_lt hp.one_lt),
          show q100 1 = 1 by decide]
        rfl]
      simp only [hp, true_and, q99, if_pos ho]
      by_cases h : n % 12 = 5 ∨ n % 12 = 7
      · simp [h]
      · have hn0 : n ≠ 0 := by omega
        simp [h, hn0]
    · have h := q115 hn ho hp
      simp [hp]
      omega
  · have he : 2 ∣ n := by
      rw [Nat.odd_iff] at ho
      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hneg := q106 (by omega : n ≠ 0) he
    have hnonneg : 0 ≤ ∑ d ∈ n.divisors.filter Odd, (d : ℤ) :=
      Finset.sum_nonneg (fun d _ => Int.natCast_nonneg d)
    have hr : ¬ (n % 12 = 5 ∨ n % 12 = 7) := by
      rw [Nat.odd_iff] at ho
      omega
    simp [hr]
    omega

/-- The exact pair of registered arithmetic assertions follows from the
divisor formula and the prime residue test. -/
theorem q118 (a : ℕ → ℚ)
    (ha : ∀ n : ℕ, 0 < n → a n = (q101 n : ℚ))
    (hprime : ∀ p : ℕ, p.Prime →
      (¬ IsSquare (3 : ZMod p) ↔ p % 12 = 5 ∨ p % 12 = 7)) :
    (∀ n : ℕ, 1 ≤ n → (a n = -1 ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k)) ∧
      (∀ n : ℕ, 2 ≤ n → (a n = 1 ↔ n.Prime ∧ ¬ IsSquare (3 : ZMod n))) := by
  constructor
  · intro n hn
    rw [ha n (by omega)]
    constructor
    · intro h
      exact (q116 hn).mp (by exact_mod_cast h)
    · intro h
      have hval := (q116 hn).mpr h
      exact_mod_cast hval
  · intro n hn
    rw [ha n (by omega)]
    constructor
    · intro h
      obtain ⟨hp, hres⟩ := (q117 hn).mp (by exact_mod_cast h)
      exact ⟨hp, (hprime n hp).mpr hres⟩
    · rintro ⟨hp, hsq⟩
      have h := (q117 hn).mpr ⟨hp, (hprime n hp).mp hsq⟩
      exact_mod_cast h

end OMA.A258328

end

section

namespace OMA.A258328

/-- The primes for which three is a quadratic nonresidue are exactly
the primes congruent to five or seven modulo twelve. -/
theorem q119 {p : ℕ} (hp : p.Prime) :
    ¬ IsSquare (3 : ZMod p) ↔ p % 12 = 5 ∨ p % 12 = 7 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have hs : IsSquare (3 : ZMod 2) := ⟨1, by decide⟩
    norm_num [hs]
  rcases eq_or_ne p 3 with rfl | hp3
  · have hs : IsSquare (3 : ZMod 3) := ⟨0, by decide⟩
    norm_num [hs]
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmod2 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have hz : p % 3 ≠ 0 := by
      intro h
      have hd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h
      exact hp3 ((hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp hd)
    omega
  have hsquare_mod_three : IsSquare (p : ZMod 3) ↔ p % 3 = 1 := by
    rw [← ZMod.natCast_mod p 3]
    rcases hmod3 with h | h
    · have hs : IsSquare (1 : ZMod 3) := ⟨1, by decide⟩
      simpa only [h, Nat.cast_one, eq_self_iff_true, iff_true] using hs
    · have hn : ¬IsSquare (2 : ZMod 3) := by
        rw [show (2 : ZMod 3) = -1 by decide, ZMod.exists_sq_eq_neg_one_iff]
        decide
      simp [h, hn]
  by_cases hmod4 : p % 4 = 1
  · have hrec : IsSquare (3 : ZMod p) ↔ IsSquare (p : ZMod 3) := by
      simpa using ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q := 3) hmod4 (by decide)
    rw [hrec, hsquare_mod_three]
    omega
  · have hmod4' : p % 4 = 3 := by omega
    have hrec : IsSquare (3 : ZMod p) ↔ ¬IsSquare (p : ZMod 3) := by
      simpa using ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (q := 3)
        hmod4' (by decide) hp3
    rw [hrec, hsquare_mod_three]
    omega

end OMA.A258328

end

section

namespace OMA.A258328

open Finset
open scoped BigOperators

/-- Connect the exact divisor formula with both registered conclusions. -/
theorem q120 (a : ℕ → ℚ)
    (ha : ∀ n : ℕ, 0 < n → a n = ∑ d ∈ n.divisors, (d : ℚ) * (q22 d : ℚ)) :
    (∀ n : ℕ, 1 ≤ n → (a n = -1 ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k)) ∧
      (∀ n : ℕ, 2 ≤ n → (a n = 1 ↔ n.Prime ∧ ¬ IsSquare (3 : ZMod n))) := by
  apply q118 a _ (fun _ hp => q119 hp)
  intro n hn
  rw [ha n hn, q101, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [q100, Int.cast_mul, Int.cast_natCast, q113, q22]

end OMA.A258328

end

section

namespace OMA.A258328

open PowerSeries
open scoped PowerSeries.WithPiTopology

noncomputable def q121 (a b : ℕ) (u v : ℚ) : ℚ⟦X⟧ :=
  ∏' i : ℕ, q55 a b u v i

/-- The five product formulas and the signed average give the Euler
product for the exact registered formal series. -/
theorem q122
    (h12 : q1 1 2 1 1 = q121 1 2 1 1)
    (h36 : q1 3 6 1 1 = q121 3 6 1 1)
    (hpos : q1 1 3 (-1) 1 = q121 1 3 (-1) 1)
    (hneg : q1 1 3 (-1) (-1) = q121 1 3 (-1) (-1))
    (h512 : q1 5 12 1 (-1) = q121 5 12 1 (-1)) :
    OMA.S_oeis_a258328.F = ∏' i : ℕ, q23 (i + 1) := by
  have hp : q1 1 2 1 1 =
      progression 1 2 1 * q1 1 3 (-1) 1 := by
    rw [h12, hpos]
    simp only [q121, q62, q68]
    ring
  have hn : q1 3 6 1 1 =
      progression 1 2 1 * q1 1 3 (-1) (-1) := by
    rw [h36, hneg]
    simp only [q121, q63]
    exact q69.symm
  apply q81 q96
  calc
    OMA.S_oeis_a258328.F =
        C (1 / 2 : ℚ) * (q1 1 2 1 1 + q1 3 6 1 1) :=
      q21
    _ = progression 1 2 1 *
        (C (1 / 2 : ℚ) * (q1 1 3 (-1) 1 + q1 1 3 (-1) (-1))) := by
      rw [hp, hn]
      ring
    _ = _ := by simp only [q18, h512, q121]

theorem q123
    (h12 : q1 1 2 1 1 = q121 1 2 1 1)
    (h36 : q1 3 6 1 1 = q121 3 6 1 1)
    (hpos : q1 1 3 (-1) 1 = q121 1 3 (-1) 1)
    (hneg : q1 1 3 (-1) (-1) = q121 1 3 (-1) (-1))
    (h512 : q1 5 12 1 (-1) = q121 5 12 1 (-1)) :
    type_of% @OMA.S_oeis_a258328.main :=
  q120 OMA.S_oeis_a258328.a
    (q43 (q98 (q122 h12 h36 hpos hneg h512)))

end OMA.A258328

end

section

/-
Finite q-binomial lemmas adapted from Jacobi triple product formalization.
Source: https://github.com/AxiomMath/RogersRamanujan-artifacts/blob/c85c657fdcf7f523b0686f815bf6d92da370f36e/jacobi-triple-product/solution.lean
The endpoint is generalized from one concrete power series ring to any commutative ring.

MIT License

Copyright (c) 2026 Axiom Math.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace OMA.A258328.FiniteQBinomial

variable {R : Type*} [CommRing R]

noncomputable def q124 {R' : Type*} [CommRing R'] (A Q : R') (n : ℕ) : R' :=
  ∏ i ∈ Finset.range n, (1 - A * Q ^ i)

noncomputable def q125 (Q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => q125 Q n k + Q ^ (k + 1) * q125 Q n (k + 1)

lemma q126 (Q : R) : ∀ {n k : ℕ}, n < k → q125 Q n k = 0
  | 0, _ + 1, _ => by simp [q125]
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    rw [q125, q126 Q (by omega : n < k),
        q126 Q (by omega : n < k + 1)]
    simp

@[simp] lemma q127 (Q : R) : ∀ n, q125 Q n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [q125, q127 Q n, q126 Q (by omega)]
    simp

lemma qPoch_succ {R' : Type*} [CommRing R'] (A Q : R') (n : ℕ) :
    q124 A Q (n + 1) = (1 - A) * q124 (A * Q) Q n := by
  simp only [q124]
  rw [Finset.prod_range_succ']
  simp only [pow_zero, mul_one]
  rw [mul_comm]
  exact congr_arg ((1 - A) * ·) (Finset.prod_congr rfl fun i _ => by ring)

lemma q128 (A Q : R) (n : ℕ) :
    (1 - A) * ∑ k ∈ Finset.range (n + 1),
      q125 Q n k * (-A) ^ k * Q ^ k * Q ^ k.choose 2 =
    ∑ k ∈ Finset.range (n + 1),
      q125 Q n k * (-A) ^ k * Q ^ k * Q ^ k.choose 2 +
    ∑ k ∈ Finset.range (n + 1),
      q125 Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 := by
  rw [show (1 - A) = 1 + (-A) by ring, add_mul, one_mul]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [show (k + 1).choose 2 = k + k.choose 2 by simp [Nat.choose_succ_succ],
        pow_add, ← pow_add, pow_succ']
    ring

lemma q129 (A Q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      q125 Q n k * (-A) ^ k * Q ^ k * Q ^ k.choose 2 =
    1 + ∑ k ∈ Finset.range n,
      q125 Q n (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1) * Q ^ (k + 1).choose 2 := by
  rw [Finset.sum_range_succ', show q125 Q n 0 * (-A) ^ 0 * Q ^ 0 * Q ^ (0 : ℕ).choose 2 = 1
    by simp [q125], add_comm]

lemma q130 (A Q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      q125 Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 =
    (∑ k ∈ Finset.range n,
      q125 Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2) +
    (-A) ^ (n + 1) * Q ^ (n + 1).choose 2 := by
  rw [Finset.sum_range_succ]
  simp [q127]

lemma q131 (A Q : R) (n k : ℕ) :
    q125 Q n (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1) * Q ^ (k + 1).choose 2 +
    q125 Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 =
    q125 Q (n + 1) (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 := by
  show _ = (q125 Q n k + Q ^ (k + 1) * q125 Q n (k + 1)) * _ * _
  ring

lemma q132 (A Q : R) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      q125 Q n (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1) * Q ^ (k + 1).choose 2) +
    (∑ k ∈ Finset.range n,
      q125 Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2) =
    ∑ k ∈ Finset.range n,
      q125 Q (n + 1) (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => q131 A Q n k

lemma q133 (A Q : R) (n : ℕ) :
    1 + ∑ k ∈ Finset.range n,
      q125 Q (n + 1) (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 +
    (-A) ^ (n + 1) * Q ^ (n + 1).choose 2 =
    ∑ k ∈ Finset.range (n + 2), q125 Q (n + 1) k * (-A) ^ k * Q ^ k.choose 2 := by
  rw [Finset.sum_range_succ]
  simp only [q127, one_mul]
  rw [Finset.sum_range_succ']
  simp only [q125, pow_zero, one_mul]
  norm_num
  ring

lemma q134 (A Q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      q125 Q n k * (-A) ^ k * Q ^ k * Q ^ k.choose 2 +
    ∑ k ∈ Finset.range (n + 1),
      q125 Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 =
    ∑ k ∈ Finset.range (n + 2), q125 Q (n + 1) k * (-A) ^ k * Q ^ k.choose 2 := by
  rw [q129, q130]
  set S1' := ∑ k ∈ Finset.range n,
    q125 Q n (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1) * Q ^ (k + 1).choose 2
  set S2' := ∑ k ∈ Finset.range n,
    q125 Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2
  set last := (-A) ^ (n + 1) * Q ^ (n + 1).choose 2
  rw [show 1 + S1' + (S2' + last) = 1 + (S1' + S2') + last by ring, q132]
  exact q133 A Q n

lemma q135 (A Q : R) (n : ℕ)
    (ih : ∀ (A' : R), q124 A' Q n =
      ∑ k ∈ Finset.range (n + 1), q125 Q n k * (-A') ^ k * Q ^ k.choose 2) :
    q124 A Q (n + 1) =
    ∑ k ∈ Finset.range (n + 2), q125 Q (n + 1) k * (-A) ^ k * Q ^ k.choose 2 := by
  rw [qPoch_succ, ih (A * Q)]
  have key : ∀ k, q125 Q n k * (-(A * Q)) ^ k * Q ^ k.choose 2 =
      q125 Q n k * (-A) ^ k * Q ^ k * Q ^ k.choose 2 := by
    intro k
    rw [show -(A * Q) = -A * Q from (neg_mul A Q).symm, mul_pow]
    ring
  simp_rw [key]
  rw [q128, q134]

lemma q136 (A Q : R) (n : ℕ) :
    q124 A Q n =
    ∑ k ∈ Finset.range (n + 1), q125 Q n k * (-A) ^ k * Q ^ k.choose 2 := by
  induction n generalizing A with
  | zero => simp [q124, q125]
  | succ n ih => exact q135 A Q n ih

lemma qPoch_succ' {R' : Type*} [CommRing R'] (A Q : R') (n : ℕ) :
    q124 A Q (n + 1) = q124 A Q n * (1 - A * Q ^ n) := by
  simp [q124, Finset.prod_range_succ, mul_comm]

lemma q137 (Q : R) (n k : ℕ) (hk : k < n) :
    (1 - Q * Q ^ k) + Q ^ (k + 1) * (1 - Q * Q ^ (n - (k + 1))) = 1 - Q * Q ^ n := by
  have h1 : Q ^ (k + 1) * (Q * Q ^ (n - (k + 1))) = Q ^ (n + 1) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  rw [show Q * Q ^ k = Q ^ (k + 1) by rw [← pow_succ'],
    show Q * Q ^ n = Q ^ (n + 1) by rw [← pow_succ'],
    show Q ^ (k + 1) * (1 - Q * Q ^ (n - (k + 1))) = Q ^ (k + 1) - Q ^ (n + 1) by
      rw [mul_sub, mul_one, h1]]
  ring

lemma q138 (Q : R) (n k : ℕ)
    (P_n P_k P_nk1 a b : R)
    (ih1 : a * P_k * (P_nk1 * (1 - Q * Q ^ (n - (k + 1)))) = P_n)
    (ih2 : b * (P_k * (1 - Q * Q ^ k)) * P_nk1 = P_n)
    (h_alg : (1 - Q * Q ^ k) + Q ^ (k + 1) * (1 - Q * Q ^ (n - (k + 1))) = 1 - Q * Q ^ n) :
    (a + Q ^ (k + 1) * b) *
      (P_k * (1 - Q * Q ^ k)) *
      (P_nk1 * (1 - Q * Q ^ (n - (k + 1)))) =
    P_n * (1 - Q * Q ^ n) := by
  grind

lemma q139 (Q : R) (n k : ℕ) (hk : k < n)
    (ih1 : q125 Q n k * q124 Q Q k * q124 Q Q (n - k) = q124 Q Q n)
    (ih2 : q125 Q n (k + 1) * q124 Q Q (k + 1) * q124 Q Q (n - (k + 1)) = q124 Q Q n) :
    (q125 Q n k + Q ^ (k + 1) * q125 Q n (k + 1)) *
      (q124 Q Q k * (1 - Q * Q ^ k)) *
      (q124 Q Q (n - (k + 1)) * (1 - Q * Q ^ (n - (k + 1)))) =
    q124 Q Q n * (1 - Q * Q ^ n) := by
  have h_unfold_nk : q124 Q Q (n - k) =
      q124 Q Q (n - (k + 1)) * (1 - Q * Q ^ (n - (k + 1))) := by
    rw [show n - k = (n - (k + 1)) + 1 by omega]
    exact qPoch_succ' Q Q (n - (k + 1))
  rw [h_unfold_nk] at ih1
  rw [qPoch_succ' Q Q k] at ih2
  exact q138 Q n k (q124 Q Q n) (q124 Q Q k) (q124 Q Q (n - (k + 1)))
    (q125 Q n k) (q125 Q n (k + 1)) ih1 ih2 (q137 Q n k hk)

lemma q140 (Q : R) (n k : ℕ) (hk : k < n)
    (ih1 : q125 Q n k * q124 Q Q k * q124 Q Q (n - k) = q124 Q Q n)
    (ih2 : q125 Q n (k + 1) * q124 Q Q (k + 1) * q124 Q Q (n - (k + 1)) = q124 Q Q n) :
    q125 Q (n + 1) (k + 1) * q124 Q Q (k + 1) * q124 Q Q (n - k) = q124 Q Q (n + 1) := by
  show (q125 Q n k + Q ^ (k + 1) * q125 Q n (k + 1)) *
    q124 Q Q (k + 1) * q124 Q Q (n - k) = q124 Q Q (n + 1)
  rw [qPoch_succ' Q Q n, qPoch_succ' Q Q k,
      show n - k = (n - (k + 1)) + 1 by omega, qPoch_succ' Q Q (n - (k + 1))]
  exact q139 Q n k hk ih1 ih2

lemma q141 (Q : R) (n k : ℕ) (hkn : k ≤ n) :
    q125 Q n k * q124 Q Q k * q124 Q Q (n - k) = q124 Q Q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl := Nat.le_zero.mp hkn
    simp [q124, q125]
  | succ n ih =>
    match k, hkn with
    | 0, _ => simp [q125, q124]
    | k + 1, hkn =>
      have hkn' := Nat.succ_le_succ_iff.mp hkn
      obtain rfl | hk := eq_or_lt_of_le hkn'
      · simp [q127, q124]
      · rw [Nat.succ_sub_succ]
        exact q140 Q n k hk (ih k hk.le) (ih (k + 1) hk)

theorem map_qPoch {S : Type*} [CommRing S] (f : R →+* S) (A Q : R) (n : ℕ) :
    f (q124 A Q n) = q124 (f A) (f Q) n := by
  simp [q124]

theorem map_qBinom {S : Type*} [CommRing S] (f : R →+* S) (Q : R) :
    ∀ n k, f (q125 Q n k) = q125 (f Q) n k := by
  intro n
  induction n with
  | zero =>
      intro k
      cases k <;> simp [q125]
  | succ n ih =>
      intro k
      cases k <;> simp [q125, ih]

end OMA.A258328.FiniteQBinomial

end

section

namespace OMA.A258328.FiniteQBinomial

variable {R : Type*} [CommRing R]

/-- The Jacobi term of index `k - L`, expressed using ordinary powers. -/
noncomputable def term (A B Q : R) (L k : ℕ) : R :=
  if L ≤ k then A ^ (k - L) * Q ^ (k - L).choose 2
  else B ^ (L - k) * Q ^ (L - k).choose 2

theorem q142 (A B Q : R) {L k : ℕ} (h : k ≤ L) :
    term A B Q L k = B ^ (L - k) * Q ^ (L - k).choose 2 := by
  rcases lt_or_eq_of_le h with h | rfl
  · simp [term, not_le_of_gt h]
  · simp [term]

theorem q143 (A B Q : R) (L k : ℕ) :
    term A B Q (L + 1) (k + 1) = term A B Q L k := by
  by_cases h : L ≤ k
  · simp [term, h, show L + 1 ≤ k + 1 by omega]
  · simp [term, h, show ¬ L + 1 ≤ k + 1 by omega]

theorem q144 (A B Q : R) (hAB : A * B = Q) (L k : ℕ) :
    (B * Q ^ L) * term A B Q L k = Q ^ k * term A B Q (L + 1) k := by
  by_cases h : L + 1 ≤ k
  · rw [term, if_pos (show L ≤ k by omega), term, if_pos h]
    set d := k - (L + 1)
    have hindex : k - L = d + 1 := by omega
    have hchoose : (d + 1).choose 2 = d + d.choose 2 := by
      simp [Nat.choose_succ_succ]
    have hexponent : Q ^ k = Q ^ L * Q ^ d * Q := by
      rw [← pow_add, ← pow_succ]
      congr 1
      omega
    rw [hindex, hchoose, hexponent, pow_succ, pow_add]
    calc
      _ = A ^ d * (A * B) * (Q ^ L * Q ^ d) * Q ^ d.choose 2 := by ring
      _ = _ := by rw [hAB]; ring
  · rw [q142 A B Q (show k ≤ L by omega),
      q142 A B Q (show k ≤ L + 1 by omega)]
    set d := L - k
    have hindex : L + 1 - k = d + 1 := by omega
    have hchoose : (d + 1).choose 2 = d + d.choose 2 := by
      simp [Nat.choose_succ_succ]
    have hexponent : Q ^ L = Q ^ k * Q ^ d := by
      rw [← pow_add]
      congr 1
      omega
    rw [hindex, hchoose, hexponent, pow_succ, pow_add]
    ring

theorem q145 (A B Q : R) (hAB : A * B = Q) (n L : ℕ) :
    (∑ k ∈ Finset.range (n + 2), q125 Q (n + 1) k * term A B Q (L + 1) k) =
      (∑ k ∈ Finset.range (n + 1), q125 Q n k * term A B Q L k) *
        (1 + B * Q ^ L) := by
  have hsummand (k : ℕ) :
      q125 Q (n + 1) (k + 1) * term A B Q (L + 1) (k + 1) =
        q125 Q n k * term A B Q L k +
          q125 Q n (k + 1) * (Q ^ (k + 1) * term A B Q (L + 1) (k + 1)) := by
    rw [q125, add_mul]
    congr 1
    · rw [q143]
    · ring
  have htail :
      (∑ k ∈ Finset.range (n + 2),
          q125 Q n k * (Q ^ k * term A B Q (L + 1) k)) =
        (∑ k ∈ Finset.range (n + 1),
          q125 Q n k * (Q ^ k * term A B Q (L + 1) k)) := by
    rw [Finset.sum_range_succ, q126 Q (Nat.lt_succ_self n),
      zero_mul, add_zero]
  have hshift := Finset.sum_range_succ' (fun k =>
    q125 Q n k * (Q ^ k * term A B Q (L + 1) k)) (n + 1)
  calc
    _ = (∑ k ∈ Finset.range (n + 1), q125 Q n k * term A B Q L k) +
          ∑ k ∈ Finset.range (n + 2), q125 Q n k * (Q ^ k * term A B Q (L + 1) k) := by
        rw [Finset.sum_range_succ', hshift]
        simp_rw [hsummand, Finset.sum_add_distrib]
        simp only [q125, one_mul, pow_zero]
        abel
    _ = _ := by
      rw [htail, mul_add, mul_one, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [← q144 A B Q hAB L k]
      ring

/-- The finite Jacobi identity with independently chosen lengths in the two factors. -/
theorem q146 (A B Q : R) (hAB : A * B = Q) (M L : ℕ) :
    q124 (-A) Q M * q124 (-B) Q L =
      ∑ k ∈ Finset.range (M + L + 1), q125 Q (M + L) k * term A B Q L k := by
  induction L with
  | zero =>
      rw [show q124 (-B) Q 0 = 1 by simp [q124], mul_one, q136]
      simp [term, mul_assoc]
  | succ L ih =>
      rw [qPoch_succ', ← mul_assoc, ih]
      simp only [Nat.add_succ, neg_mul, sub_neg_eq_add]
      exact (q145 A B Q hAB (M + L) L).symm

end OMA.A258328.FiniteQBinomial

end

section

namespace OMA.A258328.FiniteQBinomial

variable {R : Type*} [CommRing R]

/-- The two sides of the center are finite tails of the two one-sided series. -/
theorem q147 (A B Q : R) (N : ℕ) :
    (∑ k ∈ Finset.range (2 * N + 1), term A B Q N k) =
      1 + (∑ j ∈ Finset.range N, A ^ (j + 1) * Q ^ (j + 1).choose 2) +
        (∑ j ∈ Finset.range N, B ^ (j + 1) * Q ^ (j + 1).choose 2) := by
  have hpos :
      (∑ j ∈ Finset.range (N + 1), term A B Q N (N + j)) =
        1 + ∑ j ∈ Finset.range N, A ^ (j + 1) * Q ^ (j + 1).choose 2 := by
    rw [Finset.sum_range_succ']
    rw [show term A B Q N (N + 0) = 1 by simp [term], add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [term, show N ≤ N + (j + 1) by omega]
  have hneg :
      (∑ j ∈ Finset.range N, term A B Q N j) =
        ∑ j ∈ Finset.range N, B ^ (j + 1) * Q ^ (j + 1).choose 2 := by
    rw [← Finset.sum_range_reflect (term A B Q N) N]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hleft : ¬N ≤ N - 1 - j := by omega
    have hindex : N - (N - 1 - j) = j + 1 := by omega
    simp [term, hleft, hindex]
  rw [show 2 * N + 1 = N + (N + 1) by omega, Finset.sum_range_add, hpos, hneg]
  ac_rfl

open PowerSeries

theorem q148 (u v : R) (a b j : ℕ) :
    (C v * X ^ a) ^ j * (C u * X ^ b) ^ j.choose 2 =
      C (v ^ j * u ^ j.choose 2) * X ^ (a * j + b * j.choose 2) := by
  simp only [mul_pow, map_mul, map_pow, pow_add, pow_mul]
  ring

/-- The exact monomial at a centered index. -/
theorem q149 (u v w : R) (a b c N k : ℕ) :
    term (C v * X ^ a) (C w * X ^ c) (C u * X ^ b) N k =
      if N ≤ k then
        C (v ^ (k - N) * u ^ (k - N).choose 2) *
          X ^ (a * (k - N) + b * (k - N).choose 2)
      else
        C (w ^ (N - k) * u ^ (N - k).choose 2) *
          X ^ (c * (N - k) + b * (N - k).choose 2) := by
  simp only [term, q148]

end OMA.A258328.FiniteQBinomial

end

section

namespace OMA.A258328

open PowerSeries
open FiniteQBinomial
open scoped PowerSeries.WithPiTopology Topology

variable {R : Type*} [CommRing R]

theorem q150 (u v : R) (a b i : ℕ) {n : ℕ} (hcut : n ≤ a + b*i) :
    trunc n (1 - (C v * X ^ a) * (C u * X ^ b)^i) = trunc n (1 : R⟦X⟧) := by
  have hshape : (C v * X ^ a) * (C u * X ^ b)^i =
      C (v * u^i) * X^(a+b*i) := by
    rw [mul_pow, pow_add, pow_mul, map_mul, map_pow]
    exact mul_mul_mul_comm _ _ _ _
  rw [hshape]
  exact q88 hcut _

/-- Every coefficient below a+b*N is stable after N factors, for any coefficient ring. -/
theorem q151 (u v : R) (a b : ℕ) {n N K : ℕ}
    (hNK : N ≤ K) (hcut : n ≤ a + b*N) :
    trunc n (q124 (C v * X ^ a) (C u * X ^ b) K) =
      trunc n (q124 (C v * X ^ a) (C u * X ^ b) N) := by
  unfold q124
  apply q90 n (Finset.range_mono hNK)
  intro i _ hi
  have hNi : N ≤ i := by simpa only [Finset.mem_range, not_lt] using hi
  exact q150 u v a b i
    (hcut.trans (Nat.add_le_add_left (Nat.mul_le_mul_left b hNi) a))

theorem q152 (u v : R) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    [TopologicalSpace R] [T2Space R] (n : ℕ) :
    trunc n (∏' i : ℕ, (1 - (C v * X ^ a) * (C u * X ^ b)^i)) =
      trunc n (q124 (C v * X ^ a) (C u * X ^ b) n) := by
  unfold q124
  apply q94
  intro i
  apply q150
  have hi : i ≤ b*i := by simpa using Nat.mul_le_mul_right i hb
  omega

theorem q153 (u : R) {b : ℕ} (hb : 0 < b) (N : ℕ) :
    IsUnit (q124 (C u * X ^ b) (C u * X ^ b) N) := by
  have hc : constantCoeff (C u * X ^ b : R⟦X⟧) = 0 := by
    simp [zero_pow hb.ne']
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [q124, map_prod, hc]

/-- Inside the central range, multiplication by the common diagonal prefix cancels the Gaussian binomial
coefficient modulo X^t. -/
theorem q154 (u : R) {b t n k N : ℕ} (hb : 0 < b)
    (hkn : k ≤ n) (hNk : N ≤ k) (hNnk : N ≤ n-k) (ht : t ≤ b + b*N) :
    trunc t (q125 (C u * X ^ b) n k * q124 (C u * X ^ b) (C u * X ^ b) N) =
      trunc t (1 : R⟦X⟧) := by
  let Q : R⟦X⟧ := C u * X ^ b
  change trunc t (q125 Q n k * q124 Q Q N) = trunc t 1
  have hleft : trunc t (q124 Q Q k) = trunc t (q124 Q Q N) :=
    q151 u u b b hNk ht
  have hright : trunc t (q124 Q Q (n-k)) = trunc t (q124 Q Q N) :=
    q151 u u b b hNnk ht
  have hwhole : trunc t (q124 Q Q n) = trunc t (q124 Q Q N) :=
    q151 u u b b (hNk.trans hkn) ht
  apply q86 (q153 u hb N)
  calc
    trunc t (q125 Q n k * q124 Q Q N * q124 Q Q N) =
        trunc t (q125 Q n k * q124 Q Q k * q124 Q Q (n-k)) :=
      q85 (q85 rfl hleft.symm) hright.symm
    _ = trunc t (q124 Q Q n) := by rw [q141 Q n k hkn]
    _ = trunc t (1 * q124 Q Q N) := by simpa only [one_mul] using hwhole

end OMA.A258328

end

section

namespace OMA.A258328

open PowerSeries Filter
open scoped PowerSeries.WithPiTopology Topology

variable {R : Type*} [CommRing R]

theorem q155 {ι : Type*} (n : ℕ) (S : Finset ι) {f g : ι → R⟦X⟧}
    (h : ∀ i ∈ S, trunc n (f i) = trunc n (g i)) :
    trunc n (∑ i ∈ S, f i) = trunc n (∑ i ∈ S, g i) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl h

theorem trunc_monomial_pow_mul_of_le (u : R) {a k n : ℕ} (h : n ≤ a*k)
    (g : R⟦X⟧) : trunc n ((C u * X ^ a)^k * g) = 0 := by
  rw [mul_pow, ← pow_mul, mul_right_comm]
  exact q87 h _

section InfiniteSum

variable {f : ℕ → R⟦X⟧}

theorem q156 (hf : ∀ i, trunc (i+1) (f i) = 0)
    (k : ℕ) {s : Finset ℕ} (hs : Finset.range (k+1) ⊆ s) :
    coeff k (∑ i ∈ s, f i) = coeff k (∑ i ∈ Finset.range (k+1), f i) := by
  rw [map_sum, map_sum]
  symm
  apply Finset.sum_subset hs
  intro i _ hi
  have ht : k < i+1 := by
    simp only [Finset.mem_range, not_lt] at hi
    omega
  have he : trunc (i+1) (f i) = trunc (i+1) (0 : R⟦X⟧) := by
    simpa only [map_zero] using hf i
  simpa only [map_zero] using q83 he ht

variable [TopologicalSpace R]

theorem q157
    (hf : ∀ i, trunc (i+1) (f i) = 0) :
    HasSum f (mk fun k => coeff k (∑ i ∈ Finset.range (k+1), f i)) := by
  change Tendsto (fun s : Finset ℕ => ∑ i ∈ s, f i) atTop
    (𝓝 (mk fun k => coeff k (∑ i ∈ Finset.range (k+1), f i)))
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro k
  rw [coeff_mk]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (Finset.range (k+1))] with s hs
  exact (q156 hf k hs).symm

theorem q158 [T2Space R]
    (hf : ∀ i, trunc (i+1) (f i) = 0) (n : ℕ) :
    trunc n (∑' i, f i) = trunc n (∑ i ∈ Finset.range n, f i) := by
  apply q82
  intro k hk
  rw [(q157 hf).tsum_eq, coeff_mk]
  exact (q156 hf k (Finset.range_mono (by omega))).symm

end InfiniteSum

end OMA.A258328

end

section

namespace OMA.A258328

open PowerSeries FiniteQBinomial
open scoped PowerSeries.WithPiTopology

variable {R : Type*} [CommRing R]

theorem q159 (u v w : R) (a b c t : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hexp : a + c = b) (hcoef : v * w = u) :
    let Q : R⟦X⟧ := C u * X ^ b
    let A : R⟦X⟧ := C v * X ^ a
    let B : R⟦X⟧ := C w * X ^ c
    let N := 2 * t
    trunc t (q124 Q Q N * (q124 (-A) Q N * q124 (-B) Q N)) =
      trunc t (1 + (∑ j ∈ Finset.range N, A ^ (j + 1) * Q ^ (j + 1).choose 2) +
        (∑ j ∈ Finset.range N, B ^ (j + 1) * Q ^ (j + 1).choose 2)) := by
  intro Q A B N
  have hAB : A * B = Q := by
    dsimp only [A, B, Q]
    calc
      _ = (C v * C w) * (X ^ a * X ^ c) := by ac_rfl
      _ = _ := by rw [← map_mul, ← pow_add, hcoef, hexp]
  have ht : t ≤ b + b * t := by
    have h := Nat.mul_le_mul_right t hb
    omega
  have hP : trunc t (q124 Q Q N) = trunc t (q124 Q Q t) :=
    q151 u u b b (by dsimp [N]; omega) ht
  rw [q146 A B Q hAB N N, Finset.mul_sum, ← q147 A B Q N]
  simp only [two_mul]
  apply q155
  intro k hk
  have hkmax : k ≤ N + N := by simpa using Finset.mem_range.mp hk
  by_cases hmid : t ≤ k ∧ t ≤ N + N - k
  · have hprod : trunc t (q124 Q Q N * q125 Q (N + N) k) = trunc t 1 := by
      rw [mul_comm]
      exact (q85 rfl hP).trans
        (q154 u hb hkmax hmid.1 hmid.2 ht)
    rw [← mul_assoc]
    simpa only [one_mul] using q85 hprod
      (rfl : trunc t (term A B Q N k) = trunc t (term A B Q N k))
  · have hzero : trunc t (term A B Q N k) = 0 := by
      dsimp only [A, B, Q]
      rw [q149]
      by_cases hklo : k < t
      · rw [if_neg (by dsimp [N] at *; omega)]
        apply q87
        have h := Nat.mul_le_mul_right (N - k) hc
        dsimp [N] at *
        omega
      · have hkhi : N + N - k < t := lt_of_not_ge (fun h => hmid ⟨le_of_not_gt hklo, h⟩)
        rw [if_pos (by dsimp [N] at *; omega)]
        apply q87
        have h := Nat.mul_le_mul_right (k - N) ha
        dsimp [N] at *
        omega
    have hz : trunc t (term A B Q N k) = trunc t 0 := hzero.trans (map_zero _).symm
    rw [← mul_assoc]
    exact (q85 rfl hz).trans (by simpa using hz.symm)

section Infinite

variable [TopologicalSpace R] [T2Space R]

theorem q160 (u v : R) {a b m N : ℕ} (ha : 0 < a) (hmN : m < N) :
    coeff m (∑' j : ℕ, (C v * X ^ a) ^ (j + 1) * (C u * X ^ b) ^ (j + 1).choose 2) =
      coeff m (∑ j ∈ Finset.range N,
        (C v * X ^ a) ^ (j + 1) * (C u * X ^ b) ^ (j + 1).choose 2) := by
  apply q83 _ hmN
  apply q158
  intro j
  rw [q148]
  apply q87
  have h := Nat.mul_le_mul_right (j + 1) ha
  omega

/-- The Jacobi triple product with three separately grouped products and two positive-index tails. -/
theorem q161 (u v w : R) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hexp : a + c = b) (hcoef : v * w = u) :
    let Q : R⟦X⟧ := C u * X ^ b
    let A : R⟦X⟧ := C v * X ^ a
    let B : R⟦X⟧ := C w * X ^ c
    (∏' i : ℕ, (1 - Q * Q ^ i)) * ((∏' i : ℕ, (1 + A * Q ^ i)) *
      (∏' i : ℕ, (1 + B * Q ^ i))) =
      1 + (∑' j : ℕ, A ^ (j + 1) * Q ^ (j + 1).choose 2) +
        (∑' j : ℕ, B ^ (j + 1) * Q ^ (j + 1).choose 2) := by
  intro Q A B
  ext m
  let t := m + 1
  let N := 2 * t
  have hfinite (z : R) {e : ℕ} (he : 0 < e) :
      trunc t (∏' i : ℕ, (1 - (C z * X ^ e) * Q ^ i)) =
        trunc t (q124 (C z * X ^ e) Q N) := by
    apply (q152 u z he hb t).trans
    apply (q151 u z e b (by dsimp [N]; omega) ?_).symm
    have h := Nat.mul_le_mul_right t hb
    omega
  have ha' : (C (-v) * X ^ a : R⟦X⟧) = -A := by simp [A, neg_mul]
  have hc' : (C (-w) * X ^ c : R⟦X⟧) = -B := by simp [B, neg_mul]
  have hA := hfinite (-v) ha
  have hB := hfinite (-w) hc
  rw [ha'] at hA
  rw [hc'] at hB
  simp only [neg_mul, sub_neg_eq_add] at hA hB
  have hprod := q85 (hfinite u hb) (q85 hA hB)
  have heq := hprod.trans (q159 u v w a b c t ha hb hc hexp hcoef)
  rw [q83 heq (show m < t by simp [t])]
  simp only [map_add]
  rw [q160 u v ha (show m < N by dsimp [N, t]; omega),
    q160 u w hc (show m < N by dsimp [N, t]; omega)]

end Infinite

end OMA.A258328

end

section

namespace OMA.A258328

open PowerSeries
open scoped PowerSeries.WithPiTopology

theorem q162 (a b : ℕ) (u v : ℚ)
    (ha : 0 < a) (hab : a < b) (hv : v ≠ 0) :
    q1 a b u v = q121 a b u v := by
  have hb : 0 < b := by omega
  have hc : 0 < b - a := by omega
  have hexp : a + (b - a) = b := by omega
  have hcoef : v * (v⁻¹ * u) = u := by
    rw [← mul_assoc, mul_inv_cancel₀ hv, one_mul]
  have h := q161 u v (v⁻¹ * u) a b (b - a) ha hb hc hexp hcoef
  exact h.symm.trans (q71 a b hb u v)

end OMA.A258328

theorem OMA.solution : type_of% @OMA.S_oeis_a258328.main :=
  OMA.A258328.q123
    (OMA.A258328.q162 1 2 1 1 (by decide) (by decide) (by decide))
    (OMA.A258328.q162 3 6 1 1 (by decide) (by decide) (by decide))
    (OMA.A258328.q162 1 3 (-1) 1 (by decide) (by decide) (by decide))
    (OMA.A258328.q162 1 3 (-1) (-1) (by decide) (by decide) (by decide))
    (OMA.A258328.q162 5 12 1 (-1) (by decide) (by decide) (by decide))

end