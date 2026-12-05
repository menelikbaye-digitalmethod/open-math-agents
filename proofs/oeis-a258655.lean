import OMAStatements.S_oeis_a258655

/-!
# A258655: sign of square-indexed logarithmic-derivative coefficients

The proof uses Cooper and Hirschhorn, Rocky Mountain J. Math. 31 (2001),
131–139, DOI 10.1216/rmjm/1008959672, Theorem 1 and equations (7),(8).
The arithmetic sign deduction and assembly with the exact recurrence are proved below.

Foundational q-series proofs are adapted from
https://github.com/xiangyazi24/invitation-to-qseries-lean
commit e8c905a0f6b3e7ddcb32fefeea79f7bf51ef3b10:
Basic.lean; the finite algebraic sections of Chapter03.lean;
Pending/JTP_FormalPS_Pentagonal.lean (AP-product infrastructure);
Pending/Chapter10_HM.lean (bilateral theta series, Riemann addition,
and the formal Jacobi triple product);
Pending/Chapter15_FormalDeriv.lean and Pending/Chapter10_TenthOrder.lean
(formal Euler derivative and AP divisor sums).
Those portions are distributed under the Apache License, Version 2.0:
https://www.apache.org/licenses/LICENSE-2.0
Modifications include dependency extraction, pinned-Mathlib compatibility,
and specialization to the level-eight product identity. All proof terms are
checked here with the same three standard axioms as the target environment.
-/


-- Source section: ChanTheta
namespace LTSScratch.Chan
open scoped LaurentSeries
open Filter PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology
noncomputable section
/-! ## Exponent-level Laurent data -/

/- The Laurent-series coefficient field used for the Ch10 HM table. -/
set_option maxHeartbeats 2000000 in
abbrev QLaurent := LaurentSeries ℚ

/- Coefficient extraction for the Ch10 Laurent-series layer. -/
set_option maxHeartbeats 2000000 in
def lcoeff (s : QLaurent) (e : ℤ) : ℚ :=
  s.coeff e

/- The Laurent monomial `Q^e`. -/
set_option maxHeartbeats 2000000 in
def Qpow (e : ℤ) : QLaurent :=
  HahnSeries.single e (1 : ℚ)

set_option maxHeartbeats 2000000 in
@[simp] theorem coeff_Qpow (e k : ℤ) :
    lcoeff (Qpow e) k = if k = e then 1 else 0 := by
  simp [lcoeff, Qpow, HahnSeries.coeff_single]

set_option maxHeartbeats 2000000 in
@[simp] theorem Qpow_zero : Qpow 0 = (1 : QLaurent) := by
  rfl

set_option maxHeartbeats 2000000 in
@[simp] theorem Qpow_mul (a b : ℤ) :
    Qpow a * Qpow b = Qpow (a + b) := by
  simp [Qpow]

set_option maxHeartbeats 2000000 in
@[simp] theorem lcoeff_Qpow_mul (c e : ℤ) (s : QLaurent) :
    lcoeff (Qpow c * s) e = lcoeff s (e - c) := by
  simp [lcoeff, Qpow, HahnSeries.coeff_single_mul]

/- The sign `(-1)^n`, with integer exponent interpreted by parity. -/
set_option maxHeartbeats 2000000 in
def negOnePowIntQ (n : ℤ) : ℚ :=
  (-1 : ℚ) ^ n.natAbs

set_option maxHeartbeats 2000000 in
theorem negOnePowIntQ_eq_negOnePow (n : ℤ) :
    negOnePowIntQ n = ((n.negOnePow : ℤ) : ℚ) := by
  unfold negOnePowIntQ
  rw [← zpow_natCast]
  rw [← Int.cast_negOnePow ℚ (n.natAbs : ℤ)]
  rw [show (n.natAbs : ℤ) = |n| by exact Int.natCast_natAbs n]
  rw [Int.negOnePow_abs]

set_option maxHeartbeats 2000000 in
theorem negOnePowIntQ_neg (n : ℤ) :
    negOnePowIntQ (-n) = negOnePowIntQ n := by
  rw [negOnePowIntQ_eq_negOnePow, negOnePowIntQ_eq_negOnePow]
  rw [Int.negOnePow_neg]

set_option maxHeartbeats 2000000 in
theorem negOnePowIntQ_add (m n : ℤ) :
    negOnePowIntQ (m + n) = negOnePowIntQ m * negOnePowIntQ n := by
  rw [negOnePowIntQ_eq_negOnePow, negOnePowIntQ_eq_negOnePow,
    negOnePowIntQ_eq_negOnePow]
  rw [Int.negOnePow_add]
  norm_num

set_option maxHeartbeats 2000000 in
theorem negOnePowIntQ_sub (m n : ℤ) :
    negOnePowIntQ (m - n) = negOnePowIntQ m * negOnePowIntQ n := by
  rw [negOnePowIntQ_eq_negOnePow, negOnePowIntQ_eq_negOnePow,
    negOnePowIntQ_eq_negOnePow]
  rw [Int.negOnePow_sub]
  norm_num

/- A large finite window used for coefficient extraction from bilateral theta
series.  The window is deliberately oversized; it gives a concrete finite
coefficient extractor while the support guard below makes the result a genuine
Laurent series. -/
set_option maxHeartbeats 2000000 in
def jCoeffWindow (a b e : ℤ) : ℤ :=
  4 * (Int.natAbs a + Int.natAbs b + Int.natAbs e + 2 : ℤ)

/- A coarse lower support guard for `j(Q^a;Q^b)`.  In this pending file this
guard is part of the coefficient-level semantic object; later work can replace
the finite extractor by a `HahnSeries.SummableFamily` bilateral sum without
changing the public `jLaurent` interface. -/
set_option maxHeartbeats 2000000 in
def jCoeffLower (a b : ℤ) : ℤ :=
  -((Int.natAbs a + Int.natAbs b + 2 : ℤ) ^ 2)

/- Exponent of the `n`-th term in `j(Q^a; Q^b)`. -/
set_option maxHeartbeats 2000000 in
def jExp (a b n : ℤ) : ℤ :=
  b * n * (n - 1) / 2 + a * n

/- Twice the exponent of the `n`-th term in `j(Q^a; Q^b)`.  This avoids
integer-division bookkeeping in the elementary algebra lemmas. -/
set_option maxHeartbeats 2000000 in
def jExpTwice (a b n : ℤ) : ℤ :=
  b * n * (n - 1) + 2 * a * n

set_option maxHeartbeats 2000000 in
theorem jExp_eq_jExpTwice_div_two (a b n : ℤ) :
    jExp a b n = jExpTwice a b n / 2 := by
  unfold jExp jExpTwice
  rw [show b * n * (n - 1) + 2 * a * n =
      b * n * (n - 1) + (a * n) * 2 by ring]
  rw [Int.add_mul_ediv_right _ _ (by norm_num : (2 : ℤ) ≠ 0)]

/- Exponent of the numerator in
`m(Q^a, Q^90, Q^z) = j(Q^z;Q^90)^{-1} * sum_r ...`. -/
set_option maxHeartbeats 2000000 in
def appellNumeratorExp (z r : ℤ) : ℤ :=
  90 * r * (r - 1) / 2 + z * r

/- Exponent `d` in the Appell-Lerch denominator `1 - Q^d`. -/
set_option maxHeartbeats 2000000 in
def appellDenomExp (a z r : ℤ) : ℤ :=
  90 * (r - 1) + a + z

/- Coefficient extractor for `j(Q^a;Q^b)`, written as a finite search over
the possible bilateral exponents. -/
set_option maxHeartbeats 2000000 in
def jCoeff (a b e : ℤ) : ℚ :=
  if e < jCoeffLower a b then 0
  else
    ∑ n ∈ Finset.Icc (-(jCoeffWindow a b e)) (jCoeffWindow a b e),
      if jExp a b n = e then negOnePowIntQ n else 0

/- Laurent-series semantics for `j(Q^a;Q^b)`, with concrete coefficient
extraction. -/
set_option maxHeartbeats 2000000 in
def jLaurent (a b : ℤ) : QLaurent :=
  HahnSeries.ofSuppBddBelow (fun e : ℤ => jCoeff a b e) <| by
    refine ⟨jCoeffLower a b, ?_⟩
    intro e he
    by_contra hle
    have hlt : e < jCoeffLower a b := by omega
    have hz : jCoeff a b e = 0 := by
      simp [jCoeff, hlt]
    exact he hz

set_option maxHeartbeats 2000000 in
@[simp] theorem coeff_jLaurent (a b e : ℤ) :
    lcoeff (jLaurent a b) e = jCoeff a b e := by
  rfl

/- Base values for the Laurent-valued Appell-Lerch normal form on
`0 ≤ a < 90`.  The values are chosen to satisfy the inversion symmetry
`M(a)+M(90-a)=1` on the fundamental interval. -/
set_option maxHeartbeats 2000000 in
def appellMFEBase (n : ℕ) : QLaurent :=
  if n = 0 then 0
  else if 2 * n < 90 then 0
  else if 2 * n = 90 then ((1 / 2 : ℚ) : QLaurent)
  else 1

set_option maxHeartbeats 2000000 in
theorem half_Q_eq_one_sub_half_Q :
    ((1 / 2 : ℚ) : QLaurent) = 1 - ((1 / 2 : ℚ) : QLaurent) := by
  ext k
  by_cases hk : k = 0
  · subst k
    change (HahnSeries.single (0 : ℤ) (1 / 2 : ℚ)).coeff 0 =
      (1 - HahnSeries.single (0 : ℤ) (1 / 2 : ℚ)).coeff 0
    simp [HahnSeries.coeff_sub]
    norm_num
  · change (HahnSeries.single (0 : ℤ) (1 / 2 : ℚ)).coeff k =
      (1 - HahnSeries.single (0 : ℤ) (1 / 2 : ℚ)).coeff k
    simp [HahnSeries.coeff_sub, hk]

/- Nonnegative branch for the Appell-Lerch functional-equation normal form. -/
set_option maxHeartbeats 2000000 in
def appellMFENonneg : ℕ → QLaurent
  | n =>
      if h : n < 90 then appellMFEBase n
      else 1 - Qpow ((n : ℤ) - 90) * appellMFENonneg (n - 90)
termination_by n => n
decreasing_by omega

/- Laurent-series normal form for `m(Q^a,Q^90,Q^z)`.

This is the old functional-equation model used by the initial pending HM
scaffold.  It is kept under a separate name because the genuine
Hickerson-Mortenson quotient depends on `z`; see `appellM` below. -/
set_option maxHeartbeats 2000000 in
def appellMFE (a _z : ℤ) : QLaurent :=
  if _h : 0 ≤ a then appellMFENonneg a.toNat
  else Qpow (-a) * appellMFENonneg (-a).toNat

set_option maxHeartbeats 2000000 in
def appellMFECoeff (a z e : ℤ) : ℚ :=
  lcoeff (appellMFE a z) e

set_option maxHeartbeats 2000000 in
theorem jExpTwice_symm (a b n : ℤ) :
    jExpTwice (b - a) b (-n) = jExpTwice a b n := by
  unfold jExpTwice
  ring

set_option maxHeartbeats 2000000 in
theorem jExp_symm (a b n : ℤ) :
    jExp (b - a) b (-n) = jExp a b n := by
  rw [jExp_eq_jExpTwice_div_two, jExp_eq_jExpTwice_div_two, jExpTwice_symm]

set_option maxHeartbeats 2000000 in
theorem jExpTwice_shift (a b k n : ℤ) :
    jExpTwice (a + b * k) b (n - k) =
      jExpTwice a b n - 2 * a * k - b * k * (k - 1) := by
  unfold jExpTwice
  ring

set_option maxHeartbeats 2000000 in
theorem two_mul_jExp (a b n : ℤ) :
    2 * jExp a b n = jExpTwice a b n := by
  unfold jExp jExpTwice
  have hdiv : (2 : ℤ) ∣ b * n * (n - 1) := by
    have h : (2 : ℤ) ∣ (n - 1) * ((n - 1) + 1) :=
      Int.two_dvd_mul_add_one (n - 1)
    have h' : (2 : ℤ) ∣ n * (n - 1) := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_comm,
        mul_left_comm, mul_assoc] using h
    simpa [mul_assoc] using dvd_mul_of_dvd_right h' b
  rw [mul_add]
  rw [Int.mul_ediv_cancel' hdiv]
  ring

set_option maxHeartbeats 2000000 in
theorem jExpTwice_lower_bound (a b n : ℤ) (hb : 0 < b) :
    -2 * ((Int.natAbs a + Int.natAbs b + 2 : ℤ) ^ 2) ≤ jExpTwice a b n := by
  unfold jExpTwice
  let A : ℤ := |a|
  let B : ℤ := |b|
  let M : ℤ := A + B + 2
  have hA_nonneg : 0 ≤ A := by exact abs_nonneg a
  have hB_nonneg : 0 ≤ B := by exact abs_nonneg b
  have hb_ge1 : 1 ≤ b := by omega
  have hb_nonneg : 0 ≤ b := by omega
  have ha_le : a ≤ A := by exact le_abs_self a
  have hneg_le_a : -A ≤ a := by exact neg_abs_le a
  have hM_sq_ge : (A + 1) ^ 2 ≤ M ^ 2 := by
    dsimp [M]
    nlinarith [sq_nonneg (B + 1)]
  have hrewrite : ((Int.natAbs a + Int.natAbs b + 2 : ℤ) ^ 2) = M ^ 2 := by
    dsimp [M, A, B]
    rw [Int.natCast_natAbs, Int.natCast_natAbs]
  rw [hrewrite]
  by_cases hn0 : n = 0
  · subst n
    simp
    nlinarith [sq_nonneg M]
  · by_cases hn : 0 < n
    · have hn_nonneg : 0 ≤ n := by omega
      have hn1_nonneg : 0 ≤ n - 1 := by omega
      have hnprod : 0 ≤ n * (n - 1) := mul_nonneg hn_nonneg hn1_nonneg
      have hbterm : n * (n - 1) ≤ b * (n * (n - 1)) := by nlinarith
      have haterm : -A * n ≤ a * n := by nlinarith
      have hsq : 0 ≤ (n - (A + 1)) ^ 2 := sq_nonneg _
      nlinarith [hbterm, haterm, hsq, hM_sq_ge]
    · have hn_nonpos : n ≤ 0 := by omega
      have hn1_nonpos : n - 1 ≤ 0 := by omega
      have hnprod : 0 ≤ n * (n - 1) :=
        mul_nonneg_of_nonpos_of_nonpos hn_nonpos hn1_nonpos
      have hbterm : n * (n - 1) ≤ b * (n * (n - 1)) := by nlinarith
      have haterm : A * n ≤ a * n := by nlinarith
      have hsq : 0 ≤ (n + A) ^ 2 := sq_nonneg _
      nlinarith [hbterm, haterm, hsq, hM_sq_ge]

set_option maxHeartbeats 2000000 in
theorem jExp_lower_bound (a b n : ℤ) (hb : 0 < b) :
    jCoeffLower a b ≤ jExp a b n := by
  have htw := two_mul_jExp a b n
  have hlower := jExpTwice_lower_bound a b n hb
  unfold jCoeffLower
  nlinarith

set_option maxHeartbeats 2000000 in
theorem jExp_root_le_window_right (a b e n : ℤ) (hb : 0 < b)
    (h : jExp a b n = e) :
    n ≤ jCoeffWindow a b e := by
  have htw : jExpTwice a b n = 2 * e := by
    have := two_mul_jExp a b n
    nlinarith
  unfold jExpTwice at htw
  unfold jCoeffWindow
  let A : ℤ := |a|
  let B : ℤ := |b|
  let E : ℤ := |e|
  let M : ℤ := A + B + E + 2
  have hA_nonneg : 0 ≤ A := by exact abs_nonneg a
  have hB_nonneg : 0 ≤ B := by exact abs_nonneg b
  have hE_nonneg : 0 ≤ E := by exact abs_nonneg e
  have hb_ge1 : 1 ≤ b := by omega
  have ha_lower : -A ≤ a := by exact neg_abs_le a
  have he_le : e ≤ E := by exact le_abs_self e
  have hrewrite : 4 * (↑a.natAbs + ↑b.natAbs + ↑e.natAbs + 2) = 4 * M := by
    dsimp [M, A, B, E]
    rw [Int.natCast_natAbs, Int.natCast_natAbs, Int.natCast_natAbs]
  rw [hrewrite]
  by_contra hle
  have hn_gt : 4 * M < n := by omega
  have hM_nonneg : 0 ≤ M := by dsimp [M]; nlinarith
  have hn_pos : 0 < n := by nlinarith
  have hn_nonneg : 0 ≤ n := by omega
  have hn1_nonneg : 0 ≤ n - 1 := by omega
  have hnprod : 0 ≤ n * (n - 1) := mul_nonneg hn_nonneg hn1_nonneg
  have hbterm : n * (n - 1) ≤ b * (n * (n - 1)) := by nlinarith
  have haterm : -A * n ≤ a * n := by nlinarith
  have hbig : 2 * E < n * (n - 1) - 2 * A * n := by
    nlinarith [sq_nonneg (n - (2 * A + 2)), hA_nonneg, hB_nonneg, hE_nonneg, hn_gt]
  have hgt : 2 * E < b * (n * (n - 1)) + 2 * a * n := by nlinarith
  nlinarith

set_option maxHeartbeats 2000000 in
theorem jExp_root_le_window_left (a b e n : ℤ) (hb : 0 < b)
    (h : jExp a b n = e) :
    -jCoeffWindow a b e ≤ n := by
  have htw : jExpTwice a b n = 2 * e := by
    have := two_mul_jExp a b n
    nlinarith
  unfold jExpTwice at htw
  have htw' : b * (n * (n - 1)) + 2 * a * n = 2 * e := by
    nlinarith [htw]
  unfold jCoeffWindow
  let A : ℤ := |a|
  let B : ℤ := |b|
  let E : ℤ := |e|
  let M : ℤ := A + B + E + 2
  have hA_nonneg : 0 ≤ A := by exact abs_nonneg a
  have hB_nonneg : 0 ≤ B := by exact abs_nonneg b
  have hE_nonneg : 0 ≤ E := by exact abs_nonneg e
  have hb_ge1 : 1 ≤ b := by omega
  have ha_upper : a ≤ A := by exact le_abs_self a
  have he_le : e ≤ E := by exact le_abs_self e
  have hrewrite : 4 * (↑a.natAbs + ↑b.natAbs + ↑e.natAbs + 2) = 4 * M := by
    dsimp [M, A, B, E]
    rw [Int.natCast_natAbs, Int.natCast_natAbs, Int.natCast_natAbs]
  rw [hrewrite]
  by_contra hle
  have hn_lt : n < -4 * M := by omega
  have hM_nonneg : 0 ≤ M := by dsimp [M]; nlinarith
  have hn_nonpos : n ≤ 0 := by omega
  have hn1_nonpos : n - 1 ≤ 0 := by omega
  have hnprod : 0 ≤ n * (n - 1) :=
    mul_nonneg_of_nonpos_of_nonpos hn_nonpos hn1_nonpos
  have hbterm : n * (n - 1) ≤ b * (n * (n - 1)) := by nlinarith
  have haterm : A * n ≤ a * n := by nlinarith
  have hbig : 2 * E < n * (n - 1) + 2 * A * n := by
    nlinarith [sq_nonneg (n + (2 * A + 2)), hA_nonneg, hB_nonneg, hE_nonneg, hn_lt]
  have hgt : 2 * E < b * (n * (n - 1)) + 2 * a * n := by nlinarith
  nlinarith [htw', hgt, he_le]

set_option maxHeartbeats 2000000 in
theorem jCoeff_eq_window_sum (a b e : ℤ) (hb : 0 < b) :
    jCoeff a b e =
      ∑ n ∈ Finset.Icc (-(jCoeffWindow a b e)) (jCoeffWindow a b e),
        if jExp a b n = e then negOnePowIntQ n else 0 := by
  unfold jCoeff
  by_cases hlt : e < jCoeffLower a b
  · rw [if_pos hlt]
    symm
    refine Finset.sum_eq_zero ?_
    intro n hn
    by_cases hroot : jExp a b n = e
    · have hlower := jExp_lower_bound a b n hb
      omega
    · simp [hroot]
  · rw [if_neg hlt]

set_option maxHeartbeats 2000000 in
theorem jCoeff_eq_sum_Icc_of_window_le (a b e W : ℤ) (hb : 0 < b)
    (hW : jCoeffWindow a b e ≤ W) :
    jCoeff a b e =
      ∑ n ∈ Finset.Icc (-W) W, if jExp a b n = e then negOnePowIntQ n else 0 := by
  rw [jCoeff_eq_window_sum a b e hb]
  refine Finset.sum_subset ?subset ?zero
  · intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    constructor <;> omega
  · intro n hn hnot
    rw [Finset.mem_Icc] at hn
    by_cases hroot : jExp a b n = e
    · have hleft := jExp_root_le_window_left a b e n hb hroot
      have hright := jExp_root_le_window_right a b e n hb hroot
      exfalso
      apply hnot
      rw [Finset.mem_Icc]
      exact ⟨hleft, hright⟩
    · simp [hroot]

set_option maxHeartbeats 2000000 in
theorem jCoeff_eq_sum_Icc_of_window_subset (a b e L U : ℤ) (hb : 0 < b)
    (hL : L ≤ -jCoeffWindow a b e) (hU : jCoeffWindow a b e ≤ U) :
    jCoeff a b e =
      ∑ n ∈ Finset.Icc L U, if jExp a b n = e then negOnePowIntQ n else 0 := by
  rw [jCoeff_eq_window_sum a b e hb]
  refine Finset.sum_subset ?subset ?zero
  · intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    constructor <;> omega
  · intro n hn hnot
    rw [Finset.mem_Icc] at hn
    by_cases hroot : jExp a b n = e
    · have hleft := jExp_root_le_window_left a b e n hb hroot
      have hright := jExp_root_le_window_right a b e n hb hroot
      exfalso
      apply hnot
      rw [Finset.mem_Icc]
      exact ⟨hleft, hright⟩
    · simp [hroot]

/- Target-window root bound: any theta root `n` of `j(Q^a;Q^b)` whose exponent
`jExp a b n` is at most a target degree `y` has `|n| ≤ jCoeffWindow a b y`.  (The
window constant `4(|a|+|b|+|y|+2)` dominates the quadratic root growth, so a
fixed window for `y` captures every root contributing at or below `y`.) -/
set_option maxHeartbeats 2000000 in
theorem jExp_root_le_target_window_right (a b y n : ℤ) (hb : 0 < b)
    (hle : jExp a b n ≤ y) :
    n ≤ jCoeffWindow a b y := by
  have htw : jExpTwice a b n ≤ 2 * y := by
    have := two_mul_jExp a b n; omega
  unfold jExpTwice at htw
  unfold jCoeffWindow
  have hrw : 4 * ((a.natAbs : ℤ) + (b.natAbs : ℤ) + (y.natAbs : ℤ) + 2) =
      4 * (|a| + |b| + |y| + 2) := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs, Int.natCast_natAbs]
  rw [hrw]
  by_contra hlt
  have hn_gt : 4 * (|a| + |b| + |y| + 2) < n := by omega
  have hb1 : 1 ≤ b := by omega
  have hA : -|a| ≤ a := neg_abs_le a
  have hy : y ≤ |y| := le_abs_self y
  have hAn : 0 ≤ |a| := abs_nonneg a
  have hBn : 0 ≤ |b| := abs_nonneg b
  have hYn : 0 ≤ |y| := abs_nonneg y
  have hn_pos : 0 < n := by nlinarith
  have hbterm : n * (n - 1) ≤ b * (n * (n - 1)) := by nlinarith [mul_nonneg hn_pos.le (by omega : (0:ℤ) ≤ n - 1)]
  nlinarith [sq_nonneg (n - (2 * |a| + 2)), hn_gt, mul_nonneg hAn hn_pos.le]

set_option maxHeartbeats 2000000 in
theorem jExp_root_le_target_window_left (a b y n : ℤ) (hb : 0 < b)
    (hle : jExp a b n ≤ y) :
    -jCoeffWindow a b y ≤ n := by
  have htw : jExpTwice a b n ≤ 2 * y := by
    have := two_mul_jExp a b n; omega
  unfold jExpTwice at htw
  unfold jCoeffWindow
  have hrw : 4 * ((a.natAbs : ℤ) + (b.natAbs : ℤ) + (y.natAbs : ℤ) + 2) =
      4 * (|a| + |b| + |y| + 2) := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs, Int.natCast_natAbs]
  rw [hrw]
  by_contra hlt
  have hn_lt : n < -(4 * (|a| + |b| + |y| + 2)) := by omega
  have hb1 : 1 ≤ b := by omega
  have hA : a ≤ |a| := le_abs_self a
  have hy : y ≤ |y| := le_abs_self y
  have hAn : 0 ≤ |a| := abs_nonneg a
  have hBn : 0 ≤ |b| := abs_nonneg b
  have hYn : 0 ≤ |y| := abs_nonneg y
  have hn_neg : n < 0 := by nlinarith
  have hbterm : n * (n - 1) ≤ b * (n * (n - 1)) := by
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hn_neg.le (by omega : n - 1 ≤ 0)]
  nlinarith [sq_nonneg (n + (2 * |a| + 2)), hn_lt, mul_nonneg hAn (by omega : (0:ℤ) ≤ -n)]

/- Expand `jCoeff` on a fixed symmetric window that captures every root whose
exponent is at most `y`: valid whenever `e ≤ y` and `jCoeffWindow a b y ≤ W`.
Both the canonical `e`-window sum and the fixed `[-W,W]` sum equal the sum over
roots, which lie in `[-W,W]` by the target-window root bound. -/
set_option maxHeartbeats 2000000 in
theorem jCoeff_eq_sum_Icc_of_roots_le (a b e y W : ℤ) (hb : 0 < b)
    (hey : e ≤ y) (hW : jCoeffWindow a b y ≤ W) :
    jCoeff a b e =
      ∑ n ∈ Finset.Icc (-W) W, if jExp a b n = e then negOnePowIntQ n else 0 := by
  -- both sides reduce, over the union window, to the same root sum
  set U : Finset ℤ :=
    Finset.Icc (-(jCoeffWindow a b e)) (jCoeffWindow a b e) ∪ Finset.Icc (-W) W
    with hU
  have hroot_mem : ∀ n : ℤ, jExp a b n = e →
      n ∈ Finset.Icc (-(jCoeffWindow a b e)) (jCoeffWindow a b e) ∧
      n ∈ Finset.Icc (-W) W := by
    intro n hroot
    have hle : jExp a b n ≤ y := by rw [hroot]; exact hey
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_Icc]
      exact ⟨jExp_root_le_window_left a b e n hb hroot,
        jExp_root_le_window_right a b e n hb hroot⟩
    · rw [Finset.mem_Icc]
      have hl := jExp_root_le_target_window_left a b y n hb hle
      have hr := jExp_root_le_target_window_right a b y n hb hle
      omega
  have hleft : jCoeff a b e =
      ∑ n ∈ U, if jExp a b n = e then negOnePowIntQ n else 0 := by
    rw [jCoeff_eq_window_sum a b e hb]
    refine Finset.sum_subset (Finset.subset_union_left) ?_
    intro n _hn hnot
    by_cases hroot : jExp a b n = e
    · exact absurd (hroot_mem n hroot).1 hnot
    · simp [hroot]
  have hright : (∑ n ∈ Finset.Icc (-W) W,
        if jExp a b n = e then negOnePowIntQ n else 0) =
      ∑ n ∈ U, if jExp a b n = e then negOnePowIntQ n else 0 := by
    refine Finset.sum_subset (Finset.subset_union_right) ?_
    intro n _hn hnot
    by_cases hroot : jExp a b n = e
    · exact absurd (hroot_mem n hroot).2 hnot
    · simp [hroot]
  rw [hleft, hright]

set_option maxHeartbeats 2000000 in
theorem jCoeff_symm (a b e : ℤ) (hb : 0 < b) :
    jCoeff a b e = jCoeff (b - a) b e := by
  let W : ℤ := max (jCoeffWindow a b e) (jCoeffWindow (b - a) b e)
  have hWa : jCoeffWindow a b e ≤ W := by
    dsimp [W]
    exact le_max_left _ _
  have hWb : jCoeffWindow (b - a) b e ≤ W := by
    dsimp [W]
    exact le_max_right _ _
  rw [jCoeff_eq_sum_Icc_of_window_le a b e W hb hWa,
    jCoeff_eq_sum_Icc_of_window_le (b - a) b e W hb hWb]
  refine Finset.sum_bij' (fun n _ => -n) (fun n _ => -n) ?to_mem ?from_mem ?left_inv
    ?right_inv ?terms
  · intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    change -W ≤ -n ∧ -n ≤ W
    constructor <;> omega
  · intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    change -W ≤ -n ∧ -n ≤ W
    constructor <;> omega
  · intro n hn
    simp
  · intro n hn
    simp
  · intro n hn
    simp [jExp_symm, negOnePowIntQ_neg]

set_option maxHeartbeats 2000000 in
theorem jLaurent_symm (a b : ℤ) (hb : 0 < b) :
    jLaurent a b = jLaurent (b - a) b := by
  ext e
  change lcoeff (jLaurent a b) e = lcoeff (jLaurent (b - a) b) e
  rw [coeff_jLaurent, coeff_jLaurent, jCoeff_symm a b e hb]

set_option maxHeartbeats 2000000 in
def jShiftExp (a b k : ℤ) : ℤ :=
  -(b * k * (k - 1) / 2) - a * k

set_option maxHeartbeats 2000000 in
theorem two_mul_jShiftExp (a b k : ℤ) :
    2 * jShiftExp a b k = -b * k * (k - 1) - 2 * a * k := by
  unfold jShiftExp
  have hdiv : (2 : ℤ) ∣ b * k * (k - 1) := by
    have h : (2 : ℤ) ∣ (k - 1) * ((k - 1) + 1) :=
      Int.two_dvd_mul_add_one (k - 1)
    have h' : (2 : ℤ) ∣ k * (k - 1) := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_comm,
        mul_left_comm, mul_assoc] using h
    simpa [mul_assoc] using dvd_mul_of_dvd_right h' b
  have hcancel : 2 * (b * k * (k - 1) / 2) = b * k * (k - 1) :=
    Int.mul_ediv_cancel' hdiv
  nlinarith

set_option maxHeartbeats 2000000 in
theorem jExp_shift (a b k n : ℤ) :
    jExp (a + b * k) b (n - k) = jExp a b n + jShiftExp a b k := by
  have hleft := two_mul_jExp (a + b * k) b (n - k)
  have hright := two_mul_jExp a b n
  have hshift := jExpTwice_shift a b k n
  have hcoeff := two_mul_jShiftExp a b k
  nlinarith

set_option maxHeartbeats 2000000 in
theorem jCoeff_shift (a b k e : ℤ) (hb : 0 < b) :
    jCoeff (a + b * k) b e =
      negOnePowIntQ k * jCoeff a b (e - jShiftExp a b k) := by
  let c : ℤ := jShiftExp a b k
  let wl : ℤ := jCoeffWindow (a + b * k) b e
  let wr : ℤ := jCoeffWindow a b (e - c)
  let L : ℤ := min (-wr) (-wl + k)
  let U : ℤ := max wr (wl + k)
  have hrightL : L ≤ -wr := by
    dsimp [L]
    exact min_le_left _ _
  have hrightU : wr ≤ U := by
    dsimp [U]
    exact le_max_left _ _
  have hleftL : L - k ≤ -wl := by
    have h : L ≤ -wl + k := by
      dsimp [L]
      exact min_le_right _ _
    omega
  have hleftU : wl ≤ U - k := by
    have h : wl + k ≤ U := by
      dsimp [U]
      exact le_max_right _ _
    omega
  rw [jCoeff_eq_sum_Icc_of_window_subset (a + b * k) b e (L - k) (U - k) hb
      hleftL hleftU,
    jCoeff_eq_sum_Icc_of_window_subset a b (e - c) L U hb hrightL hrightU]
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun m _ => m + k) (fun n _ => n - k) ?to_mem ?from_mem
    ?left_inv ?right_inv ?terms
  · intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    change L ≤ m + k ∧ m + k ≤ U
    constructor <;> omega
  · intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    change L - k ≤ n - k ∧ n - k ≤ U - k
    constructor <;> omega
  · intro m hm
    omega
  · intro n hn
    omega
  · intro m hm
    have hshift_m : jExp (a + b * k) b m = jExp a b (m + k) + c := by
      have h := jExp_shift a b k (m + k)
      dsimp [c]
      convert h using 1
      ring_nf
    by_cases hleft : jExp (a + b * k) b m = e
    · have hright : jExp a b (m + k) = e - c := by omega
      have hsign : negOnePowIntQ m = negOnePowIntQ k * negOnePowIntQ (m + k) := by
        have hsub := negOnePowIntQ_sub (m + k) k
        have hm : m + k - k = m := by ring
        rw [hm] at hsub
        rw [hsub]
        ring
      simp [hleft, hright, hsign]
    · have hright : ¬ jExp a b (m + k) = e - c := by
        intro hr
        apply hleft
        omega
      simp [hleft, hright]

set_option maxHeartbeats 2000000 in
theorem jLaurent_shift (a b k : ℤ) (hb : 0 < b) :
    jLaurent (a + b * k) b =
      negOnePowIntQ k • (Qpow (jShiftExp a b k) * jLaurent a b) := by
  ext e
  change lcoeff (jLaurent (a + b * k) b) e =
    lcoeff (negOnePowIntQ k • (Qpow (jShiftExp a b k) * jLaurent a b)) e
  rw [coeff_jLaurent, jCoeff_shift a b k e hb]
  change negOnePowIntQ k * jCoeff a b (e - jShiftExp a b k) =
    (negOnePowIntQ k • (Qpow (jShiftExp a b k) * jLaurent a b)).coeff e
  rw [HahnSeries.coeff_smul]
  change negOnePowIntQ k * jCoeff a b (e - jShiftExp a b k) =
    negOnePowIntQ k * lcoeff (Qpow (jShiftExp a b k) * jLaurent a b) e
  rw [lcoeff_Qpow_mul, coeff_jLaurent]

set_option maxHeartbeats 2000000 in
theorem jLaurent_shift_one (a b : ℤ) (hb : 0 < b) :
    jLaurent (a + b) b = -Qpow (-a) * jLaurent a b := by
  simpa [jShiftExp, negOnePowIntQ] using jLaurent_shift a b 1 hb

set_option maxHeartbeats 2000000 in
theorem jLaurent_zero (b : ℤ) (hb : 0 < b) :
    jLaurent 0 b = 0 := by
  have hsym : jLaurent 0 b = jLaurent b b := by
    simpa using jLaurent_symm 0 b hb
  have hshift : jLaurent b b = -jLaurent 0 b := by
    simpa using jLaurent_shift_one 0 b hb
  have hself : jLaurent 0 b = -jLaurent 0 b := by
    calc
      jLaurent 0 b = jLaurent b b := hsym
      _ = -jLaurent 0 b := hshift
  ext e
  simp only [HahnSeries.coeff_zero]
  have hc := congrArg (fun s : QLaurent => s.coeff e) hself
  simp only [HahnSeries.coeff_neg] at hc
  linarith

set_option maxHeartbeats 2000000 in
theorem jLaurent_period_zero (b k : ℤ) (hb : 0 < b) :
    jLaurent (b * k) b = 0 := by
  have hshift := jLaurent_shift 0 b k hb
  simpa [jLaurent_zero b hb] using hshift

set_option maxHeartbeats 2000000 in
theorem jLaurent_self_zero (b : ℤ) (hb : 0 < b) :
    jLaurent b b = 0 := by
  simpa using jLaurent_period_zero b 1 hb

set_option maxHeartbeats 2000000 in
theorem jLaurent_neg (b : ℤ) (hb : 0 < b) :
    jLaurent (-b) b = 0 := by
  simpa using jLaurent_period_zero b (-1) hb

/-! ## JTP product bridge for `jLaurent` -/

set_option maxHeartbeats 2000000 in
theorem Qpow_ne_zero (e : ℤ) : Qpow e ≠ 0 := by
  intro h
  have hc := congrArg (fun s : QLaurent => lcoeff s e) h
  simp [lcoeff, Qpow] at hc

set_option maxHeartbeats 2000000 in
theorem Qpow_ne_one_of_pos {e : ℤ} (he : 0 < e) :
    Qpow e ≠ (1 : QLaurent) := by
  intro h
  have hc := congrArg (fun s : QLaurent => lcoeff s e) h
  simp [lcoeff, Qpow, he.ne'] at hc

set_option maxHeartbeats 2000000 in
theorem Qpow_inv (e : ℤ) :
    (Qpow e)⁻¹ = Qpow (-e) := by
  apply inv_eq_of_mul_eq_one_right
  rw [Qpow_mul]
  simp

set_option maxHeartbeats 2000000 in
theorem Qpow_inv_mul (a b : ℤ) :
    (Qpow a)⁻¹ * Qpow b = Qpow (b - a) := by
  rw [Qpow_inv, Qpow_mul]
  congr 1
  omega

set_option maxHeartbeats 2000000 in
theorem Qpow_pow_nat (e : ℤ) (n : ℕ) :
    (Qpow e) ^ n = Qpow (e * (n : ℤ)) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [pow_succ, ih, Qpow_mul]
      congr 1
      norm_num
      ring

set_option maxHeartbeats 2000000 in
theorem Qpow_zpow (e n : ℤ) :
    (Qpow e) ^ n = Qpow (e * n) := by
  rcases n with n | n
  · exact Qpow_pow_nat e n
  · change (Qpow e) ^ (-(n + 1 : ℕ) : ℤ) =
      Qpow (e * (-(n + 1 : ℕ) : ℤ))
    rw [zpow_neg]
    change ((Qpow e) ^ (n + 1))⁻¹ =
      Qpow (e * (-(n + 1 : ℕ) : ℤ))
    rw [Qpow_pow_nat, Qpow_inv]
    congr 1
    ring

set_option maxHeartbeats 2000000 in
theorem negOnePowIntQ_cast_zpow (k : ℤ) :
    ((negOnePowIntQ k : ℚ) : QLaurent) = (-1 : QLaurent) ^ k := by
  cases k with
  | ofNat n =>
      simp [negOnePowIntQ]
  | negSucc n =>
      simp [negOnePowIntQ]
      have hsq : ((-1 : QLaurent) ^ (n + 1)) *
          ((-1 : QLaurent) ^ (n + 1)) = 1 := by
        rw [← pow_add]
        rw [show n + 1 + (n + 1) = 2 * (n + 1) by ring]
        rw [pow_mul]
        norm_num
      exact eq_inv_of_mul_eq_one_right hsq

set_option maxHeartbeats 2000000 in
theorem neg_Qpow_zpow (a n : ℤ) :
    (-Qpow a) ^ n = ((negOnePowIntQ n : ℚ) : QLaurent) * Qpow (a * n) := by
  rw [show (-Qpow a : QLaurent) = (-1 : QLaurent) * Qpow a by ring]
  rw [mul_zpow]
  rw [Qpow_zpow]
  rw [← negOnePowIntQ_cast_zpow]

set_option maxHeartbeats 2000000 in
lemma int_l_mul_l_sub_one_div_two_nonneg (l : ℤ) :
    0 ≤ l * (l - 1) / 2 := by
  apply Int.ediv_nonneg _ (by omega)
  nlinarith [sq_nonneg (2 * l - 1)]

set_option maxHeartbeats 2000000 in
lemma int_two_dvd_mul_pred (l : ℤ) :
    (2 : ℤ) ∣ l * (l - 1) := by
  rcases Int.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (l - 1), by rw [hm]; ring⟩
  · exact ⟨l * m, by rw [hm]; ring⟩

/- One bilateral `j(Q^a;Q^b)` monomial. -/
set_option maxHeartbeats 2000000 in
noncomputable def jTermLaurent (a b n : ℤ) : QLaurent :=
  ((negOnePowIntQ n : ℚ) : QLaurent) * Qpow (jExp a b n)

set_option maxHeartbeats 2000000 in
theorem lcoeff_mul_jTermLaurent (C : QLaurent) (a b n d : ℤ) :
    lcoeff (C * jTermLaurent a b n) d =
      negOnePowIntQ n * lcoeff C (d - jExp a b n) := by
  unfold jTermLaurent
  change lcoeff
      (C * ((HahnSeries.single (0 : ℤ) (negOnePowIntQ n : ℚ) : QLaurent) *
        Qpow (jExp a b n))) d =
    negOnePowIntQ n * lcoeff C (d - jExp a b n)
  rw [show C *
      ((HahnSeries.single (0 : ℤ) (negOnePowIntQ n : ℚ) : QLaurent) *
        Qpow (jExp a b n)) =
      (HahnSeries.single (0 : ℤ) (negOnePowIntQ n : ℚ) : QLaurent) *
        (Qpow (jExp a b n) * C) by ring]
  rw [lcoeff, HahnSeries.coeff_single_mul]
  simp only [sub_zero]
  change negOnePowIntQ n * lcoeff (Qpow (jExp a b n) * C) d =
    negOnePowIntQ n * lcoeff C (d - jExp a b n)
  rw [lcoeff_Qpow_mul]

set_option maxHeartbeats 2000000 in
@[simp] theorem lcoeff_jTermLaurent (a b n e : ℤ) :
    lcoeff (jTermLaurent a b n) e =
      if jExp a b n = e then negOnePowIntQ n else 0 := by
  unfold jTermLaurent Qpow lcoeff
  rw [show (((negOnePowIntQ n : ℚ) : QLaurent) *
        HahnSeries.single (jExp a b n) (1 : ℚ)) =
      HahnSeries.single (jExp a b n) (negOnePowIntQ n : ℚ) by
        change HahnSeries.single (0 : ℤ) (negOnePowIntQ n : ℚ) *
            HahnSeries.single (jExp a b n) (1 : ℚ) =
          HahnSeries.single (jExp a b n) (negOnePowIntQ n : ℚ)
        rw [HahnSeries.single_mul_single]
        simp]
  by_cases h : jExp a b n = e
  · simp [h]
  · have h' : e ≠ jExp a b n := fun he => h he.symm
    simp [h, h']

set_option maxHeartbeats 2000000 in
noncomputable def jTermFamily (a b : ℤ) (hb : 0 < b) :
    HahnSeries.SummableFamily ℤ ℚ ℤ where
  toFun n := jTermLaurent a b n
  isPWO_iUnion_support' := by
    have hbdd : BddBelow {e : ℤ | jCoeffLower a b ≤ e} :=
      ⟨jCoeffLower a b, by intro e he; exact he⟩
    refine hbdd.isWF.isPWO.mono ?_
    intro e he
    rw [Set.mem_iUnion] at he
    rcases he with ⟨n, hn⟩
    rw [HahnSeries.mem_support] at hn
    change lcoeff (jTermLaurent a b n) e ≠ 0 at hn
    rw [lcoeff_jTermLaurent] at hn
    by_cases hroot : jExp a b n = e
    · have hl := jExp_lower_bound a b n hb
      rw [hroot] at hl
      exact hl
    · simp [hroot] at hn
  finite_co_support' e := by
    refine (Set.finite_Icc (-(jCoeffWindow a b e)) (jCoeffWindow a b e)).subset ?_
    intro n hn
    rw [Set.mem_ofPred_eq] at hn
    change (jTermLaurent a b n).coeff e ≠ 0 at hn
    change lcoeff (jTermLaurent a b n) e ≠ 0 at hn
    rw [lcoeff_jTermLaurent] at hn
    by_cases hroot : jExp a b n = e
    · simpa [Finset.mem_Icc] using
        (show -jCoeffWindow a b e ≤ n ∧ n ≤ jCoeffWindow a b e from
          ⟨jExp_root_le_window_left a b e n hb hroot,
            jExp_root_le_window_right a b e n hb hroot⟩)
    · simp [hroot] at hn

set_option maxHeartbeats 2000000 in
theorem jLaurent_eq_hsum_jTerm (a b : ℤ) (hb : 0 < b) :
    jLaurent a b = (jTermFamily a b hb).hsum := by
  ext e
  change lcoeff (jLaurent a b) e = lcoeff ((jTermFamily a b hb).hsum) e
  rw [coeff_jLaurent]
  symm
  change ((jTermFamily a b hb).hsum).coeff e = jCoeff a b e
  rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset
    (s := jTermFamily a b hb) (g := e)
    (t := Finset.Icc (-(jCoeffWindow a b e)) (jCoeffWindow a b e))]
  · rw [jCoeff_eq_window_sum a b e hb]
    refine Finset.sum_congr rfl ?_
    intro n _hn
    change (jTermLaurent a b n).coeff e =
      if jExp a b n = e then negOnePowIntQ n else 0
    change lcoeff (jTermLaurent a b n) e =
      if jExp a b n = e then negOnePowIntQ n else 0
    rw [lcoeff_jTermLaurent]
  · intro n hn
    change (jTermLaurent a b n).coeff e ≠ 0 at hn
    change lcoeff (jTermLaurent a b n) e ≠ 0 at hn
    rw [lcoeff_jTermLaurent] at hn
    by_cases hroot : jExp a b n = e
    · simpa [Finset.mem_Icc] using
        (show -jCoeffWindow a b e ≤ n ∧ n ≤ jCoeffWindow a b e from
          ⟨jExp_root_le_window_left a b e n hb hroot,
            jExp_root_le_window_right a b e n hb hroot⟩)
    · simp [hroot] at hn


end
end LTSScratch.Chan

-- Source section: ChanBasic
/-!
# Basic objects for q-series formalization

Definitions used throughout *An Invitation to q-Series* (Hei-Chi Chan, 2011):
partitions, triangular and pentagonal numbers, the q-Pochhammer symbol,
finite sums, and Gaussian (q-binomial) coefficients.

These live in the root `QseriesFormalization` namespace so individual
chapters (in `QseriesFormalization.PartI.Ch02` etc.) can reuse them
without prefix juggling.
-/

namespace QseriesFormalization

/-! ### Partitions (Ch 1) -/

/- A partition is represented by a weakly decreasing list of nonnegative integers. -/
set_option maxHeartbeats 2000000 in
def IsPartition (l : List Nat) : Prop :=
  l.Pairwise (fun a b => b ≤ a)

/- The size (or weight) of a partition. -/
set_option maxHeartbeats 2000000 in
def partitionWeight : List Nat → Nat
  | [] => 0
  | n :: l => n + partitionWeight l

set_option maxHeartbeats 2000000 in
@[simp] theorem partitionWeight_nil : partitionWeight [] = 0 := rfl

set_option maxHeartbeats 2000000 in
@[simp] theorem partitionWeight_cons (n : Nat) (l : List Nat) :
    partitionWeight (n :: l) = n + partitionWeight l := rfl

set_option maxHeartbeats 2000000 in
theorem partitionWeight_append (l1 l2 : List Nat) :
    partitionWeight (l1 ++ l2) = partitionWeight l1 + partitionWeight l2 := by
  induction l1 with
  | nil =>
      simp [partitionWeight]
  | cons a t ih =>
      simpa [partitionWeight, Nat.add_assoc] using congrArg (fun x => a + x) ih

/-! ### Triangular and pentagonal numbers (Ch 1, Ch 4) -/

/- Triangular number `n (n + 1) / 2`. -/
set_option maxHeartbeats 2000000 in
def triangular (n : Nat) : Nat :=
  n * (n + 1) / 2

set_option maxHeartbeats 2000000 in
@[simp] theorem triangular_zero : triangular 0 = 0 := rfl

set_option maxHeartbeats 2000000 in
@[simp] theorem triangular_one : triangular 1 = 1 := by
  simp [triangular]

/- `triangular` recursion: T(n+1) = T(n) + (n+1). -/
set_option maxHeartbeats 2000000 in
theorem triangular_succ (n : Nat) :
    triangular (Nat.succ n) = triangular n + Nat.succ n := by
  simpa [triangular, Nat.succ_eq_add_one, Nat.mul_comm] using Nat.triangle_succ (Nat.succ n)

/- `triangular` doubled is n(n+1). -/
set_option maxHeartbeats 2000000 in
theorem two_mul_triangular (n : Nat) :
    2 * triangular n = n * (n + 1) := by
  have hchoose : Nat.choose (n + 1) 2 = triangular n := by
    rw [Nat.choose_two_right]
    simp [triangular, Nat.mul_comm]
  have hmul := Nat.add_one_mul_choose_eq n 1
  simp [Nat.choose_one_right] at hmul
  rw [hchoose] at hmul
  simpa [Nat.mul_comm] using hmul.symm

/- Pentagonal number `k (3k - 1) / 2`, used in Euler's pentagonal theorem. -/
set_option maxHeartbeats 2000000 in
def pentagonalNumber (k : Nat) : Nat :=
  k * (3 * k - 1) / 2

set_option maxHeartbeats 2000000 in
@[simp] theorem pentagonalNumber_zero : pentagonalNumber 0 = 0 := rfl

set_option maxHeartbeats 2000000 in
@[simp] theorem pentagonalNumber_one : pentagonalNumber 1 = 1 := by
  simp [pentagonalNumber]

/- pentagonalNumber recursion: P(k+1) = P(k) + (3k+1). -/
set_option maxHeartbeats 2000000 in
theorem pentagonalNumber_succ (k : Nat) :
    pentagonalNumber (Nat.succ k) = pentagonalNumber k + (3 * k + 1) := by
  have hp : ∀ k : Nat, pentagonalNumber k = Nat.choose k 2 + k * k := by
    intro k
    unfold pentagonalNumber
    rw [Nat.choose_two_right]
    have hnum : k * (3 * k - 1) = k * (k - 1) + 2 * (k * k) := by
      cases k with
      | zero =>
          norm_num
      | succ j =>
          have h₁ : 3 * (j + 1) - 1 = 3 * j + 2 := by omega
          have h₂ : j + 1 - 1 = j := by omega
          rw [h₁, h₂]
          ring
    rw [hnum]
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  rw [hp (Nat.succ k), hp k]
  have hchoose : Nat.choose (Nat.succ k) 2 = Nat.choose k 2 + k := by
    rw [show 2 = Nat.succ 1 by rfl, Nat.choose_succ_succ]
    simp [Nat.choose_one_right, Nat.add_comm]
  rw [hchoose, Nat.succ_eq_add_one]
  ring

/- Concrete value of the second pentagonal number. -/
set_option maxHeartbeats 2000000 in
theorem pentagonalNumber_two : pentagonalNumber 2 = 5 := by
  norm_num [pentagonalNumber]

/- Concrete value of the third pentagonal number. -/
set_option maxHeartbeats 2000000 in
theorem pentagonalNumber_three : pentagonalNumber 3 = 12 := by
  norm_num [pentagonalNumber]

/- Concrete value of the fourth pentagonal number. -/
set_option maxHeartbeats 2000000 in
theorem pentagonalNumber_four : pentagonalNumber 4 = 22 := by
  norm_num [pentagonalNumber]

/- Concrete value of the fifth pentagonal number. -/
set_option maxHeartbeats 2000000 in
theorem pentagonalNumber_five : pentagonalNumber 5 = 35 := by
  norm_num [pentagonalNumber]

/-! ### q-Pochhammer (Ch 1) -/

section CommRing

variable {R : Type*} [CommRing R]

/- Finite q-Pochhammer symbol `(q; q)_n = ∏_{j=1}^n (1 - q^j)`. -/
set_option maxHeartbeats 2000000 in
def qPochhammer (q : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qPochhammer q n * (1 - q ^ (Nat.succ n))

/- General q-Pochhammer symbol `(a; q)_n = ∏_{k=0}^{n-1} (1 - a q^k)`. -/
set_option maxHeartbeats 2000000 in
def qPoch (a q : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qPoch a q n * (1 - a * q ^ n)

set_option maxHeartbeats 2000000 in
@[simp] theorem qPochhammer_zero (q : R) : qPochhammer q 0 = 1 := rfl

set_option maxHeartbeats 2000000 in
@[simp] theorem qPochhammer_succ (q : R) (n : Nat) :
    qPochhammer q (Nat.succ n) = qPochhammer q n * (1 - q ^ (Nat.succ n)) := rfl

set_option maxHeartbeats 2000000 in
@[simp] theorem qPoch_zero (a q : R) : qPoch a q 0 = 1 := rfl

set_option maxHeartbeats 2000000 in
@[simp] theorem qPoch_succ (a q : R) (n : Nat) :
    qPoch a q (Nat.succ n) = qPoch a q n * (1 - a * q ^ n) := rfl

set_option maxHeartbeats 2000000 in
@[simp] theorem qPoch_q_eq_qPochhammer (q : R) (n : Nat) : qPoch q q n = qPochhammer q n := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [qPoch_succ, qPochhammer_succ, ih, pow_succ]
      ring

set_option maxHeartbeats 2000000 in
@[simp] theorem qPochhammer_one_succ (n : Nat) :
    qPochhammer (R := R) 1 (Nat.succ n) = 0 := by
  simp [qPochhammer]

set_option maxHeartbeats 2000000 in
theorem qPochhammer_one (q : R) :
    qPochhammer q 1 = 1 - q := by
  simp [qPochhammer]

set_option maxHeartbeats 2000000 in
theorem qPochhammer_two (q : R) :
    qPochhammer q 2 = (1 - q) * (1 - q ^ 2) := by
  simp [qPochhammer]

set_option maxHeartbeats 2000000 in
theorem qPochhammer_three (q : R) :
    qPochhammer q 3 = (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) := by
  simp [qPochhammer]

set_option maxHeartbeats 2000000 in
theorem qPochhammer_four (q : R) :
    qPochhammer q 4 = (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) * (1 - q ^ 4) := by
  simp [qPochhammer]

set_option maxHeartbeats 2000000 in
theorem qPochhammer_five (q : R) :
    qPochhammer q 5 = (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) * (1 - q ^ 4) * (1 - q ^ 5) := by
  simp [qPochhammer]

set_option maxHeartbeats 2000000 in
theorem qPochhammer_six (q : R) :
    qPochhammer q 6 =
      (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) * (1 - q ^ 4) * (1 - q ^ 5) * (1 - q ^ 6) := by
  simp [qPochhammer]

end CommRing

/-! ### Finite sums (Ch 3) -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/- A simple finite summation helper: `natSum f n = f 0 + … + f n`. -/
set_option maxHeartbeats 2000000 in
def natSum (f : Nat → R) : Nat → R
  | 0 => f 0
  | Nat.succ n => natSum f n + f (Nat.succ n)

set_option maxHeartbeats 2000000 in
@[simp] theorem natSum_zero (f : Nat → R) : natSum f 0 = f 0 := rfl

set_option maxHeartbeats 2000000 in
@[simp] theorem natSum_succ (f : Nat → R) (n : Nat) :
    natSum f (Nat.succ n) = natSum f n + f (Nat.succ n) := rfl

/- Bilateral sum `∑_{j = -N}^{N} f j`. Implemented as
`f 0 + ∑_{k=1}^{N} (f k + f (-k))`. -/
set_option maxHeartbeats 2000000 in
def bilateralSum (f : Int → R) : Nat → R
  | 0 => f 0
  | Nat.succ n => bilateralSum f n + (f (n + 1 : Int) + f (-(n + 1 : Int)))

set_option maxHeartbeats 2000000 in
@[simp] theorem bilateralSum_zero (f : Int → R) : bilateralSum f 0 = f 0 := rfl

set_option maxHeartbeats 2000000 in
@[simp] theorem bilateralSum_succ (f : Int → R) (n : Nat) :
    bilateralSum f (Nat.succ n) =
      bilateralSum f n + (f (n + 1 : Int) + f (-(n + 1 : Int))) := rfl

set_option maxHeartbeats 2000000 in
theorem bilateralSum_congr {f g : Int → R} :
    ∀ n : Nat, (∀ j : Int, -(n : Int) ≤ j ∧ j ≤ (n : Int) → f j = g j) →
      bilateralSum f n = bilateralSum g n := by
  intro n
  induction n with
  | zero =>
      intro h
      exact h 0 (by omega)
  | succ n ih =>
      intro h
      rw [bilateralSum_succ, bilateralSum_succ]
      have hprev : bilateralSum f n = bilateralSum g n := by
        exact ih (by
          intro j hj
          exact h j (by omega))
      have hpos : f (n + 1 : Int) = g (n + 1 : Int) := h (n + 1 : Int) (by omega)
      have hneg : f (-(n + 1 : Int)) = g (-(n + 1 : Int)) := h (-(n + 1 : Int)) (by omega)
      rw [hprev, hpos, hneg]

set_option maxHeartbeats 2000000 in
theorem bilateralSum_neg (f : Int → R) (n : Nat) :
    bilateralSum (fun j => f (-j)) n = bilateralSum f n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [bilateralSum_succ, bilateralSum_succ, ih]
      simp [add_comm]

/-! ### Gaussian (q-binomial) coefficients (Ch 3) -/

/- Gaussian (q-binomial) coefficients, defined recursively as in Chapter 3. -/
set_option maxHeartbeats 2000000 in
def gaussianBinom (q : R) : Nat → Nat → R
  | 0, 0 => 1
  | 0, Nat.succ _ => 0
  | Nat.succ _, 0 => 1
  | Nat.succ n, Nat.succ k =>
      gaussianBinom q n (Nat.succ k) + q ^ (n - k) * gaussianBinom q n k

set_option maxHeartbeats 2000000 in
@[simp] theorem gaussianBinom_zero_right (q : R) (n : Nat) : gaussianBinom q n 0 = 1 := by
  cases n <;> rfl

set_option maxHeartbeats 2000000 in
@[simp] theorem gaussianBinom_zero_left_succ (q : R) (k : Nat) :
    gaussianBinom q 0 (Nat.succ k) = 0 := rfl

end CommSemiring

end QseriesFormalization

-- Source section: ChanFinite
/-!
# Chapter 3 — Part I: Second proof (Gaussian polynomials and the q-binomial theorem)

(Hei-Chi Chan, *An Invitation to q-Series*, Ch 3, pp. 11–20.)

Gaussian (q-binomial) coefficients are defined in `Basic.lean`. This file
states and proves the finite q-binomial theorem
`∏_{k=0}^{n-1} (1 + x q^k) = ∑_{k=0}^n [n choose k]_q q^{k(k-1)/2} x^k`.

The main theorem is proved by induction from the defining q-Pascal recursion
for Gaussian binomial coefficients.
-/

namespace QseriesFormalization
namespace PartI
namespace Ch03

section CommRing

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 2000000 in
theorem qPochhammer_five (q : R) :
    qPochhammer q 5 =
      (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) * (1 - q ^ 4) * (1 - q ^ 5) := by
  simp [qPochhammer]

set_option maxHeartbeats 2000000 in
theorem qPochhammer_six (q : R) :
    qPochhammer q 6 =
      (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) * (1 - q ^ 4) * (1 - q ^ 5) *
        (1 - q ^ 6) := by
  simp [qPochhammer]

end CommRing

section CommSemiring

variable {R : Type*} [CommSemiring R]

/- Left side of the finite q-binomial theorem. -/
set_option maxHeartbeats 2000000 in
def qBinomialLHS (q x : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qBinomialLHS q x n * (1 + x * q ^ n)

/- A single term on the right side of the finite q-binomial theorem. -/
set_option maxHeartbeats 2000000 in
def qBinomialTerm (q x : R) (n k : Nat) : R :=
  gaussianBinom q n k * q ^ (k * (k - 1) / 2) * x ^ k

/- Right side of the finite q-binomial theorem (closed-form finite sum). -/
set_option maxHeartbeats 2000000 in
def qBinomialRHS (q x : R) (n : Nat) : R :=
  natSum (fun k => qBinomialTerm q x n k) n

set_option maxHeartbeats 2000000 in
@[simp] theorem qBinomialLHS_zero (q x : R) : qBinomialLHS q x 0 = 1 := rfl

set_option maxHeartbeats 2000000 in
@[simp] theorem qBinomialRHS_zero (q x : R) : qBinomialRHS q x 0 = 1 := by
  simp [qBinomialRHS, qBinomialTerm]

set_option maxHeartbeats 2000000 in
@[simp] theorem qBinomialLHS_one (q x : R) : qBinomialLHS q x 1 = 1 + x := by
  simp [qBinomialLHS]

set_option maxHeartbeats 2000000 in
@[simp] theorem qBinomialRHS_one (q x : R) : qBinomialRHS q x 1 = 1 + x := by
  simp [qBinomialRHS, qBinomialTerm, gaussianBinom, natSum]

/- The `n = 1` case is fully proved and serves as a first Lean exercise. -/
set_option maxHeartbeats 2000000 in
theorem qBinomial_one (q x : R) : qBinomialLHS q x 1 = qBinomialRHS q x 1 := by
  exact Eq.trans (qBinomialLHS_one q x) (Eq.symm (qBinomialRHS_one q x))

set_option maxHeartbeats 2000000 in
lemma natSum_congr_le {f g : Nat → R} :
    ∀ n, (∀ k, k ≤ n → f k = g k) → natSum f n = natSum g n
  | 0, h => by simp [h 0 (by omega)]
  | Nat.succ n, h => by
      rw [natSum_succ, natSum_succ]
      rw [natSum_congr_le n (fun k hk => h k (by omega))]
      rw [h (Nat.succ n) (by omega)]

set_option maxHeartbeats 2000000 in
lemma natSum_add (f g : Nat → R) :
    ∀ n, natSum (fun k => f k + g k) n = natSum f n + natSum g n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_succ, natSum_add f g n]
      ring

set_option maxHeartbeats 2000000 in
lemma natSum_mul_right (f : Nat → R) (a : R) :
    ∀ n, natSum (fun k => f k * a) n = natSum f n * a
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_mul_right f a n]
      ring

set_option maxHeartbeats 2000000 in
lemma natSum_mul_left (a : R) (f : Nat → R) :
    ∀ n, natSum (fun k => a * f k) n = a * natSum f n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_mul_left a f n]
      ring

/- The repository's inclusive `natSum` agrees with the usual Finset range sum. -/
set_option maxHeartbeats 2000000 in
theorem natSum_eq_sum_range (f : ℕ → R) (N : ℕ) :
    natSum f N = ∑ n ∈ Finset.range (N + 1), f n := by
  induction N with
  | zero =>
      simp [natSum]
  | succ N ih =>
      rw [natSum_succ, ih]
      simp [Finset.sum_range_succ, Nat.add_assoc]

set_option maxHeartbeats 2000000 in
lemma natSum_succ_shift (f : Nat → R) :
    ∀ n, natSum f (Nat.succ n) = f 0 + natSum (fun k => f (Nat.succ k)) n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ_shift f n, natSum_succ]
      ring

set_option maxHeartbeats 2000000 in
@[simp] lemma gaussianBinom_eq_zero_of_lt (q : R) :
    ∀ {n k : Nat}, n < k → gaussianBinom q n k = 0
  | 0, 0, h => by omega
  | 0, Nat.succ k, _ => by rfl
  | Nat.succ n, 0, h => by omega
  | Nat.succ n, Nat.succ k, h => by
      simp [gaussianBinom, gaussianBinom_eq_zero_of_lt q (n := n) (k := Nat.succ k) (by omega),
        gaussianBinom_eq_zero_of_lt q (n := n) (k := k) (by omega)]

set_option maxHeartbeats 2000000 in
@[simp] lemma gaussianBinom_self (q : R) :
    ∀ n : Nat, gaussianBinom q n n = 1
  | 0 => by simp
  | Nat.succ n => by
      simp [gaussianBinom, gaussianBinom_self q n]

set_option maxHeartbeats 2000000 in
lemma gaussianBinom_pascal_alt (q : R) :
    ∀ (n k : Nat), k ≤ n →
      gaussianBinom q (Nat.succ n) (Nat.succ k) =
        q ^ Nat.succ k * gaussianBinom q n (Nat.succ k) +
        gaussianBinom q n k
  | 0, 0, _ => by simp [gaussianBinom]
  | 0, Nat.succ k, hk => by omega
  | Nat.succ n, k, hk => by
      rcases Nat.eq_or_lt_of_le hk with rfl | hklt
      · simp [gaussianBinom]
      · have hkn : k ≤ n := by omega
        cases k with
        | zero =>
            calc
              gaussianBinom q (Nat.succ (Nat.succ n)) 1 =
                  gaussianBinom q (Nat.succ n) 1 + q ^ Nat.succ n := by
                simp [gaussianBinom]
              _ = (q * gaussianBinom q n 1 + 1) + q ^ Nat.succ n := by
                rw [gaussianBinom_pascal_alt q n 0 (by omega)]
                simp
              _ = q * (gaussianBinom q n 1 + q ^ n) + 1 := by
                rw [pow_succ]
                ring
              _ = q ^ 1 * gaussianBinom q (Nat.succ n) 1 +
                  gaussianBinom q (Nat.succ n) 0 := by
                simp [gaussianBinom]
        | succ j =>
            have hjn : j ≤ n := by omega
            have hsjn : Nat.succ j ≤ n := by omega
            have hpow_left :
                q ^ (n - j) * q ^ Nat.succ j = q ^ Nat.succ n := by
              rw [← pow_add]
              congr 1
              omega
            have hpow_right :
                q ^ Nat.succ (Nat.succ j) * q ^ (n - Nat.succ j) =
                  q ^ Nat.succ n := by
              rw [mul_comm, ← pow_add]
              congr 1
              omega
            calc
              gaussianBinom q (Nat.succ (Nat.succ n)) (Nat.succ (Nat.succ j)) =
                  gaussianBinom q (Nat.succ n) (Nat.succ (Nat.succ j)) +
                    q ^ (n - j) * gaussianBinom q (Nat.succ n) (Nat.succ j) := by
                simp [gaussianBinom, Nat.succ_sub_succ_eq_sub]
              _ =
                  (q ^ Nat.succ (Nat.succ j) *
                      gaussianBinom q n (Nat.succ (Nat.succ j)) +
                    gaussianBinom q n (Nat.succ j)) +
                    q ^ (n - j) *
                      (q ^ Nat.succ j * gaussianBinom q n (Nat.succ j) +
                        gaussianBinom q n j) := by
                rw [gaussianBinom_pascal_alt q n (Nat.succ j) hsjn]
                rw [gaussianBinom_pascal_alt q n j hjn]
              _ =
                  q ^ Nat.succ (Nat.succ j) *
                    (gaussianBinom q n (Nat.succ (Nat.succ j)) +
                      q ^ (n - Nat.succ j) * gaussianBinom q n (Nat.succ j)) +
                    (gaussianBinom q n (Nat.succ j) +
                  q ^ (n - j) * gaussianBinom q n j) := by
                repeat rw [mul_add]
                repeat rw [← mul_assoc]
                rw [hpow_left, hpow_right]
                ring
              _ =
                  q ^ Nat.succ (Nat.succ j) *
                      gaussianBinom q (Nat.succ n) (Nat.succ (Nat.succ j)) +
                    gaussianBinom q (Nat.succ n) (Nat.succ j) := by
                simp [gaussianBinom]

set_option maxHeartbeats 2000000 in
lemma gaussianBinom_symm (q : R) :
    ∀ n k, k ≤ n → gaussianBinom q n k = gaussianBinom q n (n - k)
  | 0, 0, _ => by simp
  | 0, Nat.succ k, hk => by omega
  | Nat.succ n, 0, _ => by simp
  | Nat.succ n, Nat.succ k, hk => by
      rcases Nat.eq_or_lt_of_le hk with hk_eq | hklt
      · have : k = n := by omega
        subst k
        simp
      · have hkn : k ≤ n := by omega
        rw [gaussianBinom]
        rw [show Nat.succ n - Nat.succ k = n - k by omega]
        cases hdiff : n - k with
        | zero =>
            omega
        | succ d =>
            rw [gaussianBinom_pascal_alt q n d (by omega)]
            have hsym_k : gaussianBinom q n k = gaussianBinom q n (n - k) :=
              gaussianBinom_symm q n k hkn
            have hsym_succ :
                gaussianBinom q n (Nat.succ k) = gaussianBinom q n d := by
              rw [gaussianBinom_symm q n (Nat.succ k) (by omega)]
              rw [show n - Nat.succ k = d by omega]
            have hsym_k' :
                gaussianBinom q n k = gaussianBinom q n (Nat.succ d) := by
              simpa [hdiff] using hsym_k
            rw [hsym_succ, hsym_k']
            rw [pow_succ]
            ring

set_option maxHeartbeats 2000000 in
lemma qBinomialTerm_zero (q x : R) (n : Nat) :
    qBinomialTerm q x n 0 = 1 := by
  simp [qBinomialTerm]

set_option maxHeartbeats 2000000 in
theorem qBinomialTerm_one_zero (q x : R) : qBinomialTerm q x 1 0 = 1 := by
  simp [qBinomialTerm, gaussianBinom]

set_option maxHeartbeats 2000000 in
theorem qBinomialTerm_one_one (q x : R) : qBinomialTerm q x 1 1 = x := by
  simp [qBinomialTerm, gaussianBinom]

set_option maxHeartbeats 2000000 in
theorem qBinomialTerm_n_n (q x : R) (n : Nat) :
    qBinomialTerm q x n n = q ^ (n * (n - 1) / 2) * x ^ n := by
  simp [qBinomialTerm, gaussianBinom_self]

set_option maxHeartbeats 2000000 in
lemma qBinomialTerm_succ_row_succ (q x : R) (n k : Nat) :
    qBinomialTerm q x (Nat.succ n) (Nat.succ k) =
      gaussianBinom q n (Nat.succ k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k +
        (q ^ (n - k) * gaussianBinom q n k) * q ^ ((Nat.succ k) * k / 2) *
          x ^ Nat.succ k := by
  simp [qBinomialTerm, gaussianBinom, Nat.succ_eq_add_one]
  ring

set_option maxHeartbeats 2000000 in
lemma qBinomialTerm_succ_eq_shift_part (q x : R) (n k : Nat) :
    gaussianBinom q n (Nat.succ k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k =
      qBinomialTerm q x n (Nat.succ k) := by
  simp [qBinomialTerm]

set_option maxHeartbeats 2000000 in
lemma qBinomialTerm_mul_part (q x : R) (n k : Nat) (hk : k ≤ n) :
    (q ^ (n - k) * gaussianBinom q n k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k =
      qBinomialTerm q x n k * (x * q ^ n) := by
  have htri : (Nat.succ k) * k / 2 = k * (k - 1) / 2 + k := by
    simpa [Nat.succ_eq_add_one] using Nat.triangle_succ k
  simp [qBinomialTerm, pow_succ, htri]
  rw [pow_add]
  have hn : n - k + k = n := Nat.sub_add_cancel hk
  calc
    q ^ (n - k) * gaussianBinom q n k * (q ^ (k * (k - 1) / 2) * q ^ k) *
          (x ^ k * x) =
        gaussianBinom q n k * q ^ (k * (k - 1) / 2) * x ^ k *
          (x * (q ^ (n - k) * q ^ k)) := by
      ring
    _ = gaussianBinom q n k * q ^ (k * (k - 1) / 2) * x ^ k * (x * q ^ n) := by
      rw [← pow_add, hn]

set_option maxHeartbeats 2000000 in
lemma qBinomialRHS_eq_one_add_shift (q x : R) :
    ∀ n : Nat,
      qBinomialRHS q x n =
        1 + natSum (fun k => qBinomialTerm q x n (Nat.succ k)) n
  | 0 => by
      simp [qBinomialRHS, qBinomialTerm]
  | Nat.succ n => by
      rw [qBinomialRHS, natSum_succ_shift]
      simp [qBinomialTerm]

set_option maxHeartbeats 2000000 in
lemma qBinomialRHS_succ_eq_one_add_shift (q x : R) (n : Nat) :
    qBinomialRHS q x (Nat.succ n) =
      1 + natSum (fun k => qBinomialTerm q x (Nat.succ n) (Nat.succ k)) n := by
  rw [qBinomialRHS, natSum_succ_shift]
  simp [qBinomialTerm_zero]

set_option maxHeartbeats 2000000 in
lemma natSum_shift_qBinomialTerm_eq_tail (q x : R) (n : Nat) :
    natSum (fun k => qBinomialTerm q x n (Nat.succ k)) n =
      natSum (fun k =>
        gaussianBinom q n (Nat.succ k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k) n := by
  exact natSum_congr_le n (fun k _ => by rw [qBinomialTerm_succ_eq_shift_part])

set_option maxHeartbeats 2000000 in
lemma qBinomialRHS_succ (q x : R) (n : Nat) :
    qBinomialRHS q x (Nat.succ n) = qBinomialRHS q x n * (1 + x * q ^ n) := by
  rw [qBinomialRHS_succ_eq_one_add_shift q x n]
  rw [natSum_congr_le n (fun k _ => qBinomialTerm_succ_row_succ q x n k)]
  rw [natSum_add]
  rw [← natSum_shift_qBinomialTerm_eq_tail q x n]
  rw [natSum_congr_le n (fun k hk => qBinomialTerm_mul_part q x n k hk)]
  rw [natSum_mul_right]
  change
    1 + (natSum (fun k => qBinomialTerm q x n (Nat.succ k)) n +
      qBinomialRHS q x n * (x * q ^ n)) =
        qBinomialRHS q x n * (1 + x * q ^ n)
  rw [qBinomialRHS_eq_one_add_shift q x n]
  ring

/-
The finite q-binomial theorem:
`∏_{k=0}^{n-1} (1 + x q^k) = ∑_{k=0}^n [n choose k]_q q^{k(k-1)/2} x^k`.

-/
set_option maxHeartbeats 2000000 in
theorem finiteQBinomialTheorem (q x : R) (n : Nat) :
    qBinomialLHS q x n = qBinomialRHS q x n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [qBinomialLHS, qBinomialRHS_succ, ih]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 2000000 in
lemma qPochhammer_eq_pred_mul (q : R) {n : Nat} (hn : 0 < n) :
    qPochhammer q n = qPochhammer q (n - 1) * (1 - q ^ n) := by
  cases n with
  | zero => omega
  | succ n =>
      simp

/- Gaussian binomial closed form in product form:
`[n,m]_q (q;q)_m (q;q)_{n-m} = (q;q)_n`. -/
set_option maxHeartbeats 2000000 in
theorem gaussianBinom_mul_qPochhammer_eq (q : R) :
    ∀ n m, m ≤ n →
      gaussianBinom q n m * qPochhammer q m * qPochhammer q (n - m) =
        qPochhammer q n
  | 0, m, hm => by
      have : m = 0 := by omega
      subst m
      simp
  | Nat.succ n, 0, _ => by
      simp
  | Nat.succ n, Nat.succ k, hkm => by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hkm) with hk_eq | hk_lt
      · subst k
        simp [gaussianBinom_self]
      · have hskn : Nat.succ k ≤ n := by omega
        have hkn : k ≤ n := by omega
        have hleft := gaussianBinom_mul_qPochhammer_eq q n (Nat.succ k) hskn
        have hright := gaussianBinom_mul_qPochhammer_eq q n k hkn
        have hsub_succ : Nat.succ n - Nat.succ k = n - k := by omega
        have hsub_pred : n - Nat.succ k = n - k - 1 := by omega
        have hpoch_tail :
            qPochhammer q (n - k) =
              qPochhammer q (n - Nat.succ k) * (1 - q ^ (n - k)) := by
          rw [qPochhammer_eq_pred_mul q (n := n - k) (by omega)]
          rw [hsub_pred]
        have hpow :
            q ^ (n - k) * q ^ Nat.succ k = q ^ Nat.succ n := by
          rw [← pow_add]
          congr 1
          omega
        simp only [gaussianBinom, hsub_succ, qPochhammer_succ]
        rw [hpoch_tail]
        calc
          (gaussianBinom q n (Nat.succ k) + q ^ (n - k) * gaussianBinom q n k) *
                (qPochhammer q k * (1 - q ^ Nat.succ k)) *
                (qPochhammer q (n - Nat.succ k) * (1 - q ^ (n - k))) =
              (gaussianBinom q n (Nat.succ k) * qPochhammer q (Nat.succ k) *
                    qPochhammer q (n - Nat.succ k)) * (1 - q ^ (n - k)) +
                q ^ (n - k) *
                  (gaussianBinom q n k * qPochhammer q k * qPochhammer q (n - k)) *
                  (1 - q ^ Nat.succ k) := by
            rw [qPochhammer_succ, hpoch_tail]
            ring
          _ = qPochhammer q n * (1 - q ^ (n - k)) +
                q ^ (n - k) * qPochhammer q n * (1 - q ^ Nat.succ k) := by
            rw [hleft, hright]
          _ = qPochhammer q n * (1 - q ^ Nat.succ n) := by
            calc
              qPochhammer q n * (1 - q ^ (n - k)) +
                    q ^ (n - k) * qPochhammer q n * (1 - q ^ Nat.succ k) =
                  qPochhammer q n * (1 - q ^ (n - k) * q ^ Nat.succ k) := by
                ring
              _ = qPochhammer q n * (1 - q ^ Nat.succ n) := by
                rw [hpow]
          _ = qPochhammer q (Nat.succ n) := by
            rw [qPochhammer_succ]

/- Centered product form for the Gaussian coefficient `[2n, n+r]_q`. -/
set_option maxHeartbeats 2000000 in
theorem gaussianBinom_center_add_mul_qPochhammer_eq (q : R) (n r : Nat) (hr : r ≤ n) :
    gaussianBinom q (2 * n) (n + r) * qPochhammer q (n + r) *
        qPochhammer q (n - r) =
      qPochhammer q (2 * n) := by
  have h := gaussianBinom_mul_qPochhammer_eq q (2 * n) (n + r) (by omega)
  simpa [show 2 * n - (n + r) = n - r by omega] using h

/- Centered product form for the Gaussian coefficient `[2n, n-r]_q`. -/
set_option maxHeartbeats 2000000 in
theorem gaussianBinom_center_sub_mul_qPochhammer_eq (q : R) (n r : Nat) (hr : r ≤ n) :
    gaussianBinom q (2 * n) (n - r) * qPochhammer q (n - r) *
        qPochhammer q (n + r) =
      qPochhammer q (2 * n) := by
  have h := gaussianBinom_mul_qPochhammer_eq q (2 * n) (n - r) (by omega)
  simpa [show 2 * n - (n - r) = n + r by omega] using h

/- Chan Eq (3.10): the finite q-Pochhammer symbol satisfies
`(1 - z) (zq; q)_n = (1 - z q^n) (z; q)_n`. -/
set_option maxHeartbeats 2000000 in
theorem qPoch_functional_eq (q z : R) :
    ∀ n : Nat,
      (1 - z) * qPoch (z * q) q n = (1 - z * q ^ n) * qPoch z q n := by
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [qPoch_succ, qPoch_succ]
      calc
        (1 - z) * (qPoch (z * q) q n * (1 - (z * q) * q ^ n)) =
            (1 - (z * q) * q ^ n) * ((1 - z) * qPoch (z * q) q n) := by
          ring
        _ = (1 - (z * q) * q ^ n) * ((1 - z * q ^ n) * qPoch z q n) := by
          rw [ih]
        _ = (1 - z * q ^ Nat.succ n) * (qPoch z q n * (1 - z * q ^ n)) := by
          rw [pow_succ]
          ring

/- Multiplicative splitting of the finite q-Pochhammer symbol:
`(a; q)_{m+n} = (a; q)_m (a q^m; q)_n`. -/
set_option maxHeartbeats 2000000 in
theorem qPoch_add (q a : R) (m n : Nat) :
    qPoch a q (m + n) = qPoch a q m * qPoch (a * q ^ m) q n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Nat.add_succ, qPoch_succ, ih, qPoch_succ]
      rw [pow_add]
      ring

/- Split `(a; q)_n` at an intermediate index `k ≤ n`. -/
set_option maxHeartbeats 2000000 in
theorem qPoch_split (q a : R) (n k : Nat) (hk : k ≤ n) :
    qPoch a q n = qPoch a q k * qPoch (a * q ^ k) q (n - k) := by
  have hsum : k + (n - k) = n := by omega
  simpa [hsum] using qPoch_add q a k (n - k)

/- Split `(q; q)_n`, stated for `qPochhammer`. -/
set_option maxHeartbeats 2000000 in
theorem qPochhammer_split (q : R) (n k : Nat) (hk : k ≤ n) :
    qPochhammer q n = qPochhammer q k * qPoch (q * q ^ k) q (n - k) := by
  simpa using qPoch_split q q n k hk

set_option maxHeartbeats 2000000 in
lemma qBinomialLHS_neg_eq_qPoch (q z : R) :
    ∀ n : Nat, qBinomialLHS q (-z) n = qPoch z q n
  | 0 => by
      simp [qBinomialLHS]
  | Nat.succ n => by
      rw [qBinomialLHS, qPoch_succ, qBinomialLHS_neg_eq_qPoch q z n]
      ring

/- Chan's q-binomial theorem (Theorem 3.2):
`(z; q)_n = ∑ [n,k]_q (-1)^k q^{k(k-1)/2} z^k`. -/
set_option maxHeartbeats 2000000 in
theorem qBinomialTheorem_chanForm (q z : R) (n : Nat) :
    qPoch z q n =
      natSum (fun k => gaussianBinom q n k * q ^ (k * (k - 1) / 2) * (-1 : R) ^ k * z ^ k) n := by
  have h := finiteQBinomialTheorem q (-z) n
  rw [qBinomialLHS_neg_eq_qPoch q z n] at h
  calc
    qPoch z q n = qBinomialRHS q (-z) n := h
    _ = natSum
        (fun k => gaussianBinom q n k * q ^ (k * (k - 1) / 2) * (-1 : R) ^ k * z ^ k) n := by
      unfold qBinomialRHS qBinomialTerm
      exact natSum_congr_le n (fun k _ => by
        rw [show (-z) ^ k = (-1 : R) ^ k * z ^ k by
          rw [show -z = (-1 : R) * z by ring]
          rw [mul_pow]]
        ring)

end CommRing

section FiniteJTP

open Filter
open scoped Topology

variable {R : Type*} [Field R]

/-
The `k`-indexed summand for Chan's finite Jacobi triple product.

This encodes the bilateral index `l = k - n`, with `k = 0, ..., 2n`.
Using the integer power `(-z) ^ l` keeps the negative Laurent monomials
instead of truncating negative indices through `Int.toNat`.
-/
set_option maxHeartbeats 2000000 in
def finiteJTPSummand (q z : R) (n k : Nat) : R :=
  let l : Int := (k : Int) - (n : Int)
  gaussianBinom q (2 * n) k *
    q ^ ((l * (l - 1) / 2).toNat) *
    (-z) ^ l

/-
The finite bilateral sum in Chan Eq (3.15), encoded as the ordinary finite
sum over `k = 0, ..., 2n` after the change of variables `l = k - n`.
-/
set_option maxHeartbeats 2000000 in
def finiteJTPRHS (q z : R) (n : Nat) : R :=
  natSum (fun k => finiteJTPSummand q z n k) (2 * n)

/- The `n = 0` finite Jacobi triple product check. -/
set_option maxHeartbeats 2000000 in
theorem finite_jacobi_triple_product_zero (q z : R) :
    qPoch z q 0 * qPoch (z⁻¹ * q) q 0 = finiteJTPRHS q z 0 := by
  simp [finiteJTPRHS, finiteJTPSummand]

/-
The `n = 1` finite Jacobi triple product check:
`(1 - z) (1 - z^{-1} q) = -q z^{-1} + (1 + q) - z`.
-/
set_option maxHeartbeats 2000000 in
theorem finite_jacobi_triple_product_one (q z : R) (hz : z ≠ 0) :
    qPoch z q 1 * qPoch (z⁻¹ * q) q 1 = finiteJTPRHS q z 1 := by
  norm_num [finiteJTPRHS, finiteJTPSummand, qPoch, gaussianBinom, natSum]
  field_simp [hz]
  ring_nf

/- The `n = 2` finite Jacobi triple product check. -/
set_option maxHeartbeats 2000000 in
theorem finite_jacobi_triple_product_two (q z : R) (hz : z ≠ 0) :
    qPoch z q 2 * qPoch (z⁻¹ * q) q 2 = finiteJTPRHS q z 2 := by
  norm_num [finiteJTPRHS, finiteJTPSummand, qPoch, gaussianBinom, natSum]
  field_simp [hz]
  rw [show Int.toNat (3 : Int) = 3 by rfl]
  ring_nf

/- The `n = 3` finite Jacobi triple product check. -/
set_option maxHeartbeats 2000000 in
theorem finite_jacobi_triple_product_three (q z : R) (hz : z ≠ 0) :
    qPoch z q 3 * qPoch (z⁻¹ * q) q 3 = finiteJTPRHS q z 3 := by
  norm_num [finiteJTPRHS, finiteJTPSummand, qPoch, gaussianBinom, natSum]
  field_simp [hz]
  rw [show Int.toNat (3 : Int) = 3 by rfl]
  rw [show Int.toNat (6 : Int) = 6 by rfl]
  ring_nf

set_option maxHeartbeats 2000000 in
lemma triangular_succ_add (n : Nat) :
    triangular (Nat.succ n) = triangular n + Nat.succ n := by
  simpa [triangular, Nat.succ_eq_add_one, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] using Nat.triangle_succ (Nat.succ n)

set_option maxHeartbeats 2000000 in
lemma qPoch_succ_front (a q : R) (n : Nat) :
    qPoch a q (Nat.succ n) = (1 - a) * qPoch (a * q) q n := by
  have h := qPoch_add q a 1 n
  simpa [qPoch, Nat.one_add, pow_one, mul_comm, mul_left_comm, mul_assoc] using h

set_option maxHeartbeats 2000000 in
lemma one_sub_div_qpow_succ (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n : Nat) :
    1 - z / q ^ Nat.succ n =
      (-z) * (q ^ Nat.succ n)⁻¹ * (1 - z⁻¹ * q ^ Nat.succ n) := by
  have hqpow : q ^ Nat.succ n ≠ 0 := pow_ne_zero _ hq
  field_simp [hz, hqpow]
  ring

set_option maxHeartbeats 2000000 in
lemma qPoch_substitute_div_qpow (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) :
    ∀ n : Nat,
      qPoch (z / q ^ n) q n =
        (-z) ^ n * (q ^ triangular n)⁻¹ * qPoch (z⁻¹ * q) q n
  | 0 => by
      simp [triangular]
  | Nat.succ n => by
      have hqpow : q ^ n ≠ 0 := pow_ne_zero _ hq
      have hqpow_succ : q ^ Nat.succ n ≠ 0 := pow_ne_zero _ hq
      calc
        qPoch (z / q ^ Nat.succ n) q (Nat.succ n)
            = (1 - z / q ^ Nat.succ n) *
                qPoch ((z / q ^ Nat.succ n) * q) q n := by
              rw [qPoch_succ_front]
        _ = (1 - z / q ^ Nat.succ n) * qPoch (z / q ^ n) q n := by
              have harg : (z / q ^ Nat.succ n) * q = z / q ^ n := by
                rw [pow_succ]
                field_simp [hq, hqpow]
              rw [harg]
        _ = ((-z) * (q ^ Nat.succ n)⁻¹ * (1 - z⁻¹ * q ^ Nat.succ n)) *
              qPoch (z / q ^ n) q n := by
              rw [one_sub_div_qpow_succ q z hz hq n]
        _ = ((-z) * (q ^ Nat.succ n)⁻¹ * (1 - z⁻¹ * q ^ Nat.succ n)) *
              ((-z) ^ n * (q ^ triangular n)⁻¹ * qPoch (z⁻¹ * q) q n) := by
              rw [qPoch_substitute_div_qpow q z hz hq n]
        _ = (-z) ^ Nat.succ n * (q ^ triangular (Nat.succ n))⁻¹ *
              qPoch (z⁻¹ * q) q (Nat.succ n) := by
              rw [qPoch_succ, triangular_succ_add]
              rw [pow_add]
              field_simp [hz, hq, hqpow, hqpow_succ]
              rw [pow_succ (-z) n, pow_succ q n]
              ring_nf

set_option maxHeartbeats 2000000 in
lemma qPoch_substitute_div_qpow_two_mul (q z : R) (hz : z ≠ 0) (hq : q ≠ 0)
    (n : Nat) :
    qPoch (z / q ^ n) q (2 * n) =
      (-z) ^ n * (q ^ triangular n)⁻¹ *
        (qPoch (z⁻¹ * q) q n * qPoch z q n) := by
  have hsplit := qPoch_split q (z / q ^ n) (2 * n) n (by omega)
  have hqpow : q ^ n ≠ 0 := pow_ne_zero _ hq
  have harg : (z / q ^ n) * q ^ n = z := by
    field_simp [hqpow]
  calc
    qPoch (z / q ^ n) q (2 * n)
        = qPoch (z / q ^ n) q n * qPoch ((z / q ^ n) * q ^ n) q (2 * n - n) := hsplit
    _ = qPoch (z / q ^ n) q n * qPoch z q n := by
          rw [harg]
          congr 1
          congr 1
          omega
    _ = (-z) ^ n * (q ^ triangular n)⁻¹ *
          (qPoch (z⁻¹ * q) q n * qPoch z q n) := by
          rw [qPoch_substitute_div_qpow q z hz hq n]
          ring

/-
Rearranged finite reflection identity for the centered product
`(z / q^n; q)_{2n}`.  This is the division-free form of
`qPoch_substitute_div_qpow_two_mul`.
-/
set_option maxHeartbeats 2000000 in
theorem qPoch_reflection_two_mul_shifted (q z : R) (hq : q ≠ 0) (hz : z ≠ 0)
    (n : Nat) :
    qPoch (z / q ^ n) q (2 * n) * q ^ triangular n =
      (-z) ^ n * qPoch (z⁻¹ * q) q n * qPoch z q n := by
  have hqtri : q ^ triangular n ≠ 0 := pow_ne_zero _ hq
  rw [qPoch_substitute_div_qpow_two_mul q z hz hq n]
  field_simp [hqtri]

/-! ### Summand and sum identities for the finite Jacobi triple product -/

/- `(-z)^(n:Nat) * (-z)^((k:Int) - (n:Int)) = (-z)^(k:Nat)` when `z ≠ 0`. -/
set_option maxHeartbeats 2000000 in
private lemma neg_z_zpow_shift (z : R) (hz : z ≠ 0) (n k : Nat) :
    (-z) ^ (n : Nat) * (-z) ^ ((k : Int) - (n : Int)) = (-z) ^ (k : Nat) := by
  have hnz : (-z : R) ≠ 0 := neg_ne_zero.mpr hz
  rw [← zpow_natCast (-z) n, ← zpow_natCast (-z) k, ← zpow_add₀ hnz]
  congr 1
  ring

/- The integer `l * (l - 1) / 2` is non-negative. -/
set_option maxHeartbeats 2000000 in
private lemma int_l_mul_l_sub_one_div_two_nonneg (l : Int) : 0 ≤ l * (l - 1) / 2 := by
  apply Int.ediv_nonneg _ (by omega)
  nlinarith [sq_nonneg (2 * l - 1)]

/- Two divides any product of consecutive integers. -/
set_option maxHeartbeats 2000000 in
private lemma int_two_dvd_mul_pred (l : Int) : (2 : Int) ∣ l * (l - 1) := by
  rcases Int.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (l - 1), by rw [hm]; ring⟩
  · exact ⟨l * m, by rw [hm]; ring⟩

/- Key Nat-level exponent identity for the finite JTP:
`(l*(l-1)/2).toNat + n*k = k*(k-1)/2 + triangular n` where `l = k - n`. -/
set_option maxHeartbeats 2000000 in
private lemma finiteJTP_exponent_shift (n k : Nat) :
    ((((k : Int) - (n : Int)) * (((k : Int) - (n : Int)) - 1) / 2).toNat) + n * k =
      k * (k - 1) / 2 + triangular n := by
  set l : Int := (k : Int) - (n : Int)
  have hl_nn : 0 ≤ l * (l - 1) / 2 := int_l_mul_l_sub_one_div_two_nonneg l
  apply Nat.cast_injective (R := Rat)
  have hE_cast :
      (((((l * (l - 1) / 2 : Int).toNat) : Nat) : Rat) =
        (l : Rat) * ((l : Rat) - 1) / 2) := by
    have hto_int : (((l * (l - 1) / 2 : Int).toNat : Int) = l * (l - 1) / 2) :=
      Int.toNat_of_nonneg hl_nn
    have hto_rat :
        (((((l * (l - 1) / 2 : Int).toNat) : Nat) : Rat) =
          ((l * (l - 1) / 2 : Int) : Rat)) := by
      exact_mod_cast hto_int
    rw [hto_rat]
    rw [Int.cast_div (int_two_dvd_mul_pred l)
      (by norm_num : ((2 : Int) : Rat) ≠ 0)]
    push_cast
    ring
  have hk_cast :
      (((k * (k - 1) / 2 : Nat) : Rat) =
        (k : Rat) * ((k : Rat) - 1) / 2) := by
    rw [← Nat.choose_two_right k]
    rw [Nat.cast_choose_two Rat k]
  have htri_cast :
      ((triangular n : Nat) : Rat) = (n : Rat) * ((n : Rat) + 1) / 2 := by
    rw [show triangular n = Nat.choose (n + 1) 2 by
      rw [Nat.choose_two_right]
      simp [triangular, Nat.mul_comm]]
    rw [Nat.cast_choose_two Rat (n + 1)]
    push_cast
    ring
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [hE_cast, hk_cast, htri_cast]
  subst l
  push_cast
  ring

/- Each summand of `finiteJTPRHS`, multiplied by `(-z)^n`, equals the
corresponding q-binomial theorem term (at `z/q^n`) times `q^{tri n}`. -/
set_option maxHeartbeats 2000000 in
private lemma summand_shift (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n k : Nat) :
    (-z) ^ n * finiteJTPSummand q z n k =
      gaussianBinom q (2 * n) k * q ^ (k * (k - 1) / 2) * (-1) ^ k *
        (z / q ^ n) ^ k * q ^ (triangular n) := by
  simp only [finiteJTPSummand]
  set l : Int := (k : Int) - (n : Int)
  have hqn : q ^ n ≠ 0 := pow_ne_zero _ hq
  have hqnk : q ^ (n * k) ≠ 0 := pow_ne_zero _ hq
  have hqtri : q ^ (triangular n) ≠ 0 := pow_ne_zero _ hq
  -- Step 1: (-z)^n * (-z)^l = (-z)^k
  have hzpow : (-z) ^ n * (-z) ^ l = (-z) ^ k := neg_z_zpow_shift z hz n k
  -- Step 2: (-z)^k = (-1)^k * z^k
  have hneg_z_k : (-z : R) ^ k = (-1 : R) ^ k * z ^ k := by
    rw [show (-z : R) = (-1 : R) * z from by ring, mul_pow]
  -- Step 3: (z/q^n)^k = z^k / q^{nk}
  have hdiv_k : (z / q ^ n) ^ k = z ^ k / q ^ (n * k) := by
    rw [div_pow, ← pow_mul]
  -- Step 4: Exponent identity
  have hexp := finiteJTP_exponent_shift n k
  -- Combine: LHS = gauss * q^{toNat} * (-z)^n * (-z)^l = gauss * q^{toNat} * (-1)^k * z^k
  -- RHS = gauss * q^{k(k-1)/2} * (-1)^k * z^k / q^{nk} * q^{tri n}
  -- So need: q^{toNat} = q^{k(k-1)/2 + tri n - nk}
  -- which is: q^{toNat + nk} = q^{k(k-1)/2 + tri n}
  -- which is hexp
  rw [hdiv_k]
  field_simp [hqn, hqnk, hqtri]
  calc
    (-z) ^ n * gaussianBinom q (2 * n) k * q ^ (l * (l - 1) / 2).toNat *
          (-z) ^ l * q ^ (n * k)
        = gaussianBinom q (2 * n) k * ((-1 : R) ^ k * z ^ k) *
            (q ^ (l * (l - 1) / 2).toNat * q ^ (n * k)) := by
          rw [show (-z) ^ n * gaussianBinom q (2 * n) k *
              q ^ (l * (l - 1) / 2).toNat * (-z) ^ l * q ^ (n * k) =
              gaussianBinom q (2 * n) k * q ^ (l * (l - 1) / 2).toNat *
                ((-z) ^ n * (-z) ^ l) * q ^ (n * k) by ring]
          rw [hzpow, hneg_z_k]
          ring
    _ = gaussianBinom q (2 * n) k * ((-1 : R) ^ k * z ^ k) *
            q ^ ((l * (l - 1) / 2).toNat + n * k) := by
          rw [pow_add]
    _ = gaussianBinom q (2 * n) k * ((-1 : R) ^ k * z ^ k) *
            q ^ (k * (k - 1) / 2 + triangular n) := by
          rw [show (l * (l - 1) / 2).toNat + n * k =
            k * (k - 1) / 2 + triangular n from by simpa [l] using hexp]
    _ = gaussianBinom q (2 * n) k * q ^ (k * (k - 1) / 2) *
          (-1 : R) ^ k * z ^ k * q ^ triangular n := by
          rw [pow_add]
          ring

/-
After the substitution `q ↦ q²`, `z ↦ -zq`, a finite-JTP summand is exactly
the Laurent monomial `z^l q^{l²}` times the finite Gaussian factor, where
`l = k - n`.
-/
set_option maxHeartbeats 2000000 in
theorem finiteJTPSummand_qsq_neg_zq (q z : ℂ) (hq : q ≠ 0) (n k : Nat) :
    finiteJTPSummand (q ^ 2) (-(z * q)) n k =
      gaussianBinom (q ^ 2) (2 * n) k * z ^ ((k : Int) - (n : Int)) *
        q ^ (((k : Int) - (n : Int)) ^ 2) := by
  simp only [finiteJTPSummand]
  set l : Int := (k : Int) - (n : Int)
  have hl_nonneg : 0 ≤ l * (l - 1) / 2 := int_l_mul_l_sub_one_div_two_nonneg l
  have htwo : (2 : Int) ∣ l * (l - 1) := int_two_dvd_mul_pred l
  have hpow : (q ^ 2) ^ (l * (l - 1) / 2).toNat = q ^ (l * (l - 1)) := by
    have hto : (((l * (l - 1) / 2).toNat : Int) = l * (l - 1) / 2) :=
      Int.toNat_of_nonneg hl_nonneg
    rw [← zpow_natCast (q ^ 2) (l * (l - 1) / 2).toNat]
    rw [hto]
    change (q ^ (2 : ℤ)) ^ (l * (l - 1) / 2) = q ^ (l * (l - 1))
    rw [← zpow_mul q (2 : ℤ) (l * (l - 1) / 2)]
    congr 1
    have hdiv := Int.ediv_mul_cancel htwo
    omega
  rw [hpow]
  rw [show -(-(z * q)) = z * q by ring]
  rw [mul_zpow]
  rw [show gaussianBinom (q ^ 2) (2 * n) k * q ^ (l * (l - 1)) * (z ^ l * q ^ l) =
      gaussianBinom (q ^ 2) (2 * n) k * z ^ l * (q ^ (l * (l - 1)) * q ^ l) by
    ring]
  rw [← zpow_add₀ hq]
  congr 2
  ring

/- The finite-JTP RHS after `q ↦ q²`, `z ↦ -zq` as a weighted symmetric Laurent sum. -/
set_option maxHeartbeats 2000000 in
theorem finiteJTPRHS_qsq_neg_zq (q z : ℂ) (hq : q ≠ 0) (n : Nat) :
    finiteJTPRHS (q ^ 2) (-(z * q)) n =
      natSum (fun k =>
        gaussianBinom (q ^ 2) (2 * n) k * z ^ ((k : Int) - (n : Int)) *
          q ^ (((k : Int) - (n : Int)) ^ 2)) (2 * n) := by
  unfold finiteJTPRHS
  exact natSum_congr_le (2 * n) fun k _ => finiteJTPSummand_qsq_neg_zq q z hq n k

/- The core sum identity: `(-z)^n * finiteJTPRHS = qPoch(z/q^n, q, 2n) * q^{tri n}`. -/
set_option maxHeartbeats 2000000 in
private lemma finiteJTPRHS_mul_neg_z_pow (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n : Nat) :
    (-z) ^ n * finiteJTPRHS q z n =
      qPoch (z / q ^ n) q (2 * n) * q ^ (triangular n) := by
  rw [qBinomialTheorem_chanForm q (z / q ^ n) (2 * n)]
  simp only [finiteJTPRHS]
  -- LHS = ∑ ((-z)^n * summand_k), RHS = (∑ chan_k) * q^{tri n} = ∑ (chan_k * q^{tri n})
  rw [← natSum_mul_left ((-z) ^ n)
    (fun k => finiteJTPSummand q z n k) (2 * n)]
  rw [← natSum_mul_right
    (fun k => gaussianBinom q (2 * n) k * q ^ (k * (k - 1) / 2) *
      (-1) ^ k * (z / q ^ n) ^ k) (q ^ triangular n) (2 * n)]
  exact natSum_congr_le (2 * n) fun k _ => summand_shift q z hz hq n k

/-
**The finite Jacobi triple product** (Chan, Theorem 3.3):
`(z; q)_n (z⁻¹ q; q)_n = ∑_{k=0}^{2n} [2n, k]_q  q^{(k−n)(k−n−1)/2} (−z)^{k−n}`.
-/
set_option maxHeartbeats 2000000 in
theorem finite_jacobi_triple_product (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n : Nat) :
    qPoch z q n * qPoch (z⁻¹ * q) q n = finiteJTPRHS q z n := by
  have hnz : (-z) ^ n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hz)
  have hrefl := qPoch_reflection_two_mul_shifted q z hq hz n
  have hsum := finiteJTPRHS_mul_neg_z_pow q z hz hq n
  -- hrefl : qPoch(z/q^n, q, 2n) * q^{tri n} = (-z)^n * (z⁻¹q;q)_n * (z;q)_n
  -- hsum  : (-z)^n * finiteJTPRHS = qPoch(z/q^n, q, 2n) * q^{tri n}
  -- Therefore: (-z)^n * finiteJTPRHS = (-z)^n * (z;q)_n * (z⁻¹q;q)_n
  have h : (-z) ^ n * finiteJTPRHS q z n =
      (-z) ^ n * (qPoch z q n * qPoch (z⁻¹ * q) q n) := by
    rw [hsum, hrefl]; ring
  exact (mul_left_cancel₀ hnz h).symm


end FiniteJTP
end Ch03
end PartI
end QseriesFormalization

-- Source section: ChanAP
/-!
# Formal power-series shells for the mod-5 JTP pentagonal specialisations

This pending file isolates the formal objects for Hirschhorn's two
mod-5 Jacobi-triple-product specialisations.  The full analytic-to-formal
coefficient bridge is not asserted here; all declarations below are fully
proved.
-/

namespace QseriesFormalization
namespace Pending
namespace JTPFormalPSPentagonal

open Filter
open PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology

/-! ## Formal AP products -/

/- The formal factor `1 - X^(r + m n)`. -/
set_option maxHeartbeats 2000000 in
noncomputable def apFactorPS (R : Type*) [CommRing R] (r m n : ℕ) : R⟦X⟧ :=
  (1 : R⟦X⟧) - PowerSeries.X ^ (r + m * n)

set_option maxHeartbeats 2000000 in
@[simp] theorem apFactorPS_def (R : Type*) [CommRing R] (r m n : ℕ) :
    apFactorPS R r m n = (1 : R⟦X⟧) - PowerSeries.X ^ (r + m * n) := rfl

/- The formal AP product `(q^r;q^m)_∞ = ∏_{n≥0} (1 - X^(r+mn))`. -/
set_option maxHeartbeats 2000000 in
noncomputable def qPochAPPS (R : Type*) [CommRing R] [TopologicalSpace R]
    (r m : ℕ) : R⟦X⟧ :=
  ∏' n : ℕ, apFactorPS R r m n

/- The AP product is multipliable when the step is positive. -/
set_option maxHeartbeats 2000000 in
theorem multipliable_apFactorPS (R : Type*) [CommRing R] [TopologicalSpace R]
    (r m : ℕ) (hm : 0 < m) :
    Multipliable fun n : ℕ => apFactorPS R r m n := by
  nontriviality R
  simp_rw [apFactorPS, sub_eq_add_neg]
  apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k =>
    Filter.eventually_atTop.mpr ⟨k + 1, ?_⟩
  intro n hn
  rw [PowerSeries.order_neg, PowerSeries.order_X_pow]
  norm_cast
  have hm1 : 1 ≤ m := Nat.succ_le_iff.mpr hm
  calc
    k < n := by omega
    _ ≤ m * n := Nat.le_mul_of_pos_left n hm1
    _ ≤ r + m * n := Nat.le_add_left _ _

/- HasProd form of `qPochAPPS`. -/
set_option maxHeartbeats 2000000 in
theorem hasProd_qPochAPPS (R : Type*) [CommRing R] [TopologicalSpace R]
    (r m : ℕ) (hm : 0 < m) :
    HasProd (fun n : ℕ => apFactorPS R r m n) (qPochAPPS R r m) :=
  (multipliable_apFactorPS R r m hm).hasProd

/- Finite partial products converge to `qPochAPPS`. -/
set_option maxHeartbeats 2000000 in
theorem tendsto_qPochAPPS_partial (R : Type*) [CommRing R] [TopologicalSpace R]
    (r m : ℕ) (hm : 0 < m) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, apFactorPS R r m n) atTop
      (𝓝 (qPochAPPS R r m)) :=
  (multipliable_apFactorPS R r m hm).tendsto_prod_tprod_nat


end JTPFormalPSPentagonal
end Pending
end QseriesFormalization

-- Source section: ChanProduct
namespace LTSScratch.Chan
open QseriesFormalization
open scoped LaurentSeries
open Filter PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology
open QseriesFormalization.Pending.JTPFormalPSPentagonal
noncomputable section
set_option maxHeartbeats 2000000 in
lemma coeff_mul_apFactorPS_eq_of_lt
    (R : Type*) [CommRing R] (P : R⟦X⟧) (k r m N : ℕ)
    (hk : k < r + m * N) :
    (P * apFactorPS R r m N).coeff k = P.coeff k := by
  rw [apFactorPS, mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  simp [Nat.not_le_of_gt hk]

/- The two finite q-Pochhammer factors in Chan's finite JTP, specialized to
`z=Q^a`, `q=Q^b`.  For `0 < a < b`, these are
`(Q^a;Q^b)_N (Q^(b-a);Q^b)_N`. -/
set_option maxHeartbeats 2000000 in
noncomputable def jFiniteProductLaurent (a b : ℤ) (N : ℕ) : QLaurent :=
  qPoch (Qpow a) (Qpow b) N * qPoch (Qpow (b - a)) (Qpow b) N

/- The finite three-factor product partial
`(Q^b;Q^b)_N (Q^a;Q^b)_N (Q^(b-a);Q^b)_N`. -/
set_option maxHeartbeats 2000000 in
noncomputable def jTripleProductPartialLaurent (a b : ℤ) (N : ℕ) : QLaurent :=
  qPochhammer (Qpow b) N * jFiniteProductLaurent a b N

set_option maxHeartbeats 2000000 in
theorem jFiniteJTPSummand_Qpow (a b : ℤ) (N k : ℕ) :
    QseriesFormalization.PartI.Ch03.finiteJTPSummand (Qpow b) (Qpow a) N k =
      gaussianBinom (Qpow b) (2 * N) k *
        jTermLaurent a b ((k : ℤ) - (N : ℤ)) := by
  unfold QseriesFormalization.PartI.Ch03.finiteJTPSummand jTermLaurent
  let l : ℤ := (k : ℤ) - (N : ℤ)
  have hl_nonneg : 0 ≤ l * (l - 1) / 2 := int_l_mul_l_sub_one_div_two_nonneg l
  have hto : (((l * (l - 1) / 2).toNat : ℕ) : ℤ) = l * (l - 1) / 2 :=
    Int.toNat_of_nonneg hl_nonneg
  change gaussianBinom (Qpow b) (2 * N) k *
      (Qpow b) ^ (l * (l - 1) / 2).toNat * (-Qpow a) ^ l =
    gaussianBinom (Qpow b) (2 * N) k *
      (((negOnePowIntQ l : ℚ) : QLaurent) * Qpow (jExp a b l))
  rw [Qpow_pow_nat]
  rw [show b * ↑((l * (l - 1) / 2).toNat) =
      b * (l * (l - 1) / 2) by rw [hto]]
  rw [neg_Qpow_zpow]
  have hexp : b * (l * (l - 1) / 2) + a * l = jExp a b l := by
    unfold jExp
    have hdiv : (2 : ℤ) ∣ l * (l - 1) := int_two_dvd_mul_pred l
    have hmuldiv : b * (l * (l - 1)) / 2 =
        b * (l * (l - 1) / 2) :=
      Int.mul_ediv_assoc b hdiv
    rw [← hmuldiv]
    ring_nf
  calc
    gaussianBinom (Qpow b) (2 * N) k *
          Qpow (b * (l * (l - 1) / 2)) *
          (((negOnePowIntQ l : ℚ) : QLaurent) * Qpow (a * l))
        = gaussianBinom (Qpow b) (2 * N) k *
            ((negOnePowIntQ l : ℚ) : QLaurent) *
              (Qpow (b * (l * (l - 1) / 2)) * Qpow (a * l)) := by
            ring
    _ = gaussianBinom (Qpow b) (2 * N) k *
            ((negOnePowIntQ l : ℚ) : QLaurent) *
              Qpow (b * (l * (l - 1) / 2) + a * l) := by
            rw [Qpow_mul]
    _ = gaussianBinom (Qpow b) (2 * N) k *
          (((negOnePowIntQ l : ℚ) : QLaurent) * Qpow (jExp a b l)) := by
            rw [hexp]
            ring

/- Specialized finite-JTP RHS as a Gaussian-weighted finite `j`-term sum. -/
set_option maxHeartbeats 2000000 in
theorem finiteJTPRHS_Qpow_eq_natSum_jTerm (a b : ℤ) (N : ℕ) :
    QseriesFormalization.PartI.Ch03.finiteJTPRHS (Qpow b) (Qpow a) N =
      natSum (fun k =>
        gaussianBinom (Qpow b) (2 * N) k *
          jTermLaurent a b ((k : ℤ) - (N : ℤ))) (2 * N) := by
  unfold QseriesFormalization.PartI.Ch03.finiteJTPRHS
  exact QseriesFormalization.PartI.Ch03.natSum_congr_le (2 * N)
    (fun k _ => jFiniteJTPSummand_Qpow a b N k)

/- Finite-JTP product bridge specialized to Laurent monomials.  This is the
repository's proved finite JTP (`Chapter03.finite_jacobi_triple_product`) with
`q=Q^b`, `z=Q^a`, and the second q-Pochhammer factor normalized to
`Q^(b-a)`. -/
set_option maxHeartbeats 2000000 in
theorem jFiniteProductLaurent_eq_finiteJTPRHS (a b : ℤ) (N : ℕ) :
    jFiniteProductLaurent a b N =
      QseriesFormalization.PartI.Ch03.finiteJTPRHS (Qpow b) (Qpow a) N := by
  unfold jFiniteProductLaurent
  have h := QseriesFormalization.PartI.Ch03.finite_jacobi_triple_product
    (Qpow b) (Qpow a) (Qpow_ne_zero a) (Qpow_ne_zero b) N
  rwa [Qpow_inv_mul] at h

/- Three-factor finite product partial reduced to the finite-JTP RHS.  This is
the finite partial-product bridge for the eventual
`(Q^b;Q^b)_∞ (Q^a;Q^b)_∞ (Q^(b-a);Q^b)_∞` product form. -/
set_option maxHeartbeats 2000000 in
theorem jTripleProductPartialLaurent_eq_qPochhammer_mul_finiteJTPRHS
    (a b : ℤ) (N : ℕ) :
    jTripleProductPartialLaurent a b N =
      qPochhammer (Qpow b) N *
        QseriesFormalization.PartI.Ch03.finiteJTPRHS (Qpow b) (Qpow a) N := by
  unfold jTripleProductPartialLaurent
  rw [jFiniteProductLaurent_eq_finiteJTPRHS]

set_option maxHeartbeats 2000000 in
theorem qPoch_Qpow_eq_coe_apFinitePS (r m N : ℕ) :
    qPoch (Qpow (r : ℤ)) (Qpow (m : ℤ)) N =
      ((∏ n ∈ Finset.range N, apFactorPS ℚ r m n : ℚ⟦X⟧) : QLaurent) := by
  induction N with
  | zero =>
      simp [qPoch]
  | succ N ih =>
      rw [qPoch_succ, ih, Finset.prod_range_succ, map_mul]
      congr 1
      simp [apFactorPS, Qpow, Nat.cast_add, Nat.cast_mul, mul_comm]

set_option maxHeartbeats 2000000 in
theorem qPochhammer_Qpow_eq_coe_apFinitePS (m N : ℕ) :
    qPochhammer (Qpow (m : ℤ)) N =
      ((∏ n ∈ Finset.range N, apFactorPS ℚ m m n : ℚ⟦X⟧) : QLaurent) := by
  rw [← qPoch_q_eq_qPochhammer]
  exact qPoch_Qpow_eq_coe_apFinitePS m m N

set_option maxHeartbeats 2000000 in
theorem one_sub_Qpow_ne_zero_of_pos {e : ℤ} (he : 0 < e) :
    (1 : QLaurent) - Qpow e ≠ 0 := by
  intro h
  have hq : Qpow e = (1 : QLaurent) := by
    exact (sub_eq_zero.mp h).symm
  exact Qpow_ne_one_of_pos he hq

set_option maxHeartbeats 2000000 in
theorem qPochhammer_Qpow_ne_zero (b N : ℕ) (hb : 0 < b) :
    qPochhammer (Qpow (b : ℤ)) N ≠ 0 := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      rw [qPochhammer_succ]
      refine mul_ne_zero ih ?_
      rw [Qpow_pow_nat]
      exact one_sub_Qpow_ne_zero_of_pos (by positivity)

set_option maxHeartbeats 2000000 in
theorem coeff_apFinitePS_eq_one_of_lt (r m N k : ℕ) (hk : k < r) :
    (PowerSeries.coeff k
        (∏ n ∈ Finset.range N, apFactorPS ℚ r m n : ℚ⟦X⟧)) =
      if k = 0 then 1 else 0 := by
  have h := PowerSeries.coeff_mul_prod_one_sub_of_lt_order
    (R := ℚ) (ι := ℕ) k (Finset.range N) (1 : ℚ⟦X⟧)
      (fun n : ℕ => PowerSeries.X ^ (r + m * n))
  have horder :
      ∀ n ∈ Finset.range N, ↑k < (PowerSeries.X ^ (r + m * n) : ℚ⟦X⟧).order := by
    intro n _hn
    rw [PowerSeries.order_X_pow]
    norm_cast
    omega
  simpa [apFactorPS] using h horder

set_option maxHeartbeats 2000000 in
theorem qPochhammer_mul_gaussian_center_add_eq_tail
    (b N r : ℕ) (hb : 0 < b) (hr : r ≤ N) :
    qPochhammer (Qpow (b : ℤ)) N *
        gaussianBinom (Qpow (b : ℤ)) (2 * N) (N + r) =
      qPoch ((Qpow (b : ℤ)) * (Qpow (b : ℤ)) ^ (N - r))
          (Qpow (b : ℤ)) r *
        qPoch ((Qpow (b : ℤ)) * (Qpow (b : ℤ)) ^ (N + r))
          (Qpow (b : ℤ)) (N - r) := by
  let q : QLaurent := Qpow (b : ℤ)
  have hcenter :=
    QseriesFormalization.PartI.Ch03.gaussianBinom_center_add_mul_qPochhammer_eq
      q N r hr
  have hden :
      qPochhammer q (N + r) * qPochhammer q (N - r) ≠ 0 := by
    exact mul_ne_zero (by simpa [q] using qPochhammer_Qpow_ne_zero b (N + r) hb)
      (by simpa [q] using qPochhammer_Qpow_ne_zero b (N - r) hb)
  have hNsplit :
      qPochhammer q N =
        qPochhammer q (N - r) * qPoch (q * q ^ (N - r)) q r := by
    have h := QseriesFormalization.PartI.Ch03.qPochhammer_split q N (N - r) (by omega)
    simpa [show N - (N - r) = r by omega] using h
  have h2split :
      qPochhammer q (2 * N) =
        qPochhammer q (N + r) * qPoch (q * q ^ (N + r)) q (N - r) := by
    have h := QseriesFormalization.PartI.Ch03.qPochhammer_split q (2 * N) (N + r) (by omega)
    simpa [show 2 * N - (N + r) = N - r by omega] using h
  apply mul_right_cancel₀ hden
  calc
    (qPochhammer (Qpow (b : ℤ)) N * gaussianBinom (Qpow (b : ℤ)) (2 * N) (N + r)) *
        (qPochhammer q (N + r) * qPochhammer q (N - r))
        = qPochhammer q N *
            (gaussianBinom q (2 * N) (N + r) *
              qPochhammer q (N + r) * qPochhammer q (N - r)) := by
          simp [q]
          ring
    _ = qPochhammer q N * qPochhammer q (2 * N) := by
          rw [hcenter]
    _ = (qPoch (q * q ^ (N - r)) q r *
          qPoch (q * q ^ (N + r)) q (N - r)) *
            (qPochhammer q (N + r) * qPochhammer q (N - r)) := by
          rw [hNsplit, h2split]
          ring

set_option maxHeartbeats 2000000 in
theorem qPochhammer_mul_gaussian_center_sub_eq_tail
    (b N r : ℕ) (hb : 0 < b) (hr : r ≤ N) :
    qPochhammer (Qpow (b : ℤ)) N *
        gaussianBinom (Qpow (b : ℤ)) (2 * N) (N - r) =
      qPoch ((Qpow (b : ℤ)) * (Qpow (b : ℤ)) ^ (N - r))
          (Qpow (b : ℤ)) r *
        qPoch ((Qpow (b : ℤ)) * (Qpow (b : ℤ)) ^ (N + r))
          (Qpow (b : ℤ)) (N - r) := by
  let q : QLaurent := Qpow (b : ℤ)
  have hcenter :=
    QseriesFormalization.PartI.Ch03.gaussianBinom_center_sub_mul_qPochhammer_eq
      q N r hr
  have hden :
      qPochhammer q (N - r) * qPochhammer q (N + r) ≠ 0 := by
    exact mul_ne_zero (by simpa [q] using qPochhammer_Qpow_ne_zero b (N - r) hb)
      (by simpa [q] using qPochhammer_Qpow_ne_zero b (N + r) hb)
  have hNsplit :
      qPochhammer q N =
        qPochhammer q (N - r) * qPoch (q * q ^ (N - r)) q r := by
    have h := QseriesFormalization.PartI.Ch03.qPochhammer_split q N (N - r) (by omega)
    simpa [show N - (N - r) = r by omega] using h
  have h2split :
      qPochhammer q (2 * N) =
        qPochhammer q (N + r) * qPoch (q * q ^ (N + r)) q (N - r) := by
    have h := QseriesFormalization.PartI.Ch03.qPochhammer_split q (2 * N) (N + r) (by omega)
    simpa [show 2 * N - (N + r) = N - r by omega] using h
  apply mul_right_cancel₀ hden
  calc
    (qPochhammer (Qpow (b : ℤ)) N * gaussianBinom (Qpow (b : ℤ)) (2 * N) (N - r)) *
        (qPochhammer q (N - r) * qPochhammer q (N + r))
        = qPochhammer q N *
            (gaussianBinom q (2 * N) (N - r) *
              qPochhammer q (N - r) * qPochhammer q (N + r)) := by
          simp [q]
          ring
    _ = qPochhammer q N * qPochhammer q (2 * N) := by
          rw [hcenter]
    _ = (qPoch (q * q ^ (N - r)) q r *
          qPoch (q * q ^ (N + r)) q (N - r)) *
            (qPochhammer q (N - r) * qPochhammer q (N + r)) := by
          rw [hNsplit, h2split]
          ring

set_option maxHeartbeats 2000000 in
theorem lcoeff_qPoch_tail_pair_low_nat
    (b s t L₁ L₂ k : ℕ) (hst : s ≤ t) (hk : k < b * s) :
    lcoeff
        (qPoch (Qpow ((b * s : ℕ) : ℤ)) (Qpow (b : ℤ)) L₁ *
          qPoch (Qpow ((b * t : ℕ) : ℤ)) (Qpow (b : ℤ)) L₂)
        (k : ℤ) =
      if k = 0 then 1 else 0 := by
  let P₁ : ℚ⟦X⟧ := ∏ n ∈ Finset.range L₁, apFactorPS ℚ (b * s) b n
  let P₂ : ℚ⟦X⟧ := ∏ n ∈ Finset.range L₂, apFactorPS ℚ (b * t) b n
  rw [qPoch_Qpow_eq_coe_apFinitePS (b * s) b L₁,
    qPoch_Qpow_eq_coe_apFinitePS (b * t) b L₂]
  rw [← PowerSeries.coe_mul]
  change lcoeff ((P₁ * P₂ : ℚ⟦X⟧) : QLaurent) (k : ℤ) =
    if k = 0 then 1 else 0
  rw [lcoeff, LaurentSeries.coeff_coe_powerSeries]
  have hP₂ :
      PowerSeries.coeff k (P₁ * P₂) = PowerSeries.coeff k P₁ := by
    have h := PowerSeries.coeff_mul_prod_one_sub_of_lt_order
      (R := ℚ) (ι := ℕ) k (Finset.range L₂) P₁
        (fun n : ℕ => PowerSeries.X ^ (b * t + b * n))
    have horder :
        ∀ n ∈ Finset.range L₂,
          ↑k < (PowerSeries.X ^ (b * t + b * n) : ℚ⟦X⟧).order := by
      intro n _hn
      rw [PowerSeries.order_X_pow]
      norm_cast
      have hbs_le_bt : b * s ≤ b * t := Nat.mul_le_mul_left b hst
      omega
    simpa [P₂, apFactorPS] using h horder
  rw [hP₂]
  exact coeff_apFinitePS_eq_one_of_lt (b * s) b L₁ k hk

set_option maxHeartbeats 2000000 in
theorem lcoeff_qPochhammer_mul_gaussian_center_add_low_nat
    (b N r k : ℕ) (hb : 0 < b) (hr : r ≤ N)
    (hk : k < b * (N - r + 1)) :
    lcoeff
        (qPochhammer (Qpow (b : ℤ)) N *
          gaussianBinom (Qpow (b : ℤ)) (2 * N) (N + r))
        (k : ℤ) =
      if k = 0 then 1 else 0 := by
  rw [qPochhammer_mul_gaussian_center_add_eq_tail b N r hb hr]
  have hq₁ :
      Qpow (b : ℤ) * Qpow (b : ℤ) ^ (N - r) =
        Qpow ((b * (N - r + 1) : ℕ) : ℤ) := by
    rw [Qpow_pow_nat, Qpow_mul]
    congr 1
    norm_num [Nat.cast_mul, Nat.cast_add]
    ring
  have hq₂ :
      Qpow (b : ℤ) * Qpow (b : ℤ) ^ (N + r) =
        Qpow ((b * (N + r + 1) : ℕ) : ℤ) := by
    rw [Qpow_pow_nat, Qpow_mul]
    congr 1
    norm_num [Nat.cast_mul, Nat.cast_add]
    ring
  rw [hq₁, hq₂]
  exact lcoeff_qPoch_tail_pair_low_nat b (N - r + 1) (N + r + 1) r (N - r) k
    (by omega) hk

set_option maxHeartbeats 2000000 in
theorem lcoeff_qPochhammer_mul_gaussian_center_sub_low_nat
    (b N r k : ℕ) (hb : 0 < b) (hr : r ≤ N)
    (hk : k < b * (N - r + 1)) :
    lcoeff
        (qPochhammer (Qpow (b : ℤ)) N *
          gaussianBinom (Qpow (b : ℤ)) (2 * N) (N - r))
        (k : ℤ) =
      if k = 0 then 1 else 0 := by
  rw [qPochhammer_mul_gaussian_center_sub_eq_tail b N r hb hr]
  have hq₁ :
      Qpow (b : ℤ) * Qpow (b : ℤ) ^ (N - r) =
        Qpow ((b * (N - r + 1) : ℕ) : ℤ) := by
    rw [Qpow_pow_nat, Qpow_mul]
    congr 1
    norm_num [Nat.cast_mul, Nat.cast_add]
    ring
  have hq₂ :
      Qpow (b : ℤ) * Qpow (b : ℤ) ^ (N + r) =
        Qpow ((b * (N + r + 1) : ℕ) : ℤ) := by
    rw [Qpow_pow_nat, Qpow_mul]
    congr 1
    norm_num [Nat.cast_mul, Nat.cast_add]
    ring
  rw [hq₁, hq₂]
  exact lcoeff_qPoch_tail_pair_low_nat b (N - r + 1) (N + r + 1) r (N - r) k
    (by omega) hk

set_option maxHeartbeats 2000000 in
theorem lcoeff_qPochhammer_mul_gaussian_center_add_low_int
    (b N r : ℕ) (hb : 0 < b) (hr : r ≤ N) (t : ℤ)
    (ht : t < (b * (N - r + 1) : ℕ)) :
    lcoeff
        (qPochhammer (Qpow (b : ℤ)) N *
          gaussianBinom (Qpow (b : ℤ)) (2 * N) (N + r))
        t =
      if t = 0 then 1 else 0 := by
  by_cases htneg : t < 0
  · rw [qPochhammer_mul_gaussian_center_add_eq_tail b N r hb hr]
    have hq₁ :
        Qpow (b : ℤ) * Qpow (b : ℤ) ^ (N - r) =
          Qpow ((b * (N - r + 1) : ℕ) : ℤ) := by
      rw [Qpow_pow_nat, Qpow_mul]
      congr 1
      norm_num [Nat.cast_mul, Nat.cast_add]
      ring
    have hq₂ :
        Qpow (b : ℤ) * Qpow (b : ℤ) ^ (N + r) =
          Qpow ((b * (N + r + 1) : ℕ) : ℤ) := by
      rw [Qpow_pow_nat, Qpow_mul]
      congr 1
      norm_num [Nat.cast_mul, Nat.cast_add]
      ring
    rw [hq₁, hq₂, qPoch_Qpow_eq_coe_apFinitePS, qPoch_Qpow_eq_coe_apFinitePS]
    rw [← PowerSeries.coe_mul]
    rw [if_neg htneg.ne]
    change
        (((∏ x ∈ Finset.range r, apFactorPS ℚ (b * (N - r + 1)) b x) *
          (∏ x ∈ Finset.range (N - r), apFactorPS ℚ (b * (N + r + 1)) b x) :
            ℚ⟦X⟧) : QLaurent).coeff t = 0
    rw [PowerSeries.coeff_coe]
    simp [htneg]
  · have ht_nonneg : 0 ≤ t := by omega
    let k : ℕ := t.toNat
    have hkcast : (k : ℤ) = t := by
      dsimp [k]
      exact Int.toNat_of_nonneg ht_nonneg
    have hk : k < b * (N - r + 1) := by
      dsimp [k]
      omega
    have hnat := lcoeff_qPochhammer_mul_gaussian_center_add_low_nat b N r k hb hr hk
    rw [← hkcast]
    simpa using hnat

set_option maxHeartbeats 2000000 in
theorem lcoeff_qPochhammer_mul_gaussian_center_sub_low_int
    (b N r : ℕ) (hb : 0 < b) (hr : r ≤ N) (t : ℤ)
    (ht : t < (b * (N - r + 1) : ℕ)) :
    lcoeff
        (qPochhammer (Qpow (b : ℤ)) N *
          gaussianBinom (Qpow (b : ℤ)) (2 * N) (N - r))
        t =
      if t = 0 then 1 else 0 := by
  by_cases htneg : t < 0
  · rw [qPochhammer_mul_gaussian_center_sub_eq_tail b N r hb hr]
    have hq₁ :
        Qpow (b : ℤ) * Qpow (b : ℤ) ^ (N - r) =
          Qpow ((b * (N - r + 1) : ℕ) : ℤ) := by
      rw [Qpow_pow_nat, Qpow_mul]
      congr 1
      norm_num [Nat.cast_mul, Nat.cast_add]
      ring
    have hq₂ :
        Qpow (b : ℤ) * Qpow (b : ℤ) ^ (N + r) =
          Qpow ((b * (N + r + 1) : ℕ) : ℤ) := by
      rw [Qpow_pow_nat, Qpow_mul]
      congr 1
      norm_num [Nat.cast_mul, Nat.cast_add]
      ring
    rw [hq₁, hq₂, qPoch_Qpow_eq_coe_apFinitePS, qPoch_Qpow_eq_coe_apFinitePS]
    rw [← PowerSeries.coe_mul]
    rw [if_neg htneg.ne]
    change
        (((∏ x ∈ Finset.range r, apFactorPS ℚ (b * (N - r + 1)) b x) *
          (∏ x ∈ Finset.range (N - r), apFactorPS ℚ (b * (N + r + 1)) b x) :
            ℚ⟦X⟧) : QLaurent).coeff t = 0
    rw [PowerSeries.coeff_coe]
    simp [htneg]
  · have ht_nonneg : 0 ≤ t := by omega
    let k : ℕ := t.toNat
    have hkcast : (k : ℤ) = t := by
      dsimp [k]
      exact Int.toNat_of_nonneg ht_nonneg
    have hk : k < b * (N - r + 1) := by
      dsimp [k]
      omega
    have hnat := lcoeff_qPochhammer_mul_gaussian_center_sub_low_nat b N r k hb hr hk
    rw [← hkcast]
    simpa using hnat

set_option maxHeartbeats 2000000 in
noncomputable def jTripleFactorPS (R : Type*) [CommRing R] (A B n : ℕ) : R⟦X⟧ :=
  apFactorPS R B B n * apFactorPS R A B n * apFactorPS R (B - A) B n

set_option maxHeartbeats 2000000 in
noncomputable def jTripleProductInfPS (A B : ℕ) : ℚ⟦X⟧ :=
  qPochAPPS ℚ B B * qPochAPPS ℚ A B * qPochAPPS ℚ (B - A) B

set_option maxHeartbeats 2000000 in
theorem hasProd_jTripleFactorPS (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    HasProd (fun n : ℕ => jTripleFactorPS ℚ A B n)
      (jTripleProductInfPS A B) := by
  unfold jTripleFactorPS jTripleProductInfPS
  exact ((hasProd_qPochAPPS ℚ B B (by omega)).mul
    (hasProd_qPochAPPS ℚ A B (by omega))).mul
      (hasProd_qPochAPPS ℚ (B - A) B (by omega))

set_option maxHeartbeats 2000000 in
theorem partial_prod_jTripleFactorPS_coeff_stable
    (A B k N : ℕ) (hA : 0 < A) (hAB : A < B) (hN : k ≤ N) :
    PowerSeries.coeff k
        (∏ n ∈ Finset.range (N + 1), jTripleFactorPS ℚ A B n) =
      PowerSeries.coeff k
        (∏ n ∈ Finset.range N, jTripleFactorPS ℚ A B n) := by
  rw [Finset.prod_range_succ]
  change PowerSeries.coeff k
      ((∏ n ∈ Finset.range N, jTripleFactorPS ℚ A B n) *
        (apFactorPS ℚ B B N * apFactorPS ℚ A B N * apFactorPS ℚ (B - A) B N)) =
    PowerSeries.coeff k (∏ n ∈ Finset.range N, jTripleFactorPS ℚ A B n)
  let P : ℚ⟦X⟧ := ∏ n ∈ Finset.range N, jTripleFactorPS ℚ A B n
  have hBpos : 1 ≤ B := by omega
  have hN_le_BN : N ≤ B * N := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right N hBpos
  calc
    PowerSeries.coeff k
        (P * (apFactorPS ℚ B B N * apFactorPS ℚ A B N * apFactorPS ℚ (B - A) B N))
        = PowerSeries.coeff k
          (((P * apFactorPS ℚ B B N) * apFactorPS ℚ A B N) *
            apFactorPS ℚ (B - A) B N) := by
          ring_nf
    _ = PowerSeries.coeff k ((P * apFactorPS ℚ B B N) * apFactorPS ℚ A B N) :=
          coeff_mul_apFactorPS_eq_of_lt ℚ
            ((P * apFactorPS ℚ B B N) * apFactorPS ℚ A B N) k (B - A) B N
            (by omega)
    _ = PowerSeries.coeff k (P * apFactorPS ℚ B B N) :=
          coeff_mul_apFactorPS_eq_of_lt ℚ (P * apFactorPS ℚ B B N) k A B N
            (by omega)
    _ = PowerSeries.coeff k P :=
          coeff_mul_apFactorPS_eq_of_lt ℚ P k B B N (by omega)

set_option maxHeartbeats 2000000 in
theorem partial_prod_jTripleFactorPS_coeff_eq
    (A B k N M : ℕ) (hA : 0 < A) (hAB : A < B) (hkN : k ≤ N) (hNM : N ≤ M) :
    PowerSeries.coeff k
        (∏ n ∈ Finset.range M, jTripleFactorPS ℚ A B n) =
      PowerSeries.coeff k
        (∏ n ∈ Finset.range N, jTripleFactorPS ℚ A B n) := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ M _ ih =>
      rw [partial_prod_jTripleFactorPS_coeff_stable A B k M hA hAB (by omega), ih]

set_option maxHeartbeats 2000000 in
theorem coeff_jTripleProductInfPS_eq_coeff_partial
    (A B k : ℕ) (hA : 0 < A) (hAB : A < B) :
    (jTripleProductInfPS A B).coeff k =
      (∏ n ∈ Finset.range (k + 1), jTripleFactorPS ℚ A B n).coeff k := by
  have h_tendsto : Tendsto
      (fun N : ℕ => ∏ n ∈ Finset.range N, jTripleFactorPS ℚ A B n) atTop
      (𝓝 (jTripleProductInfPS A B)) :=
    (hasProd_jTripleFactorPS A B hA hAB).tendsto_prod_nat
  have h_coeff_tendsto : Tendsto
      (fun N : ℕ => PowerSeries.coeff k
        (∏ n ∈ Finset.range N, jTripleFactorPS ℚ A B n)) atTop
      (𝓝 (PowerSeries.coeff k (jTripleProductInfPS A B))) :=
    ((PowerSeries.WithPiTopology.continuous_coeff ℚ k).tendsto _).comp h_tendsto
  have h_const_tendsto : Tendsto
      (fun N : ℕ => PowerSeries.coeff k
        (∏ n ∈ Finset.range N, jTripleFactorPS ℚ A B n)) atTop
      (𝓝 (PowerSeries.coeff k
        (∏ n ∈ Finset.range (k + 1), jTripleFactorPS ℚ A B n))) := by
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    exact ⟨k + 1, fun N hN =>
      (partial_prod_jTripleFactorPS_coeff_eq A B k (k + 1) N hA hAB (by omega) hN).symm⟩
  exact tendsto_nhds_unique h_coeff_tendsto h_const_tendsto

set_option maxHeartbeats 2000000 in
theorem jExpTwice_pos_of_ne_zero_of_pos_lt (a b n : ℤ)
    (ha : 0 < a) (hab : a < b) (hn : n ≠ 0) :
    0 < jExpTwice a b n := by
  have hb : 0 < b := by omega
  unfold jExpTwice
  by_cases hnpos : 0 < n
  · have hfac : 0 < b * (n - 1) + 2 * a := by
      have hn1 : 0 ≤ n - 1 := by omega
      nlinarith [mul_nonneg (by omega : 0 ≤ b) hn1]
    have hmul : 0 < n * (b * (n - 1) + 2 * a) := mul_pos hnpos hfac
    nlinarith
  · have hnneg : n < 0 := by omega
    have hfac : b * (n - 1) + 2 * a < 0 := by
      have hnle : n - 1 ≤ -2 := by omega
      nlinarith [mul_le_mul_of_nonneg_left hnle (by omega : 0 ≤ b)]
    have hmul : 0 < n * (b * (n - 1) + 2 * a) := mul_pos_of_neg_of_neg hnneg hfac
    nlinarith

set_option maxHeartbeats 2000000 in
theorem abs_le_jExp_of_pos_lt (a b n : ℤ) (ha : 0 < a) (hab : a < b) :
    |n| ≤ jExp a b n := by
  have hb : 0 < b := by omega
  have htw := two_mul_jExp a b n
  by_cases hnneg : n < 0
  · have hspos : 0 < -n := by omega
    have hrewrite :
        jExpTwice a b n =
          b * (-n) * ((-n) - 1) + 2 * (b - a) * (-n) := by
      unfold jExpTwice
      ring
    have hprod_nonneg : 0 ≤ b * (-n) * ((-n) - 1) := by
      have hsnonneg : 0 ≤ -n := by omega
      have hs1nonneg : 0 ≤ (-n) - 1 := by omega
      nlinarith [mul_nonneg hsnonneg hs1nonneg]
    have hba : 1 ≤ b - a := by omega
    have hmain : 2 * (-n) ≤ jExpTwice a b n := by
      rw [hrewrite]
      nlinarith
    have habs : |n| = -n := abs_of_neg hnneg
    nlinarith
  · have hnnonneg : 0 ≤ n := by omega
    have hn1nonneg : 0 ≤ n - 1 ∨ n = 0 := by omega
    have hprod_nonneg : 0 ≤ b * n * (n - 1) := by
      by_cases hn0 : n = 0
      · subst hn0
        simp
      · have hnpos : 0 < n := by omega
        have hn1 : 0 ≤ n - 1 := by omega
        nlinarith [mul_nonneg hnnonneg hn1]
    have ha1 : 1 ≤ a := by omega
    have hmain : 2 * n ≤ jExpTwice a b n := by
      unfold jExpTwice
      nlinarith
    have habs : |n| = n := abs_of_nonneg hnnonneg
    nlinarith

set_option maxHeartbeats 2000000 in
theorem jExp_nonneg_of_pos_lt (a b n : ℤ) (ha : 0 < a) (hab : a < b) :
    0 ≤ jExp a b n := by
  exact le_trans (abs_nonneg n) (abs_le_jExp_of_pos_lt a b n ha hab)

set_option maxHeartbeats 2000000 in
private theorem degree_sub_lt_center_start
    (A B d r : ℕ) (hA : 0 < A) (hAB : A < B) (hr : r ≤ d + 1)
    (n : ℤ) (hnabs : |n| = (r : ℤ)) :
    (d : ℤ) - jExp (A : ℤ) (B : ℤ) n <
      (B * (d + 1 - r + 1) : ℕ) := by
  have hB1 : 1 ≤ B := by omega
  have hstart_ge :
      d + 1 - r + 1 ≤ B * (d + 1 - r + 1) := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right (d + 1 - r + 1) hB1
  have hbase : (d : ℤ) - (r : ℤ) < (B * (d + 1 - r + 1) : ℕ) := by
    omega
  have hexp_ge : (r : ℤ) ≤ jExp (A : ℤ) (B : ℤ) n := by
    rw [← hnabs]
    exact abs_le_jExp_of_pos_lt (A : ℤ) (B : ℤ) n (by omega) (by omega)
  omega

set_option maxHeartbeats 2000000 in
theorem lcoeff_center_add_mul_jTerm_eq_of_succ_degree
    (A B d r : ℕ) (hA : 0 < A) (hAB : A < B) (hr : r ≤ d + 1) :
    lcoeff
        ((qPochhammer (Qpow (B : ℤ)) (d + 1) *
            gaussianBinom (Qpow (B : ℤ)) (2 * (d + 1)) ((d + 1) + r)) *
          jTermLaurent (A : ℤ) (B : ℤ) (r : ℤ))
        (d : ℤ) =
      if jExp (A : ℤ) (B : ℤ) (r : ℤ) = (d : ℤ) then
        negOnePowIntQ (r : ℤ) else 0 := by
  rw [lcoeff_mul_jTermLaurent]
  have hlow := degree_sub_lt_center_start A B d r hA hAB hr (r : ℤ) (by
    rw [abs_of_nonneg]
    exact Int.natCast_nonneg r)
  have hcorr := lcoeff_qPochhammer_mul_gaussian_center_add_low_int
    B (d + 1) r (by omega : 0 < B) hr
    ((d : ℤ) - jExp (A : ℤ) (B : ℤ) (r : ℤ)) hlow
  rw [hcorr]
  by_cases heq : jExp (A : ℤ) (B : ℤ) (r : ℤ) = (d : ℤ)
  · simp [heq]
  · have htne : (d : ℤ) - jExp (A : ℤ) (B : ℤ) (r : ℤ) ≠ 0 := by omega
    simp [heq, htne]

set_option maxHeartbeats 2000000 in
theorem lcoeff_center_sub_mul_jTerm_eq_of_succ_degree
    (A B d r : ℕ) (hA : 0 < A) (hAB : A < B) (hr : r ≤ d + 1) :
    lcoeff
        ((qPochhammer (Qpow (B : ℤ)) (d + 1) *
            gaussianBinom (Qpow (B : ℤ)) (2 * (d + 1)) ((d + 1) - r)) *
          jTermLaurent (A : ℤ) (B : ℤ) (-(r : ℤ)))
        (d : ℤ) =
      if jExp (A : ℤ) (B : ℤ) (-(r : ℤ)) = (d : ℤ) then
        negOnePowIntQ (-(r : ℤ)) else 0 := by
  rw [lcoeff_mul_jTermLaurent]
  have hlow := degree_sub_lt_center_start A B d r hA hAB hr (-(r : ℤ)) (by
    rw [abs_of_nonpos]
    · simp
    · exact neg_nonpos.mpr (Int.natCast_nonneg r))
  have hcorr := lcoeff_qPochhammer_mul_gaussian_center_sub_low_int
    B (d + 1) r (by omega : 0 < B) hr
    ((d : ℤ) - jExp (A : ℤ) (B : ℤ) (-(r : ℤ))) hlow
  rw [hcorr]
  by_cases heq : jExp (A : ℤ) (B : ℤ) (-(r : ℤ)) = (d : ℤ)
  · simp [heq]
  · have htne : (d : ℤ) - jExp (A : ℤ) (B : ℤ) (-(r : ℤ)) ≠ 0 := by omega
    simp [heq, htne]

set_option maxHeartbeats 2000000 in
theorem sum_range_center_eq_sum_Icc {M : Type*} [AddCommMonoid M]
    (F : ℤ → M) (N : ℕ) :
    (∑ k ∈ Finset.range (2 * N + 1), F ((k : ℤ) - (N : ℤ))) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), F n := by
  symm
  refine Finset.sum_bij' (fun n _ => (n + (N : ℤ)).toNat)
    (fun k _ => (k : ℤ) - (N : ℤ)) ?to_mem ?from_mem ?left_inv ?right_inv ?terms
  · intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_range]
    have hnonneg : 0 ≤ n + (N : ℤ) := by omega
    have hcast : (((n + (N : ℤ)).toNat : ℕ) : ℤ) = n + (N : ℤ) :=
      Int.toNat_of_nonneg hnonneg
    have hltz : (((n + (N : ℤ)).toNat : ℕ) : ℤ) < (2 * N + 1 : ℕ) := by
      rw [hcast]
      norm_num
      omega
    exact_mod_cast hltz
  · intro k hk
    rw [Finset.mem_range] at hk
    have hkz : (k : ℤ) < (2 * N + 1 : ℕ) := by
      exact_mod_cast hk
    rw [Finset.mem_Icc]
    constructor
    · change -(N : ℤ) ≤ (k : ℤ) - (N : ℤ)
      omega
    · change (k : ℤ) - (N : ℤ) ≤ (N : ℤ)
      omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    have hnonneg : 0 ≤ n + (N : ℤ) := by omega
    have hcast : (((n + (N : ℤ)).toNat : ℕ) : ℤ) = n + (N : ℤ) :=
      Int.toNat_of_nonneg hnonneg
    change (((n + (N : ℤ)).toNat : ℤ) - (N : ℤ)) = n
    rw [hcast]
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    have hnonneg : 0 ≤ (k : ℤ) - (N : ℤ) + (N : ℤ) := by omega
    have hcast :
        ((((k : ℤ) - (N : ℤ) + (N : ℤ)).toNat : ℕ) : ℤ) =
          (k : ℤ) - (N : ℤ) + (N : ℤ) :=
      Int.toNat_of_nonneg hnonneg
    apply Nat.cast_injective (R := ℤ)
    rw [hcast]
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    have hnonneg : 0 ≤ n + (N : ℤ) := by omega
    have hcast : (((n + (N : ℤ)).toNat : ℕ) : ℤ) = n + (N : ℤ) :=
      Int.toNat_of_nonneg hnonneg
    congr 1
    rw [hcast]
    omega

set_option maxHeartbeats 2000000 in
theorem jCoeff_eq_sum_Icc_succ_degree (A B d : ℕ) (hA : 0 < A) (hAB : A < B) :
    jCoeff (A : ℤ) (B : ℤ) (d : ℤ) =
      ∑ n ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ),
        if jExp (A : ℤ) (B : ℤ) n = (d : ℤ) then negOnePowIntQ n else 0 := by
  let W : ℤ := max (jCoeffWindow (A : ℤ) (B : ℤ) (d : ℤ)) (d + 1 : ℤ)
  have hW : jCoeffWindow (A : ℤ) (B : ℤ) (d : ℤ) ≤ W := by
    dsimp [W]
    exact le_max_left _ _
  have hNleW : (d + 1 : ℤ) ≤ W := by
    dsimp [W]
    exact le_max_right _ _
  rw [jCoeff_eq_sum_Icc_of_window_le (A : ℤ) (B : ℤ) (d : ℤ) W (by omega) hW]
  let S : Finset ℤ := Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ)
  let T : Finset ℤ := Finset.Icc (-W) W
  have hSsubT : S ⊆ T := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    constructor <;> omega
  symm
  refine Finset.sum_subset hSsubT ?_
  intro n hnT hnS
  rw [Finset.mem_Icc] at hnT
  by_cases hroot : jExp (A : ℤ) (B : ℤ) n = (d : ℤ)
  · have habs := abs_le_jExp_of_pos_lt (A : ℤ) (B : ℤ) n (by omega) (by omega)
    have hn_abs_le : |n| ≤ (d : ℤ) := by omega
    exfalso
    apply hnS
    rw [Finset.mem_Icc]
    have hn_le : n ≤ (d : ℤ) := le_trans (le_abs_self n) hn_abs_le
    have hneg_le : -(d : ℤ) ≤ n := by
      have h := neg_abs_le n
      omega
    constructor <;> omega
  · simp [hroot]

set_option maxHeartbeats 2000000 in
theorem lcoeff_jTripleProductPartialLaurent_eq_jCoeff_succ_degree
    (A B d : ℕ) (hA : 0 < A) (hAB : A < B) :
    lcoeff (jTripleProductPartialLaurent (A : ℤ) (B : ℤ) (d + 1)) (d : ℤ) =
      jCoeff (A : ℤ) (B : ℤ) (d : ℤ) := by
  let N : ℕ := d + 1
  have hsum :
      lcoeff (jTripleProductPartialLaurent (A : ℤ) (B : ℤ) N) (d : ℤ) =
        ∑ k ∈ Finset.range (2 * N + 1),
          lcoeff
            (qPochhammer (Qpow (B : ℤ)) N *
              (gaussianBinom (Qpow (B : ℤ)) (2 * N) k *
                jTermLaurent (A : ℤ) (B : ℤ) ((k : ℤ) - (N : ℤ))))
            (d : ℤ) := by
    rw [jTripleProductPartialLaurent_eq_qPochhammer_mul_finiteJTPRHS,
      finiteJTPRHS_Qpow_eq_natSum_jTerm]
    rw [QseriesFormalization.PartI.Ch03.natSum_eq_sum_range]
    simp only [Finset.mul_sum]
    simp [lcoeff]
  rw [hsum]
  have hterms :
      (∑ k ∈ Finset.range (2 * N + 1),
          lcoeff
            (qPochhammer (Qpow (B : ℤ)) N *
              (gaussianBinom (Qpow (B : ℤ)) (2 * N) k *
                jTermLaurent (A : ℤ) (B : ℤ) ((k : ℤ) - (N : ℤ))))
            (d : ℤ)) =
        ∑ k ∈ Finset.range (2 * N + 1),
          if jExp (A : ℤ) (B : ℤ) ((k : ℤ) - (N : ℤ)) = (d : ℤ) then
            negOnePowIntQ ((k : ℤ) - (N : ℤ)) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_le : k ≤ 2 * N := by omega
    by_cases hNk : N ≤ k
    · let r : ℕ := k - N
      have hr : r ≤ d + 1 := by
        dsimp [r, N]
        omega
      have hk_eq : k = N + r := by
        dsimp [r]
        omega
      have hn_eq : (k : ℤ) - (N : ℤ) = (r : ℤ) := by
        dsimp [r]
        omega
      subst N
      have hn_r : ((d + 1 + r : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ) = (r : ℤ) := by
        omega
      rw [hk_eq, hn_r]
      rw [show qPochhammer (Qpow (B : ℤ)) (d + 1) *
          (gaussianBinom (Qpow (B : ℤ)) (2 * (d + 1)) ((d + 1) + r) *
            jTermLaurent (A : ℤ) (B : ℤ) (r : ℤ)) =
          (qPochhammer (Qpow (B : ℤ)) (d + 1) *
            gaussianBinom (Qpow (B : ℤ)) (2 * (d + 1)) ((d + 1) + r)) *
              jTermLaurent (A : ℤ) (B : ℤ) (r : ℤ) by ring]
      exact lcoeff_center_add_mul_jTerm_eq_of_succ_degree A B d r hA hAB hr
    · let r : ℕ := N - k
      have hr : r ≤ d + 1 := by
        dsimp [r, N]
        omega
      have hk_eq : k = N - r := by
        dsimp [r]
        omega
      have hn_eq : (k : ℤ) - (N : ℤ) = -(r : ℤ) := by
        dsimp [r]
        omega
      subst N
      have hn_r : ((d + 1 - r : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ) = -(r : ℤ) := by
        omega
      rw [hk_eq, hn_r]
      rw [show qPochhammer (Qpow (B : ℤ)) (d + 1) *
          (gaussianBinom (Qpow (B : ℤ)) (2 * (d + 1)) ((d + 1) - r) *
            jTermLaurent (A : ℤ) (B : ℤ) (-(r : ℤ))) =
          (qPochhammer (Qpow (B : ℤ)) (d + 1) *
            gaussianBinom (Qpow (B : ℤ)) (2 * (d + 1)) ((d + 1) - r)) *
              jTermLaurent (A : ℤ) (B : ℤ) (-(r : ℤ)) by ring]
      exact lcoeff_center_sub_mul_jTerm_eq_of_succ_degree A B d r hA hAB hr
  rw [hterms]
  rw [sum_range_center_eq_sum_Icc
    (fun n : ℤ =>
      if jExp (A : ℤ) (B : ℤ) n = (d : ℤ) then negOnePowIntQ n else 0) N]
  dsimp [N]
  exact (jCoeff_eq_sum_Icc_succ_degree A B d hA hAB).symm

set_option maxHeartbeats 2000000 in
theorem jTripleProductPartialLaurent_eq_coe_partial_jTripleFactorPS
    (A B N : ℕ) (hAB : A < B) :
    jTripleProductPartialLaurent (A : ℤ) (B : ℤ) N =
      ((∏ n ∈ Finset.range N, jTripleFactorPS ℚ A B n : ℚ⟦X⟧) : QLaurent) := by
  unfold jTripleProductPartialLaurent jFiniteProductLaurent
  have hsub : Qpow ((B : ℤ) - (A : ℤ)) = Qpow ((B - A : ℕ) : ℤ) := by
    congr 1
    omega
  rw [hsub]
  rw [qPochhammer_Qpow_eq_coe_apFinitePS B N,
    qPoch_Qpow_eq_coe_apFinitePS A B N,
    qPoch_Qpow_eq_coe_apFinitePS (B - A) B N]
  rw [← PowerSeries.coe_mul, ← PowerSeries.coe_mul]
  congr 1
  simp [jTripleFactorPS, Finset.prod_mul_distrib, mul_assoc]

set_option maxHeartbeats 2000000 in
theorem jCoeff_eq_zero_of_neg_of_pos_lt
    (A B : ℕ) (hA : 0 < A) (hAB : A < B) {e : ℤ} (he : e < 0) :
    jCoeff (A : ℤ) (B : ℤ) e = 0 := by
  rw [jCoeff_eq_window_sum (A : ℤ) (B : ℤ) e (by omega)]
  refine Finset.sum_eq_zero ?_
  intro n _hn
  by_cases hroot : jExp (A : ℤ) (B : ℤ) n = e
  · have hnonneg := jExp_nonneg_of_pos_lt (A : ℤ) (B : ℤ) n (by omega) (by omega)
    omega
  · simp [hroot]

set_option maxHeartbeats 2000000 in
theorem jLaurent_nat_eq_jTripleProductInfPS
    (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    jLaurent (A : ℤ) (B : ℤ) =
      ((jTripleProductInfPS A B : ℚ⟦X⟧) : QLaurent) := by
  ext e
  change lcoeff (jLaurent (A : ℤ) (B : ℤ)) e =
    lcoeff ((jTripleProductInfPS A B : ℚ⟦X⟧) : QLaurent) e
  by_cases he : e < 0
  · rw [coeff_jLaurent, jCoeff_eq_zero_of_neg_of_pos_lt A B hA hAB he]
    rw [lcoeff, PowerSeries.coeff_coe]
    simp [he]
  · have he_nonneg : 0 ≤ e := by omega
    let d : ℕ := e.toNat
    have hd : (d : ℤ) = e := by
      dsimp [d]
      exact Int.toNat_of_nonneg he_nonneg
    rw [← hd]
    calc
      lcoeff (jLaurent (A : ℤ) (B : ℤ)) (d : ℤ)
          = jCoeff (A : ℤ) (B : ℤ) (d : ℤ) := by
              rw [coeff_jLaurent]
      _ = lcoeff (jTripleProductPartialLaurent (A : ℤ) (B : ℤ) (d + 1)) (d : ℤ) := by
              exact (lcoeff_jTripleProductPartialLaurent_eq_jCoeff_succ_degree A B d hA hAB).symm
      _ = lcoeff (((∏ n ∈ Finset.range (d + 1), jTripleFactorPS ℚ A B n : ℚ⟦X⟧) :
            QLaurent)) (d : ℤ) := by
              rw [jTripleProductPartialLaurent_eq_coe_partial_jTripleFactorPS A B (d + 1) hAB]
      _ = PowerSeries.coeff d
            (∏ n ∈ Finset.range (d + 1), jTripleFactorPS ℚ A B n) := by
              rw [lcoeff, LaurentSeries.coeff_coe_powerSeries]
      _ = PowerSeries.coeff d (jTripleProductInfPS A B) := by
              exact (coeff_jTripleProductInfPS_eq_coeff_partial A B d hA hAB).symm
      _ = lcoeff ((jTripleProductInfPS A B : ℚ⟦X⟧) : QLaurent) (d : ℤ) := by
              rw [lcoeff, LaurentSeries.coeff_coe_powerSeries]

set_option maxHeartbeats 2000000 in
theorem jLaurent_eq_tripleProductInf (a b : ℤ) (ha : 0 < a) (hab : a < b) :
    jLaurent a b =
      ((qPochAPPS ℚ b.toNat b.toNat : ℚ⟦X⟧) : QLaurent) *
        ((qPochAPPS ℚ a.toNat b.toNat : ℚ⟦X⟧) : QLaurent) *
          ((qPochAPPS ℚ (b - a).toNat b.toNat : ℚ⟦X⟧) : QLaurent) := by
  let A : ℕ := a.toNat
  let B : ℕ := b.toNat
  have hA : 0 < A := by
    dsimp [A]
    omega
  have hAB : A < B := by
    dsimp [A, B]
    omega
  have hAcast : (A : ℤ) = a := by
    dsimp [A]
    omega
  have hBcast : (B : ℤ) = b := by
    dsimp [B]
    omega
  have hsub : B - A = (b - a).toNat := by
    dsimp [A, B]
    omega
  have hnat := jLaurent_nat_eq_jTripleProductInfPS A B hA hAB
  rw [← hAcast, ← hBcast]
  rw [hnat]
  unfold jTripleProductInfPS
  rw [PowerSeries.coe_mul, PowerSeries.coe_mul]
  rw [show ((B : ℤ).toNat) = B by omega,
    show ((A : ℤ).toNat) = A by omega,
    show (((B : ℤ) - (A : ℤ)).toNat) = B - A by omega]


end
end LTSScratch.Chan

-- Source section: ChanFormalDeriv
/-!
# Chapter 15 formal logarithmic derivative infrastructure

This file packages the formal derivative and Euler theta operator used in the
Chan §15 logarithmic-derivative route.
-/

namespace QseriesFormalization
namespace Pending
namespace Ch15FormalDeriv

open PowerSeries
open scoped PowerSeries

variable {R : Type*}

/- Formal derivative on one-variable formal power series.  This is Mathlib's
`PowerSeries.derivative`, exposed under the name used in the Chapter 15 notes. -/
set_option maxHeartbeats 2000000 in
noncomputable abbrev formalDeriv [CommSemiring R] (f : R⟦X⟧) : R⟦X⟧ :=
  d⁄dX R f

set_option maxHeartbeats 2000000 in
@[simp] theorem coeff_formalDeriv [CommSemiring R] (f : R⟦X⟧) (n : ℕ) :
    (formalDeriv f).coeff n = f.coeff (n + 1) * (n + 1 : R) := by
  exact PowerSeries.coeff_derivative f n

/- Euler's theta operator `X d/dX`. -/
set_option maxHeartbeats 2000000 in
noncomputable def thetaOp [CommSemiring R] (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.X * formalDeriv f

set_option maxHeartbeats 2000000 in
@[simp] theorem coeff_zero_thetaOp [CommSemiring R] (f : R⟦X⟧) :
    (thetaOp f).coeff 0 = 0 := by
  simp [thetaOp]

set_option maxHeartbeats 2000000 in
@[simp] theorem coeff_thetaOp [CommSemiring R] (f : R⟦X⟧) (n : ℕ) :
    (thetaOp f).coeff n = f.coeff n * (n : R) := by
  cases n with
  | zero =>
      simp
  | succ n =>
      simp [thetaOp, Nat.cast_add, Nat.cast_one]

set_option maxHeartbeats 2000000 in
@[simp] theorem thetaOp_zero [CommSemiring R] :
    thetaOp (0 : R⟦X⟧) = 0 := by
  simp [thetaOp, formalDeriv]

set_option maxHeartbeats 2000000 in
@[simp] theorem thetaOp_one [CommSemiring R] :
    thetaOp (1 : R⟦X⟧) = 0 := by
  simp [thetaOp, formalDeriv]

set_option maxHeartbeats 2000000 in
@[simp] theorem thetaOp_C [CommSemiring R] (r : R) :
    thetaOp (PowerSeries.C r) = 0 := by
  simp [thetaOp, formalDeriv]

set_option maxHeartbeats 2000000 in
@[simp] theorem thetaOp_X [CommSemiring R] :
    thetaOp (PowerSeries.X : R⟦X⟧) = PowerSeries.X := by
  simp [thetaOp, formalDeriv]

set_option maxHeartbeats 2000000 in
theorem thetaOp_add [CommSemiring R] (f g : R⟦X⟧) :
    thetaOp (f + g) = thetaOp f + thetaOp g := by
  unfold thetaOp formalDeriv
  rw [map_add]
  ring

set_option maxHeartbeats 2000000 in
theorem thetaOp_sub [CommRing R] (f g : R⟦X⟧) :
    thetaOp (f - g) = thetaOp f - thetaOp g := by
  unfold thetaOp formalDeriv
  rw [map_sub]
  ring

set_option maxHeartbeats 2000000 in
@[simp] theorem thetaOp_neg [CommRing R] (f : R⟦X⟧) :
    thetaOp (-f) = -thetaOp f := by
  unfold thetaOp formalDeriv
  rw [map_neg]
  ring

/- Euler's theta operator is a derivation. -/
set_option maxHeartbeats 2000000 in
theorem thetaOp_mul [CommSemiring R] (f g : R⟦X⟧) :
    thetaOp (f * g) = f * thetaOp g + g * thetaOp f := by
  unfold thetaOp formalDeriv
  rw [Derivation.leibniz]
  simp [smul_eq_mul]
  ring

set_option maxHeartbeats 2000000 in
theorem thetaOp_C_mul [CommSemiring R] (r : R) (f : R⟦X⟧) :
    thetaOp (PowerSeries.C r * f) = PowerSeries.C r * thetaOp f := by
  rw [thetaOp_mul, thetaOp_C]
  ring

set_option maxHeartbeats 2000000 in
theorem thetaOp_X_mul [CommSemiring R] (f : R⟦X⟧) :
    thetaOp (PowerSeries.X * f) = PowerSeries.X * f + PowerSeries.X * thetaOp f := by
  rw [thetaOp_mul, thetaOp_X]
  ring

set_option maxHeartbeats 2000000 in
theorem thetaOp_pow [CommSemiring R] (f : R⟦X⟧) (n : ℕ) :
    thetaOp (f ^ n) = (n : R⟦X⟧) * f ^ (n - 1) * thetaOp f := by
  unfold thetaOp formalDeriv
  rw [Derivation.leibniz_pow]
  simp [nsmul_eq_mul, smul_eq_mul]
  ring


end Ch15FormalDeriv
end Pending
end QseriesFormalization

-- Source section: ChanAPLog
namespace LTSScratch.Chan
open Filter PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology
open QseriesFormalization.Pending.JTPFormalPSPentagonal
open QseriesFormalization.Pending.Ch15FormalDeriv
noncomputable section
set_option maxHeartbeats 2000000 in
noncomputable def divisorGeomPSLocal (R : Type*) [CommRing R] (d : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n => if d ∣ n ∧ 0 < n then (1 : R) else 0

set_option maxHeartbeats 2000000 in
@[simp] theorem coeff_divisorGeomPSLocal (R : Type*) [CommRing R] (d n : ℕ) :
    (divisorGeomPSLocal R d).coeff n = if d ∣ n ∧ 0 < n then (1 : R) else 0 := by
  simp [divisorGeomPSLocal]

set_option maxHeartbeats 2000000 in
private theorem coeff_X_pow_mul_eq_zero_of_lt_local (R : Type*) [CommRing R]
    (G : R⟦X⟧) {d n : ℕ} (hnd : n < d) :
    (PowerSeries.X ^ d * G).coeff n = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [PowerSeries.coeff_X_pow]
  split_ifs with hx1
  · have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    omega
  · simp

set_option maxHeartbeats 2000000 in
private theorem coeff_X_pow_mul_cases_local (R : Type*) [CommRing R]
    (G : R⟦X⟧) (d n : ℕ) :
    (PowerSeries.X ^ d * G).coeff n = if d ≤ n then G.coeff (n - d) else 0 := by
  by_cases hdn : d ≤ n
  · have h := PowerSeries.coeff_X_pow_mul G d (n - d)
    rw [if_pos hdn]
    simpa [Nat.sub_add_cancel hdn, Nat.add_comm] using h
  · rw [if_neg hdn]
    exact coeff_X_pow_mul_eq_zero_of_lt_local R G (Nat.lt_of_not_ge hdn)

set_option maxHeartbeats 2000000 in
theorem one_sub_X_pow_mul_divisorGeomPSLocal
    (R : Type*) [CommRing R] {d : ℕ} (hd : 0 < d) :
    ((1 : R⟦X⟧) - PowerSeries.X ^ d) * divisorGeomPSLocal R d =
      PowerSeries.X ^ d := by
  ext n
  rw [sub_mul]
  simp only [map_sub]
  rw [coeff_X_pow_mul_cases_local R (divisorGeomPSLocal R d) d n]
  rw [PowerSeries.coeff_X_pow]
  by_cases hn0 : n = 0
  · subst n
    have hz : ¬ 0 = d := by omega
    simp [hz]
  by_cases hdn : d ≤ n
  · rw [if_pos hdn]
    by_cases hnd : n = d
    · subst n
      simp [hd]
    · have hlt : d < n := lt_of_le_of_ne hdn (Ne.symm hnd)
      have hn_minus_pos : 0 < n - d := Nat.sub_pos_of_lt hlt
      by_cases hdiv : d ∣ n
      · have hdiv_sub : d ∣ n - d := by
          rcases hdiv with ⟨a, ha⟩
          have ha_pos : 0 < a := by
            by_contra haz
            have ha0 : a = 0 := Nat.eq_zero_of_not_pos haz
            simp [ha0] at ha
            omega
          refine ⟨a - 1, ?_⟩
          calc
            n - d = d * a - d := by rw [ha]
            _ = d * a - d * 1 := by simp
            _ = d * (a - 1) := by rw [← Nat.mul_sub_left_distrib]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        simp [hdiv, hdiv_sub, hn_minus_pos, hnpos, hnd]
      · have hdiv_sub_false : ¬ d ∣ n - d := by
          intro hs
          apply hdiv
          rcases hs with ⟨a, ha⟩
          refine ⟨a + 1, ?_⟩
          calc
            n = (n - d) + d := (Nat.sub_add_cancel hdn).symm
            _ = d * a + d := by rw [ha]
            _ = d * (a + 1) := by ring
        simp [hdiv, hdiv_sub_false, hn_minus_pos, hnd]
  · rw [if_neg hdn]
    have hx : ¬ (d ∣ n ∧ 0 < n) := by
      intro h
      exact hdn (Nat.le_of_dvd h.2 h.1)
    have hne : ¬ n = d := by omega
    simp [hx, hne]

set_option maxHeartbeats 2000000 in
theorem thetaOp_X_pow_local (R : Type*) [CommRing R] (d : ℕ) :
    thetaOp (PowerSeries.X ^ d : R⟦X⟧) =
      PowerSeries.C (d : R) * PowerSeries.X ^ d := by
  ext n
  rw [coeff_thetaOp, PowerSeries.coeff_C_mul]
  rw [PowerSeries.coeff_X_pow]
  split_ifs with h <;> subst_vars <;> simp

set_option maxHeartbeats 2000000 in
theorem thetaOp_one_sub_X_pow_local (R : Type*) [CommRing R] (d : ℕ) :
    thetaOp ((1 : R⟦X⟧) - PowerSeries.X ^ d) =
      -PowerSeries.C (d : R) * PowerSeries.X ^ d := by
  rw [thetaOp_sub, thetaOp_one, thetaOp_X_pow_local]
  ring

set_option maxHeartbeats 2000000 in
noncomputable def qPochAPFinitePS (R : Type*) [CommRing R]
    (r m N : ℕ) : R⟦X⟧ :=
  ∏ n ∈ Finset.range N, apFactorPS R r m n

set_option maxHeartbeats 2000000 in
noncomputable def apDivisorSigmaFinitePS (R : Type*) [CommRing R]
    (r m N : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range N,
      if r + m * k ∣ n ∧ 0 < n then ((r + m * k : ℕ) : R) else 0

set_option maxHeartbeats 2000000 in
noncomputable def apDivisorSigmaPS (R : Type*) [CommRing R]
    (r m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1),
      if r + m * k ∣ n ∧ 0 < n then ((r + m * k : ℕ) : R) else 0

set_option maxHeartbeats 2000000 in
@[simp] theorem coeff_apDivisorSigmaFinitePS (R : Type*) [CommRing R]
    (r m N n : ℕ) :
    (apDivisorSigmaFinitePS R r m N).coeff n =
      ∑ k ∈ Finset.range N,
        if r + m * k ∣ n ∧ 0 < n then ((r + m * k : ℕ) : R) else 0 := by
  simp [apDivisorSigmaFinitePS]

set_option maxHeartbeats 2000000 in
@[simp] theorem coeff_apDivisorSigmaPS (R : Type*) [CommRing R]
    (r m n : ℕ) :
    (apDivisorSigmaPS R r m).coeff n =
      ∑ k ∈ Finset.range (n + 1),
        if r + m * k ∣ n ∧ 0 < n then ((r + m * k : ℕ) : R) else 0 := by
  simp [apDivisorSigmaPS]

set_option maxHeartbeats 2000000 in
@[simp] theorem coeff_zero_apDivisorSigmaPS (R : Type*) [CommRing R] (r m : ℕ) :
    (apDivisorSigmaPS R r m).coeff 0 = 0 := by
  simp [apDivisorSigmaPS]

set_option maxHeartbeats 2000000 in
@[simp] theorem constantCoeff_apDivisorSigmaPS (R : Type*) [CommRing R] (r m : ℕ) :
    PowerSeries.constantCoeff (apDivisorSigmaPS R r m) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_zero_apDivisorSigmaPS R r m

set_option maxHeartbeats 2000000 in
theorem qPochAPFinitePS_succ (R : Type*) [CommRing R] (r m N : ℕ) :
    qPochAPFinitePS R r m (N + 1) =
      qPochAPFinitePS R r m N * apFactorPS R r m N := by
  simp [qPochAPFinitePS, Finset.prod_range_succ]

set_option maxHeartbeats 2000000 in
theorem apDivisorSigmaFinitePS_succ (R : Type*) [CommRing R] (r m N : ℕ) :
    apDivisorSigmaFinitePS R r m (N + 1) =
      apDivisorSigmaFinitePS R r m N +
        PowerSeries.C (((r + m * N : ℕ) : R)) *
          divisorGeomPSLocal R (r + m * N) := by
  ext n
  rw [map_add, PowerSeries.coeff_C_mul, coeff_apDivisorSigmaFinitePS,
    coeff_apDivisorSigmaFinitePS,
    coeff_divisorGeomPSLocal]
  rw [Finset.sum_range_succ]
  by_cases h : r + m * N ∣ n ∧ 0 < n <;> simp [h]

set_option maxHeartbeats 2000000 in
theorem thetaOp_qPochAPFinitePS (R : Type*) [CommRing R]
    {r m : ℕ} (hr : 0 < r) (N : ℕ) :
    thetaOp (qPochAPFinitePS R r m N) =
      -qPochAPFinitePS R r m N * apDivisorSigmaFinitePS R r m N := by
  induction N with
  | zero =>
      have hzero : apDivisorSigmaFinitePS R r m 0 = 0 := by
        ext n
        simp [apDivisorSigmaFinitePS]
      simp [qPochAPFinitePS, hzero]
  | succ N ih =>
      rw [qPochAPFinitePS_succ, apDivisorSigmaFinitePS_succ]
      rw [thetaOp_mul, apFactorPS, thetaOp_one_sub_X_pow_local, ih]
      have hdpos : 0 < r + m * N := by omega
      have hgeom :=
        one_sub_X_pow_mul_divisorGeomPSLocal R (d := r + m * N) hdpos
      calc
        (qPochAPFinitePS R r m N *
              (-C ↑(r + m * N) * X ^ (r + m * N)) +
            apFactorPS R r m N *
              (-qPochAPFinitePS R r m N * apDivisorSigmaFinitePS R r m N))
            =
          -qPochAPFinitePS R r m N * apDivisorSigmaFinitePS R r m N *
              apFactorPS R r m N -
            qPochAPFinitePS R r m N * (C ↑(r + m * N) * X ^ (r + m * N)) := by
            ring
        _ =
          -qPochAPFinitePS R r m N * apDivisorSigmaFinitePS R r m N *
              apFactorPS R r m N -
            qPochAPFinitePS R r m N *
              (C ↑(r + m * N) *
                (apFactorPS R r m N *
                  divisorGeomPSLocal R (r + m * N))) := by
            rw [apFactorPS, hgeom]
        _ =
          -(qPochAPFinitePS R r m N * apFactorPS R r m N) *
            (apDivisorSigmaFinitePS R r m N +
              C ↑(r + m * N) *
                divisorGeomPSLocal R (r + m * N)) := by
            ring

set_option maxHeartbeats 2000000 in
theorem qPochAPFinitePS_coeff_stable
    (R : Type*) [CommRing R] (r m k N : ℕ) (hk : k < r + m * N) :
    (qPochAPFinitePS R r m (N + 1)).coeff k =
      (qPochAPFinitePS R r m N).coeff k := by
  rw [qPochAPFinitePS_succ]
  exact coeff_mul_apFactorPS_eq_of_lt R (qPochAPFinitePS R r m N) k r m N hk

set_option maxHeartbeats 2000000 in
theorem qPochAPFinitePS_coeff_eq_of_le
    (R : Type*) [CommRing R] {r m k N M : ℕ}
    (hk : k < r + m * N) (hNM : N ≤ M) :
    (qPochAPFinitePS R r m M).coeff k =
      (qPochAPFinitePS R r m N).coeff k := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ M hNM ih =>
      have hmono : m * N ≤ m * M := Nat.mul_le_mul_left m hNM
      rw [qPochAPFinitePS_coeff_stable R r m k M (by omega), ih]

set_option maxHeartbeats 2000000 in
theorem coeff_qPochAPPS_eq_qPochAPFinitePS_rat
    (r m k : ℕ) (hr : 0 < r) (hm : 0 < m) :
    (qPochAPPS ℚ r m).coeff k =
      (qPochAPFinitePS ℚ r m (k + 1)).coeff k := by
  have h_tendsto : Tendsto
      (fun N : ℕ => qPochAPFinitePS ℚ r m N) atTop
      (𝓝 (qPochAPPS ℚ r m)) := by
    simpa [qPochAPFinitePS] using tendsto_qPochAPPS_partial ℚ r m hm
  have h_coeff_tendsto : Tendsto
      (fun N : ℕ => (qPochAPFinitePS ℚ r m N).coeff k) atTop
      (𝓝 ((qPochAPPS ℚ r m).coeff k)) :=
    ((PowerSeries.WithPiTopology.continuous_coeff ℚ k).tendsto _).comp h_tendsto
  have h_const_tendsto : Tendsto
      (fun N : ℕ => (qPochAPFinitePS ℚ r m N).coeff k) atTop
      (𝓝 ((qPochAPFinitePS ℚ r m (k + 1)).coeff k)) := by
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨k + 1, fun N hN => ?_⟩
    have hk : k < r + m * (k + 1) := by
      have hm1 : 1 ≤ m := Nat.succ_le_of_lt hm
      have hle : k + 1 ≤ m * (k + 1) := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_right (k + 1) hm1
      omega
    exact (qPochAPFinitePS_coeff_eq_of_le ℚ
      (r := r) (m := m) (k := k) (N := k + 1) (M := N) hk hN).symm
  exact tendsto_nhds_unique h_coeff_tendsto h_const_tendsto

set_option maxHeartbeats 2000000 in
theorem coeff_apDivisorSigmaFinitePS_eq_apDivisorSigmaPS
    (R : Type*) [CommRing R] (r m n N : ℕ) (hr : 0 < r) (hm : 0 < m)
    (hN : n + 1 ≤ N) :
    (apDivisorSigmaFinitePS R r m N).coeff n =
      (apDivisorSigmaPS R r m).coeff n := by
  rw [coeff_apDivisorSigmaFinitePS, coeff_apDivisorSigmaPS]
  rw [← Finset.sum_range_add_sum_Ico
    (fun k => if r + m * k ∣ n ∧ 0 < n then ((r + m * k : ℕ) : R) else 0) hN]
  have htail : (∑ k ∈ Finset.Ico (n + 1) N,
      (if r + m * k ∣ n ∧ 0 < n then ((r + m * k : ℕ) : R) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hgt : n < r + m * k := by
      have hm1 : 1 ≤ m := Nat.succ_le_of_lt hm
      have hk_le : k ≤ m * k := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_right k hm1
      omega
    have hnot : ¬ (r + m * k ∣ n ∧ 0 < n) := by
      intro h
      exact Nat.not_lt_of_ge (Nat.le_of_dvd h.2 h.1) hgt
    simp [hnot]
  rw [htail, add_zero]

set_option maxHeartbeats 2000000 in
theorem thetaOp_qPochAPPS_rat (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    thetaOp (qPochAPPS ℚ r m) =
      -qPochAPPS ℚ r m * apDivisorSigmaPS ℚ r m := by
  ext n
  let N := n + 1
  have hcoeff_q := coeff_qPochAPPS_eq_qPochAPFinitePS_rat r m n hr hm
  have htheta :
      (thetaOp (qPochAPPS ℚ r m)).coeff n =
        (thetaOp (qPochAPFinitePS ℚ r m N)).coeff n := by
    rw [coeff_thetaOp, coeff_thetaOp, hcoeff_q]
  have hfin := congrArg (fun f : ℚ⟦X⟧ => f.coeff n)
    (thetaOp_qPochAPFinitePS ℚ (r := r) (m := m) hr N)
  have hfin' :
      (thetaOp (qPochAPFinitePS ℚ r m N)).coeff n =
        (-qPochAPFinitePS ℚ r m N *
          apDivisorSigmaFinitePS ℚ r m N).coeff n := by
    simpa using hfin
  rw [htheta, hfin']
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [map_neg, map_neg]
  have hp_sum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hp1 : p.1 ≤ n := by omega
  have hp2N : p.2 + 1 ≤ N := by omega
  have hp1N : p.1 + 1 ≤ N := by omega
  have hq_stable :
      (qPochAPFinitePS ℚ r m N).coeff p.1 =
        (qPochAPFinitePS ℚ r m (p.1 + 1)).coeff p.1 := by
    have hk : p.1 < r + m * (p.1 + 1) := by
      have hm1 : 1 ≤ m := Nat.succ_le_of_lt hm
      have hle : p.1 + 1 ≤ m * (p.1 + 1) := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_right (p.1 + 1) hm1
      omega
    exact qPochAPFinitePS_coeff_eq_of_le ℚ (r := r) (m := m) (k := p.1)
      (N := p.1 + 1) (M := N) hk hp1N
  rw [hq_stable]
  rw [← coeff_qPochAPPS_eq_qPochAPFinitePS_rat r m p.1 hr hm]
  rw [coeff_apDivisorSigmaFinitePS_eq_apDivisorSigmaPS ℚ r m p.2 N hr hm hp2N]

set_option maxHeartbeats 2000000 in
theorem constantCoeff_qPochAPPS_rat (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    PowerSeries.constantCoeff (qPochAPPS ℚ r m) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [coeff_qPochAPPS_eq_qPochAPFinitePS_rat r m 0 hr hm]
  simp [qPochAPFinitePS, apFactorPS, hr.ne']


end
end LTSScratch.Chan

-- Source section: APResidues
namespace LTSScratch.Chan
open PowerSeries
open scoped PowerSeries PowerSeries.WithPiTopology

set_option maxHeartbeats 2000000 in
lemma apDivisorSigmaPS_coeff_divisors (r n : ℕ) (hr : 1 ≤ r) (hr8 : r ≤ 8) (hn : 0 < n) :
    (apDivisorSigmaPS ℚ r 8).coeff n =
      ∑ d ∈ n.divisors, if d % 8 = r % 8 then (d : ℚ) else 0 := by
  rw [coeff_apDivisorSigmaPS, ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => r+8*k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    constructor
    · exact Nat.mem_divisors.mpr ⟨hk.2.1, by omega⟩
    · omega
  · intro k hk l hl heq
    omega
  · intro d hd
    rw [Finset.mem_filter] at hd
    have hddiv := Nat.mem_divisors.mp hd.1
    have hdpos := Nat.pos_of_mem_divisors hd.1
    have hdle := Nat.le_of_dvd hn hddiv.1
    have hdr : r ≤ d := by omega
    have hdk : d = r + 8*((d-r)/8) := by omega
    refine ⟨(d-r)/8, ?_, hdk.symm⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [← hdk]
    exact ⟨hddiv.1, hn⟩
  · intro k hk
    rfl

end LTSScratch.Chan

-- Source section: SignArithmetic
namespace LTSScratch.SignArithmetic
open Finset ArithmeticFunction

set_option maxHeartbeats 2000000 in
def weight : ArithmeticFunction ℤ :=
  ⟨fun n => (n : ℤ) * ZMod.χ₈ (n : ZMod 8), by simp⟩

set_option maxHeartbeats 2000000 in
lemma weight_mul (m n : ℕ) : weight (m * n) = weight m * weight n := by
  change ((m*n : ℕ) : ℤ) * ZMod.χ₈ ((m*n : ℕ) : ZMod 8) = _
  change _ = ((m : ℤ) * ZMod.χ₈ (m : ZMod 8)) * ((n : ℤ) * ZMod.χ₈ (n : ZMod 8))
  simp only [Nat.cast_mul, map_mul]
  ring

set_option maxHeartbeats 2000000 in
lemma weight_mult : weight.IsMultiplicative := by
  constructor
  · simp [weight]
  · intro m n _
    exact weight_mul m n

set_option maxHeartbeats 2000000 in
def divisorWeight (n : ℕ) : ℤ := ∑ d ∈ n.divisors, weight d

set_option maxHeartbeats 2000000 in
lemma even_geom_pos (x : ℤ) (k : ℕ) :
    0 < ∑ i ∈ range (2*k+1), x^i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : 0 ≤ x ^ (2*k) := by
      rw [show 2*k = k*2 by omega, pow_mul]
      exact sq_nonneg _
    have hx : 0 ≤ x * (1+x) := by by_cases h : 0 ≤ x <;> nlinarith
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega, sum_range_succ, sum_range_succ]
    have eqn : x^(2*k+1) + x^(2*k+1+1) = x^(2*k) * (x*(1+x)) := by ring
    linarith [mul_nonneg he hx]

set_option maxHeartbeats 2000000 in
lemma weight_pow (p k : ℕ) : weight (p^k) = weight p ^ k := by
  induction k with
  | zero => simp [weight]
  | succ k ih => rw [pow_succ, weight_mul, ih, pow_succ]

set_option maxHeartbeats 2000000 in
lemma divisorWeight_mul {m n : ℕ} (h : m.Coprime n) :
    divisorWeight (m*n) = divisorWeight m * divisorWeight n := by
  have hm := (isMultiplicative_zeta.natCast (R := ℤ)).mul weight_mult
  simpa only [coe_zeta_mul_apply, divisorWeight] using hm.map_mul_of_coprime h

set_option maxHeartbeats 2000000 in
lemma divisorWeight_square_pos (n : ℕ) (hn : n ≠ 0) : 0 < divisorWeight (n^2) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p k hp =>
    simp only [divisorWeight, ← pow_mul, Nat.sum_divisors_prime_pow hp, weight_pow]
    simpa [mul_comm] using even_geom_pos (weight p) k
  | coprime a b _ _ hab ha hb =>
    rw [mul_pow, divisorWeight_mul (hab.pow_left 2 |>.pow_right 2)]
    exact mul_pos (ha (left_ne_zero_of_mul hn)) (hb (right_ne_zero_of_mul hn))

set_option maxHeartbeats 2000000 in
def divisorSum (n : ℕ) : ℤ := (ArithmeticFunction.sigma 1 n : ℤ)

set_option maxHeartbeats 2000000 in
lemma weight_le (n : ℕ) : weight n ≤ (n : ℤ) := by
  have hc : ZMod.χ₈ (n : ZMod 8) ≤ 1 := by
    have hall : ∀ x : ZMod 8, ZMod.χ₈ x ≤ 1 := by decide +kernel
    exact hall _
  change (n : ℤ) * ZMod.χ₈ (n : ZMod 8) ≤ (n : ℤ)
  nlinarith [Nat.cast_nonneg (α := ℤ) n]

set_option maxHeartbeats 2000000 in
lemma divisorWeight_le (n : ℕ) : divisorWeight n ≤ divisorSum n := by
  change (∑ d ∈ n.divisors, weight d) ≤ (ArithmeticFunction.sigma 1 n : ℤ)
  rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  exact sum_le_sum fun d _ => weight_le d

set_option maxHeartbeats 2000000 in
lemma divisorSum_pos (n : ℕ) (hn : n ≠ 0) : 0 < divisorSum n := by
  unfold divisorSum
  exact_mod_cast (ArithmeticFunction.sigma_pos_iff (k := 1)).mpr (Nat.pos_of_ne_zero hn)

set_option maxHeartbeats 2000000 in
def squareModel (v m : ℕ) : ℤ :=
  divisorWeight (m^2) +
    (if v = 0 then 0 else 12 - (2 : ℤ)^(2*v+1)) * divisorSum (m^2)

set_option maxHeartbeats 2000000 in
lemma squareModel_pos {v m : ℕ} (hv : v < 2) (hm : m ≠ 0) :
    0 < squareModel v m := by
  have hD := divisorWeight_square_pos m hm
  have hS := divisorSum_pos (m^2) (pow_ne_zero _ hm)
  interval_cases v <;> norm_num [squareModel] <;> omega

set_option maxHeartbeats 2000000 in
lemma squareModel_neg {v m : ℕ} (hv : 2 ≤ v) (hm : m ≠ 0) :
    squareModel v m < 0 := by
  have hD := divisorWeight_le (m^2)
  have hS := divisorSum_pos (m^2) (pow_ne_zero _ hm)
  have hp : (32 : ℤ) ≤ 2^(2*v+1) := by
    calc (32 : ℤ) = 2^5 := by norm_num
         _ ≤ 2^(2*v+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hv0 : v ≠ 0 := by omega
  simp only [squareModel, if_neg hv0]
  nlinarith

end LTSScratch.SignArithmetic

-- Source section: NegateAP
namespace LTSScratch.Chan
open Filter PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology
open QseriesFormalization.Pending.JTPFormalPSPentagonal
noncomputable section

set_option maxHeartbeats 2000000 in
lemma continuous_rescale_rat (a : ℚ) : Continuous (PowerSeries.rescale a) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  simp only [PowerSeries.coeff_rescale]
  exact (continuous_const.mul (PowerSeries.WithPiTopology.continuous_coeff ℚ n)).tendsto f

set_option maxHeartbeats 2000000 in
lemma negate_apFactor_odd (r m n : ℕ) (hr : Odd r) (hm : Even m) :
    PowerSeries.rescale (-1 : ℚ) (apFactorPS ℚ r m n) * apFactorPS ℚ r m n =
      apFactorPS ℚ (2*r) (2*m) n := by
  have he : Odd (r + m*n) := hr.add_even (hm.mul_right n)
  rw [apFactorPS, map_sub, map_one, map_pow, rescale_neg_one_X, he.neg_pow]
  unfold apFactorPS
  have hex : 2*r+(2*m)*n = 2*(r+m*n) := by ring
  rw [hex, pow_mul]
  ring

set_option maxHeartbeats 2000000 in
lemma negate_AP_odd (r m : ℕ) (hr : Odd r) (hm : Even m) (hm0 : 0 < m) :
    PowerSeries.rescale (-1 : ℚ) (qPochAPPS ℚ r m) * qPochAPPS ℚ r m =
      qPochAPPS ℚ (2*r) (2*m) := by
  have hf := hasProd_qPochAPPS ℚ r m hm0
  have hn := hf.map (PowerSeries.rescale (-1 : ℚ)) (continuous_rescale_rat (-1))
  have hp := hn.mul hf
  have heq : (fun n => PowerSeries.rescale (-1 : ℚ) (apFactorPS ℚ r m n) * apFactorPS ℚ r m n) =
      fun n => apFactorPS ℚ (2*r) (2*m) n := by
    funext n
    exact negate_apFactor_odd r m n hr hm
  simp only [Function.comp_apply] at hp
  rw [heq] at hp
  exact hp.unique (hasProd_qPochAPPS ℚ (2*r) (2*m) (by omega))

set_option maxHeartbeats 2000000 in
lemma negate_apFactor_even (r m n : ℕ) (hr : Even r) (hm : Even m) :
    PowerSeries.rescale (-1 : ℚ) (apFactorPS ℚ r m n) = apFactorPS ℚ r m n := by
  have he : Even (r + m*n) := hr.add (hm.mul_right n)
  rw [apFactorPS, map_sub, map_one, map_pow, rescale_neg_one_X, he.neg_pow]

set_option maxHeartbeats 2000000 in
lemma negate_AP_even (r m : ℕ) (hr : Even r) (hm : Even m) (hm0 : 0 < m) :
    PowerSeries.rescale (-1 : ℚ) (qPochAPPS ℚ r m) = qPochAPPS ℚ r m := by
  have hf := hasProd_qPochAPPS ℚ r m hm0
  have hn := hf.map (PowerSeries.rescale (-1 : ℚ)) (continuous_rescale_rat (-1))
  have heq : (fun n => PowerSeries.rescale (-1 : ℚ) (apFactorPS ℚ r m n)) =
      fun n => apFactorPS ℚ r m n := by
    funext n
    exact negate_apFactor_even r m n hr hm
  change HasProd (fun n => PowerSeries.rescale (-1 : ℚ) (apFactorPS ℚ r m n))
    (PowerSeries.rescale (-1 : ℚ) (qPochAPPS ℚ r m)) at hn
  rw [heq] at hn
  exact hn.unique hf

end
end LTSScratch.Chan

-- Source section: ChanRefine
namespace LTSScratch.Chan
open Filter PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology
open QseriesFormalization.Pending.JTPFormalPSPentagonal
noncomputable section
set_option maxHeartbeats 2000000 in
private def finSigmaNatEquivNat (k : ℕ) (hk : k ≠ 0) :
    (Sigma fun _ : Fin k => ℕ) ≃ ℕ where
  toFun p := k * p.2 + p.1.val
  invFun n := Sigma.mk ⟨n % k, Nat.mod_lt n (Nat.pos_of_ne_zero hk)⟩ (n / k)
  left_inv := by
    rintro ⟨i, n⟩
    simp
    constructor
    · ext
      exact Nat.mod_eq_of_lt i.2
    · have hi : i.val < k := i.2
      rw [Nat.mul_add_div (Nat.pos_of_ne_zero hk), Nat.div_eq_of_lt hi, add_zero]
  right_inv := by
    intro n
    exact Nat.div_add_mod n k

set_option maxHeartbeats 2000000 in
private theorem Fin_prod_univ_ten {M : Type*} [CommMonoid M] (f : Fin 10 → M) :
    (∏ i, f i) =
      f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 := by
  rw [show (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} by
    ext i
    fin_cases i <;> simp]
  simp
  ac_rfl

/- Arithmetic-progression refinement of formal q-Pochhammer products. -/
set_option maxHeartbeats 2000000 in
theorem qPochAPPS_refine_mul_rat (r m k : ℕ) (hm : 0 < m) (hk : k ≠ 0) :
    qPochAPPS ℚ r m =
      ∏ i : Fin k, qPochAPPS ℚ (r + m * i.val) (m * k) := by
  let f : ℕ → PowerSeries ℚ := fun n => apFactorPS ℚ r m n
  let e : (Sigma fun _ : Fin k => ℕ) ≃ ℕ := finSigmaNatEquivNat k hk
  let g : Fin k → PowerSeries ℚ := fun i => qPochAPPS ℚ (r + m * i.val) (m * k)
  have hf : HasProd f (qPochAPPS ℚ r m) := hasProd_qPochAPPS ℚ r m hm
  have hsig : HasProd (f ∘ e) (qPochAPPS ℚ r m) :=
    (Equiv.hasProd_iff e).mpr hf
  have hfiber : ∀ i : Fin k,
      HasProd (fun n : ℕ => (f ∘ e) ⟨i, n⟩) (g i) := by
    intro i
    convert hasProd_qPochAPPS ℚ (r + m * i.val) (m * k)
      (Nat.mul_pos hm (Nat.pos_of_ne_zero hk)) using 1
    ext n
    simp [f, e, finSigmaNatEquivNat, apFactorPS]
    congr 1
    ring_nf
  have hfin : HasProd g (qPochAPPS ℚ r m) := hsig.sigma hfiber
  have hfin' : HasProd g (∏ i : Fin k, g i) := hasProd_fintype _
  exact hfin.unique hfin'

set_option maxHeartbeats 2000000 in
private theorem continuous_expand_ch10 (R : Type*) [CommRing R] [TopologicalSpace R]
    (s : ℕ) (hs : s ≠ 0) :
    Continuous (PowerSeries.expand s hs : R⟦X⟧ → R⟦X⟧) := by
  rw [continuous_iff_continuousAt]
  intro φ
  rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  simp_rw [PowerSeries.coeff_expand s hs]
  by_cases hdiv : s ∣ n
  · simpa [hdiv] using
      (PowerSeries.WithPiTopology.continuous_coeff R (n / s)).tendsto φ
  · simpa [hdiv] using tendsto_const_nhds

set_option maxHeartbeats 2000000 in
theorem expand_qPochAPPS_rat (s r m : ℕ) (hs : s ≠ 0) (hm : 0 < m) :
    PowerSeries.expand s hs (qPochAPPS ℚ r m) =
      qPochAPPS ℚ (s * r) (s * m) := by
  unfold qPochAPPS
  rw [(multipliable_apFactorPS ℚ r m hm).map_tprod
    (PowerSeries.expand s hs) (continuous_expand_ch10 ℚ s hs)]
  apply tprod_congr
  intro n
  calc
    PowerSeries.expand s hs (apFactorPS ℚ r m n)
        = (1 : ℚ⟦X⟧) - PowerSeries.X ^ (s * (r + m * n)) := by
          rw [apFactorPS, map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
    _ = apFactorPS ℚ (s * r) (s * m) n := by
          rw [apFactorPS]
          congr 1
          ring


end
end LTSScratch.Chan

-- Source section: ThetaThreePS
namespace LTSScratch.Chan
open Filter PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology
open QseriesFormalization.Pending.JTPFormalPSPentagonal
noncomputable section

set_option maxHeartbeats 2000000 in
def thetaThree : PowerSeries ℚ := rescale (-1) (jTripleProductInfPS 1 2)

set_option maxHeartbeats 2000000 in
lemma thetaThree_product :
    thetaThree * qPochAPPS ℚ 1 2 ^ 2 = qPochAPPS ℚ 2 2 * qPochAPPS ℚ 2 4 ^ 2 := by
  unfold thetaThree jTripleProductInfPS
  rw [map_mul, map_mul,
    negate_AP_even 2 2 (by decide) (by decide) (by norm_num)]
  have h := negate_AP_odd 1 2 (by decide) (by decide) (by norm_num)
  norm_num at h
  calc
    _ = qPochAPPS ℚ 2 2 *
        (rescale (-1 : ℚ) (qPochAPPS ℚ 1 2) * qPochAPPS ℚ 1 2)^2 := by ring
    _ = _ := by rw [h]

set_option maxHeartbeats 2000000 in
lemma thetaThree_expand_product (d : ℕ) (hd : d ≠ 0) :
    expand d hd thetaThree * qPochAPPS ℚ d (2*d) ^ 2 =
      qPochAPPS ℚ (2*d) (2*d) * qPochAPPS ℚ (2*d) (4*d) ^ 2 := by
  have h := congrArg (expand d hd) thetaThree_product
  simp only [map_mul, map_pow,
    expand_qPochAPPS_rat d 1 2 hd (by norm_num),
    expand_qPochAPPS_rat d 2 2 hd (by norm_num),
    expand_qPochAPPS_rat d 2 4 hd (by norm_num), mul_one] at h
  simpa [Nat.mul_comm] using h

set_option maxHeartbeats 2000000 in
lemma jExp_one_two (z : ℤ) : jExp 1 2 z = z^2 := by
  have h := two_mul_jExp 1 2 z
  unfold jExpTwice at h
  nlinarith

set_option maxHeartbeats 2000000 in
lemma negOnePowIntQ_square (z : ℤ) : negOnePowIntQ (z^2) = negOnePowIntQ z := by
  simp only [negOnePowIntQ_eq_negOnePow, pow_two, Int.negOnePow_mul_self]

set_option maxHeartbeats 2000000 in
lemma negOnePowIntQ_mul_self (z : ℤ) : negOnePowIntQ z * negOnePowIntQ z = 1 := by
  unfold negOnePowIntQ
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

set_option maxHeartbeats 2000000 in
lemma thetaThree_coeff_int (n : ℕ) :
    thetaThree.coeff n = ∑ z ∈ Finset.Icc (-(n+1 : ℤ)) (n+1 : ℤ),
      if z^2 = (n : ℤ) then (1 : ℚ) else 0 := by
  have hc : (jTripleProductInfPS 1 2).coeff n = jCoeff 1 2 n := by
    have h := congrArg (fun x : QLaurent => lcoeff x n)
      (jLaurent_nat_eq_jTripleProductInfPS 1 2 (by norm_num) (by norm_num))
    rw [coeff_jLaurent] at h
    rw [lcoeff, LaurentSeries.coeff_coe_powerSeries] at h
    exact h.symm
  have hsmall := jCoeff_eq_sum_Icc_succ_degree 1 2 n (by norm_num) (by norm_num)
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hsmall
  rw [thetaThree, coeff_rescale, hc, hsmall, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [jExp_one_two]
  by_cases hr : z^2 = (n : ℤ)
  · rw [if_pos hr, if_pos hr]
    have hs : (-1 : ℚ)^n = negOnePowIntQ z := by
      calc (-1 : ℚ)^n = negOnePowIntQ (n : ℤ) := by simp [negOnePowIntQ]
           _ = negOnePowIntQ (z^2) := by rw [hr]
           _ = negOnePowIntQ z := negOnePowIntQ_square z
    rw [hs, negOnePowIntQ_mul_self]
  · simp [hr]

set_option maxHeartbeats 2000000 in
lemma thetaThree_coeff_nat (n : ℕ) :
    thetaThree.coeff n = 2 * (∑ k ∈ Finset.range (n+1),
      if k*k = n then (1 : ℚ) else 0) - if n = 0 then 1 else 0 := by
  rw [thetaThree_coeff_int]
  have he : (fun z : ℤ => if z^2 = (n : ℤ) then (1 : ℚ) else 0).Even := by
    intro z
    simp
  have hsum := Finset.sum_Icc_of_even_eq_range he (n+1)
  push_cast at hsum
  rw [hsum]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [Finset.sum_range_succ _ (n+1)]
  push_cast
  have hlast : ¬ ((n+1 : ℤ)^2 = (n : ℤ)) := by nlinarith
  simp only [hlast, if_false, add_zero]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have heq : ((k : ℤ)^2 = (n : ℤ)) ↔ k*k = n := by exact_mod_cast (show k^2 = n ↔ k*k = n by rw [pow_two])
    simp only [heq]
  · congr 1
    simp [eq_comm]

end
end LTSScratch.Chan

-- Source section: A258655Series
namespace OMA.S_oeis_a258655
set_option maxHeartbeats 2000000 in
@[simp] lemma c_zero : c 0 = 1 := by simp [c]
set_option maxHeartbeats 2000000 in
@[simp] lemma b_zero : b 0 = 0 := by
  rw [b]
  exact rfl

set_option maxHeartbeats 2000000 in
lemma identify_b (f : ℕ → ℤ) (hf0 : f 0 = 0)
    (hconv : ∀ n : ℕ, 0 < n → (n : ℤ) * c n = ∑ k ∈ Finset.Icc 1 n, f k * c (n-k)) :
    ∀ n, b n = f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hf0]
    rw [b]
    have hs : (∑ k ∈ (Finset.Ico 1 n).attach, b k.1 * c (n-k.1)) =
        ∑ k ∈ Finset.Ico 1 n, f k * c (n-k) := by
      calc
        _ = ∑ k ∈ (Finset.Ico 1 n).attach, f k.1 * c (n-k.1) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [ih k.1 (Finset.mem_Ico.mp k.2).2]
        _ = _ := Finset.sum_attach (Finset.Ico 1 n) (fun k : ℕ => f k * c (n-k))
    rw [hs]
    have hc := hconv n hn
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega)] at hc
    simp only [Nat.sub_self, c_zero, mul_one] at hc
    linarith

set_option maxHeartbeats 2000000 in
noncomputable def Cseries : PowerSeries ℤ := PowerSeries.mk c

set_option maxHeartbeats 2000000 in
lemma identify_b_of_derivative (f : ℕ → ℤ) (hf0 : f 0 = 0)
    (h : PowerSeries.mk f * Cseries = PowerSeries.X * PowerSeries.derivative ℤ Cseries) :
    ∀ n, b n = f n := by
  apply identify_b f hf0
  intro n hn
  have hc := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simp only [PowerSeries.coeff_mk, Cseries] at hc
  have hn1 : n = (n-1)+1 := by omega
  have hright : PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative ℤ (PowerSeries.mk c)) =
      (n : ℤ) * c n := by
    conv_lhs => arg 2; lhs; rw [← pow_one (PowerSeries.X : PowerSeries ℤ)]
    rw [hn1, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
    push_cast
    ring
  rw [hright] at hc
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (by omega : 1 ≤ n+1)]
  simpa [Finset.sum_range_one, hf0, Finset.Ico_add_one_right_eq_Icc] using hc.symm

end OMA.S_oeis_a258655

-- Source section: SeriesCounts
namespace LTSScratch.Chan
open PowerSeries
open scoped PowerSeries PowerSeries.WithPiTopology
noncomputable section

set_option maxHeartbeats 2000000 in
def squareRoots (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (fun k => k*k=n)
set_option maxHeartbeats 2000000 in
def doubleSquareRoots (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (fun k => 2*k*k=n)

set_option maxHeartbeats 2000000 in
lemma thetaThree_coeff_count (n : ℕ) :
    thetaThree.coeff n = if n = 0 then 1 else 2*((squareRoots n).card : ℚ) := by
  by_cases hn : n = 0
  · subst n
    norm_num [thetaThree_coeff_nat]
  rw [if_neg hn, thetaThree_coeff_nat, if_neg hn, sub_zero]
  congr 1
  have hs := Finset.sum_Ico_eq_sub
    (fun k : ℕ => if k*k=n then (1 : ℚ) else 0) (by omega : 1 ≤ n+1)
  rw [Finset.Ico_add_one_right_eq_Icc, Finset.sum_range_one] at hs
  have hcard : (∑ k ∈ Finset.Icc 1 n, if k*k=n then (1 : ℚ) else 0) =
      ((squareRoots n).card : ℚ) := by
    rw [← Finset.sum_filter]
    simp [squareRoots]
  rw [hcard] at hs
  simp only [zero_mul, if_neg (Ne.symm hn), sub_zero] at hs
  exact hs.symm

set_option maxHeartbeats 2000000 in
lemma doubleSquareRoots_even (n : ℕ) (hn : 2 ∣ n) :
    doubleSquareRoots n = squareRoots (n/2) := by
  ext k
  simp only [doubleSquareRoots, squareRoots, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hk, hkn⟩, heq⟩
    have heq2 : n = 2*(k*k) := by nlinarith
    have hr : n/2=k*k := by omega
    refine ⟨⟨hk, ?_⟩, hr.symm⟩
    rw [hr]
    nlinarith
  · rintro ⟨⟨hk, hkn⟩, heq⟩
    have hmod := Nat.mod_eq_zero_of_dvd hn
    have hn2 : n = 2*(n/2) := by omega
    refine ⟨⟨hk, by omega⟩, ?_⟩
    nlinarith

set_option maxHeartbeats 2000000 in
lemma doubleSquareRoots_odd (n : ℕ) (hn : ¬ 2 ∣ n) : doubleSquareRoots n = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  have heq := (Finset.mem_filter.mp hk).2
  apply hn
  exact ⟨k*k, by nlinarith⟩

set_option maxHeartbeats 2000000 in
lemma thetaExpanded_coeff_count (n : ℕ) :
    (expand 2 (by decide) thetaThree).coeff n =
      if n = 0 then 1 else 2*((doubleSquareRoots n).card : ℚ) := by
  rw [coeff_expand]
  by_cases hn : n = 0
  · subst n
    norm_num [thetaThree_coeff_count]
  rw [if_neg hn]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2, thetaThree_coeff_count, doubleSquareRoots_even n h2,
      if_neg (show n/2 ≠ 0 by have hm := Nat.mod_eq_zero_of_dvd h2; omega)]
  · rw [if_neg h2, doubleSquareRoots_odd n h2]
    simp

set_option maxHeartbeats 2000000 in
noncomputable def exactSeriesQ : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (OMA.S_oeis_a258655.c n : ℚ))

set_option maxHeartbeats 2000000 in
lemma exactSeriesQ_theta :
    (2 : PowerSeries ℚ)*exactSeriesQ = thetaThree + expand 2 (by decide) thetaThree := by
  ext n
  rw [two_mul, map_add, map_add]
  simp only [exactSeriesQ, coeff_mk]
  rw [thetaThree_coeff_count, thetaExpanded_coeff_count]
  by_cases hn : n = 0
  · subst n
    norm_num [OMA.S_oeis_a258655.c]
  · simp only [OMA.S_oeis_a258655.c, if_neg hn]
    push_cast
    simp only [squareRoots, doubleSquareRoots]
    ring

end
end LTSScratch.Chan

-- Source section: ChanRiemann
namespace LTSScratch.Chan
open scoped LaurentSeries
open Filter PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology
noncomputable section
/-! ## Formal Riemann addition relation for `jLaurent` -/

/- Integer four-tuples indexing products of four bilateral `j`-terms. -/
structure ZQuad where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ
deriving DecidableEq

namespace ZQuad

set_option maxHeartbeats 2000000 in
def sum (u : ZQuad) : ℤ :=
  u.p + u.q + u.r + u.s

set_option maxHeartbeats 2000000 in
theorem ext {u v : ZQuad}
    (hp : u.p = v.p) (hq : u.q = v.q) (hr : u.r = v.r) (hs : u.s = v.s) :
    u = v := by
  rcases u
  rcases v
  simp_all

set_option maxHeartbeats 2000000 in
def nestedEquiv : (((ℤ × ℤ) × ℤ) × ℤ) ≃ ZQuad where
  toFun u := ⟨u.1.1.1, u.1.1.2, u.1.2, u.2⟩
  invFun u := (((u.p, u.q), u.r), u.s)
  left_inv u := by
    rcases u with ⟨⟨⟨p, q⟩, r⟩, s⟩
    rfl
  right_inv u := by
    rcases u
    rfl

end ZQuad

set_option maxHeartbeats 2000000 in
noncomputable def jQuadTerm (a₁ a₂ a₃ a₄ M : ℤ) (u : ZQuad) : QLaurent :=
  jTermLaurent a₁ M u.p * jTermLaurent a₂ M u.q *
    jTermLaurent a₃ M u.r * jTermLaurent a₄ M u.s

set_option maxHeartbeats 2000000 in
def jQuadExp (a₁ a₂ a₃ a₄ M : ℤ) (u : ZQuad) : ℤ :=
  jExp a₁ M u.p + jExp a₂ M u.q + jExp a₃ M u.r + jExp a₄ M u.s

set_option maxHeartbeats 2000000 in
def jQuadExpTwice (a₁ a₂ a₃ a₄ M : ℤ) (u : ZQuad) : ℤ :=
  jExpTwice a₁ M u.p + jExpTwice a₂ M u.q +
    jExpTwice a₃ M u.r + jExpTwice a₄ M u.s

set_option maxHeartbeats 2000000 in
theorem two_mul_jQuadExp (a₁ a₂ a₃ a₄ M : ℤ) (u : ZQuad) :
    2 * jQuadExp a₁ a₂ a₃ a₄ M u =
      jQuadExpTwice a₁ a₂ a₃ a₄ M u := by
  unfold jQuadExp jQuadExpTwice
  nlinarith [two_mul_jExp a₁ M u.p, two_mul_jExp a₂ M u.q,
    two_mul_jExp a₃ M u.r, two_mul_jExp a₄ M u.s]

set_option maxHeartbeats 2000000 in
theorem negOnePowIntQ_eq_of_even_sub {m n : ℤ} (h : Even (m - n)) :
    negOnePowIntQ m = negOnePowIntQ n := by
  rw [negOnePowIntQ_eq_negOnePow, negOnePowIntQ_eq_negOnePow]
  exact_mod_cast ((Int.negOnePow_eq_iff m n).mpr h)

set_option maxHeartbeats 2000000 in
theorem negOnePowIntQ_add_one (n : ℤ) :
    negOnePowIntQ (n + 1) = -negOnePowIntQ n := by
  rw [negOnePowIntQ_add]
  norm_num [negOnePowIntQ]

set_option maxHeartbeats 2000000 in
theorem negOnePowIntQ_eq_neg_of_odd_sub {m n : ℤ} (h : Odd (m - n)) :
    negOnePowIntQ m = -negOnePowIntQ n := by
  have heven : Even (m - (n + 1)) := by
    rcases h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    omega
  rw [negOnePowIntQ_eq_of_even_sub heven, negOnePowIntQ_add_one]

set_option maxHeartbeats 2000000 in
private theorem negOnePowIntQ_of_even {n : ℤ} (h : Even n) :
    negOnePowIntQ n = 1 := by
  rw [negOnePowIntQ_eq_negOnePow]
  rw [Int.negOnePow_even]
  · norm_num
  · exact h

set_option maxHeartbeats 2000000 in
private theorem negOnePowIntQ_of_odd {n : ℤ} (h : Odd n) :
    negOnePowIntQ n = -1 := by
  rcases h with ⟨k, hk⟩
  rw [hk]
  rw [negOnePowIntQ_add]
  rw [negOnePowIntQ_of_even (show Even (2 * k) from ⟨k, by ring⟩)]
  norm_num [negOnePowIntQ]

set_option maxHeartbeats 2000000 in
private theorem odd_of_not_two_dvd {n : ℤ} (h : ¬ 2 ∣ n) : Odd n := by
  rw [← Int.not_even_iff_odd]
  intro he
  rcases he with ⟨k, hk⟩
  apply h
  refine ⟨k, ?_⟩
  omega

set_option maxHeartbeats 2000000 in
private theorem not_two_dvd_of_odd {n : ℤ} (h : Odd n) : ¬ 2 ∣ n := by
  intro he
  rcases h with ⟨k, hk⟩
  rcases he with ⟨l, hl⟩
  omega

set_option maxHeartbeats 2000000 in
theorem jQuadTerm_eq_Qpow (a₁ a₂ a₃ a₄ M : ℤ) (u : ZQuad) :
    jQuadTerm a₁ a₂ a₃ a₄ M u =
      ((negOnePowIntQ u.sum : ℚ) : QLaurent) *
        Qpow (jQuadExp a₁ a₂ a₃ a₄ M u) := by
  rcases u with ⟨p, q, r, s⟩
  unfold jQuadTerm jTermLaurent jQuadExp ZQuad.sum
  have hsign :
      negOnePowIntQ p * negOnePowIntQ q * negOnePowIntQ r * negOnePowIntQ s =
        negOnePowIntQ (p + q + r + s) := by
    rw [negOnePowIntQ_add, negOnePowIntQ_add, negOnePowIntQ_add]
  change
    (HahnSeries.single (0 : ℤ) (negOnePowIntQ p : ℚ) *
          HahnSeries.single (jExp a₁ M p) (1 : ℚ) *
        (HahnSeries.single (0 : ℤ) (negOnePowIntQ q : ℚ) *
          HahnSeries.single (jExp a₂ M q) (1 : ℚ)) *
        (HahnSeries.single (0 : ℤ) (negOnePowIntQ r : ℚ) *
          HahnSeries.single (jExp a₃ M r) (1 : ℚ)) *
        (HahnSeries.single (0 : ℤ) (negOnePowIntQ s : ℚ) *
          HahnSeries.single (jExp a₄ M s) (1 : ℚ)) =
      HahnSeries.single (0 : ℤ) (negOnePowIntQ (p + q + r + s) : ℚ) *
        HahnSeries.single
          (jExp a₁ M p + jExp a₂ M q + jExp a₃ M r + jExp a₄ M s) (1 : ℚ))
  rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single,
    HahnSeries.single_mul_single, HahnSeries.single_mul_single,
    HahnSeries.single_mul_single, HahnSeries.single_mul_single,
    HahnSeries.single_mul_single]
  have hsign_assoc :
      negOnePowIntQ p * (negOnePowIntQ q * (negOnePowIntQ r * negOnePowIntQ s)) =
        negOnePowIntQ (p + (q + (r + s))) := by
    rw [show p + (q + (r + s)) = p + q + r + s by ring]
    rw [← hsign]
    ring
  simp [hsign_assoc, add_assoc, mul_assoc]

set_option maxHeartbeats 2000000 in
@[simp] theorem lcoeff_jQuadTerm (a₁ a₂ a₃ a₄ M : ℤ) (u : ZQuad) (e : ℤ) :
    lcoeff (jQuadTerm a₁ a₂ a₃ a₄ M u) e =
      if jQuadExp a₁ a₂ a₃ a₄ M u = e then negOnePowIntQ u.sum else 0 := by
  rw [jQuadTerm_eq_Qpow]
  unfold lcoeff Qpow
  change (HahnSeries.single (0 : ℤ) (negOnePowIntQ u.sum : ℚ) *
      HahnSeries.single (jQuadExp a₁ a₂ a₃ a₄ M u) (1 : ℚ)).coeff e =
    if jQuadExp a₁ a₂ a₃ a₄ M u = e then negOnePowIntQ u.sum else 0
  rw [HahnSeries.single_mul_single]
  by_cases h : jQuadExp a₁ a₂ a₃ a₄ M u = e
  · simp [h]
  · have h' : e ≠ jQuadExp a₁ a₂ a₃ a₄ M u := fun he => h he.symm
    simp [h, h']

set_option maxHeartbeats 2000000 in
@[simp] theorem coeff_jQuadTerm' (a₁ a₂ a₃ a₄ M : ℤ) (u : ZQuad) (e : ℤ) :
    (jQuadTerm a₁ a₂ a₃ a₄ M u).coeff e =
      if jQuadExp a₁ a₂ a₃ a₄ M u = e then negOnePowIntQ u.sum else 0 := by
  exact lcoeff_jQuadTerm a₁ a₂ a₃ a₄ M u e

set_option maxHeartbeats 2000000 in
@[simp] theorem lcoeff_Qpow_mul_jQuadTerm
    (c a₁ a₂ a₃ a₄ M : ℤ) (u : ZQuad) (e : ℤ) :
    lcoeff (Qpow c * jQuadTerm a₁ a₂ a₃ a₄ M u) e =
      if c + jQuadExp a₁ a₂ a₃ a₄ M u = e then negOnePowIntQ u.sum else 0 := by
  rw [lcoeff_Qpow_mul, lcoeff_jQuadTerm]
  by_cases h : c + jQuadExp a₁ a₂ a₃ a₄ M u = e
  · have h' : jQuadExp a₁ a₂ a₃ a₄ M u = e - c := by omega
    simp [h']
  · have h' : ¬ jQuadExp a₁ a₂ a₃ a₄ M u = e - c := by
      intro hroot
      apply h
      omega
    simp [h, h']

set_option maxHeartbeats 2000000 in
@[simp] theorem coeff_Qpow_mul_jQuadTerm' (c a₁ a₂ a₃ a₄ M : ℤ) (u : ZQuad) (e : ℤ) :
    (Qpow c * jQuadTerm a₁ a₂ a₃ a₄ M u).coeff e =
      if c + jQuadExp a₁ a₂ a₃ a₄ M u = e then negOnePowIntQ u.sum else 0 := by
  exact lcoeff_Qpow_mul_jQuadTerm c a₁ a₂ a₃ a₄ M u e

set_option maxHeartbeats 2000000 in
noncomputable def jQuadFamily (a₁ a₂ a₃ a₄ M : ℤ) (hM : 0 < M) :
    HahnSeries.SummableFamily ℤ ℚ ZQuad :=
  HahnSeries.SummableFamily.Equiv ZQuad.nestedEquiv
    ((((jTermFamily a₁ M hM).mul (jTermFamily a₂ M hM)).mul
      (jTermFamily a₃ M hM)).mul (jTermFamily a₄ M hM))

set_option maxHeartbeats 2000000 in
@[simp] theorem jQuadFamily_apply (a₁ a₂ a₃ a₄ M : ℤ) (hM : 0 < M) (u : ZQuad) :
    jQuadFamily a₁ a₂ a₃ a₄ M hM u =
      jQuadTerm a₁ a₂ a₃ a₄ M u := by
  rcases u with ⟨p, q, r, s⟩
  unfold jQuadFamily jQuadTerm
  rfl

set_option maxHeartbeats 2000000 in
theorem jQuadFamily_hsum (a₁ a₂ a₃ a₄ M : ℤ) (hM : 0 < M) :
    (jQuadFamily a₁ a₂ a₃ a₄ M hM).hsum =
      jLaurent a₁ M * jLaurent a₂ M * jLaurent a₃ M * jLaurent a₄ M := by
  unfold jQuadFamily
  rw [HahnSeries.SummableFamily.hsum_equiv]
  rw [HahnSeries.SummableFamily.hsum_mul]
  rw [HahnSeries.SummableFamily.hsum_mul]
  rw [HahnSeries.SummableFamily.hsum_mul]
  rw [← jLaurent_eq_hsum_jTerm a₁ M hM,
    ← jLaurent_eq_hsum_jTerm a₂ M hM,
    ← jLaurent_eq_hsum_jTerm a₃ M hM,
    ← jLaurent_eq_hsum_jTerm a₄ M hM]

inductive RiemannSide where
  | lhs
  | rhs₁
  | rhs₂
deriving DecidableEq

set_option maxHeartbeats 2000000 in
def riemannSideEmb (side : RiemannSide) : ZQuad ↪ RiemannSide × ZQuad where
  toFun u := (side, u)
  inj' := by
    intro u v h
    exact (Prod.mk.inj h).2

set_option maxHeartbeats 2000000 in
@[simp] theorem riemannSideEmb_apply (side : RiemannSide) (u : ZQuad) :
    riemannSideEmb side u = (side, u) := rfl

set_option maxHeartbeats 2000000 in
theorem riemannSideEmb_notin_range {side side' : RiemannSide} (h : side' ≠ side)
    (u : ZQuad) :
    (side', u) ∉ Set.range (riemannSideEmb side) := by
  rintro ⟨v, hv⟩
  exact h (Prod.mk.inj hv).1.symm

set_option maxHeartbeats 2000000 in
@[simp] theorem embDomain_riemannSide_same
    (F : HahnSeries.SummableFamily ℤ ℚ ZQuad) (side : RiemannSide) (u : ZQuad) :
    F.embDomain (riemannSideEmb side) (side, u) = F u := by
  exact HahnSeries.SummableFamily.embDomain_image F (riemannSideEmb side)

set_option maxHeartbeats 2000000 in
@[simp] theorem embDomain_riemannSide_ne
    (F : HahnSeries.SummableFamily ℤ ℚ ZQuad) {side side' : RiemannSide}
    (h : side' ≠ side) (u : ZQuad) :
    F.embDomain (riemannSideEmb side) (side', u) = 0 := by
  exact HahnSeries.SummableFamily.embDomain_of_notMem_range F (riemannSideEmb side)
    (riemannSideEmb_notin_range h u)

set_option maxHeartbeats 2000000 in
noncomputable def riemannDiffFamily (M : ℤ) (hM : 0 < M)
    (A B C D : ℤ) : HahnSeries.SummableFamily ℤ ℚ (RiemannSide × ZQuad) :=
  (jQuadFamily (A + C) (A - C) (B + D) (B - D) M hM).embDomain
      (riemannSideEmb RiemannSide.lhs) -
    (jQuadFamily (A + D) (A - D) (B + C) (B - C) M hM).embDomain
      (riemannSideEmb RiemannSide.rhs₁) -
      ((Qpow (B - C)) •
        jQuadFamily (A + B) (A - B) (C + D) (C - D) M hM).embDomain
        (riemannSideEmb RiemannSide.rhs₂)

set_option maxHeartbeats 2000000 in
@[simp] theorem riemannDiffFamily_lhs_apply (M : ℤ) (hM : 0 < M)
    (A B C D : ℤ) (u : ZQuad) :
    riemannDiffFamily M hM A B C D (RiemannSide.lhs, u) =
      jQuadTerm (A + C) (A - C) (B + D) (B - D) M u := by
  unfold riemannDiffFamily
  simp

set_option maxHeartbeats 2000000 in
@[simp] theorem riemannDiffFamily_rhs₁_apply (M : ℤ) (hM : 0 < M)
    (A B C D : ℤ) (u : ZQuad) :
    riemannDiffFamily M hM A B C D (RiemannSide.rhs₁, u) =
      -jQuadTerm (A + D) (A - D) (B + C) (B - C) M u := by
  unfold riemannDiffFamily
  simp

set_option maxHeartbeats 2000000 in
@[simp] theorem riemannDiffFamily_rhs₂_apply (M : ℤ) (hM : 0 < M)
    (A B C D : ℤ) (u : ZQuad) :
    riemannDiffFamily M hM A B C D (RiemannSide.rhs₂, u) =
      -(Qpow (B - C) * jQuadTerm (A + B) (A - B) (C + D) (C - D) M u) := by
  unfold riemannDiffFamily
  simp
  rfl

set_option maxHeartbeats 2000000 in
theorem riemannDiffFamily_hsum (M : ℤ) (hM : 0 < M) (A B C D : ℤ) :
    (riemannDiffFamily M hM A B C D).hsum =
      jLaurent (A + C) M * jLaurent (A - C) M *
          jLaurent (B + D) M * jLaurent (B - D) M -
        jLaurent (A + D) M * jLaurent (A - D) M *
          jLaurent (B + C) M * jLaurent (B - C) M -
          Qpow (B - C) * jLaurent (A + B) M * jLaurent (A - B) M *
            jLaurent (C + D) M * jLaurent (C - D) M := by
  unfold riemannDiffFamily
  rw [HahnSeries.SummableFamily.hsum_sub, HahnSeries.SummableFamily.hsum_sub]
  rw [HahnSeries.SummableFamily.hsum_embDomain,
    HahnSeries.SummableFamily.hsum_embDomain,
    HahnSeries.SummableFamily.hsum_embDomain]
  rw [HahnSeries.SummableFamily.hsum_smul]
  rw [jQuadFamily_hsum, jQuadFamily_hsum, jQuadFamily_hsum]
  ring

set_option maxHeartbeats 2000000 in
def riemannEvenLR (u : ZQuad) : ZQuad where
  p := (u.p + u.q + u.r - u.s) / 2
  q := (u.p + u.q - u.r + u.s) / 2
  r := (u.r + u.s + u.p - u.q) / 2
  s := (u.r + u.s - u.p + u.q) / 2

set_option maxHeartbeats 2000000 in
def riemannOddLR₂ (u : ZQuad) : ZQuad where
  p := (u.p + u.q + u.r + u.s - 1) / 2
  q := (u.p + u.q - u.r - u.s + 1) / 2
  r := (u.p - u.q + u.r - u.s + 1) / 2
  s := (u.p - u.q - u.r + u.s + 1) / 2

set_option maxHeartbeats 2000000 in
def riemannRhs₁OddRhs₂ (u : ZQuad) : ZQuad where
  p := (u.p + u.q + u.r + u.s - 1) / 2
  q := (u.p + u.q - u.r - u.s + 1) / 2
  r := (u.p - u.q + u.r - u.s + 1) / 2
  s := (-u.p + u.q + u.r - u.s + 1) / 2

set_option maxHeartbeats 2000000 in
def riemannRhs₂EvenRhs₁ (u : ZQuad) : ZQuad where
  p := (u.p + u.q + u.r - u.s) / 2
  q := (u.p + u.q - u.r + u.s) / 2
  r := (u.p - u.q + u.r + u.s) / 2
  s := (u.p - u.q - u.r - u.s) / 2 + 1

set_option maxHeartbeats 2000000 in
private theorem riemannEvenLR_sum_eq (u : ZQuad) (h : 2 ∣ u.sum) :
    (riemannEvenLR u).sum = u.sum := by
  rcases u with ⟨p, q, r, s⟩
  rcases h with ⟨k, hk⟩
  change p + q + r + s = 2 * k at hk
  unfold riemannEvenLR ZQuad.sum
  dsimp
  have hpdiv : 2 ∣ p + q + r - s := by refine ⟨k - s, by omega⟩
  have hqdiv : 2 ∣ p + q - r + s := by refine ⟨k - r, by omega⟩
  have hrdiv : 2 ∣ r + s + p - q := by refine ⟨k - q, by omega⟩
  have hsdiv : 2 ∣ r + s - p + q := by refine ⟨k - p, by omega⟩
  have hp : 2 * ((p + q + r - s) / 2) = p + q + r - s :=
    Int.mul_ediv_cancel' hpdiv
  have hq : 2 * ((p + q - r + s) / 2) = p + q - r + s :=
    Int.mul_ediv_cancel' hqdiv
  have hr : 2 * ((r + s + p - q) / 2) = r + s + p - q :=
    Int.mul_ediv_cancel' hrdiv
  have hs : 2 * ((r + s - p + q) / 2) = r + s - p + q :=
    Int.mul_ediv_cancel' hsdiv
  omega

set_option maxHeartbeats 2000000 in
private theorem riemannEvenLR_even (u : ZQuad) (h : 2 ∣ u.sum) :
    2 ∣ (riemannEvenLR u).sum := by
  rw [riemannEvenLR_sum_eq u h]
  exact h

set_option maxHeartbeats 2000000 in
private theorem riemannEvenLR_involutive (u : ZQuad) (h : 2 ∣ u.sum) :
    riemannEvenLR (riemannEvenLR u) = u := by
  rcases u with ⟨p, q, r, s⟩
  rcases h with ⟨k, hk⟩
  change p + q + r + s = 2 * k at hk
  unfold riemannEvenLR
  dsimp
  have hpdiv : 2 ∣ p + q + r - s := by refine ⟨k - s, by omega⟩
  have hqdiv : 2 ∣ p + q - r + s := by refine ⟨k - r, by omega⟩
  have hrdiv : 2 ∣ r + s + p - q := by refine ⟨k - q, by omega⟩
  have hsdiv : 2 ∣ r + s - p + q := by refine ⟨k - p, by omega⟩
  have hp : 2 * ((p + q + r - s) / 2) = p + q + r - s :=
    Int.mul_ediv_cancel' hpdiv
  have hq : 2 * ((p + q - r + s) / 2) = p + q - r + s :=
    Int.mul_ediv_cancel' hqdiv
  have hr : 2 * ((r + s + p - q) / 2) = r + s + p - q :=
    Int.mul_ediv_cancel' hrdiv
  have hs : 2 * ((r + s - p + q) / 2) = r + s - p + q :=
    Int.mul_ediv_cancel' hsdiv
  apply ZQuad.ext <;> dsimp
  · have hdiv :
        2 ∣ (p + q + r - s) / 2 + (p + q - r + s) / 2 +
            (r + s + p - q) / 2 - (r + s - p + q) / 2 := by
      refine ⟨p, by omega⟩
    have hhalf := Int.mul_ediv_cancel' hdiv
    omega
  · have hdiv :
        2 ∣ (p + q + r - s) / 2 + (p + q - r + s) / 2 -
            (r + s + p - q) / 2 + (r + s - p + q) / 2 := by
      refine ⟨q, by omega⟩
    have hhalf := Int.mul_ediv_cancel' hdiv
    omega
  · have hdiv :
        2 ∣ (r + s + p - q) / 2 + (r + s - p + q) / 2 +
            (p + q + r - s) / 2 - (p + q - r + s) / 2 := by
      refine ⟨r, by omega⟩
    have hhalf := Int.mul_ediv_cancel' hdiv
    omega
  · have hdiv :
        2 ∣ (r + s + p - q) / 2 + (r + s - p + q) / 2 -
            (p + q + r - s) / 2 + (p + q - r + s) / 2 := by
      refine ⟨s, by omega⟩
    have hhalf := Int.mul_ediv_cancel' hdiv
    omega

set_option maxHeartbeats 2000000 in
private theorem riemannOddLR₂_sum_eq (u : ZQuad) (h : ¬ 2 ∣ u.sum) :
    (riemannOddLR₂ u).sum = 2 * u.p + 1 := by
  rcases u with ⟨p, q, r, s⟩
  have hodd : Odd (p + q + r + s) := odd_of_not_two_dvd h
  rcases hodd with ⟨k, hk⟩
  change p + q + r + s = 2 * k + 1 at hk
  unfold riemannOddLR₂ ZQuad.sum
  dsimp
  have hxdiv : 2 ∣ p + q + r + s - 1 := by refine ⟨k, by omega⟩
  have hydiv : 2 ∣ p + q - r - s + 1 := by refine ⟨k - r - s + 1, by omega⟩
  have hzdiv : 2 ∣ p - q + r - s + 1 := by refine ⟨k - q - s + 1, by omega⟩
  have hwdiv : 2 ∣ p - q - r + s + 1 := by refine ⟨k - q - r + 1, by omega⟩
  have hx : 2 * ((p + q + r + s - 1) / 2) = p + q + r + s - 1 :=
    Int.mul_ediv_cancel' hxdiv
  have hy : 2 * ((p + q - r - s + 1) / 2) = p + q - r - s + 1 :=
    Int.mul_ediv_cancel' hydiv
  have hz : 2 * ((p - q + r - s + 1) / 2) = p - q + r - s + 1 :=
    Int.mul_ediv_cancel' hzdiv
  have hw : 2 * ((p - q - r + s + 1) / 2) = p - q - r + s + 1 :=
    Int.mul_ediv_cancel' hwdiv
  omega

set_option maxHeartbeats 2000000 in
private theorem riemannOddLR₂_odd (u : ZQuad) (h : ¬ 2 ∣ u.sum) :
    ¬ 2 ∣ (riemannOddLR₂ u).sum := by
  have hsum := riemannOddLR₂_sum_eq u h
  apply not_two_dvd_of_odd
  refine ⟨u.p, ?_⟩
  omega

set_option maxHeartbeats 2000000 in
private theorem riemannOddLR₂_involutive (u : ZQuad) (h : ¬ 2 ∣ u.sum) :
    riemannOddLR₂ (riemannOddLR₂ u) = u := by
  rcases u with ⟨p, q, r, s⟩
  have hodd : Odd (p + q + r + s) := odd_of_not_two_dvd h
  rcases hodd with ⟨k, hk⟩
  change p + q + r + s = 2 * k + 1 at hk
  unfold riemannOddLR₂
  dsimp
  have hxdiv : 2 ∣ p + q + r + s - 1 := by refine ⟨k, by omega⟩
  have hydiv : 2 ∣ p + q - r - s + 1 := by refine ⟨k - r - s + 1, by omega⟩
  have hzdiv : 2 ∣ p - q + r - s + 1 := by refine ⟨k - q - s + 1, by omega⟩
  have hwdiv : 2 ∣ p - q - r + s + 1 := by refine ⟨k - q - r + 1, by omega⟩
  have hx : 2 * ((p + q + r + s - 1) / 2) = p + q + r + s - 1 :=
    Int.mul_ediv_cancel' hxdiv
  have hy : 2 * ((p + q - r - s + 1) / 2) = p + q - r - s + 1 :=
    Int.mul_ediv_cancel' hydiv
  have hz : 2 * ((p - q + r - s + 1) / 2) = p - q + r - s + 1 :=
    Int.mul_ediv_cancel' hzdiv
  have hw : 2 * ((p - q - r + s + 1) / 2) = p - q - r + s + 1 :=
    Int.mul_ediv_cancel' hwdiv
  apply ZQuad.ext <;> dsimp
  · have hdiv :
        2 ∣ (p + q + r + s - 1) / 2 + (p + q - r - s + 1) / 2 +
              (p - q + r - s + 1) / 2 +
            (p - q - r + s + 1) / 2 - 1 := by
      refine ⟨p, by omega⟩
    have hhalf := Int.mul_ediv_cancel' hdiv
    omega
  · have hdiv :
        2 ∣ (p + q + r + s - 1) / 2 + (p + q - r - s + 1) / 2 -
              (p - q + r - s + 1) / 2 -
            (p - q - r + s + 1) / 2 + 1 := by
      refine ⟨q, by omega⟩
    have hhalf := Int.mul_ediv_cancel' hdiv
    omega
  · have hdiv :
        2 ∣ (p + q + r + s - 1) / 2 - (p + q - r - s + 1) / 2 +
              (p - q + r - s + 1) / 2 -
            (p - q - r + s + 1) / 2 + 1 := by
      refine ⟨r, by omega⟩
    have hhalf := Int.mul_ediv_cancel' hdiv
    omega
  · have hdiv :
        2 ∣ (p + q + r + s - 1) / 2 - (p + q - r - s + 1) / 2 -
              (p - q + r - s + 1) / 2 +
            (p - q - r + s + 1) / 2 + 1 := by
      refine ⟨s, by omega⟩
    have hhalf := Int.mul_ediv_cancel' hdiv
    omega

set_option maxHeartbeats 2000000 in
private theorem riemannRhs₁OddRhs₂_even (u : ZQuad) (h : ¬ 2 ∣ u.sum) :
    2 ∣ (riemannRhs₁OddRhs₂ u).sum := by
  rcases u with ⟨p, q, r, s⟩
  have hodd : Odd (p + q + r + s) := odd_of_not_two_dvd h
  rcases hodd with ⟨k, hk⟩
  change p + q + r + s = 2 * k + 1 at hk
  unfold riemannRhs₁OddRhs₂ ZQuad.sum
  dsimp
  have hxdiv : 2 ∣ p + q + r + s - 1 := by refine ⟨k, by omega⟩
  have hydiv : 2 ∣ p + q - r - s + 1 := by refine ⟨k - r - s + 1, by omega⟩
  have hzdiv : 2 ∣ p - q + r - s + 1 := by refine ⟨k - q - s + 1, by omega⟩
  have hwdiv : 2 ∣ -p + q + r - s + 1 := by refine ⟨k - p - s + 1, by omega⟩
  have hx : 2 * ((p + q + r + s - 1) / 2) = p + q + r + s - 1 :=
    Int.mul_ediv_cancel' hxdiv
  have hy : 2 * ((p + q - r - s + 1) / 2) = p + q - r - s + 1 :=
    Int.mul_ediv_cancel' hydiv
  have hz : 2 * ((p - q + r - s + 1) / 2) = p - q + r - s + 1 :=
    Int.mul_ediv_cancel' hzdiv
  have hw : 2 * ((-p + q + r - s + 1) / 2) = -p + q + r - s + 1 :=
    Int.mul_ediv_cancel' hwdiv
  refine ⟨k - s + 1, ?_⟩
  omega

set_option maxHeartbeats 2000000 in
private theorem riemannRhs₂EvenRhs₁_odd (u : ZQuad) (h : 2 ∣ u.sum) :
    ¬ 2 ∣ (riemannRhs₂EvenRhs₁ u).sum := by
  rcases u with ⟨x, y, z, w⟩
  rcases h with ⟨k, hk⟩
  change x + y + z + w = 2 * k at hk
  unfold riemannRhs₂EvenRhs₁ ZQuad.sum
  dsimp
  have hpdiv : 2 ∣ x + y + z - w := by refine ⟨k - w, by omega⟩
  have hqdiv : 2 ∣ x + y - z + w := by refine ⟨k - z, by omega⟩
  have hrdiv : 2 ∣ x - y + z + w := by refine ⟨k - y, by omega⟩
  have hsdiv : 2 ∣ x - y - z - w := by refine ⟨x - k, by omega⟩
  have hp : 2 * ((x + y + z - w) / 2) = x + y + z - w :=
    Int.mul_ediv_cancel' hpdiv
  have hq : 2 * ((x + y - z + w) / 2) = x + y - z + w :=
    Int.mul_ediv_cancel' hqdiv
  have hr : 2 * ((x - y + z + w) / 2) = x - y + z + w :=
    Int.mul_ediv_cancel' hrdiv
  have hs : 2 * ((x - y - z - w) / 2) = x - y - z - w :=
    Int.mul_ediv_cancel' hsdiv
  apply not_two_dvd_of_odd
  refine ⟨x, ?_⟩
  omega

set_option maxHeartbeats 2000000 in
private theorem riemannRhs₁OddRhs₂_left_inverse (u : ZQuad) (h : ¬ 2 ∣ u.sum) :
    riemannRhs₂EvenRhs₁ (riemannRhs₁OddRhs₂ u) = u := by
  rcases u with ⟨p, q, r, s⟩
  have hodd : Odd (p + q + r + s) := odd_of_not_two_dvd h
  rcases hodd with ⟨k, hk⟩
  change p + q + r + s = 2 * k + 1 at hk
  unfold riemannRhs₁OddRhs₂ riemannRhs₂EvenRhs₁
  dsimp
  have hxdiv : 2 ∣ p + q + r + s - 1 := by refine ⟨k, by omega⟩
  have hydiv : 2 ∣ p + q - r - s + 1 := by refine ⟨k - r - s + 1, by omega⟩
  have hzdiv : 2 ∣ p - q + r - s + 1 := by refine ⟨k - q - s + 1, by omega⟩
  have hwdiv : 2 ∣ -p + q + r - s + 1 := by refine ⟨k - p - s + 1, by omega⟩
  have hx : 2 * ((p + q + r + s - 1) / 2) = p + q + r + s - 1 :=
    Int.mul_ediv_cancel' hxdiv
  have hy : 2 * ((p + q - r - s + 1) / 2) = p + q - r - s + 1 :=
    Int.mul_ediv_cancel' hydiv
  have hz : 2 * ((p - q + r - s + 1) / 2) = p - q + r - s + 1 :=
    Int.mul_ediv_cancel' hzdiv
  have hw : 2 * ((-p + q + r - s + 1) / 2) = -p + q + r - s + 1 :=
    Int.mul_ediv_cancel' hwdiv
  apply ZQuad.ext <;> dsimp
  · have hdiv :
        2 ∣ (p + q + r + s - 1) / 2 + (p + q - r - s + 1) / 2 +
            (p - q + r - s + 1) / 2 - (-p + q + r - s + 1) / 2 := by
      refine ⟨p, by omega⟩
    have hhalf := Int.mul_ediv_cancel' hdiv
    omega
  · have hdiv :
        2 ∣ (p + q + r + s - 1) / 2 + (p + q - r - s + 1) / 2 -
            (p - q + r - s + 1) / 2 + (-p + q + r - s + 1) / 2 := by
      refine ⟨q, by omega⟩
    have hhalf := Int.mul_ediv_cancel' hdiv
    omega
  · have hdiv :
        2 ∣ (p + q + r + s - 1) / 2 - (p + q - r - s + 1) / 2 +
            (p - q + r - s + 1) / 2 + (-p + q + r - s + 1) / 2 := by
      refine ⟨r, by omega⟩
    have hhalf := Int.mul_ediv_cancel' hdiv
    omega
  · have hdiv :
        2 ∣ (p + q + r + s - 1) / 2 - (p + q - r - s + 1) / 2 -
            (p - q + r - s + 1) / 2 - (-p + q + r - s + 1) / 2 := by
      refine ⟨s - 1, by omega⟩
    have hhalf := Int.mul_ediv_cancel' hdiv
    omega

set_option maxHeartbeats 2000000 in
private theorem riemannRhs₂EvenRhs₁_right_inverse (u : ZQuad) (h : 2 ∣ u.sum) :
    riemannRhs₁OddRhs₂ (riemannRhs₂EvenRhs₁ u) = u := by
  rcases u with ⟨x, y, z, w⟩
  rcases h with ⟨k, hk⟩
  change x + y + z + w = 2 * k at hk
  unfold riemannRhs₂EvenRhs₁ riemannRhs₁OddRhs₂
  dsimp
  have hpdiv : 2 ∣ x + y + z - w := by refine ⟨k - w, by omega⟩
  have hqdiv : 2 ∣ x + y - z + w := by refine ⟨k - z, by omega⟩
  have hrdiv : 2 ∣ x - y + z + w := by refine ⟨k - y, by omega⟩
  have hsdiv : 2 ∣ x - y - z - w := by refine ⟨x - k, by omega⟩
  have hp : 2 * ((x + y + z - w) / 2) = x + y + z - w :=
    Int.mul_ediv_cancel' hpdiv
  have hq : 2 * ((x + y - z + w) / 2) = x + y - z + w :=
    Int.mul_ediv_cancel' hqdiv
  have hr : 2 * ((x - y + z + w) / 2) = x - y + z + w :=
    Int.mul_ediv_cancel' hrdiv
  have hs : 2 * ((x - y - z - w) / 2) = x - y - z - w :=
    Int.mul_ediv_cancel' hsdiv
  apply ZQuad.ext <;> dsimp
  · have hdiv :
        2 ∣ (x + y + z - w) / 2 + (x + y - z + w) / 2 +
              (x - y + z + w) / 2 +
            ((x - y - z - w) / 2 + 1) - 1 := by
      refine ⟨x, by omega⟩
    have hhalf := Int.mul_ediv_cancel' hdiv
    omega
  · have hdiv :
        2 ∣ (x + y + z - w) / 2 + (x + y - z + w) / 2 -
              (x - y + z + w) / 2 -
            ((x - y - z - w) / 2 + 1) + 1 := by
      refine ⟨y, by omega⟩
    have hhalf := Int.mul_ediv_cancel' hdiv
    omega
  · have hdiv :
        2 ∣ (x + y + z - w) / 2 - (x + y - z + w) / 2 +
              (x - y + z + w) / 2 -
            ((x - y - z - w) / 2 + 1) + 1 := by
      refine ⟨z, by omega⟩
    have hhalf := Int.mul_ediv_cancel' hdiv
    omega
  · have hdiv :
        2 ∣ -((x + y + z - w) / 2) + (x + y - z + w) / 2 +
              (x - y + z + w) / 2 -
            ((x - y - z - w) / 2 + 1) + 1 := by
      refine ⟨w, by omega⟩
    have hhalf := Int.mul_ediv_cancel' hdiv
    omega
set_option maxHeartbeats 2000000 in
private theorem riemann_evenLR_expTwice_of_halves
    (M A B C D p q r s p' q' r' s' : ℤ)
    (hp : 2 * p' = p + q + r - s)
    (hq : 2 * q' = p + q - r + s)
    (hr : 2 * r' = r + s + p - q)
    (hs : 2 * s' = r + s - p + q) :
    jExpTwice (A + C) M p + jExpTwice (A - C) M q +
        jExpTwice (B + D) M r + jExpTwice (B - D) M s =
      jExpTwice (A + D) M p' + jExpTwice (A - D) M q' +
        jExpTwice (B + C) M r' + jExpTwice (B - C) M s' := by
  apply Int.cast_injective (α := ℚ)
  have hpQ : (p' : ℚ) = ((p + q + r - s : ℤ) : ℚ) / 2 := by
    norm_num [← hp]
  have hqQ : (q' : ℚ) = ((p + q - r + s : ℤ) : ℚ) / 2 := by
    norm_num [← hq]
  have hrQ : (r' : ℚ) = ((r + s + p - q : ℤ) : ℚ) / 2 := by
    norm_num [← hr]
  have hsQ : (s' : ℚ) = ((r + s - p + q : ℤ) : ℚ) / 2 := by
    norm_num [← hs]
  simp only [Int.cast_add]
  unfold jExpTwice
  norm_num [hpQ, hqQ, hrQ, hsQ]
  ring

set_option maxHeartbeats 2000000 in
private theorem riemann_oddLR₂_expTwice_of_halves
    (M A B C D p q r s x y z w : ℤ)
    (hx : 2 * x = p + q + r + s - 1)
    (hy : 2 * y = p + q - r - s + 1)
    (hz : 2 * z = p - q + r - s + 1)
    (hw : 2 * w = p - q - r + s + 1) :
    jExpTwice (A + C) M p + jExpTwice (A - C) M q +
        jExpTwice (B + D) M r + jExpTwice (B - D) M s =
      2 * (B - C) +
        (jExpTwice (A + B) M x + jExpTwice (A - B) M y +
          jExpTwice (C + D) M z + jExpTwice (C - D) M w) := by
  apply Int.cast_injective (α := ℚ)
  have hxQ : (x : ℚ) = ((p + q + r + s - 1 : ℤ) : ℚ) / 2 := by
    norm_num [← hx]
  have hyQ : (y : ℚ) = ((p + q - r - s + 1 : ℤ) : ℚ) / 2 := by
    norm_num [← hy]
  have hzQ : (z : ℚ) = ((p - q + r - s + 1 : ℤ) : ℚ) / 2 := by
    norm_num [← hz]
  have hwQ : (w : ℚ) = ((p - q - r + s + 1 : ℤ) : ℚ) / 2 := by
    norm_num [← hw]
  simp only [Int.cast_add]
  unfold jExpTwice
  norm_num [hxQ, hyQ, hzQ, hwQ]
  ring

set_option maxHeartbeats 2000000 in
private theorem riemann_rhs₁Odd_rhs₂_expTwice_of_halves
    (M A B C D p q r s x y z w : ℤ)
    (hx : 2 * x = p + q + r + s - 1)
    (hy : 2 * y = p + q - r - s + 1)
    (hz : 2 * z = p - q + r - s + 1)
    (hw : 2 * w = -p + q + r - s + 1) :
    jExpTwice (A + D) M p + jExpTwice (A - D) M q +
        jExpTwice (B + C) M r + jExpTwice (B - C) M s =
      2 * (B - C) +
        (jExpTwice (A + B) M x + jExpTwice (A - B) M y +
          jExpTwice (C + D) M z + jExpTwice (C - D) M w) := by
  apply Int.cast_injective (α := ℚ)
  have hxQ : (x : ℚ) = ((p + q + r + s - 1 : ℤ) : ℚ) / 2 := by
    norm_num [← hx]
  have hyQ : (y : ℚ) = ((p + q - r - s + 1 : ℤ) : ℚ) / 2 := by
    norm_num [← hy]
  have hzQ : (z : ℚ) = ((p - q + r - s + 1 : ℤ) : ℚ) / 2 := by
    norm_num [← hz]
  have hwQ : (w : ℚ) = ((-p + q + r - s + 1 : ℤ) : ℚ) / 2 := by
    norm_num [← hw]
  simp only [Int.cast_add]
  unfold jExpTwice
  norm_num [hxQ, hyQ, hzQ, hwQ]
  ring

set_option maxHeartbeats 2000000 in
private theorem riemann_rhs₂Even_rhs₁_expTwice_of_halves
    (M A B C D x y z w p q r s : ℤ)
    (hp : 2 * p = x + y + z - w)
    (hq : 2 * q = x + y - z + w)
    (hr : 2 * r = x - y + z + w)
    (hs : 2 * s = x - y - z - w + 2) :
    2 * (B - C) +
        (jExpTwice (A + B) M x + jExpTwice (A - B) M y +
          jExpTwice (C + D) M z + jExpTwice (C - D) M w) =
      jExpTwice (A + D) M p + jExpTwice (A - D) M q +
        jExpTwice (B + C) M r + jExpTwice (B - C) M s := by
  apply Int.cast_injective (α := ℚ)
  have hpQ : (p : ℚ) = ((x + y + z - w : ℤ) : ℚ) / 2 := by
    norm_num [← hp]
  have hqQ : (q : ℚ) = ((x + y - z + w : ℤ) : ℚ) / 2 := by
    norm_num [← hq]
  have hrQ : (r : ℚ) = ((x - y + z + w : ℤ) : ℚ) / 2 := by
    norm_num [← hr]
  have hsQ : (s : ℚ) = ((x - y - z - w + 2 : ℤ) : ℚ) / 2 := by
    norm_num [← hs]
  simp only [Int.cast_add]
  unfold jExpTwice
  norm_num [hpQ, hqQ, hrQ, hsQ]
  ring

set_option maxHeartbeats 2000000 in
private theorem riemannEvenLR_exp (M A B C D : ℤ) (u : ZQuad) (h : 2 ∣ u.sum) :
    jQuadExp (A + C) (A - C) (B + D) (B - D) M u =
      jQuadExp (A + D) (A - D) (B + C) (B - C) M (riemannEvenLR u) := by
  rcases u with ⟨p, q, r, s⟩
  rcases h with ⟨k, hk⟩
  change p + q + r + s = 2 * k at hk
  unfold riemannEvenLR
  dsimp
  have hpdiv : 2 ∣ p + q + r - s := by refine ⟨k - s, by omega⟩
  have hqdiv : 2 ∣ p + q - r + s := by refine ⟨k - r, by omega⟩
  have hrdiv : 2 ∣ r + s + p - q := by refine ⟨k - q, by omega⟩
  have hsdiv : 2 ∣ r + s - p + q := by refine ⟨k - p, by omega⟩
  have hp : 2 * ((p + q + r - s) / 2) = p + q + r - s :=
    Int.mul_ediv_cancel' hpdiv
  have hq : 2 * ((p + q - r + s) / 2) = p + q - r + s :=
    Int.mul_ediv_cancel' hqdiv
  have hr : 2 * ((r + s + p - q) / 2) = r + s + p - q :=
    Int.mul_ediv_cancel' hrdiv
  have hs : 2 * ((r + s - p + q) / 2) = r + s - p + q :=
    Int.mul_ediv_cancel' hsdiv
  have htw := riemann_evenLR_expTwice_of_halves M A B C D p q r s
    ((p + q + r - s) / 2) ((p + q - r + s) / 2)
    ((r + s + p - q) / 2) ((r + s - p + q) / 2) hp hq hr hs
  have hL := two_mul_jQuadExp (A + C) (A - C) (B + D) (B - D) M ⟨p, q, r, s⟩
  have hR := two_mul_jQuadExp (A + D) (A - D) (B + C) (B - C) M
    ⟨(p + q + r - s) / 2, (p + q - r + s) / 2,
      (r + s + p - q) / 2, (r + s - p + q) / 2⟩
  unfold jQuadExpTwice at hL hR
  nlinarith

set_option maxHeartbeats 2000000 in
private theorem riemannEvenLR_sign (u : ZQuad) (h : 2 ∣ u.sum) :
    negOnePowIntQ (riemannEvenLR u).sum = negOnePowIntQ u.sum := by
  have hsum := riemannEvenLR_sum_eq u h
  apply negOnePowIntQ_eq_of_even_sub
  refine ⟨0, ?_⟩
  omega

set_option maxHeartbeats 2000000 in
private theorem riemannOddLR₂_exp (M A B C D : ℤ) (u : ZQuad) (h : ¬ 2 ∣ u.sum) :
    jQuadExp (A + C) (A - C) (B + D) (B - D) M u =
      (B - C) + jQuadExp (A + B) (A - B) (C + D) (C - D) M (riemannOddLR₂ u) := by
  rcases u with ⟨p, q, r, s⟩
  have hodd : Odd (p + q + r + s) := odd_of_not_two_dvd h
  rcases hodd with ⟨k, hk⟩
  change p + q + r + s = 2 * k + 1 at hk
  unfold riemannOddLR₂
  dsimp
  have hxdiv : 2 ∣ p + q + r + s - 1 := by refine ⟨k, by omega⟩
  have hydiv : 2 ∣ p + q - r - s + 1 := by refine ⟨k - r - s + 1, by omega⟩
  have hzdiv : 2 ∣ p - q + r - s + 1 := by refine ⟨k - q - s + 1, by omega⟩
  have hwdiv : 2 ∣ p - q - r + s + 1 := by refine ⟨k - q - r + 1, by omega⟩
  have hx : 2 * ((p + q + r + s - 1) / 2) = p + q + r + s - 1 :=
    Int.mul_ediv_cancel' hxdiv
  have hy : 2 * ((p + q - r - s + 1) / 2) = p + q - r - s + 1 :=
    Int.mul_ediv_cancel' hydiv
  have hz : 2 * ((p - q + r - s + 1) / 2) = p - q + r - s + 1 :=
    Int.mul_ediv_cancel' hzdiv
  have hw : 2 * ((p - q - r + s + 1) / 2) = p - q - r + s + 1 :=
    Int.mul_ediv_cancel' hwdiv
  have htw := riemann_oddLR₂_expTwice_of_halves M A B C D p q r s
    ((p + q + r + s - 1) / 2) ((p + q - r - s + 1) / 2)
    ((p - q + r - s + 1) / 2) ((p - q - r + s + 1) / 2) hx hy hz hw
  have hL := two_mul_jQuadExp (A + C) (A - C) (B + D) (B - D) M ⟨p, q, r, s⟩
  have hR := two_mul_jQuadExp (A + B) (A - B) (C + D) (C - D) M
    ⟨(p + q + r + s - 1) / 2, (p + q - r - s + 1) / 2,
      (p - q + r - s + 1) / 2, (p - q - r + s + 1) / 2⟩
  unfold jQuadExpTwice at hL hR
  nlinarith

set_option maxHeartbeats 2000000 in
private theorem riemannOddLR₂_sign (u : ZQuad) (h : ¬ 2 ∣ u.sum) :
    negOnePowIntQ (riemannOddLR₂ u).sum = negOnePowIntQ u.sum := by
  rcases u with ⟨p, q, r, s⟩
  change ¬ 2 ∣ p + q + r + s at h
  have hodd : Odd (p + q + r + s) := odd_of_not_two_dvd h
  have hout : Odd (riemannOddLR₂ ⟨p, q, r, s⟩).sum :=
    odd_of_not_two_dvd (riemannOddLR₂_odd ⟨p, q, r, s⟩ h)
  change negOnePowIntQ (riemannOddLR₂ ⟨p, q, r, s⟩).sum =
    negOnePowIntQ (p + q + r + s)
  rw [negOnePowIntQ_of_odd hout, negOnePowIntQ_of_odd hodd]

set_option maxHeartbeats 2000000 in
private theorem riemannRhs₁OddRhs₂_exp (M A B C D : ℤ) (u : ZQuad)
    (h : ¬ 2 ∣ u.sum) :
    jQuadExp (A + D) (A - D) (B + C) (B - C) M u =
      (B - C) + jQuadExp (A + B) (A - B) (C + D) (C - D) M
        (riemannRhs₁OddRhs₂ u) := by
  rcases u with ⟨p, q, r, s⟩
  have hodd : Odd (p + q + r + s) := odd_of_not_two_dvd h
  rcases hodd with ⟨k, hk⟩
  change p + q + r + s = 2 * k + 1 at hk
  unfold riemannRhs₁OddRhs₂
  dsimp
  have hxdiv : 2 ∣ p + q + r + s - 1 := by refine ⟨k, by omega⟩
  have hydiv : 2 ∣ p + q - r - s + 1 := by refine ⟨k - r - s + 1, by omega⟩
  have hzdiv : 2 ∣ p - q + r - s + 1 := by refine ⟨k - q - s + 1, by omega⟩
  have hwdiv : 2 ∣ -p + q + r - s + 1 := by refine ⟨k - p - s + 1, by omega⟩
  have hx : 2 * ((p + q + r + s - 1) / 2) = p + q + r + s - 1 :=
    Int.mul_ediv_cancel' hxdiv
  have hy : 2 * ((p + q - r - s + 1) / 2) = p + q - r - s + 1 :=
    Int.mul_ediv_cancel' hydiv
  have hz : 2 * ((p - q + r - s + 1) / 2) = p - q + r - s + 1 :=
    Int.mul_ediv_cancel' hzdiv
  have hw : 2 * ((-p + q + r - s + 1) / 2) = -p + q + r - s + 1 :=
    Int.mul_ediv_cancel' hwdiv
  have htw := riemann_rhs₁Odd_rhs₂_expTwice_of_halves M A B C D p q r s
    ((p + q + r + s - 1) / 2) ((p + q - r - s + 1) / 2)
    ((p - q + r - s + 1) / 2) ((-p + q + r - s + 1) / 2) hx hy hz hw
  have hL := two_mul_jQuadExp (A + D) (A - D) (B + C) (B - C) M ⟨p, q, r, s⟩
  have hR := two_mul_jQuadExp (A + B) (A - B) (C + D) (C - D) M
    ⟨(p + q + r + s - 1) / 2, (p + q - r - s + 1) / 2,
      (p - q + r - s + 1) / 2, (-p + q + r - s + 1) / 2⟩
  unfold jQuadExpTwice at hL hR
  nlinarith

set_option maxHeartbeats 2000000 in
private theorem riemannRhs₁OddRhs₂_sign (u : ZQuad) (h : ¬ 2 ∣ u.sum) :
    negOnePowIntQ (riemannRhs₁OddRhs₂ u).sum = -negOnePowIntQ u.sum := by
  have hout := riemannRhs₁OddRhs₂_even u h
  have hin : Odd u.sum := odd_of_not_two_dvd h
  apply negOnePowIntQ_eq_neg_of_odd_sub
  rcases hout with ⟨k, hk⟩
  rcases hin with ⟨l, hl⟩
  refine ⟨k - l - 1, ?_⟩
  omega

set_option maxHeartbeats 2000000 in
private theorem riemannRhs₂EvenRhs₁_exp (M A B C D : ℤ) (u : ZQuad)
    (h : 2 ∣ u.sum) :
    (B - C) + jQuadExp (A + B) (A - B) (C + D) (C - D) M u =
      jQuadExp (A + D) (A - D) (B + C) (B - C) M
        (riemannRhs₂EvenRhs₁ u) := by
  rcases u with ⟨x, y, z, w⟩
  rcases h with ⟨k, hk⟩
  change x + y + z + w = 2 * k at hk
  unfold riemannRhs₂EvenRhs₁
  dsimp
  have hpdiv : 2 ∣ x + y + z - w := by refine ⟨k - w, by omega⟩
  have hqdiv : 2 ∣ x + y - z + w := by refine ⟨k - z, by omega⟩
  have hrdiv : 2 ∣ x - y + z + w := by refine ⟨k - y, by omega⟩
  have hsdiv : 2 ∣ x - y - z - w := by refine ⟨x - k, by omega⟩
  have hp : 2 * ((x + y + z - w) / 2) = x + y + z - w :=
    Int.mul_ediv_cancel' hpdiv
  have hq : 2 * ((x + y - z + w) / 2) = x + y - z + w :=
    Int.mul_ediv_cancel' hqdiv
  have hr : 2 * ((x - y + z + w) / 2) = x - y + z + w :=
    Int.mul_ediv_cancel' hrdiv
  have hs : 2 * (((x - y - z - w) / 2) + 1) = x - y - z - w + 2 := by
    have hs0 : 2 * ((x - y - z - w) / 2) = x - y - z - w :=
      Int.mul_ediv_cancel' hsdiv
    omega
  have htw := riemann_rhs₂Even_rhs₁_expTwice_of_halves M A B C D x y z w
    ((x + y + z - w) / 2) ((x + y - z + w) / 2)
    ((x - y + z + w) / 2) ((x - y - z - w) / 2 + 1) hp hq hr hs
  have hL := two_mul_jQuadExp (A + B) (A - B) (C + D) (C - D) M ⟨x, y, z, w⟩
  have hR := two_mul_jQuadExp (A + D) (A - D) (B + C) (B - C) M
    ⟨(x + y + z - w) / 2, (x + y - z + w) / 2,
      (x - y + z + w) / 2, (x - y - z - w) / 2 + 1⟩
  unfold jQuadExpTwice at hL hR
  nlinarith

set_option maxHeartbeats 2000000 in
private theorem riemannRhs₂EvenRhs₁_sign (u : ZQuad) (h : 2 ∣ u.sum) :
    negOnePowIntQ (riemannRhs₂EvenRhs₁ u).sum = -negOnePowIntQ u.sum := by
  have hout : Odd (riemannRhs₂EvenRhs₁ u).sum := odd_of_not_two_dvd
    (riemannRhs₂EvenRhs₁_odd u h)
  apply negOnePowIntQ_eq_neg_of_odd_sub
  rcases hout with ⟨k, hk⟩
  rcases h with ⟨l, hl⟩
  refine ⟨k - l, ?_⟩
  omega

set_option maxHeartbeats 2000000 in
def riemannPair (x : RiemannSide × ZQuad) : RiemannSide × ZQuad :=
  match x.1 with
  | RiemannSide.lhs =>
      if 2 ∣ x.2.sum then
        (RiemannSide.rhs₁, riemannEvenLR x.2)
      else
        (RiemannSide.rhs₂, riemannOddLR₂ x.2)
  | RiemannSide.rhs₁ =>
      if 2 ∣ x.2.sum then
        (RiemannSide.lhs, riemannEvenLR x.2)
      else
        (RiemannSide.rhs₂, riemannRhs₁OddRhs₂ x.2)
  | RiemannSide.rhs₂ =>
      if 2 ∣ x.2.sum then
        (RiemannSide.rhs₁, riemannRhs₂EvenRhs₁ x.2)
      else
        (RiemannSide.lhs, riemannOddLR₂ x.2)

set_option maxHeartbeats 2000000 in
private theorem riemannPair_involutive (x : RiemannSide × ZQuad) :
    riemannPair (riemannPair x) = x := by
  rcases x with ⟨side, u⟩
  cases side
  · by_cases h : 2 ∣ u.sum
    · simp [riemannPair, h, riemannEvenLR_even u h, riemannEvenLR_involutive u h]
    · simp [riemannPair, h, riemannOddLR₂_odd u h, riemannOddLR₂_involutive u h]
  · by_cases h : 2 ∣ u.sum
    · simp [riemannPair, h, riemannEvenLR_even u h, riemannEvenLR_involutive u h]
    · simp [riemannPair, h, riemannRhs₁OddRhs₂_even u h,
        riemannRhs₁OddRhs₂_left_inverse u h]
  · by_cases h : 2 ∣ u.sum
    · simp [riemannPair, h, riemannRhs₂EvenRhs₁_odd u h,
        riemannRhs₂EvenRhs₁_right_inverse u h]
    · simp [riemannPair, h, riemannOddLR₂_odd u h, riemannOddLR₂_involutive u h]

set_option maxHeartbeats 2000000 in
private theorem riemannPair_ne_self (x : RiemannSide × ZQuad) :
    riemannPair x ≠ x := by
  rcases x with ⟨side, u⟩
  cases side <;> by_cases h : 2 ∣ u.sum <;> simp [riemannPair, h]

set_option maxHeartbeats 2000000 in
private theorem riemannDiffFamily_coeff_pair_cancel
    (M : ℤ) (hM : 0 < M) (A B C D e : ℤ) (x : RiemannSide × ZQuad) :
    lcoeff (riemannDiffFamily M hM A B C D x) e +
      lcoeff (riemannDiffFamily M hM A B C D (riemannPair x)) e = 0 := by
  rcases x with ⟨side, u⟩
  cases side
  · by_cases h : 2 ∣ u.sum
    · simp [riemannPair, h, riemannEvenLR_exp M A B C D u h,
        riemannEvenLR_sign u h, lcoeff]
    · simp [riemannPair, h, riemannOddLR₂_exp M A B C D u h,
        riemannOddLR₂_sign u h, lcoeff]
  · by_cases h : 2 ∣ u.sum
    · have hExp := riemannEvenLR_exp M A B C D (riemannEvenLR u)
        (riemannEvenLR_even u h)
      rw [riemannEvenLR_involutive u h] at hExp
      simp [riemannPair, h, hExp, riemannEvenLR_sign u h, lcoeff]
    · simp [riemannPair, h, riemannRhs₁OddRhs₂_exp M A B C D u h,
        riemannRhs₁OddRhs₂_sign u h, lcoeff]
      by_cases hc :
          B - C + jQuadExp (A + B) (A - B) (C + D) (C - D) M
            (riemannRhs₁OddRhs₂ u) = e <;> simp [hc]
  · by_cases h : 2 ∣ u.sum
    · simp [riemannPair, h, riemannRhs₂EvenRhs₁_exp M A B C D u h,
        riemannRhs₂EvenRhs₁_sign u h, lcoeff]
      by_cases hc :
          jQuadExp (A + D) (A - D) (B + C) (B - C) M
            (riemannRhs₂EvenRhs₁ u) = e <;> simp [hc]
    · have hExp := riemannOddLR₂_exp M A B C D (riemannOddLR₂ u)
        (riemannOddLR₂_odd u h)
      rw [riemannOddLR₂_involutive u h] at hExp
      simp [riemannPair, h, hExp, riemannOddLR₂_sign u h, lcoeff]

set_option maxHeartbeats 2000000 in
private theorem riemannDiffFamily_hsum_zero
    (M : ℤ) (hM : 0 < M) (A B C D : ℤ) :
    (riemannDiffFamily M hM A B C D).hsum = 0 := by
  let F := riemannDiffFamily M hM A B C D
  ext e
  change lcoeff F.hsum e = lcoeff (0 : QLaurent) e
  rw [lcoeff, HahnSeries.SummableFamily.coeff_hsum_eq_sum]
  refine Finset.sum_involution (s := (F.coeff e).support)
    (f := fun x => (F x).coeff e) (g := fun x _ => riemannPair x) ?cancel ?ne ?mem ?inv
  · intro x hx
    change lcoeff (F x) e + lcoeff (F (riemannPair x)) e = 0
    exact riemannDiffFamily_coeff_pair_cancel M hM A B C D e x
  · intro x hx hxne
    exact riemannPair_ne_self x
  · intro x hx
    rw [Finsupp.mem_support_iff] at hx ⊢
    change (F (riemannPair x)).coeff e ≠ 0
    intro hzero
    have hcancel := riemannDiffFamily_coeff_pair_cancel M hM A B C D e x
    change (F x).coeff e + (F (riemannPair x)).coeff e = 0 at hcancel
    rw [hzero, add_zero] at hcancel
    exact hx hcancel
  · intro x hx
    exact riemannPair_involutive x

set_option maxHeartbeats 2000000 in
theorem jLaurent_riemann (M : ℕ) (hM : 0 < M) (A B C D : ℤ) :
    jLaurent (A + C) M * jLaurent (A - C) M * jLaurent (B + D) M *
        jLaurent (B - D) M =
      jLaurent (A + D) M * jLaurent (A - D) M * jLaurent (B + C) M *
          jLaurent (B - C) M +
        Qpow (B - C) * jLaurent (A + B) M * jLaurent (A - B) M *
          jLaurent (C + D) M * jLaurent (C - D) M := by
  have hMint : 0 < (M : ℤ) := by omega
  have hzero := riemannDiffFamily_hsum_zero (M : ℤ) hMint A B C D
  have hdiff :
      jLaurent (A + C) (M : ℤ) * jLaurent (A - C) (M : ℤ) *
          jLaurent (B + D) (M : ℤ) * jLaurent (B - D) (M : ℤ) -
        jLaurent (A + D) (M : ℤ) * jLaurent (A - D) (M : ℤ) *
          jLaurent (B + C) (M : ℤ) * jLaurent (B - C) (M : ℤ) -
          Qpow (B - C) * jLaurent (A + B) (M : ℤ) * jLaurent (A - B) (M : ℤ) *
            jLaurent (C + D) (M : ℤ) * jLaurent (C - D) (M : ℤ) = 0 := by
    rw [← riemannDiffFamily_hsum (M : ℤ) hMint A B C D]
    exact hzero
  change
    jLaurent (A + C) (M : ℤ) * jLaurent (A - C) (M : ℤ) *
        jLaurent (B + D) (M : ℤ) * jLaurent (B - D) (M : ℤ) =
      jLaurent (A + D) (M : ℤ) * jLaurent (A - D) (M : ℤ) *
          jLaurent (B + C) (M : ℤ) * jLaurent (B - C) (M : ℤ) +
        Qpow (B - C) * jLaurent (A + B) (M : ℤ) * jLaurent (A - B) (M : ℤ) *
          jLaurent (C + D) (M : ℤ) * jLaurent (C - D) (M : ℤ)
  linear_combination hdiff


end
end LTSScratch.Chan

-- Source section: CooperRelations
namespace LTSScratch.Chan
noncomputable section

set_option maxHeartbeats 2000000 in
lemma jLaurent_neg_arg (t b : ℤ) (hb : 0 < b) :
    jLaurent (-t) b = -Qpow (-t) * jLaurent t b := by
  rw [jLaurent_symm (-t) b hb]
  convert jLaurent_shift_one t b hb using 1; congr 1; ring

set_option maxHeartbeats 2000000 in
lemma cooper_seven : jLaurent 2 8 ^ 3 * jLaurent 4 8 =
    jLaurent 1 8 * jLaurent 3 8 ^ 3 + Qpow 1 * jLaurent 1 8 ^ 3 * jLaurent 3 8 := by
  have h := jLaurent_riemann 8 (by norm_num) 2 3 0 (-1)
  norm_num at h
  have h5 : jLaurent 5 8 = jLaurent 3 8 := by
    simpa using jLaurent_symm 5 8 (by norm_num)
  have hn := jLaurent_neg_arg 1 8 (by norm_num)
  norm_num at hn
  rw [h5, hn] at h
  have hq : Qpow 3 * Qpow (-1) * Qpow (-1) = Qpow 1 := by simp
  calc
    _ = jLaurent 1 8 * jLaurent 3 8 ^ 3 +
        (Qpow 3 * Qpow (-1) * Qpow (-1)) * jLaurent 1 8 ^ 3 * jLaurent 3 8 := by
      linear_combination h
    _ = _ := by rw [hq]

set_option maxHeartbeats 2000000 in
lemma cooper_eight : jLaurent 1 8 * jLaurent 3 8 * jLaurent 4 8 ^ 2 =
    jLaurent 2 8 ^ 2 * jLaurent 3 8 ^ 2 - Qpow 1 * jLaurent 1 8 ^ 2 * jLaurent 2 8 ^ 2 := by
  have h := jLaurent_riemann 8 (by norm_num) 2 4 (-1) 0
  norm_num at h
  have h5 : jLaurent 5 8 = jLaurent 3 8 := by
    simpa using jLaurent_symm 5 8 (by norm_num)
  have h6 : jLaurent 6 8 = jLaurent 2 8 := by
    simpa using jLaurent_symm 6 8 (by norm_num)
  have hn1 := jLaurent_neg_arg 1 8 (by norm_num)
  have hn2 := jLaurent_neg_arg 2 8 (by norm_num)
  norm_num at hn1 hn2
  rw [h5, h6, hn1, hn2] at h
  have hq : Qpow 5 * Qpow (-2) * Qpow (-1) * Qpow (-1) = Qpow 1 := by simp
  calc
    _ = jLaurent 2 8 ^ 2 * jLaurent 3 8 ^ 2 -
        (Qpow 5 * Qpow (-2) * Qpow (-1) * Qpow (-1)) * jLaurent 1 8 ^ 2 * jLaurent 2 8 ^ 2 := by
      linear_combination h
    _ = _ := by rw [hq]

end
end LTSScratch.Chan

-- Source section: CooperAlgebra
namespace LTSScratch.Chan
set_option maxHeartbeats 2000000 in
lemma cooper_algebra {K : Type*} [CommRing K] [IsDomain K]
    (A B C D E x T U : K) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hT : T * A^2 * C^2 = B^3 * D * E)
    (hU : U * B^2 = D^3 * E)
    (h7 : B^3 * D^2 = A*C^3 + x*A^3*C)
    (h8 : A*C*D^4 = B^2*C^2 - x*A^2*B^2) :
    (T+U)*A*D = 2*C*E := by
  have h1 : T*A*C*D = (C^2+x*A^2)*E := by
    apply mul_left_cancel₀ (mul_ne_zero hA hC)
    linear_combination D*hT + E*h7
  have h2 : U*A*C*D = (C^2-x*A^2)*E := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hB)
    linear_combination A*C*D*hU + E*h8
  apply mul_left_cancel₀ hC
  linear_combination h1+h2
end LTSScratch.Chan

-- Source section: CooperProducts
namespace LTSScratch.Chan
open Filter PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology
open QseriesFormalization.Pending.JTPFormalPSPentagonal
noncomputable section

set_option maxHeartbeats 2000000 in
def ap8 (r : ℕ) : PowerSeries ℚ := qPochAPPS ℚ r 8

set_option maxHeartbeats 2000000 in
lemma ap8_ne_zero (r : ℕ) (hr : 0 < r) : ap8 r ≠ 0 := by
  have h := constantCoeff_qPochAPPS_rat r 8 hr (by norm_num)
  intro hz
  change constantCoeff (ap8 r) = 1 at h
  rw [hz, map_zero] at h
  norm_num at h

set_option maxHeartbeats 2000000 in
lemma ap_refine_two (r m : ℕ) (hm : 0 < m) :
    qPochAPPS ℚ r m = qPochAPPS ℚ r (m*2) * qPochAPPS ℚ (r+m) (m*2) := by
  rw [qPochAPPS_refine_mul_rat r m 2 hm (by norm_num), Fin.prod_univ_two]
  simp

set_option maxHeartbeats 2000000 in
lemma ap_refine_four (r m : ℕ) (hm : 0 < m) :
    qPochAPPS ℚ r m = qPochAPPS ℚ r (m*4) * qPochAPPS ℚ (r+m) (m*4) *
      qPochAPPS ℚ (r+2*m) (m*4) * qPochAPPS ℚ (r+3*m) (m*4) := by
  rw [qPochAPPS_refine_mul_rat r m 4 hm (by norm_num), Fin.prod_univ_four]
  simp [Nat.mul_comm]

set_option maxHeartbeats 2000000 in
lemma thetaThree_product_eight :
    thetaThree * (ap8 1 * ap8 7)^2 * (ap8 3 * ap8 5)^2 =
      (ap8 2 * ap8 6)^3 * ap8 4 * ap8 8 := by
  have h := thetaThree_product
  rw [ap_refine_four 1 2 (by norm_num), ap_refine_four 2 2 (by norm_num),
    ap_refine_two 2 4 (by norm_num)] at h
  norm_num at h
  unfold ap8
  linear_combination h

set_option maxHeartbeats 2000000 in
lemma thetaThree_expand_product_eight :
    expand 2 (by decide) thetaThree * (ap8 2 * ap8 6)^2 = ap8 4^3 * ap8 8 := by
  have h := thetaThree_expand_product 2 (by decide)
  norm_num at h
  rw [ap_refine_two 2 4 (by norm_num), ap_refine_two 4 4 (by norm_num)] at h
  norm_num at h
  unfold ap8
  linear_combination h

set_option maxHeartbeats 2000000 in
lemma cooper_seven_PS :
    (ap8 2 * ap8 6)^3 * ap8 4^2 =
      (ap8 1 * ap8 7)*(ap8 3 * ap8 5)^3 +
        X*(ap8 1 * ap8 7)^3*(ap8 3 * ap8 5) := by
  have h := cooper_seven
  have e1 := jLaurent_nat_eq_jTripleProductInfPS 1 8 (by norm_num) (by norm_num)
  have e2 := jLaurent_nat_eq_jTripleProductInfPS 2 8 (by norm_num) (by norm_num)
  have e3 := jLaurent_nat_eq_jTripleProductInfPS 3 8 (by norm_num) (by norm_num)
  have e4 := jLaurent_nat_eq_jTripleProductInfPS 4 8 (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at e1 e2 e3 e4
  rw [e1, e2, e3, e4] at h
  have hJ : (jTripleProductInfPS 2 8)^3 * jTripleProductInfPS 4 8 =
      jTripleProductInfPS 1 8 * (jTripleProductInfPS 3 8)^3 +
        X*(jTripleProductInfPS 1 8)^3*jTripleProductInfPS 3 8 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    simpa only [map_mul, map_pow, map_add, HahnSeries.ofPowerSeries_X, Qpow] using h
  apply mul_left_cancel₀ (pow_ne_zero 4 (ap8_ne_zero 8 (by norm_num)))
  unfold jTripleProductInfPS at hJ
  norm_num at hJ
  unfold ap8
  linear_combination hJ

set_option maxHeartbeats 2000000 in
lemma cooper_eight_PS :
    (ap8 1 * ap8 7)*(ap8 3 * ap8 5)*ap8 4^4 =
      (ap8 2 * ap8 6)^2*(ap8 3 * ap8 5)^2 -
        X*(ap8 1 * ap8 7)^2*(ap8 2 * ap8 6)^2 := by
  have h := cooper_eight
  have e1 := jLaurent_nat_eq_jTripleProductInfPS 1 8 (by norm_num) (by norm_num)
  have e2 := jLaurent_nat_eq_jTripleProductInfPS 2 8 (by norm_num) (by norm_num)
  have e3 := jLaurent_nat_eq_jTripleProductInfPS 3 8 (by norm_num) (by norm_num)
  have e4 := jLaurent_nat_eq_jTripleProductInfPS 4 8 (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at e1 e2 e3 e4
  rw [e1, e2, e3, e4] at h
  have hJ : jTripleProductInfPS 1 8 * jTripleProductInfPS 3 8 * (jTripleProductInfPS 4 8)^2 =
      (jTripleProductInfPS 2 8)^2 * (jTripleProductInfPS 3 8)^2 -
        X*(jTripleProductInfPS 1 8)^2*(jTripleProductInfPS 2 8)^2 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    simpa only [map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X, Qpow] using h
  apply mul_left_cancel₀ (pow_ne_zero 4 (ap8_ne_zero 8 (by norm_num)))
  unfold jTripleProductInfPS at hJ
  norm_num at hJ
  unfold ap8
  linear_combination hJ

set_option maxHeartbeats 2000000 in
lemma cooper_theta_product :
    (thetaThree + expand 2 (by decide) thetaThree) * (ap8 1 * ap8 7) * ap8 4 =
      2 * (ap8 3 * ap8 5) * ap8 8 := by
  apply cooper_algebra (ap8 1 * ap8 7) (ap8 2 * ap8 6) (ap8 3 * ap8 5)
    (ap8 4) (ap8 8) X thetaThree (expand 2 (by decide) thetaThree)
  · exact mul_ne_zero (ap8_ne_zero 1 (by norm_num)) (ap8_ne_zero 7 (by norm_num))
  · exact mul_ne_zero (ap8_ne_zero 2 (by norm_num)) (ap8_ne_zero 6 (by norm_num))
  · exact mul_ne_zero (ap8_ne_zero 3 (by norm_num)) (ap8_ne_zero 5 (by norm_num))
  · exact thetaThree_product_eight
  · exact thetaThree_expand_product_eight
  · exact cooper_seven_PS
  · exact cooper_eight_PS

end
end LTSScratch.Chan

-- Source section: ExactProductLog
namespace LTSScratch.Chan
open PowerSeries
open scoped PowerSeries PowerSeries.WithPiTopology
open QseriesFormalization.Pending.Ch15FormalDeriv
noncomputable section

set_option maxHeartbeats 2000000 in
lemma exactSeries_product :
    exactSeriesQ * (ap8 1 * ap8 7 * ap8 4) = (ap8 3 * ap8 5) * ap8 8 := by
  have h := cooper_theta_product
  rw [← exactSeriesQ_theta] at h
  have h2 : (2 : PowerSeries ℚ) ≠ 0 := by
    intro he
    have hh := congrArg (constantCoeff (R := ℚ)) he
    change (2 : ℚ) = 0 at hh
    norm_num at hh
  apply mul_left_cancel₀ h2
  linear_combination h

set_option maxHeartbeats 2000000 in
lemma theta_ap8_three (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    thetaOp (ap8 a * ap8 b * ap8 c) =
      -(ap8 a * ap8 b * ap8 c) *
        (apDivisorSigmaPS ℚ a 8 + apDivisorSigmaPS ℚ b 8 + apDivisorSigmaPS ℚ c 8) := by
  rw [thetaOp_mul, thetaOp_mul]
  unfold ap8
  rw [thetaOp_qPochAPPS_rat a 8 ha (by norm_num),
    thetaOp_qPochAPPS_rat b 8 hb (by norm_num),
    thetaOp_qPochAPPS_rat c 8 hc (by norm_num)]
  ring

set_option maxHeartbeats 2000000 in
def eulerLogSeries : PowerSeries ℚ :=
  (apDivisorSigmaPS ℚ 1 8 + apDivisorSigmaPS ℚ 7 8 + apDivisorSigmaPS ℚ 4 8) -
    (apDivisorSigmaPS ℚ 3 8 + apDivisorSigmaPS ℚ 5 8 + apDivisorSigmaPS ℚ 8 8)

set_option maxHeartbeats 2000000 in
lemma exactSeries_log : thetaOp exactSeriesQ = exactSeriesQ * eulerLogSeries := by
  have h := exactSeries_product
  have hd := congrArg thetaOp h
  rw [thetaOp_mul, theta_ap8_three 1 7 4 (by norm_num) (by norm_num) (by norm_num),
    theta_ap8_three 3 5 8 (by norm_num) (by norm_num) (by norm_num)] at hd
  apply mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (ap8_ne_zero 1 (by norm_num)) (ap8_ne_zero 7 (by norm_num)))
      (ap8_ne_zero 4 (by norm_num)))
  unfold eulerLogSeries
  linear_combination hd +
    (apDivisorSigmaPS ℚ 3 8 + apDivisorSigmaPS ℚ 5 8 + apDivisorSigmaPS ℚ 8 8)*h

end
end LTSScratch.Chan

-- Source section: EulerDivisors
namespace LTSScratch.Chan
open PowerSeries
open scoped PowerSeries PowerSeries.WithPiTopology

set_option maxHeartbeats 2000000 in
def eulerWeight (d : ℕ) : ℤ :=
  if d%8=1 ∨ d%8=4 ∨ d%8=7 then 1 else
    if d%8=3 ∨ d%8=5 ∨ d%8=0 then -1 else 0

set_option maxHeartbeats 2000000 in
def eulerDivSum (n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d : ℤ) * eulerWeight d

set_option maxHeartbeats 2000000 in
def multipleDivSum (k n : ℕ) : ℤ := ∑ d ∈ n.divisors, if k ∣ d then (d : ℤ) else 0

set_option maxHeartbeats 2000000 in
lemma eulerWeight_decomp (d : ℕ) : eulerWeight d =
    ZMod.χ₈ (d : ZMod 8) + (if 4 ∣ d then 1 else 0) - (if 8 ∣ d then 2 else 0) := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight]
  simp only [Nat.dvd_iff_mod_eq_zero]
  have h2 : d%2=(d%8)%2 := by omega
  have h4 : d%4=(d%8)%4 := by omega
  rw [h2,h4]
  have h8 := Nat.mod_lt d (by decide : 0 < 8)
  generalize he : d%8 = t at *
  interval_cases t <;> norm_num [eulerWeight,he]

set_option maxHeartbeats 2000000 in
lemma eulerDivSum_decomp (n : ℕ) : eulerDivSum n =
    LTSScratch.SignArithmetic.divisorWeight n + multipleDivSum 4 n - 2*multipleDivSum 8 n := by
  unfold eulerDivSum LTSScratch.SignArithmetic.divisorWeight multipleDivSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [eulerWeight_decomp]
  change (d : ℤ) * _ = (d : ℤ) * ZMod.χ₈ (d : ZMod 8) + _ - _
  split_ifs <;> ring

set_option maxHeartbeats 2000000 in
lemma eulerLogSeries_coeff (n : ℕ) : eulerLogSeries.coeff n = (eulerDivSum n : ℚ) := by
  by_cases hn : n = 0
  · subst n
    simp [eulerLogSeries,eulerDivSum]
  have hp : 0 < n := by omega
  simp only [eulerLogSeries,map_sub,map_add]
  rw [apDivisorSigmaPS_coeff_divisors 1 n (by norm_num) (by norm_num) hp,
      apDivisorSigmaPS_coeff_divisors 7 n (by norm_num) (by norm_num) hp,
      apDivisorSigmaPS_coeff_divisors 4 n (by norm_num) (by norm_num) hp,
      apDivisorSigmaPS_coeff_divisors 3 n (by norm_num) (by norm_num) hp,
      apDivisorSigmaPS_coeff_divisors 5 n (by norm_num) (by norm_num) hp,
      apDivisorSigmaPS_coeff_divisors 8 n (by norm_num) (by norm_num) hp]
  unfold eulerDivSum
  push_cast
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have h8 := Nat.mod_lt d (by decide : 0 < 8)
  generalize he : d%8 = t at *
  interval_cases t <;> norm_num [eulerWeight,he]

end LTSScratch.Chan

-- Source section: DivisorMultiples
namespace LTSScratch.SignArithmetic
open Finset

set_option maxHeartbeats 2000000 in
def divisibleDivisorSum (k n : ℕ) : ℤ := ∑ d ∈ n.divisors, if k ∣ d then (d : ℤ) else 0

set_option maxHeartbeats 2000000 in
lemma divisibleDivisorSum_eq (k n : ℕ) (hk : 0 < k) :
    divisibleDivisorSum k n = if k ∣ n then (k : ℤ)*divisorSum (n/k) else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [divisibleDivisorSum, divisorSum]
  have hnpos : 0 < n := by omega
  by_cases hkn : k ∣ n
  · rw [if_pos hkn]
    have hN : n/k ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hnpos hkn) hk)
    have hprod : k*(n/k)=n := Nat.mul_div_cancel' hkn
    have hbij : (∑ t ∈ (n/k).divisors, ((k*t : ℕ) : ℤ)) =
        ∑ d ∈ n.divisors, if k ∣ d then (d : ℤ) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun t _ => k*t) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter]
        refine ⟨Nat.mem_divisors.mpr ⟨?_, hn⟩, by simp⟩
        rcases (Nat.mem_divisors.mp ht).1 with ⟨s,hs⟩
        refine ⟨s, ?_⟩
        calc n = k*(n/k) := hprod.symm
             _ = (k*t)*s := by rw [hs]; ring
      · intro t ht u hu heq
        exact Nat.eq_of_mul_eq_mul_left hk heq
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hd, hkd⟩
        rcases hkd with ⟨t,rfl⟩
        refine ⟨t, Nat.mem_divisors.mpr ⟨?_,hN⟩, rfl⟩
        rcases (Nat.mem_divisors.mp hd).1 with ⟨s,hs⟩
        refine ⟨s, Nat.eq_of_mul_eq_mul_left hk ?_⟩
        calc k*(n/k)=n := hprod
             _ = k*(t*s) := by rw [hs]; ring
      · intro t ht
        rfl
    unfold divisibleDivisorSum
    rw [← hbij]
    simp only [Nat.cast_mul, ← Finset.mul_sum]
    congr 1
    simp [divisorSum, ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  · rw [if_neg hkn]
    unfold divisibleDivisorSum
    apply Finset.sum_eq_zero
    intro d hd
    apply if_neg
    intro hkd
    exact hkn (dvd_trans hkd (Nat.mem_divisors.mp hd).1)

end LTSScratch.SignArithmetic

-- Source section: DyadicArithmetic
namespace LTSScratch.SignArithmetic
open Finset ArithmeticFunction

set_option maxHeartbeats 2000000 in
lemma divisorSum_mul {m n : ℕ} (h : m.Coprime n) :
    divisorSum (m*n) = divisorSum m * divisorSum n := by
  unfold divisorSum
  rw [isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul]

set_option maxHeartbeats 2000000 in
lemma divisorWeight_two_pow (t : ℕ) : divisorWeight (2^t) = 1 := by
  unfold divisorWeight
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  simp only [weight_pow, show weight 2 = 0 by decide +kernel]
  simp [zero_pow_eq]

set_option maxHeartbeats 2000000 in
lemma geom_two (t : ℕ) : (∑ i ∈ range (t+1), (2 : ℤ)^i) = 2^(t+1)-1 := by
  induction t with
  | zero => norm_num
  | succ t ih => rw [sum_range_succ,ih,pow_succ]; ring

set_option maxHeartbeats 2000000 in
lemma divisorSum_two_pow (t : ℕ) : divisorSum (2^t) = (2 : ℤ)^(t+1)-1 := by
  unfold divisorSum
  rw [sigma_one_apply, Nat.sum_divisors_prime_pow Nat.prime_two, Nat.cast_sum]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact geom_two t

set_option maxHeartbeats 2000000 in
lemma divisorWeight_dyadic (t m : ℕ) (hm : Odd m) :
    divisorWeight (2^t*m^2) = divisorWeight (m^2) := by
  have hc : (2 : ℕ).Coprime m := Nat.coprime_two_left.mpr hm
  rw [divisorWeight_mul (hc.pow_left t |>.pow_right 2), divisorWeight_two_pow, one_mul]

set_option maxHeartbeats 2000000 in
lemma divisorSum_dyadic (t m : ℕ) (hm : Odd m) :
    divisorSum (2^t*m^2) = ((2 : ℤ)^(t+1)-1)*divisorSum (m^2) := by
  have hc : (2 : ℕ).Coprime m := Nat.coprime_two_left.mpr hm
  rw [divisorSum_mul (hc.pow_left t |>.pow_right 2), divisorSum_two_pow]

set_option maxHeartbeats 2000000 in
lemma powTwo_factor (a t M : ℕ) (hat : a ≤ t) :
    2^t*M = 2^a*(2^(t-a)*M) := by
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hat]

set_option maxHeartbeats 2000000 in
lemma powTwo_div (a t M : ℕ) (hat : a ≤ t) :
    (2^t*M)/(2^a) = 2^(t-a)*M := by
  rw [powTwo_factor a t M hat]
  simp

set_option maxHeartbeats 2000000 in
def correctedDivisorSum (N : ℕ) : ℤ :=
  divisorWeight N + divisibleDivisorSum 4 N - 2*divisibleDivisorSum 8 N

set_option maxHeartbeats 2000000 in
lemma corrected_square_dyadic (v m : ℕ) (hm : Odd m) :
    correctedDivisorSum ((2^v*m)^2) = squareModel v m := by
  have hmod : (m^2)%2=1 := Nat.odd_iff.mp (hm.pow : Odd (m^2))
  have hnot2 : ¬2 ∣ m^2 := by intro hd; have hh := Nat.mod_eq_zero_of_dvd hd; omega
  rcases v with _ | v
  · have h4 : ¬4 ∣ m^2 := fun h => hnot2 (dvd_trans (by decide : 2 ∣ 4) h)
    have h8 : ¬8 ∣ m^2 := fun h => hnot2 (dvd_trans (by decide : 2 ∣ 8) h)
    simp [correctedDivisorSum, squareModel, divisibleDivisorSum_eq, h4,h8]
  rcases v with _ | v
  · have h4 : 4 ∣ (2^1*m)^2 := by use m^2; ring
    have h8 : ¬8 ∣ (2^1*m)^2 := by
      rintro ⟨k,hk⟩
      apply hnot2
      refine ⟨k, ?_⟩
      norm_num at hk
      nlinarith
    have hd : ((2^1*m)^2)/4=m^2 := by
      rw [show (2^1*m)^2 = 4*m^2 by ring]
      simp
    have hD : divisorWeight ((2^1*m)^2) = divisorWeight (m^2) := by
      rw [show (2^1*m)^2 = 2^2*m^2 by ring]
      exact divisorWeight_dyadic 2 m hm
    simp only [correctedDivisorSum, divisibleDivisorSum_eq 4 _ (by norm_num),
      divisibleDivisorSum_eq 8 _ (by norm_num), if_pos h4, if_neg h8, mul_zero, sub_zero, hd,hD]
    norm_num [squareModel]
  · have hN : (2^(v+1+1)*m)^2 = 2^(2*(v+2))*m^2 := by
      rw [mul_pow, ← pow_mul]
      congr 2
      omega
    have h4 : 4 ∣ 2^(2*(v+2))*m^2 := by
      change 2^2 ∣ _
      exact ⟨2^(2*(v+2)-2)*m^2, powTwo_factor 2 _ _ (by omega)⟩
    have h8 : 8 ∣ 2^(2*(v+2))*m^2 := by
      change 2^3 ∣ _
      exact ⟨2^(2*(v+2)-3)*m^2, powTwo_factor 3 _ _ (by omega)⟩
    have hq4 : (2^(2*(v+2))*m^2)/4 = 2^(2*v+2)*m^2 := by
      rw [show (4 : ℕ) = 2^2 by norm_num, powTwo_div 2 _ _ (by omega)]
      congr 2
    have hq8 : (2^(2*(v+2))*m^2)/8 = 2^(2*v+1)*m^2 := by
      rw [show (8 : ℕ) = 2^3 by norm_num, powTwo_div 3 _ _ (by omega)]
      congr 2
    rw [hN]
    simp only [correctedDivisorSum, divisibleDivisorSum_eq 4 _ (by norm_num),
      divisibleDivisorSum_eq 8 _ (by norm_num), if_pos h4, if_pos h8,hq4,hq8,
      divisorWeight_dyadic _ m hm, divisorSum_dyadic _ m hm]
    simp only [squareModel, show v+1+1 ≠ 0 by omega, if_false]
    rw [show 2*(v+1+1)+1 = 2*v+5 by omega]
    simp only [pow_add]
    norm_num
    ring

end LTSScratch.SignArithmetic

-- Source section: RatDerivative
namespace LTSScratch.Chan
open PowerSeries
open scoped PowerSeries

set_option maxHeartbeats 2000000 in
lemma identify_b_rat (f : ℕ → ℤ) (hf0 : f 0 = 0)
    (h : PowerSeries.mk (fun n => (f n : ℚ)) * exactSeriesQ =
      X * derivative ℚ exactSeriesQ) :
    ∀ n, OMA.S_oeis_a258655.b n = f n := by
  apply OMA.S_oeis_a258655.identify_b_of_derivative f hf0
  apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hF : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk f) =
      PowerSeries.mk (fun n => (f n : ℚ)) := by
    ext n
    simp only [coeff_map,coeff_mk]
    rfl
  have hC : PowerSeries.map (Int.castRingHom ℚ) OMA.S_oeis_a258655.Cseries = exactSeriesQ := by
    ext n
    simp only [coeff_map, OMA.S_oeis_a258655.Cseries, exactSeriesQ, coeff_mk]
    rfl
  have hD : PowerSeries.map (Int.castRingHom ℚ)
      (derivative ℤ OMA.S_oeis_a258655.Cseries) = derivative ℚ exactSeriesQ := by
    ext n
    simp only [coeff_map, coeff_derivative,
      OMA.S_oeis_a258655.Cseries, exactSeriesQ, coeff_mk]
    change ((OMA.S_oeis_a258655.c (n+1) * (n+1) : ℤ) : ℚ) = _
    push_cast
    rfl
  rw [map_mul,map_mul,PowerSeries.map_X,hF,hC,hD]
  exact h

end LTSScratch.Chan

-- Source section: A258655Final
namespace LTSScratch.Chan
open PowerSeries
open scoped PowerSeries PowerSeries.WithPiTopology
open QseriesFormalization.Pending.Ch15FormalDeriv

set_option maxHeartbeats 2000000 in
lemma b_eulerDivSum : ∀ n, OMA.S_oeis_a258655.b n = eulerDivSum n := by
  apply identify_b_rat eulerDivSum (by simp [eulerDivSum])
  have hL : eulerLogSeries = PowerSeries.mk (fun n => (eulerDivSum n : ℚ)) := by
    ext n
    rw [coeff_mk,eulerLogSeries_coeff]
  rw [← hL,mul_comm]
  exact exactSeries_log.symm

set_option maxHeartbeats 2000000 in
lemma eulerDivSum_corrected (n : ℕ) :
    eulerDivSum n = LTSScratch.SignArithmetic.correctedDivisorSum n := by
  rw [eulerDivSum_decomp]
  rfl

set_option maxHeartbeats 2000000 in
lemma a_squareModel (v m : ℕ) (hm : Odd m) :
    OMA.S_oeis_a258655.a (2^v*m) = LTSScratch.SignArithmetic.squareModel v m := by
  rw [OMA.S_oeis_a258655.a,b_eulerDivSum,eulerDivSum_corrected,
    LTSScratch.SignArithmetic.corrected_square_dyadic v m hm]

set_option maxHeartbeats 2000000 in
lemma a_sign {n : ℕ} (hn : 1 ≤ n) :
    (4 ∣ n → OMA.S_oeis_a258655.a n < 0) ∧
    (¬4 ∣ n → 0 < OMA.S_oeis_a258655.a n) := by
  obtain ⟨v,m,hm,heq⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  have hm0 : m ≠ 0 := by intro hh; subst m; norm_num at hm
  have hmnot : ¬2 ∣ m := by
    have hmod := Nat.odd_iff.mp hm
    intro hdiv
    have hzero := Nat.mod_eq_zero_of_dvd hdiv
    omega
  have hsmall : v < 2 → ¬4 ∣ 2^v*m := by
    intro hv hdiv
    interval_cases v
    · norm_num at hdiv
      exact hmnot (dvd_trans (by decide : 2 ∣ 4) hdiv)
    · norm_num at hdiv
      rcases hdiv with ⟨k,hk⟩
      apply hmnot
      refine ⟨k, ?_⟩
      nlinarith
  have hlarge : 2 ≤ v → 4 ∣ 2^v*m := by
    intro hv
    refine ⟨2^(v-2)*m, ?_⟩
    simpa using LTSScratch.SignArithmetic.powTwo_factor 2 v m hv
  rw [heq,a_squareModel v m hm]
  constructor
  · intro hd
    apply LTSScratch.SignArithmetic.squareModel_neg (m := m) (by
      by_contra hv
      exact hsmall (by omega) hd) hm0
  · intro hd
    apply LTSScratch.SignArithmetic.squareModel_pos (m := m) (by
      by_contra hv
      exact hd (hlarge (by omega))) hm0

set_option maxHeartbeats 2000000 in
theorem candidate_main :
    (∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a258655.a (4*n) < 0) ∧
    (∀ n : ℕ, 1 ≤ n → ¬4 ∣ n → 0 < OMA.S_oeis_a258655.a n) := by
  constructor
  · intro n hn
    exact (a_sign (n := 4*n) (by omega)).1 (by exact ⟨n,rfl⟩)
  · intro n hn h4
    exact (a_sign hn).2 h4

end LTSScratch.Chan

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a258655.main :=
  LTSScratch.Chan.candidate_main
