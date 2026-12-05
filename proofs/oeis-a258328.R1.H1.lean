import OMAReductions.R_oeis_a258328_R1
import Mathlib

/-!
# Cooper and Hirschhorn's level-twelve theta identity

The general Jacobi triple product, Riemann addition formula, and
arithmetic-progression product lemmas are from the merged proof oeis-a258655.
The adapted q-series lemmas originate in xiangyazi24/invitation-to-qseries-lean
(commit e8c905a0f6b3e7ddcb32fefeea79f7bf51ef3b10, Apache-2.0).

The two Riemann relations at base X¹² evaluate the sum of the theta
series at X and X³. Truncating the resulting Euler product gives Theorem 3
of Cooper and Hirschhorn, Rocky Mountain J. Math. 31 (2001), 131–139.
-/

namespace A258328

/-! ## Bilateral theta series in the Laurent series ring -/

namespace Theta
open scoped LaurentSeries
open Filter PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology
noncomputable section

/- The ring of Laurent series in the formal variable Q. -/
abbrev QLaurent := LaurentSeries ℚ

/- Coefficient extraction at an integer exponent. -/
def lcoeff (s : QLaurent) (e : ℤ) : ℚ :=
  s.coeff e

/- The Laurent monomial `Q^e`. -/
def Qpow (e : ℤ) : QLaurent :=
  HahnSeries.single e (1 : ℚ)

@[simp] theorem Qpow_zero : Qpow 0 = (1 : QLaurent) := by
  rfl

@[simp] theorem Qpow_mul (a b : ℤ) :
    Qpow a * Qpow b = Qpow (a + b) := by
  simp [Qpow]

@[simp] theorem lcoeff_Qpow_mul (c e : ℤ) (s : QLaurent) :
    lcoeff (Qpow c * s) e = lcoeff s (e - c) := by
  simp [lcoeff, Qpow, HahnSeries.coeff_single_mul]

/- The sign `(-1)^n`, with integer exponent interpreted by parity. -/
def negOnePowIntQ (n : ℤ) : ℚ :=
  (-1 : ℚ) ^ n.natAbs

theorem negOnePowIntQ_eq_negOnePow (n : ℤ) :
    negOnePowIntQ n = ((n.negOnePow : ℤ) : ℚ) := by
  unfold negOnePowIntQ
  rw [← zpow_natCast]
  rw [← Int.cast_negOnePow ℚ (n.natAbs : ℤ)]
  rw [show (n.natAbs : ℤ) = |n| by exact Int.natCast_natAbs n]
  rw [Int.negOnePow_abs]

theorem negOnePowIntQ_neg (n : ℤ) :
    negOnePowIntQ (-n) = negOnePowIntQ n := by
  rw [negOnePowIntQ_eq_negOnePow, negOnePowIntQ_eq_negOnePow]
  rw [Int.negOnePow_neg]

theorem negOnePowIntQ_add (m n : ℤ) :
    negOnePowIntQ (m + n) = negOnePowIntQ m * negOnePowIntQ n := by
  rw [negOnePowIntQ_eq_negOnePow, negOnePowIntQ_eq_negOnePow,
    negOnePowIntQ_eq_negOnePow]
  rw [Int.negOnePow_add]
  norm_num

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
def jCoeffWindow (a b e : ℤ) : ℤ :=
  4 * (Int.natAbs a + Int.natAbs b + Int.natAbs e + 2 : ℤ)

/- A lower bound on the exponents in the bilateral theta series. -/
def jCoeffLower (a b : ℤ) : ℤ :=
  -((Int.natAbs a + Int.natAbs b + 2 : ℤ) ^ 2)

/- Exponent of the `n`-th term in `j(Q^a; Q^b)`. -/
def jExp (a b n : ℤ) : ℤ :=
  b * n * (n - 1) / 2 + a * n

/- Twice the exponent of the `n`-th term in `j(Q^a; Q^b)`.  This avoids
integer-division bookkeeping in the elementary algebra lemmas. -/
def jExpTwice (a b n : ℤ) : ℤ :=
  b * n * (n - 1) + 2 * a * n

theorem jExp_eq_jExpTwice_div_two (a b n : ℤ) :
    jExp a b n = jExpTwice a b n / 2 := by
  unfold jExp jExpTwice
  rw [show b * n * (n - 1) + 2 * a * n =
      b * n * (n - 1) + (a * n) * 2 by ring]
  rw [Int.add_mul_ediv_right _ _ (by norm_num : (2 : ℤ) ≠ 0)]

/- Coefficient extractor for `j(Q^a;Q^b)`, written as a finite search over
the possible bilateral exponents. -/
def jCoeff (a b e : ℤ) : ℚ :=
  if e < jCoeffLower a b then 0
  else
    ∑ n ∈ Finset.Icc (-(jCoeffWindow a b e)) (jCoeffWindow a b e),
      if jExp a b n = e then negOnePowIntQ n else 0

/- Laurent-series semantics for `j(Q^a;Q^b)`, with concrete coefficient
extraction. -/
def jLaurent (a b : ℤ) : QLaurent :=
  HahnSeries.ofSuppBddBelow (fun e : ℤ => jCoeff a b e) <| by
    refine ⟨jCoeffLower a b, ?_⟩
    intro e he
    by_contra hle
    have hlt : e < jCoeffLower a b := by omega
    have hz : jCoeff a b e = 0 := by
      simp [jCoeff, hlt]
    exact he hz

@[simp] theorem coeff_jLaurent (a b e : ℤ) :
    lcoeff (jLaurent a b) e = jCoeff a b e := by
  rfl

theorem jExpTwice_symm (a b n : ℤ) :
    jExpTwice (b - a) b (-n) = jExpTwice a b n := by
  unfold jExpTwice
  ring

theorem jExp_symm (a b n : ℤ) :
    jExp (b - a) b (-n) = jExp a b n := by
  rw [jExp_eq_jExpTwice_div_two, jExp_eq_jExpTwice_div_two, jExpTwice_symm]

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

theorem jLaurent_symm (a b : ℤ) (hb : 0 < b) :
    jLaurent a b = jLaurent (b - a) b := by
  ext e
  change lcoeff (jLaurent a b) e = lcoeff (jLaurent (b - a) b) e
  rw [coeff_jLaurent, coeff_jLaurent, jCoeff_symm a b e hb]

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

theorem jLaurent_shift_one (a b : ℤ) (hb : 0 < b) :
    jLaurent (a + b) b = -Qpow (-a) * jLaurent a b := by
  simpa [jShiftExp, negOnePowIntQ] using jLaurent_shift a b 1 hb

theorem Qpow_ne_zero (e : ℤ) : Qpow e ≠ 0 := by
  intro h
  have hc := congrArg (fun s : QLaurent => lcoeff s e) h
  simp [lcoeff, Qpow] at hc

theorem Qpow_ne_one_of_pos {e : ℤ} (he : 0 < e) :
    Qpow e ≠ (1 : QLaurent) := by
  intro h
  have hc := congrArg (fun s : QLaurent => lcoeff s e) h
  simp [lcoeff, Qpow, he.ne'] at hc

theorem Qpow_inv (e : ℤ) :
    (Qpow e)⁻¹ = Qpow (-e) := by
  apply inv_eq_of_mul_eq_one_right
  rw [Qpow_mul]
  simp

theorem Qpow_inv_mul (a b : ℤ) :
    (Qpow a)⁻¹ * Qpow b = Qpow (b - a) := by
  rw [Qpow_inv, Qpow_mul]
  congr 1
  omega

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

theorem neg_Qpow_zpow (a n : ℤ) :
    (-Qpow a) ^ n = ((negOnePowIntQ n : ℚ) : QLaurent) * Qpow (a * n) := by
  rw [show (-Qpow a : QLaurent) = (-1 : QLaurent) * Qpow a by ring]
  rw [mul_zpow]
  rw [Qpow_zpow]
  rw [← negOnePowIntQ_cast_zpow]

lemma int_l_mul_l_sub_one_div_two_nonneg (l : ℤ) :
    0 ≤ l * (l - 1) / 2 := by
  apply Int.ediv_nonneg _ (by omega)
  nlinarith [sq_nonneg (2 * l - 1)]

lemma int_two_dvd_mul_pred (l : ℤ) :
    (2 : ℤ) ∣ l * (l - 1) := by
  rcases Int.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (l - 1), by rw [hm]; ring⟩
  · exact ⟨l * m, by rw [hm]; ring⟩

/- One bilateral `j(Q^a;Q^b)` monomial. -/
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
end Theta

/-! ## The finite Jacobi triple product -/

namespace QSeries

/- Triangular number `n (n + 1) / 2`. -/
def triangular (n : Nat) : Nat :=
  n * (n + 1) / 2

section CommRing

variable {R : Type*} [CommRing R]

/- Finite q-Pochhammer symbol `(q; q)_n = ∏_{j=1}^n (1 - q^j)`. -/
def qPochhammer (q : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qPochhammer q n * (1 - q ^ (Nat.succ n))

/- General q-Pochhammer symbol `(a; q)_n = ∏_{k=0}^{n-1} (1 - a q^k)`. -/
def qPoch (a q : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qPoch a q n * (1 - a * q ^ n)

@[simp] theorem qPochhammer_zero (q : R) : qPochhammer q 0 = 1 := rfl

@[simp] theorem qPochhammer_succ (q : R) (n : Nat) :
    qPochhammer q (Nat.succ n) = qPochhammer q n * (1 - q ^ (Nat.succ n)) := rfl

@[simp] theorem qPoch_zero (a q : R) : qPoch a q 0 = 1 := rfl

@[simp] theorem qPoch_succ (a q : R) (n : Nat) :
    qPoch a q (Nat.succ n) = qPoch a q n * (1 - a * q ^ n) := rfl

@[simp] theorem qPoch_q_eq_qPochhammer (q : R) (n : Nat) : qPoch q q n = qPochhammer q n := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [qPoch_succ, qPochhammer_succ, ih, pow_succ]
      ring

end CommRing

section CommSemiring

variable {R : Type*} [CommSemiring R]

/- A simple finite summation helper: `natSum f n = f 0 + … + f n`. -/
def natSum (f : Nat → R) : Nat → R
  | 0 => f 0
  | Nat.succ n => natSum f n + f (Nat.succ n)

@[simp] theorem natSum_zero (f : Nat → R) : natSum f 0 = f 0 := rfl

@[simp] theorem natSum_succ (f : Nat → R) (n : Nat) :
    natSum f (Nat.succ n) = natSum f n + f (Nat.succ n) := rfl

/- Gaussian (q-binomial) coefficients, defined recursively as in Chapter 3. -/
def gaussianBinom (q : R) : Nat → Nat → R
  | 0, 0 => 1
  | 0, Nat.succ _ => 0
  | Nat.succ _, 0 => 1
  | Nat.succ n, Nat.succ k =>
      gaussianBinom q n (Nat.succ k) + q ^ (n - k) * gaussianBinom q n k

@[simp] theorem gaussianBinom_zero_right (q : R) (n : Nat) : gaussianBinom q n 0 = 1 := by
  cases n <;> rfl

end CommSemiring

end QSeries

namespace QSeries
namespace PartI
namespace Ch03

section CommSemiring

variable {R : Type*} [CommSemiring R]

/- Left side of the finite q-binomial theorem. -/
def qBinomialLHS (q x : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qBinomialLHS q x n * (1 + x * q ^ n)

/- A single term on the right side of the finite q-binomial theorem. -/
def qBinomialTerm (q x : R) (n k : Nat) : R :=
  gaussianBinom q n k * q ^ (k * (k - 1) / 2) * x ^ k

/- Right side of the finite q-binomial theorem (closed-form finite sum). -/
def qBinomialRHS (q x : R) (n : Nat) : R :=
  natSum (fun k => qBinomialTerm q x n k) n

@[simp] theorem qBinomialLHS_zero (q x : R) : qBinomialLHS q x 0 = 1 := rfl

@[simp] theorem qBinomialRHS_zero (q x : R) : qBinomialRHS q x 0 = 1 := by
  simp [qBinomialRHS, qBinomialTerm]

lemma natSum_congr_le {f g : Nat → R} :
    ∀ n, (∀ k, k ≤ n → f k = g k) → natSum f n = natSum g n
  | 0, h => by simp [h 0 (by omega)]
  | Nat.succ n, h => by
      rw [natSum_succ, natSum_succ]
      rw [natSum_congr_le n (fun k hk => h k (by omega))]
      rw [h (Nat.succ n) (by omega)]

lemma natSum_add (f g : Nat → R) :
    ∀ n, natSum (fun k => f k + g k) n = natSum f n + natSum g n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_succ, natSum_add f g n]
      ring

lemma natSum_mul_right (f : Nat → R) (a : R) :
    ∀ n, natSum (fun k => f k * a) n = natSum f n * a
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_mul_right f a n]
      ring

lemma natSum_mul_left (a : R) (f : Nat → R) :
    ∀ n, natSum (fun k => a * f k) n = a * natSum f n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_mul_left a f n]
      ring

/- The inclusive sum through n is the sum over `Finset.range (n + 1)`. -/
theorem natSum_eq_sum_range (f : ℕ → R) (N : ℕ) :
    natSum f N = ∑ n ∈ Finset.range (N + 1), f n := by
  induction N with
  | zero =>
      simp [natSum]
  | succ N ih =>
      rw [natSum_succ, ih]
      simp [Finset.sum_range_succ, Nat.add_assoc]

lemma natSum_succ_shift (f : Nat → R) :
    ∀ n, natSum f (Nat.succ n) = f 0 + natSum (fun k => f (Nat.succ k)) n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ_shift f n, natSum_succ]
      ring

@[simp] lemma gaussianBinom_eq_zero_of_lt (q : R) :
    ∀ {n k : Nat}, n < k → gaussianBinom q n k = 0
  | 0, 0, h => by omega
  | 0, Nat.succ k, _ => by rfl
  | Nat.succ n, 0, h => by omega
  | Nat.succ n, Nat.succ k, h => by
      simp [gaussianBinom, gaussianBinom_eq_zero_of_lt q (n := n) (k := Nat.succ k) (by omega),
        gaussianBinom_eq_zero_of_lt q (n := n) (k := k) (by omega)]

@[simp] lemma gaussianBinom_self (q : R) :
    ∀ n : Nat, gaussianBinom q n n = 1
  | 0 => by simp
  | Nat.succ n => by
      simp [gaussianBinom, gaussianBinom_self q n]

lemma qBinomialTerm_zero (q x : R) (n : Nat) :
    qBinomialTerm q x n 0 = 1 := by
  simp [qBinomialTerm]

lemma qBinomialTerm_succ_row_succ (q x : R) (n k : Nat) :
    qBinomialTerm q x (Nat.succ n) (Nat.succ k) =
      gaussianBinom q n (Nat.succ k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k +
        (q ^ (n - k) * gaussianBinom q n k) * q ^ ((Nat.succ k) * k / 2) *
          x ^ Nat.succ k := by
  simp [qBinomialTerm, gaussianBinom, Nat.succ_eq_add_one]
  ring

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

lemma qBinomialRHS_eq_one_add_shift (q x : R) :
    ∀ n : Nat,
      qBinomialRHS q x n =
        1 + natSum (fun k => qBinomialTerm q x n (Nat.succ k)) n
  | 0 => by
      simp [qBinomialRHS, qBinomialTerm]
  | Nat.succ n => by
      rw [qBinomialRHS, natSum_succ_shift]
      simp [qBinomialTerm]

lemma qBinomialRHS_succ_eq_one_add_shift (q x : R) (n : Nat) :
    qBinomialRHS q x (Nat.succ n) =
      1 + natSum (fun k => qBinomialTerm q x (Nat.succ n) (Nat.succ k)) n := by
  rw [qBinomialRHS, natSum_succ_shift]
  simp [qBinomialTerm_zero]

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
theorem gaussianBinom_center_add_mul_qPochhammer_eq (q : R) (n r : Nat) (hr : r ≤ n) :
    gaussianBinom q (2 * n) (n + r) * qPochhammer q (n + r) *
        qPochhammer q (n - r) =
      qPochhammer q (2 * n) := by
  have h := gaussianBinom_mul_qPochhammer_eq q (2 * n) (n + r) (by omega)
  simpa [show 2 * n - (n + r) = n - r by omega] using h

/- Centered product form for the Gaussian coefficient `[2n, n-r]_q`. -/
theorem gaussianBinom_center_sub_mul_qPochhammer_eq (q : R) (n r : Nat) (hr : r ≤ n) :
    gaussianBinom q (2 * n) (n - r) * qPochhammer q (n - r) *
        qPochhammer q (n + r) =
      qPochhammer q (2 * n) := by
  have h := gaussianBinom_mul_qPochhammer_eq q (2 * n) (n - r) (by omega)
  simpa [show 2 * n - (n - r) = n + r by omega] using h

/- Multiplicative splitting of the finite q-Pochhammer symbol:
`(a; q)_{m+n} = (a; q)_m (a q^m; q)_n`. -/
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
theorem qPoch_split (q a : R) (n k : Nat) (hk : k ≤ n) :
    qPoch a q n = qPoch a q k * qPoch (a * q ^ k) q (n - k) := by
  have hsum : k + (n - k) = n := by omega
  simpa [hsum] using qPoch_add q a k (n - k)

/- Split `(q; q)_n`, stated for `qPochhammer`. -/
theorem qPochhammer_split (q : R) (n k : Nat) (hk : k ≤ n) :
    qPochhammer q n = qPochhammer q k * qPoch (q * q ^ k) q (n - k) := by
  simpa using qPoch_split q q n k hk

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
def finiteJTPSummand (q z : R) (n k : Nat) : R :=
  let l : Int := (k : Int) - (n : Int)
  gaussianBinom q (2 * n) k *
    q ^ ((l * (l - 1) / 2).toNat) *
    (-z) ^ l

/-
The finite bilateral sum in Chan Eq (3.15), encoded as the ordinary finite
sum over `k = 0, ..., 2n` after the change of variables `l = k - n`.
-/
def finiteJTPRHS (q z : R) (n : Nat) : R :=
  natSum (fun k => finiteJTPSummand q z n k) (2 * n)

lemma triangular_succ_add (n : Nat) :
    triangular (Nat.succ n) = triangular n + Nat.succ n := by
  simpa [triangular, Nat.succ_eq_add_one, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] using Nat.triangle_succ (Nat.succ n)

lemma qPoch_succ_front (a q : R) (n : Nat) :
    qPoch a q (Nat.succ n) = (1 - a) * qPoch (a * q) q n := by
  have h := qPoch_add q a 1 n
  simpa [qPoch, Nat.one_add, pow_one, mul_comm, mul_left_comm, mul_assoc] using h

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
theorem qPoch_reflection_two_mul_shifted (q z : R) (hq : q ≠ 0) (hz : z ≠ 0)
    (n : Nat) :
    qPoch (z / q ^ n) q (2 * n) * q ^ triangular n =
      (-z) ^ n * qPoch (z⁻¹ * q) q n * qPoch z q n := by
  have hqtri : q ^ triangular n ≠ 0 := pow_ne_zero _ hq
  rw [qPoch_substitute_div_qpow_two_mul q z hz hq n]
  field_simp [hqtri]

/- `(-z)^(n:Nat) * (-z)^((k:Int) - (n:Int)) = (-z)^(k:Nat)` when `z ≠ 0`. -/
private lemma neg_z_zpow_shift (z : R) (hz : z ≠ 0) (n k : Nat) :
    (-z) ^ (n : Nat) * (-z) ^ ((k : Int) - (n : Int)) = (-z) ^ (k : Nat) := by
  have hnz : (-z : R) ≠ 0 := neg_ne_zero.mpr hz
  rw [← zpow_natCast (-z) n, ← zpow_natCast (-z) k, ← zpow_add₀ hnz]
  congr 1
  ring

/- The integer `l * (l - 1) / 2` is non-negative. -/
private lemma int_l_mul_l_sub_one_div_two_nonneg (l : Int) : 0 ≤ l * (l - 1) / 2 := by
  apply Int.ediv_nonneg _ (by omega)
  nlinarith [sq_nonneg (2 * l - 1)]

/- Two divides any product of consecutive integers. -/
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
end QSeries

/-! ## Arithmetic-progression products -/

namespace QSeries
namespace Pending
namespace JTPFormalPSPentagonal

open Filter
open PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology

/- The formal factor `1 - X^(r + m n)`. -/
noncomputable def apFactorPS (R : Type*) [CommRing R] (r m n : ℕ) : R⟦X⟧ :=
  (1 : R⟦X⟧) - PowerSeries.X ^ (r + m * n)

/- The formal AP product `(q^r;q^m)_∞ = ∏_{n≥0} (1 - X^(r+mn))`. -/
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
theorem hasProd_qPochAPPS (R : Type*) [CommRing R] [TopologicalSpace R]
    (r m : ℕ) (hm : 0 < m) :
    HasProd (fun n : ℕ => apFactorPS R r m n) (qPochAPPS R r m) :=
  (multipliable_apFactorPS R r m hm).hasProd

end JTPFormalPSPentagonal
end Pending
end QSeries

namespace Theta
open QSeries
open scoped LaurentSeries
open Filter PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology
open QSeries.Pending.JTPFormalPSPentagonal
noncomputable section

lemma coeff_mul_apFactorPS_eq_of_lt
    (R : Type*) [CommRing R] (P : R⟦X⟧) (k r m N : ℕ)
    (hk : k < r + m * N) :
    (P * apFactorPS R r m N).coeff k = P.coeff k := by
  rw [apFactorPS, mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  simp [Nat.not_le_of_gt hk]

/- The two finite q-Pochhammer factors in Chan's finite JTP, specialized to
`z=Q^a`, `q=Q^b`.  For `0 < a < b`, these are
`(Q^a;Q^b)_N (Q^(b-a);Q^b)_N`. -/
noncomputable def jFiniteProductLaurent (a b : ℤ) (N : ℕ) : QLaurent :=
  qPoch (Qpow a) (Qpow b) N * qPoch (Qpow (b - a)) (Qpow b) N

/- The finite three-factor product partial
`(Q^b;Q^b)_N (Q^a;Q^b)_N (Q^(b-a);Q^b)_N`. -/
noncomputable def jTripleProductPartialLaurent (a b : ℤ) (N : ℕ) : QLaurent :=
  qPochhammer (Qpow b) N * jFiniteProductLaurent a b N

set_option maxHeartbeats 2000000 in
theorem jFiniteJTPSummand_Qpow (a b : ℤ) (N k : ℕ) :
    QSeries.PartI.Ch03.finiteJTPSummand (Qpow b) (Qpow a) N k =
      gaussianBinom (Qpow b) (2 * N) k *
        jTermLaurent a b ((k : ℤ) - (N : ℤ)) := by
  unfold QSeries.PartI.Ch03.finiteJTPSummand jTermLaurent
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
theorem finiteJTPRHS_Qpow_eq_natSum_jTerm (a b : ℤ) (N : ℕ) :
    QSeries.PartI.Ch03.finiteJTPRHS (Qpow b) (Qpow a) N =
      natSum (fun k =>
        gaussianBinom (Qpow b) (2 * N) k *
          jTermLaurent a b ((k : ℤ) - (N : ℤ))) (2 * N) := by
  unfold QSeries.PartI.Ch03.finiteJTPRHS
  exact QSeries.PartI.Ch03.natSum_congr_le (2 * N)
    (fun k _ => jFiniteJTPSummand_Qpow a b N k)

/- The finite Jacobi triple product at q = Q^b and z = Q^a. -/
theorem jFiniteProductLaurent_eq_finiteJTPRHS (a b : ℤ) (N : ℕ) :
    jFiniteProductLaurent a b N =
      QSeries.PartI.Ch03.finiteJTPRHS (Qpow b) (Qpow a) N := by
  unfold jFiniteProductLaurent
  have h := QSeries.PartI.Ch03.finite_jacobi_triple_product
    (Qpow b) (Qpow a) (Qpow_ne_zero a) (Qpow_ne_zero b) N
  rwa [Qpow_inv_mul] at h

/- Three-factor finite product partial reduced to the finite-JTP RHS.  This is
the finite partial-product bridge for the eventual
`(Q^b;Q^b)_∞ (Q^a;Q^b)_∞ (Q^(b-a);Q^b)_∞` product form. -/
theorem jTripleProductPartialLaurent_eq_qPochhammer_mul_finiteJTPRHS
    (a b : ℤ) (N : ℕ) :
    jTripleProductPartialLaurent a b N =
      qPochhammer (Qpow b) N *
        QSeries.PartI.Ch03.finiteJTPRHS (Qpow b) (Qpow a) N := by
  unfold jTripleProductPartialLaurent
  rw [jFiniteProductLaurent_eq_finiteJTPRHS]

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

theorem qPochhammer_Qpow_eq_coe_apFinitePS (m N : ℕ) :
    qPochhammer (Qpow (m : ℤ)) N =
      ((∏ n ∈ Finset.range N, apFactorPS ℚ m m n : ℚ⟦X⟧) : QLaurent) := by
  rw [← qPoch_q_eq_qPochhammer]
  exact qPoch_Qpow_eq_coe_apFinitePS m m N

theorem one_sub_Qpow_ne_zero_of_pos {e : ℤ} (he : 0 < e) :
    (1 : QLaurent) - Qpow e ≠ 0 := by
  intro h
  have hq : Qpow e = (1 : QLaurent) := by
    exact (sub_eq_zero.mp h).symm
  exact Qpow_ne_one_of_pos he hq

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
    QSeries.PartI.Ch03.gaussianBinom_center_add_mul_qPochhammer_eq
      q N r hr
  have hden :
      qPochhammer q (N + r) * qPochhammer q (N - r) ≠ 0 := by
    exact mul_ne_zero (by simpa [q] using qPochhammer_Qpow_ne_zero b (N + r) hb)
      (by simpa [q] using qPochhammer_Qpow_ne_zero b (N - r) hb)
  have hNsplit :
      qPochhammer q N =
        qPochhammer q (N - r) * qPoch (q * q ^ (N - r)) q r := by
    have h := QSeries.PartI.Ch03.qPochhammer_split q N (N - r) (by omega)
    simpa [show N - (N - r) = r by omega] using h
  have h2split :
      qPochhammer q (2 * N) =
        qPochhammer q (N + r) * qPoch (q * q ^ (N + r)) q (N - r) := by
    have h := QSeries.PartI.Ch03.qPochhammer_split q (2 * N) (N + r) (by omega)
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
    QSeries.PartI.Ch03.gaussianBinom_center_sub_mul_qPochhammer_eq
      q N r hr
  have hden :
      qPochhammer q (N - r) * qPochhammer q (N + r) ≠ 0 := by
    exact mul_ne_zero (by simpa [q] using qPochhammer_Qpow_ne_zero b (N - r) hb)
      (by simpa [q] using qPochhammer_Qpow_ne_zero b (N + r) hb)
  have hNsplit :
      qPochhammer q N =
        qPochhammer q (N - r) * qPoch (q * q ^ (N - r)) q r := by
    have h := QSeries.PartI.Ch03.qPochhammer_split q N (N - r) (by omega)
    simpa [show N - (N - r) = r by omega] using h
  have h2split :
      qPochhammer q (2 * N) =
        qPochhammer q (N + r) * qPoch (q * q ^ (N + r)) q (N - r) := by
    have h := QSeries.PartI.Ch03.qPochhammer_split q (2 * N) (N + r) (by omega)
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

noncomputable def jTripleFactorPS (R : Type*) [CommRing R] (A B n : ℕ) : R⟦X⟧ :=
  apFactorPS R B B n * apFactorPS R A B n * apFactorPS R (B - A) B n

noncomputable def jTripleProductInfPS (A B : ℕ) : ℚ⟦X⟧ :=
  qPochAPPS ℚ B B * qPochAPPS ℚ A B * qPochAPPS ℚ (B - A) B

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
    rw [QSeries.PartI.Ch03.natSum_eq_sum_range]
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

end
end Theta

namespace Theta
open Filter PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology
open QSeries.Pending.JTPFormalPSPentagonal
noncomputable section

lemma continuous_rescale_rat (a : ℚ) : Continuous (PowerSeries.rescale a) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  simp only [PowerSeries.coeff_rescale]
  exact (continuous_const.mul (PowerSeries.WithPiTopology.continuous_coeff ℚ n)).tendsto f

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
end Theta

namespace Theta
open Filter PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology
open QSeries.Pending.JTPFormalPSPentagonal
noncomputable section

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
end Theta

namespace Theta
open Filter PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology
open QSeries.Pending.JTPFormalPSPentagonal
noncomputable section

def thetaThree : PowerSeries ℚ := rescale (-1) (jTripleProductInfPS 1 2)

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

lemma thetaThree_expand_product (d : ℕ) (hd : d ≠ 0) :
    expand d hd thetaThree * qPochAPPS ℚ d (2*d) ^ 2 =
      qPochAPPS ℚ (2*d) (2*d) * qPochAPPS ℚ (2*d) (4*d) ^ 2 := by
  have h := congrArg (expand d hd) thetaThree_product
  simp only [map_mul, map_pow,
    expand_qPochAPPS_rat d 1 2 hd (by norm_num),
    expand_qPochAPPS_rat d 2 2 hd (by norm_num),
    expand_qPochAPPS_rat d 2 4 hd (by norm_num), mul_one] at h
  simpa [Nat.mul_comm] using h

lemma jExp_one_two (z : ℤ) : jExp 1 2 z = z^2 := by
  have h := two_mul_jExp 1 2 z
  unfold jExpTwice at h
  nlinarith

lemma negOnePowIntQ_square (z : ℤ) : negOnePowIntQ (z^2) = negOnePowIntQ z := by
  simp only [negOnePowIntQ_eq_negOnePow, pow_two, Int.negOnePow_mul_self]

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
end Theta

namespace Theta
open scoped LaurentSeries
open Filter PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology
noncomputable section

/-! ## Riemann addition by a signed involution -/

/- Integer four-tuples indexing products of four bilateral `j`-terms. -/
structure ZQuad where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ
deriving DecidableEq

namespace ZQuad

def sum (u : ZQuad) : ℤ :=
  u.p + u.q + u.r + u.s

theorem ext {u v : ZQuad}
    (hp : u.p = v.p) (hq : u.q = v.q) (hr : u.r = v.r) (hs : u.s = v.s) :
    u = v := by
  rcases u
  rcases v
  simp_all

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

noncomputable def jQuadTerm (a₁ a₂ a₃ a₄ M : ℤ) (u : ZQuad) : QLaurent :=
  jTermLaurent a₁ M u.p * jTermLaurent a₂ M u.q *
    jTermLaurent a₃ M u.r * jTermLaurent a₄ M u.s

def jQuadExp (a₁ a₂ a₃ a₄ M : ℤ) (u : ZQuad) : ℤ :=
  jExp a₁ M u.p + jExp a₂ M u.q + jExp a₃ M u.r + jExp a₄ M u.s

def jQuadExpTwice (a₁ a₂ a₃ a₄ M : ℤ) (u : ZQuad) : ℤ :=
  jExpTwice a₁ M u.p + jExpTwice a₂ M u.q +
    jExpTwice a₃ M u.r + jExpTwice a₄ M u.s

theorem two_mul_jQuadExp (a₁ a₂ a₃ a₄ M : ℤ) (u : ZQuad) :
    2 * jQuadExp a₁ a₂ a₃ a₄ M u =
      jQuadExpTwice a₁ a₂ a₃ a₄ M u := by
  unfold jQuadExp jQuadExpTwice
  nlinarith [two_mul_jExp a₁ M u.p, two_mul_jExp a₂ M u.q,
    two_mul_jExp a₃ M u.r, two_mul_jExp a₄ M u.s]

theorem negOnePowIntQ_eq_of_even_sub {m n : ℤ} (h : Even (m - n)) :
    negOnePowIntQ m = negOnePowIntQ n := by
  rw [negOnePowIntQ_eq_negOnePow, negOnePowIntQ_eq_negOnePow]
  exact_mod_cast ((Int.negOnePow_eq_iff m n).mpr h)

theorem negOnePowIntQ_add_one (n : ℤ) :
    negOnePowIntQ (n + 1) = -negOnePowIntQ n := by
  rw [negOnePowIntQ_add]
  norm_num [negOnePowIntQ]

theorem negOnePowIntQ_eq_neg_of_odd_sub {m n : ℤ} (h : Odd (m - n)) :
    negOnePowIntQ m = -negOnePowIntQ n := by
  have heven : Even (m - (n + 1)) := by
    rcases h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    omega
  rw [negOnePowIntQ_eq_of_even_sub heven, negOnePowIntQ_add_one]

private theorem negOnePowIntQ_of_even {n : ℤ} (h : Even n) :
    negOnePowIntQ n = 1 := by
  rw [negOnePowIntQ_eq_negOnePow]
  rw [Int.negOnePow_even]
  · norm_num
  · exact h

private theorem negOnePowIntQ_of_odd {n : ℤ} (h : Odd n) :
    negOnePowIntQ n = -1 := by
  rcases h with ⟨k, hk⟩
  rw [hk]
  rw [negOnePowIntQ_add]
  rw [negOnePowIntQ_of_even (show Even (2 * k) from ⟨k, by ring⟩)]
  norm_num [negOnePowIntQ]

private theorem odd_of_not_two_dvd {n : ℤ} (h : ¬ 2 ∣ n) : Odd n := by
  rw [← Int.not_even_iff_odd]
  intro he
  rcases he with ⟨k, hk⟩
  apply h
  refine ⟨k, ?_⟩
  omega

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

@[simp] theorem coeff_Qpow_mul_jQuadTerm' (c a₁ a₂ a₃ a₄ M : ℤ) (u : ZQuad) (e : ℤ) :
    (Qpow c * jQuadTerm a₁ a₂ a₃ a₄ M u).coeff e =
      if c + jQuadExp a₁ a₂ a₃ a₄ M u = e then negOnePowIntQ u.sum else 0 := by
  exact lcoeff_Qpow_mul_jQuadTerm c a₁ a₂ a₃ a₄ M u e

noncomputable def jQuadFamily (a₁ a₂ a₃ a₄ M : ℤ) (hM : 0 < M) :
    HahnSeries.SummableFamily ℤ ℚ ZQuad :=
  HahnSeries.SummableFamily.Equiv ZQuad.nestedEquiv
    ((((jTermFamily a₁ M hM).mul (jTermFamily a₂ M hM)).mul
      (jTermFamily a₃ M hM)).mul (jTermFamily a₄ M hM))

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

def riemannSideEmb (side : RiemannSide) : ZQuad ↪ RiemannSide × ZQuad where
  toFun u := (side, u)
  inj' := by
    intro u v h
    exact (Prod.mk.inj h).2

@[simp] theorem embDomain_riemannSide_same
    (F : HahnSeries.SummableFamily ℤ ℚ ZQuad) (side : RiemannSide) (u : ZQuad) :
    F.embDomain (riemannSideEmb side) (side, u) = F u := by
  exact HahnSeries.SummableFamily.embDomain_image F (riemannSideEmb side)

theorem riemannSideEmb_notin_range {side side' : RiemannSide} (h : side' ≠ side)
    (u : ZQuad) : (side', u) ∉ Set.range (riemannSideEmb side) := by
  rintro ⟨v, hv⟩
  exact h (Prod.mk.inj hv).1.symm

@[simp] theorem embDomain_riemannSide_ne
    (F : HahnSeries.SummableFamily ℤ ℚ ZQuad) {side side' : RiemannSide}
    (h : side' ≠ side) (u : ZQuad) :
    F.embDomain (riemannSideEmb side) (side', u) = 0 := by
  exact HahnSeries.SummableFamily.embDomain_of_notMem_range F (riemannSideEmb side)
    (riemannSideEmb_notin_range h u)

noncomputable def riemannDiffFamily (M : ℤ) (hM : 0 < M)
    (A B C D : ℤ) : HahnSeries.SummableFamily ℤ ℚ (RiemannSide × ZQuad) :=
  (jQuadFamily (A + C) (A - C) (B + D) (B - D) M hM).embDomain
      (riemannSideEmb RiemannSide.lhs) -
    (jQuadFamily (A + D) (A - D) (B + C) (B - C) M hM).embDomain
      (riemannSideEmb RiemannSide.rhs₁) -
      ((Qpow (B - C)) •
        jQuadFamily (A + B) (A - B) (C + D) (C - D) M hM).embDomain
        (riemannSideEmb RiemannSide.rhs₂)

@[simp] theorem riemannDiffFamily_lhs_apply (M : ℤ) (hM : 0 < M)
    (A B C D : ℤ) (u : ZQuad) :
    riemannDiffFamily M hM A B C D (RiemannSide.lhs, u) =
      jQuadTerm (A + C) (A - C) (B + D) (B - D) M u := by
  unfold riemannDiffFamily
  simp

@[simp] theorem riemannDiffFamily_rhs₁_apply (M : ℤ) (hM : 0 < M)
    (A B C D : ℤ) (u : ZQuad) :
    riemannDiffFamily M hM A B C D (RiemannSide.rhs₁, u) =
      -jQuadTerm (A + D) (A - D) (B + C) (B - C) M u := by
  unfold riemannDiffFamily
  simp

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

def riemannEvenLR (u : ZQuad) : ZQuad where
  p := (u.p + u.q + u.r - u.s) / 2
  q := (u.p + u.q - u.r + u.s) / 2
  r := (u.r + u.s + u.p - u.q) / 2
  s := (u.r + u.s - u.p + u.q) / 2

def riemannOddLR₂ (u : ZQuad) : ZQuad where
  p := (u.p + u.q + u.r + u.s - 1) / 2
  q := (u.p + u.q - u.r - u.s + 1) / 2
  r := (u.p - u.q + u.r - u.s + 1) / 2
  s := (u.p - u.q - u.r + u.s + 1) / 2

def riemannRhs₁OddRhs₂ (u : ZQuad) : ZQuad where
  p := (u.p + u.q + u.r + u.s - 1) / 2
  q := (u.p + u.q - u.r - u.s + 1) / 2
  r := (u.p - u.q + u.r - u.s + 1) / 2
  s := (-u.p + u.q + u.r - u.s + 1) / 2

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

private theorem riemannRhs₂EvenRhs₁_sign (u : ZQuad) (h : 2 ∣ u.sum) :
    negOnePowIntQ (riemannRhs₂EvenRhs₁ u).sum = -negOnePowIntQ u.sum := by
  have hout : Odd (riemannRhs₂EvenRhs₁ u).sum := odd_of_not_two_dvd
    (riemannRhs₂EvenRhs₁_odd u h)
  apply negOnePowIntQ_eq_neg_of_odd_sub
  rcases hout with ⟨k, hk⟩
  rcases h with ⟨l, hl⟩
  refine ⟨k - l, ?_⟩
  omega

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
end Theta

namespace Theta
noncomputable section

lemma jLaurent_neg_arg (t b : ℤ) (hb : 0 < b) :
    jLaurent (-t) b = -Qpow (-t) * jLaurent t b := by
  rw [jLaurent_symm (-t) b hb]
  convert jLaurent_shift_one t b hb using 1; congr 1; ring

end
end Theta

open Finset Filter PowerSeries
open scoped LaurentSeries Topology PowerSeries PowerSeries.WithPiTopology
open Theta QSeries.Pending.JTPFormalPSPentagonal

noncomputable section

private abbrev PS := ℚ⟦X⟧

private def Agree (N : ℕ) (f g : PS) : Prop :=
  ∀ j ≤ N, coeff j f = coeff j g

private lemma agree_mul {N : ℕ} {a b c d : PS}
    (h₁ : Agree N a b) (h₂ : Agree N c d) : Agree N (a * c) (b * d) := by
  intro j hj
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have h := mem_antidiagonal.mp hp
  rw [h₁ _ (by omega), h₂ _ (by omega)]

private lemma agree_prod {ι : Type*} (s : Finset ι) {N : ℕ} {f g : ι → PS}
    (h : ∀ i ∈ s, Agree N (f i) (g i)) :
    Agree N (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Agree]
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact agree_mul (h i (mem_insert_self _ _))
      (ih fun k hk => h k (mem_insert_of_mem hk))

private abbrev factor (d : ℕ) : PS := 1 - X ^ d

private lemma factor_agree {N d : ℕ} (h : N < d) : Agree N (factor d) 1 := by
  intro j hj
  rw [map_sub, coeff_X_pow, if_neg (by omega), sub_zero]

/-- The representative in `{1,…,12}` of a positive exponent modulo twelve. -/
private def residue (d : ℕ) : ℕ := (d - 1) % 12 + 1

private def finiteAP (N r : ℕ) : PS :=
  ∏ d ∈ (Icc 1 N).filter (fun d => residue d = r), factor d

private abbrev ap12 (r : ℕ) : PS := qPochAPPS ℚ r 12

set_option maxHeartbeats 2000000 in
private lemma finiteAP_eq_range {N r M : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 12) (hM : N ≤ M) :
    finiteAP N r = ∏ i ∈ range M, if r + 12 * i ≤ N then factor (r + 12 * i) else 1 := by
  calc
    finiteAP N r = ∏ i ∈ (range M).filter (fun i => r + 12 * i ≤ N), factor (r + 12 * i) := by
      symm
      unfold finiteAP
      refine prod_bij (fun i _ => r + 12 * i) ?_ ?_ ?_ ?_
      · intro i hi
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (mem_filter.mp hi).2⟩, ?_⟩
        unfold residue
        rw [show r + 12 * i - 1 = (r - 1) + 12 * i by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · intro i _ k _ h
        omega
      · intro d hd
        simp only [mem_filter, mem_Icc] at hd
        have he : d = r + 12 * ((d - 1) / 12) := by
          have h := Nat.mod_add_div (d - 1) 12
          unfold residue at hd
          omega
        refine ⟨(d - 1) / 12, ?_, he.symm⟩
        simp only [mem_filter, mem_range]
        omega
      · intros
        rfl
    _ = _ := prod_filter _ _

set_option maxHeartbeats 2000000 in
private lemma ap12_agree {N r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 12) :
    Agree N (ap12 r) (finiteAP N r) := by
  intro j hj
  have ht := (hasProd_qPochAPPS ℚ r 12 (by decide)).tendsto_prod_nat
  have ht' := ((PowerSeries.WithPiTopology.continuous_coeff ℚ j).tendsto _).comp ht
  change Tendsto (fun M => coeff j (∏ i ∈ range M, factor (r + 12 * i)))
    atTop (𝓝 (coeff j (ap12 r))) at ht'
  apply tendsto_nhds_unique ht'
  apply Tendsto.congr' _ tendsto_const_nhds
  rw [EventuallyEq, eventually_atTop]
  refine ⟨N, fun M hM => ?_⟩
  rw [finiteAP_eq_range hr hr' hM]
  apply (agree_prod (range M) ?_ j hj).symm
  intro i _
  split_ifs with h
  · exact fun _ _ => rfl
  · exact factor_agree (by omega)

private lemma ap12_nonzero {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 12) :
    ap12 r ≠ 0 := by
  have h : coeff 0 (ap12 r) = 1 := by
    simpa [finiteAP] using ap12_agree (N := 0) hr hr' 0 (by omega)
  intro hz
  simp [hz] at h

private abbrev pair12 (r : ℕ) : PS := ap12 r * ap12 (12 - r)

private lemma pair12_nonzero {r : ℕ} (hr : 0 < r) (hr' : r < 12) :
    pair12 r ≠ 0 :=
  mul_ne_zero (ap12_nonzero (by omega) (by omega)) (ap12_nonzero (by omega) (by omega))

private lemma jLaurent_neg_12 (t : ℤ) :
    jLaurent (-t) 12 = -Qpow (-t) * jLaurent t 12 :=
  jLaurent_neg_arg t 12 (by decide)

private lemma jLaurent_7 : jLaurent 7 12 = jLaurent 5 12 :=
  jLaurent_symm 7 12 (by decide)

private lemma jLaurent_8 : jLaurent 8 12 = jLaurent 4 12 :=
  jLaurent_symm 8 12 (by decide)

/-! ## The two addition formulas at base X¹² -/
set_option maxHeartbeats 2000000 in
private lemma riemann₁_laurent :
    jLaurent 2 12 ^ 2 * jLaurent 4 12 * jLaurent 6 12 =
      jLaurent 1 12 * jLaurent 3 12 * jLaurent 5 12 ^ 2 +
        Qpow 1 * jLaurent 1 12 ^ 2 * jLaurent 3 12 * jLaurent 5 12 := by
  have h := jLaurent_riemann 12 (by decide) 0 1 2 5
  norm_num at h
  rw [jLaurent_neg_12 2, jLaurent_neg_12 4, jLaurent_neg_12 5, jLaurent_neg_12 1,
    jLaurent_neg_12 3, jLaurent_7] at h
  have e₁ : Qpow (-2) * Qpow (-4) = Qpow (-6) := by simp
  have e₂ : Qpow (-5) * Qpow (-1) = Qpow (-6) := by simp
  have e₃ : Qpow (-1) * Qpow (-1) * Qpow (-3) = Qpow (-6) * Qpow 1 := by simp
  apply mul_left_cancel₀ (Qpow_ne_zero (-6))
  rw [← e₁]
  linear_combination h + (e₂ - e₁) * (jLaurent 1 12 * jLaurent 3 12 * jLaurent 5 12 ^ 2) +
    (e₃ - e₁ * Qpow 1) * (jLaurent 1 12 ^ 2 * jLaurent 3 12 * jLaurent 5 12)

set_option maxHeartbeats 2000000 in
private lemma riemann₂_laurent :
    jLaurent 4 12 * (jLaurent 2 12 * jLaurent 3 12 * jLaurent 5 12) =
      jLaurent 4 12 * (jLaurent 1 12 * jLaurent 5 12 * jLaurent 6 12 +
        Qpow 1 * jLaurent 1 12 * jLaurent 2 12 * jLaurent 3 12) := by
  have h := jLaurent_riemann 12 (by decide) 1 2 3 5
  norm_num at h
  rw [jLaurent_neg_12 2, jLaurent_neg_12 3, jLaurent_neg_12 4, jLaurent_neg_12 1,
    jLaurent_7, jLaurent_8] at h
  have e₁ : Qpow (-2) * Qpow (-3) = Qpow (-5) := by simp
  have e₂ : Qpow (-4) * Qpow (-1) = Qpow (-5) := by simp
  have e₃ : Qpow (-1) * Qpow (-1) * Qpow (-2) = Qpow (-5) * Qpow 1 := by simp
  apply mul_left_cancel₀ (Qpow_ne_zero (-5))
  rw [← e₁]
  linear_combination h + (e₂ - e₁) * (jLaurent 1 12 * jLaurent 4 12 *
      jLaurent 5 12 * jLaurent 6 12) +
    (e₃ - e₁ * Qpow 1) * (jLaurent 1 12 * jLaurent 2 12 * jLaurent 3 12 * jLaurent 4 12)

private lemma jLaurent_12 {r : ℕ} (h₁ : 0 < r) (h₂ : r < 12) :
    jLaurent (r : ℤ) 12 = HahnSeries.ofPowerSeries ℤ ℚ (ap12 12 * pair12 r) := by
  rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, jLaurent_nat_eq_jTripleProductInfPS _ _ h₁ h₂]
  unfold jTripleProductInfPS
  simp only [mul_assoc]

set_option maxHeartbeats 2000000 in
private lemma riemann₁ :
    pair12 2 ^ 2 * pair12 4 * (ap12 6)^2 =
      pair12 1 * pair12 3 * pair12 5 ^ 2 +
        X * pair12 1 ^ 2 * pair12 3 * pair12 5 := by
  have h := riemann₁_laurent
  have j1 := jLaurent_12 (r := 1) (by decide) (by decide)
  have j2 := jLaurent_12 (r := 2) (by decide) (by decide)
  have j3 := jLaurent_12 (r := 3) (by decide) (by decide)
  have j4 := jLaurent_12 (r := 4) (by decide) (by decide)
  have j5 := jLaurent_12 (r := 5) (by decide) (by decide)
  have j6 := jLaurent_12 (r := 6) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at j1 j2 j3 j4 j5 j6
  rw [j1, j2, j3, j4, j5, j6] at h
  have eqX : Qpow 1 = HahnSeries.ofPowerSeries ℤ ℚ (X : PS) := by
    simp [Qpow]
  rw [eqX] at h
  simp only [← map_pow, ← map_mul, ← map_add] at h
  have hp := HahnSeries.ofPowerSeries_injective (Γ := ℤ) h
  apply mul_left_cancel₀ (pow_ne_zero 4 (ap12_nonzero (r := 12) (by decide) (by decide)))
  linear_combination hp

set_option maxHeartbeats 2000000 in
private lemma riemann₂ :
    pair12 1 * pair12 5 * (ap12 6)^2 =
      pair12 2 * pair12 3 * pair12 5 - X * pair12 1 * pair12 2 * pair12 3 := by
  have h := riemann₂_laurent
  have j1 := jLaurent_12 (r := 1) (by decide) (by decide)
  have j2 := jLaurent_12 (r := 2) (by decide) (by decide)
  have j3 := jLaurent_12 (r := 3) (by decide) (by decide)
  have j4 := jLaurent_12 (r := 4) (by decide) (by decide)
  have j5 := jLaurent_12 (r := 5) (by decide) (by decide)
  have j6 := jLaurent_12 (r := 6) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at j1 j2 j3 j4 j5 j6
  rw [j1, j2, j3, j4, j5, j6] at h
  have eqX : Qpow 1 = HahnSeries.ofPowerSeries ℤ ℚ (X : PS) := by
    simp [Qpow]
  rw [eqX] at h
  simp only [← map_mul, ← map_add] at h
  have hp := HahnSeries.ofPowerSeries_injective (Γ := ℤ) h
  apply mul_left_cancel₀ (mul_ne_zero
    (pow_ne_zero 4 (ap12_nonzero (r := 12) (by decide) (by decide)))
    (pair12_nonzero (r := 4) (by decide) (by decide)))
  linear_combination -hp

private lemma odd_AP :
    qPochAPPS ℚ 1 2 = pair12 1 * pair12 3 * pair12 5 := by
  rw [qPochAPPS_refine_mul_rat 1 2 6 (by decide) (by decide)]
  norm_num [Fin.prod_univ_succ]
  ring

private lemma even_AP :
    qPochAPPS ℚ 2 2 = pair12 2 * pair12 4 * ap12 6 * ap12 12 := by
  rw [qPochAPPS_refine_mul_rat 2 2 6 (by decide) (by decide)]
  norm_num [Fin.prod_univ_succ]
  ring

private lemma twice_odd_AP :
    qPochAPPS ℚ 2 4 = pair12 2 * ap12 6 := by
  rw [qPochAPPS_refine_mul_rat 2 4 3 (by decide) (by decide)]
  norm_num [Fin.prod_univ_succ]
  ring

private lemma three_odd_AP :
    qPochAPPS ℚ 3 6 = pair12 3 := by
  rw [qPochAPPS_refine_mul_rat 3 6 2 (by decide) (by decide)]
  norm_num [Fin.prod_univ_succ]

private lemma six_AP :
    qPochAPPS ℚ 6 6 = ap12 6 * ap12 12 := by
  rw [qPochAPPS_refine_mul_rat 6 6 2 (by decide) (by decide)]
  norm_num [Fin.prod_univ_succ]

private lemma thetaThree_product_twelve :
    thetaThree * (pair12 1 * pair12 3 * pair12 5) =
      pair12 2 * ap12 6 * ap12 12 * (pair12 5 + X * pair12 1) := by
  have h := thetaThree_product
  rw [odd_AP, even_AP, twice_odd_AP] at h
  apply mul_left_cancel₀ (mul_ne_zero
    (mul_ne_zero (pair12_nonzero (r := 1) (by decide) (by decide))
      (pair12_nonzero (r := 3) (by decide) (by decide)))
    (pair12_nonzero (r := 5) (by decide) (by decide)))
  linear_combination h + (pair12 2 * ap12 6 * ap12 12) * riemann₁

private lemma thetaThree_cubic_product_twelve :
    expand 3 (by decide) thetaThree * (pair12 1 * pair12 3 * pair12 5) =
      pair12 2 * ap12 6 * ap12 12 * (pair12 5 - X * pair12 1) := by
  have h := thetaThree_expand_product 3 (by decide)
  norm_num at h
  rw [three_odd_AP, six_AP] at h
  apply mul_left_cancel₀ (pair12_nonzero (r := 3) (by decide) (by decide))
  linear_combination (pair12 1 * pair12 5) * h + (ap12 6 * ap12 12) * riemann₂

set_option maxHeartbeats 2000000 in
private lemma square_sum (n : ℕ) :
    (∑ k ∈ range (n + 1), if k * k = n then (1 : ℚ) else 0) =
      if IsSquare n then 1 else 0 := by
  by_cases h : IsSquare n
  · rw [if_pos h]
    obtain ⟨k, hk⟩ := h
    rw [sum_eq_single k]
    · simp [hk]
    · intro l _ hl
      rw [if_neg]
      intro he
      apply hl
      exact Nat.mul_self_inj.mp (he.trans hk)
    · intro hnot
      exact (hnot (mem_range.mpr (by have := Nat.le_mul_self k; omega))).elim
  · rw [if_neg h]
    refine sum_eq_zero fun k _ => if_neg fun hk => h ⟨k, hk.symm⟩

private lemma thetaThree_coeff (n : ℕ) :
    coeff n thetaThree = 2 * (if IsSquare n then 1 else 0) - (if n = 0 then 1 else 0) := by
  rw [thetaThree_coeff_nat, square_sum]

private lemma two_eq_C : (2 : PS) = C (2 : ℚ) := by
  simp only [map_ofNat]

set_option maxHeartbeats 2000000 in
private lemma two_mul_F :
    2 * OMA.S_oeis_a258328.F = thetaThree + expand 3 (by decide) thetaThree := by
  ext n
  rw [two_eq_C, coeff_C_mul, map_add, thetaThree_coeff,
    coeff_expand, OMA.S_oeis_a258328.F, coeff_mk]
  by_cases hn : n = 0
  · subst n
    norm_num [thetaThree_coeff, show IsSquare (0 : ℕ) from ⟨0, rfl⟩]
  · by_cases hd : 3 ∣ n
    · have hq : n / 3 ≠ 0 := by omega
      simp only [if_neg hn, hd, true_and, if_true, thetaThree_coeff, if_neg hq, sub_zero]
      ring
    · simp only [if_neg hn, hd, false_and, if_false, sub_zero, add_zero]

/-- Adding the two theta identities cancels the terms involving the shift X. -/
private lemma F_times_denominator :
    OMA.S_oeis_a258328.F * (pair12 1 * pair12 3) = pair12 2 * ap12 6 * ap12 12 := by
  have ht : (2 : PS) ≠ 0 := by
    rw [two_eq_C]
    intro h
    exact (by norm_num : (2 : ℚ) ≠ 0) (C_injective (h.trans (map_zero C).symm))
  apply mul_left_cancel₀ (mul_ne_zero ht
    (pair12_nonzero (r := 5) (by decide) (by decide)))
  linear_combination thetaThree_product_twelve + thetaThree_cubic_product_twelve +
    (pair12 1 * pair12 3 * pair12 5) * two_mul_F

/-! ## Truncation by degree -/
private def residueProduct (N : ℕ) (s : Finset ℕ) : PS :=
  ∏ d ∈ Icc 1 N, if residue d ∈ s then factor d else 1

private lemma residueProduct_insert (N : ℕ) {r : ℕ} {s : Finset ℕ} (h : r ∉ s) :
    residueProduct N (insert r s) = finiteAP N r * residueProduct N s := by
  unfold residueProduct finiteAP
  rw [prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun d _ => ?_
  by_cases hd : residue d = r
  · simp [hd, h]
  · simp [hd]

private lemma residueProduct_singleton (N r : ℕ) :
    residueProduct N {r} = finiteAP N r := by
  simp [residueProduct, finiteAP, prod_filter]

private def denominatorResidues : Finset ℕ := {1, 11, 3, 9}
private def numeratorResidues : Finset ℕ := {2, 10, 6, 12}

private lemma denominator_finite (N : ℕ) :
    residueProduct N denominatorResidues =
      (finiteAP N 1 * finiteAP N 11) * (finiteAP N 3 * finiteAP N 9) := by
  simp [denominatorResidues, residueProduct_insert, residueProduct_singleton, mul_assoc]

private lemma numerator_finite (N : ℕ) :
    residueProduct N numeratorResidues =
      (finiteAP N 2 * finiteAP N 10) * finiteAP N 6 * finiteAP N 12 := by
  simp [numeratorResidues, residueProduct_insert, residueProduct_singleton, mul_assoc]

private abbrev denominatorExponent (d : ℕ) : Prop :=
  d % 12 = 1 ∨ d % 12 = 3 ∨ d % 12 = 9 ∨ d % 12 = 11

private abbrev numeratorExponent (d : ℕ) : Prop :=
  d % 4 = 2 ∨ d % 12 = 0

private lemma denominator_mem {d : ℕ} (h : 1 ≤ d) :
    residue d ∈ denominatorResidues ↔ denominatorExponent d := by
  simp only [denominatorResidues, mem_insert, mem_singleton, residue]
  omega

private lemma numerator_mem {d : ℕ} (h : 1 ≤ d) :
    residue d ∈ numeratorResidues ↔ numeratorExponent d := by
  simp only [numeratorResidues, mem_insert, mem_singleton, residue]
  omega

private def eulerProduct (N : ℕ) : PS :=
  ∏ d ∈ Icc 1 N, if denominatorExponent d then (factor d)⁻¹
    else if numeratorExponent d then factor d else 1

private lemma factor_const {d : ℕ} (h : 1 ≤ d) :
    constantCoeff (factor d) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, factor_agree (N := 0) (by omega) 0 le_rfl]
  simp

private lemma residueProduct_const (N : ℕ) (s : Finset ℕ) :
    constantCoeff (residueProduct N s) = 1 := by
  unfold residueProduct
  rw [map_prod]
  refine prod_eq_one fun d hd => ?_
  split_ifs
  · exact factor_const (mem_Icc.mp hd).1
  · exact map_one _

set_option maxHeartbeats 2000000 in
private lemma eulerProduct_mul_denominator (N : ℕ) :
    eulerProduct N * residueProduct N denominatorResidues =
      residueProduct N numeratorResidues := by
  unfold eulerProduct residueProduct
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun d hd => ?_
  have hdpos := (mem_Icc.mp hd).1
  simp only [denominator_mem hdpos, numerator_mem hdpos]
  by_cases h : denominatorExponent d
  · have hn : ¬ numeratorExponent d := by omega
    rw [if_pos h, if_pos h, if_neg hn, PowerSeries.inv_mul_cancel _]
    rw [factor_const hdpos]
    norm_num
  · simp [h]

set_option maxHeartbeats 2000000 in
theorem finite_product (N : ℕ) :
    Agree N OMA.S_oeis_a258328.F (eulerProduct N) := by
  have hden : Agree N (pair12 1 * pair12 3) (residueProduct N denominatorResidues) := by
    rw [denominator_finite]
    exact agree_mul
      (agree_mul (ap12_agree (by decide) (by decide)) (ap12_agree (by decide) (by decide)))
      (agree_mul (ap12_agree (by decide) (by decide)) (ap12_agree (by decide) (by decide)))
  have hnum : Agree N (pair12 2 * ap12 6 * ap12 12) (residueProduct N numeratorResidues) := by
    rw [numerator_finite]
    exact agree_mul
      (agree_mul
        (agree_mul (ap12_agree (by decide) (by decide)) (ap12_agree (by decide) (by decide)))
        (ap12_agree (by decide) (by decide)))
      (ap12_agree (by decide) (by decide))
  have h : Agree N (OMA.S_oeis_a258328.F * residueProduct N denominatorResidues)
      (eulerProduct N * residueProduct N denominatorResidues) := by
    rw [eulerProduct_mul_denominator]
    intro j hj
    exact (agree_mul (fun _ _ => rfl) hden j hj).symm.trans
      ((congrArg (coeff j) F_times_denominator).trans (hnum j hj))
  have hinv : Agree N (residueProduct N denominatorResidues)⁻¹
      (residueProduct N denominatorResidues)⁻¹ := fun _ _ => rfl
  have hc : constantCoeff (residueProduct N denominatorResidues) ≠ 0 := by
    rw [residueProduct_const]
    norm_num
  simpa only [mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one] using agree_mul h hinv

end
end A258328

theorem OMA.solution : OMA.R_oeis_a258328_R1.H1 := by
  intro N j hj
  exact A258328.finite_product N j hj
