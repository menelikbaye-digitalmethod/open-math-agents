import OMAStatements.S_oeis_a342839
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.R_oeis_a342839_R1

open scoped Nat.Prime

/-- Dusart, arXiv:1002.0442, Theorem 6.9, equation (6.7). -/
def H1 : Prop :=
  ∀ n : ℕ, 88_783 < n →
    let z := Real.log n
    (n : ℝ) * (1 / z + 1 / z^2 + 2 / z^3) ≤ (π n : ℝ)

/-- Axler, Integers 24, Theorem 2, equation (12). -/
def H2 : Prop :=
  ∀ n : ℕ, 48 ≤ n →
    let z := Real.log n
    (π n : ℝ) < (n : ℝ) *
      (1 / (z - 1 - 1 / z - 3.024334 / z^2 - 12.975666 / z^3 - 71.048668 / z^4 -
        461.364417856444 / z^5 - 4331.1 / z^6))

/-- The finite interval below the analytic cutoff, including the last reversal. -/
def H3 : Prop :=
  (2 * π (4 * 11895) < π (3 * 11895) + π (5 * 11895)) ∧
  (∀ k : ℕ, 11895 < k → k < 4000000 → ¬ (2 * π (4 * k) < π (3 * k) + π (5 * k))) ∧
  Nat.count (fun k : ℕ => 2 * π (4 * k) < π (3 * k) + π (5 * k)) 4000000 = 876

section

private theorem dusartShape_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (fun z : ℝ => 1 / z + 1 / z^2 + 2 / z^3) y ≤ (fun z : ℝ => 1 / z + 1 / z^2 + 2 / z^3) x := by
  dsimp only
  gcongr

private theorem axlerDenominator_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (fun z : ℝ => z - 1 - 1 / z - 3.024334 / z^2 - 12.975666 / z^3 - 71.048668 / z^4 - 461.364417856444 /
      z^5 - 4331.1 / z^6) x ≤ (fun z : ℝ => z - 1 - 1 / z - 3.024334 / z^2 - 12.975666 / z^3 - 71.048668
      / z^4 - 461.364417856444 / z^5 - 4331.1 / z^6) y := by
  dsimp only
  gcongr

private theorem axlerDenominator_pos {x : ℝ} (hx : 10 ≤ x) :
    0 < (fun z : ℝ => z - 1 - 1 / z - 3.024334 / z^2 - 12.975666 / z^3 - 71.048668 / z^4 -
      461.364417856444 / z^5 - 4331.1 / z^6) x :=
  lt_of_lt_of_le (by norm_num)
    (axlerDenominator_mono (by norm_num) hx)

private theorem axlerShape_antitone {x y : ℝ} (hx : 10 ≤ x) (hxy : x ≤ y) :
    (fun z : ℝ => 1 / (fun z : ℝ => z - 1 - 1 / z - 3.024334 / z^2 - 12.975666 / z^3 - 71.048668 / z^4 -
      461.364417856444 / z^5 - 4331.1 / z^6) z) y ≤ (fun z : ℝ => 1 / (fun z : ℝ => z - 1 - 1 / z -
      3.024334 / z^2 - 12.975666 / z^3 - 71.048668 / z^4 - 461.364417856444 / z^5 - 4331.1 / z^6) z) x :=
  one_div_le_one_div_of_le (axlerDenominator_pos hx)
    (axlerDenominator_mono (by linarith) hxy)

private theorem denominatorPolynomial_eq {z : ℝ} (hz : z ≠ 0) :
    (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444
      * z - 4331.1) z = z^6 * (fun z : ℝ => z - 1 - 1 / z - 3.024334 / z^2 - 12.975666 / z^3 - 71.048668
      / z^4 - 461.364417856444 / z^5 - 4331.1 / z^6) z := by
  dsimp only
  field_simp [hz]

private theorem denominatorPolynomial_pos {z : ℝ} (hz : 10 ≤ z) :
    0 < (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 -
      461.364417856444 * z - 4331.1) z := by
  rw [denominatorPolynomial_eq (by linarith)]
  exact mul_pos (pow_pos (by linarith) _) (axlerDenominator_pos hz)

private theorem axlerShape_eq {z : ℝ} (hz : 10 ≤ z) :
    (fun z : ℝ => 1 / (fun z : ℝ => z - 1 - 1 / z - 3.024334 / z^2 - 12.975666 / z^3 - 71.048668 / z^4 -
      461.364417856444 / z^5 - 4331.1 / z^6) z) z = z^6 / (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4
      - 12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) z := by
  rw [denominatorPolynomial_eq (by linarith)]
  field_simp [(axlerDenominator_pos hz).ne', show z ≠ 0 by linarith]

private theorem dusartShape_eq {z : ℝ} (hz : 0 < z) :
    (fun z : ℝ => 1 / z + 1 / z^2 + 2 / z^3) z = (z^2 + z + 2) / z^3 := by
  dsimp only
  field_simp

private theorem clear_denominators {a b c x y z px pz : ℝ}
    (hpx : px ≠ 0) (hpz : pz ≠ 0) (hy : y ≠ 0) :
    (2 * b * ((y^2 + y + 2) / y^3) - (a * (x^6 / px) + c * (z^6 / pz))) *
      (y^3 * px * pz) =
      2 * b * (y^2 + y + 2) * px * pz - a * x^6 * y^3 * pz - c * z^6 * y^3 * px := by
  field_simp [hpx, hpz, hy]
  ring

private theorem comparison_of_numerator_pos {a b c x y z : ℝ}
    (hx : 10 ≤ x) (hy : 0 < y) (hz : 10 ≤ z) (hnum : 0 < (fun a b c x y z : ℝ => 2 * b * (y^2 + y + 2) *
      (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 -
      461.364417856444 * z - 4331.1) x * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3
      - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) z - a * x^6 * y^3 * (fun z : ℝ => z^7 - z^6 -
      z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) z - c *
      z^6 * y^3 * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 -
      461.364417856444 * z - 4331.1) x) a b c x y z) :
    a * (fun z : ℝ => 1 / (fun z : ℝ => z - 1 - 1 / z - 3.024334 / z^2 - 12.975666 / z^3 - 71.048668 /
      z^4 - 461.364417856444 / z^5 - 4331.1 / z^6) z) x + c * (fun z : ℝ => 1 / (fun z : ℝ => z - 1 - 1 /
      z - 3.024334 / z^2 - 12.975666 / z^3 - 71.048668 / z^4 - 461.364417856444 / z^5 - 4331.1 / z^6) z)
      z < 2 * b * (fun z : ℝ => 1 / z + 1 / z^2 + 2 / z^3) y := by
  have hPx := denominatorPolynomial_pos hx
  have hPz := denominatorPolynomial_pos hz
  have hden : 0 < y^3 * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 *
    z^2 - 461.364417856444 * z - 4331.1) x * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 *
    z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) z := by positivity
  have hid : (2 * b * (fun z : ℝ => 1 / z + 1 / z^2 + 2 / z^3) y - (a * (fun z : ℝ => 1 / (fun z : ℝ => z
    - 1 - 1 / z - 3.024334 / z^2 - 12.975666 / z^3 - 71.048668 / z^4 - 461.364417856444 / z^5 - 4331.1 /
    z^6) z) x + c * (fun z : ℝ => 1 / (fun z : ℝ => z - 1 - 1 / z - 3.024334 / z^2 - 12.975666 / z^3 -
    71.048668 / z^4 - 461.364417856444 / z^5 - 4331.1 / z^6) z) z)) *
      (y^3 * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 -
        461.364417856444 * z - 4331.1) x * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 *
        z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) z) = (fun a b c x y z : ℝ => 2 * b * (y^2
        + y + 2) * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 -
        461.364417856444 * z - 4331.1) x * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 *
        z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) z - a * x^6 * y^3 * (fun z : ℝ => z^7 -
        z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) z
        - c * z^6 * y^3 * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 *
        z^2 - 461.364417856444 * z - 4331.1) x) a b c x y z := by
    rw [dusartShape_eq hy, axlerShape_eq hx, axlerShape_eq hz]
    exact clear_denominators hPx.ne' hPz.ne' hy.ne'
  have hdiff := pos_of_mul_pos_left (hid ▸ hnum) hden.le
  exact sub_pos.mp hdiff

private theorem log_nat_mul (a k : ℕ) (ha : 0 < a) (hk : 0 < k) :
    Real.log ((a * k : ℕ) : ℝ) = Real.log k + Real.log a := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_comm]

private theorem lower_log_of_pow (m k : ℕ) (hk : 0 < k)
    (h : (2.72 : ℝ)^m ≤ k) : (m : ℝ) ≤ Real.log k := by
  apply (Real.le_log_iff_exp_le (by positivity)).2
  rw [← mul_one (m : ℝ), Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_one_lt_d9.le.trans (by norm_num)) _).trans h

private theorem midpoint_of_comparison (hL : H1) (hU : H2)
    {a b c k : ℕ} {x y z : ℝ} (hk : 0 < k)
    (hA : 48 ≤ a * k) (hB : 88_783 < b * k) (hC : 48 ≤ c * k)
    (hx : 10 ≤ x) (hz : 10 ≤ z)
    (hxlog : x ≤ Real.log ((a * k : ℕ) : ℝ))
    (hylog : Real.log ((b * k : ℕ) : ℝ) ≤ y)
    (hzlog : z ≤ Real.log ((c * k : ℕ) : ℝ))
    (hcompare : (a : ℝ) * (fun z : ℝ => 1 / (fun z : ℝ => z - 1 - 1 / z - 3.024334 / z^2 - 12.975666 /
      z^3 - 71.048668 / z^4 - 461.364417856444 / z^5 - 4331.1 / z^6) z) x + (c : ℝ) * (fun z : ℝ => 1 /
      (fun z : ℝ => z - 1 - 1 / z - 3.024334 / z^2 - 12.975666 / z^3 - 71.048668 / z^4 - 461.364417856444
      / z^5 - 4331.1 / z^6) z) z < 2 * (b : ℝ) * (fun z : ℝ => 1 / z + 1 / z^2 + 2 / z^3) y) :
    Nat.primeCounting (a * k) + Nat.primeCounting (c * k) < 2 * Nat.primeCounting (b * k) := by
  have hbpos : (1 : ℝ) < ((b * k : ℕ) : ℝ) := by exact_mod_cast (show 1 < b * k by omega)
  have hA' := (hU _ hA).trans_le <| mul_le_mul_of_nonneg_left
    (axlerShape_antitone hx hxlog) (by positivity)
  have hB' := (mul_le_mul_of_nonneg_left
    (dusartShape_antitone (Real.log_pos hbpos) hylog) (by positivity)).trans (hL _ hB)
  have hC' := (hU _ hC).trans_le <| mul_le_mul_of_nonneg_left
    (axlerShape_antitone hz hzlog) (by positivity)
  have hR : (Nat.primeCounting (a * k) : ℝ) + (Nat.primeCounting (c * k) : ℝ) <
      2 * (Nat.primeCounting (b * k) : ℝ) := by
    calc
      _ < ((a * k : ℕ) : ℝ) * (fun z : ℝ => 1 / (fun z : ℝ => z - 1 - 1 / z - 3.024334 / z^2 - 12.975666
        / z^3 - 71.048668 / z^4 - 461.364417856444 / z^5 - 4331.1 / z^6) z) x + ((c * k : ℕ) : ℝ) * (fun
        z : ℝ => 1 / (fun z : ℝ => z - 1 - 1 / z - 3.024334 / z^2 - 12.975666 / z^3 - 71.048668 / z^4 -
        461.364417856444 / z^5 - 4331.1 / z^6) z) z :=
        add_lt_add hA' hC'
      _ = ((a : ℝ) * (fun z : ℝ => 1 / (fun z : ℝ => z - 1 - 1 / z - 3.024334 / z^2 - 12.975666 / z^3 -
        71.048668 / z^4 - 461.364417856444 / z^5 - 4331.1 / z^6) z) x + (c : ℝ) * (fun z : ℝ => 1 / (fun
        z : ℝ => z - 1 - 1 / z - 3.024334 / z^2 - 12.975666 / z^3 - 71.048668 / z^4 - 461.364417856444 /
        z^5 - 4331.1 / z^6) z) z) * k := by push_cast; ring
      _ < (2 * (b : ℝ) * (fun z : ℝ => 1 / z + 1 / z^2 + 2 / z^3) y) * k := mul_lt_mul_of_pos_right
        hcompare (by positivity)
      _ = 2 * (((b * k : ℕ) : ℝ) * (fun z : ℝ => 1 / z + 1 / z^2 + 2 / z^3) y) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB' (by norm_num)
  exact_mod_cast hR

private theorem numerator_three {t : ℝ} (ht : 0 ≤ t) :
    0 < (fun a b c x y z : ℝ => 2 * b * (y^2 + y + 2) * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 -
      12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) x * (fun z : ℝ => z^7 - z^6 -
      z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) z - a *
      x^6 * y^3 * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 -
      461.364417856444 * z - 4331.1) z - c * z^6 * y^3 * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 -
      12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) x) 3 4 5 (t + 16.0986) (t +
      16.3863) (t + 16.6094) := by
  have hid :
      (610351562500000000000000000000000000000000000000000000000000 : ℝ) * (fun a b c x y z : ℝ => 2 * b
        * (y^2 + y + 2) * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 *
        z^2 - 461.364417856444 * z - 4331.1) x * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 -
        12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) z - a * x^6 * y^3 * (fun z : ℝ
        => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z -
        4331.1) z - c * z^6 * y^3 * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 -
        71.048668 * z^2 - 461.364417856444 * z - 4331.1) x) 3 4 5 (t + 16.0986) (t + 16.3863) (t +
        16.6094) =
      7380215761988287334290791017773493431579627596844060298594537423422848559971 +
      37280842769561778975868165423582724828140686903676616473697247058771243730000 * t +
      27768364735870263076052158388284314988201392522802791514327367500854650000000 * t^2 +
      10181024643711033245276645437633623585514506360004866378715859640500000000000 * t^3 +
      2333222095667028940158918153110286710605475534442156761140828125000000000000 * t^4 +
      369927274842085031970362871778230781178179005901036638993750000000000000000 * t^5 +
      42781734239642549075755939598069112702550256509067500000000000000000000000 * t^6 +
      3716024986771931885930649842869082368406648956250000000000000000000000000 * t^7 +
      246060614544489244240137210903660742227642578125000000000000000000000000 * t^8 +
      12474409817845446894246236227621715136718750000000000000000000000000000 * t^9 +
      481633142836150825623743561291269531250000000000000000000000000000000 * t^10 +
      13936183290452118434928036914062500000000000000000000000000000000000 * t^11 +
      292959079824235479524169921875000000000000000000000000000000000000 * t^12 +
      4228207178983928222656250000000000000000000000000000000000000000 * t^13 +
      37492196411132812500000000000000000000000000000000000000000000 * t^14 +
      154052734375000000000000000000000000000000000000000000000000 * t^15 := by
    dsimp only
    ring
  have h : (0 : ℝ) < (610351562500000000000000000000000000000000000000000000000000 : ℝ) * (fun a b c x y
    z : ℝ => 2 * b * (y^2 + y + 2) * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 -
    71.048668 * z^2 - 461.364417856444 * z - 4331.1) x * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 -
    12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) z - a * x^6 * y^3 * (fun z : ℝ =>
    z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1)
    z - c * z^6 * y^3 * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 *
    z^2 - 461.364417856444 * z - 4331.1) x) 3 4 5 (t + 16.0986) (t + 16.3863) (t + 16.6094) := by
    rw [hid]
    positivity
  exact pos_of_mul_pos_right h (by positivity)

private theorem tail_of_certificate (hL : H1) (hU : H2)
    {a b c k K m : ℕ} {loA hiB loC : ℝ} (hK : K ≤ k)
    (hpow : (2.72 : ℝ)^m ≤ K)
    (hCutoffs : 48 ≤ a * K ∧ 88_783 < b * K ∧ 48 ≤ c * K)
    (hBase : 10 ≤ (m : ℝ) + loA ∧ 0 < (m : ℝ) + hiB ∧ 10 ≤ (m : ℝ) + loC)
    (hBrackets : loA ≤ Real.log a ∧ Real.log b ≤ hiB ∧ loC ≤ Real.log c)
    (hNumerator : ∀ t : ℝ, 0 ≤ t →
      0 < (fun a b c x y z : ℝ => 2 * b * (y^2 + y + 2) * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4
        - 12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) x * (fun z : ℝ => z^7 - z^6
        - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) z - a
        * x^6 * y^3 * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2
        - 461.364417856444 * z - 4331.1) z - c * z^6 * y^3 * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 *
        z^4 - 12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) x) a b c (t + ((m : ℝ) +
        loA)) (t + ((m : ℝ) + hiB)) (t + ((m : ℝ) + loC))) :
    Nat.primeCounting (a * k) + Nat.primeCounting (c * k) < 2 * Nat.primeCounting (b * k) := by
  obtain ⟨hA, hB, hC⟩ := hCutoffs
  have hKpos : 0 < K := Nat.pos_of_ne_zero (fun h => by simp [h] at hA)
  have ha : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at hA)
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hB)
  have hc : 0 < c := Nat.pos_of_ne_zero (fun h => by simp [h] at hC)
  have hk : 0 < k := hKpos.trans_le hK
  have hlog := lower_log_of_pow m k hk (hpow.trans (by exact_mod_cast hK))
  let t := Real.log (k : ℝ) - m
  have ht : 0 ≤ t := sub_nonneg.mpr hlog
  have hx : 10 ≤ t + ((m : ℝ) + loA) := by linarith [hBase.1]
  have hy : 0 < t + ((m : ℝ) + hiB) := by linarith [hBase.2.1]
  have hz : 10 ≤ t + ((m : ℝ) + loC) := by linarith [hBase.2.2]
  have hLogA : t + ((m : ℝ) + loA) ≤ Real.log ((a * k : ℕ) : ℝ) := by
    rw [log_nat_mul a k ha hk]
    dsimp [t]
    linarith [hBrackets.1]
  have hLogB : Real.log ((b * k : ℕ) : ℝ) ≤ t + ((m : ℝ) + hiB) := by
    rw [log_nat_mul b k hb hk]
    dsimp [t]
    linarith [hBrackets.2.1]
  have hLogC : t + ((m : ℝ) + loC) ≤ Real.log ((c * k : ℕ) : ℝ) := by
    rw [log_nat_mul c k hc hk]
    dsimp [t]
    linarith [hBrackets.2.2]
  exact midpoint_of_comparison hL hU hk (hA.trans (Nat.mul_le_mul_left _ hK))
    (hB.trans_le (Nat.mul_le_mul_left _ hK)) (hC.trans (Nat.mul_le_mul_left _ hK)) hx hz
    hLogA hLogB hLogC (comparison_of_numerator_pos hx hy hz (hNumerator t ht))

theorem tail (hL : H1) (hU : H2) {k : ℕ} (hk : 4_000_000 ≤ k) :
    Nat.primeCounting (3 * k) + Nat.primeCounting (5 * k) < 2 * Nat.primeCounting (4 * k) := by
  refine tail_of_certificate hL hU (m := 15) (loA := 1.0986) (hiB := 1.3863) (loC := 1.6094)
    hk (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · refine ⟨by linarith [Real.log_three_gt_d9], ?_, by linarith [Real.log_five_gt_d9]⟩
    norm_num only [Nat.cast_ofNat]
    rw [Real.log_four_eq]
    linarith [Real.log_two_lt_d9]
  · intro t ht
    convert numerator_three ht using 1; norm_num

private theorem reversal_iff_difference (a k : ℕ) :
    (2 * π ((a + 1) * k) < π (a * k) + π ((a + 2) * k)) ↔
      Nat.primeCounting ((a + 1) * k) - Nat.primeCounting (a * k) <
      Nat.primeCounting ((a + 2) * k) - Nat.primeCounting ((a + 1) * k) := by
  have hLeft := Nat.monotone_primeCounting (Nat.mul_le_mul_right k (show a ≤ a + 1 by omega))
  have hRight := Nat.monotone_primeCounting (Nat.mul_le_mul_right k (show a + 1 ≤ a + 2 by omega))
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a342839.main := by
  intro hL hU hFinite
  have membership (k : ℕ) : k ∈ OMA.S_oeis_a342839.terms ↔ (2 * π (4 * k) < π (3 * k) + π (5 * k)) := by
    change (0 < k ∧ π (4 * k) - π (3 * k) < π (5 * k) - π (4 * k)) ↔ _
    rw [← reversal_iff_difference 3 k]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    by_contra! hz
    have hz' : k = 0 := by omega
    simp [hz'] at h
  obtain ⟨witness, small, count⟩ := hFinite
  have limit (k : ℕ) (hk : 4000000 ≤ k) : ¬ (2 * π (4 * k) < π (3 * k) + π (5 * k)) :=
    not_lt_of_gt (tail hL hU hk)
  constructor
  · refine ⟨(membership 11895).2 witness, ?_⟩
    intro k hk
    have reverse := (membership k).1 hk
    change k ≤ 11895
    by_contra! h
    by_cases hCutoff : k < 4000000
    · exact small k h hCutoff reverse
    · exact limit k (by omega) reverse
  · let below := (Finset.range 4000000).filter (fun k : ℕ => 2 * π (4 * k) < π (3 * k) + π (5 * k))
    have hset : OMA.S_oeis_a342839.terms = (below : Set ℕ) := by
      ext k
      simp only [membership, below, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun hk => ⟨by_contra fun hn => limit k (by omega) hk, hk⟩, And.right⟩
    rw [hset, Set.ncard_coe_finset, ← Nat.count_eq_card_filter_range]
    exact count

end

end OMA.R_oeis_a342839_R1
