import OMAStatements.S_oeis_a342071
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.R_oeis_a342071_R1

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
  (2 * π (3 * 3977) < π (2 * 3977) + π (4 * 3977)) ∧
  (∀ k : ℕ, 3977 < k → k < 500000 → ¬ (2 * π (3 * k) < π (2 * k) + π (4 * k)))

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

private theorem numerator_two {t : ℝ} (ht : 0 ≤ t) :
    0 < (fun a b c x y z : ℝ => 2 * b * (y^2 + y + 2) * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 -
      12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) x * (fun z : ℝ => z^7 - z^6 -
      z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) z - a *
      x^6 * y^3 * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 -
      461.364417856444 * z - 4331.1) z - c * z^6 * y^3 * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 -
      12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) x) 2 3 4 (t + 13.69) (t + 14.10)
      (t + 14.38) := by
  have hid :
      (62500000000000000000000000000 : ℝ) * (fun a b c x y z : ℝ => 2 * b * (y^2 + y + 2) * (fun z : ℝ =>
        z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z -
        4331.1) x * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 -
        461.364417856444 * z - 4331.1) z - a * x^6 * y^3 * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4
        - 12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) z - c * z^6 * y^3 * (fun z :
        ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z
        - 4331.1) x) 2 3 4 (t + 13.69) (t + 14.10) (t + 14.38) =
      259657929632717218397788229695978208320690179 +
      689700080241657640084799438087110751664318330 * t +
      528654802739873156421937028801731014861708900 * t^2 +
      214379354318829823281476147669382391610835000 * t^3 +
      55615679510159786743403736496562802552000000 * t^4 +
      10088134462303185757724992238556133650000000 * t^5 +
      1342623981162232130163576416794777500000000 * t^6 +
      134702824979503061226662813806500000000000 * t^7 +
      10328667981836188133996950650000000000000 * t^8 +
      607493174596442867963021250000000000000 * t^9 +
      27251868251909448249750000000000000000 * t^10 +
      917297310050572762500000000000000000 * t^11 +
      22455157686480000000000000000000000 * t^12 +
      377764134375000000000000000000000 * t^13 +
      3907950000000000000000000000000 * t^14 +
      18750000000000000000000000000 * t^15 := by
    dsimp only
    ring
  have h : (0 : ℝ) < (62500000000000000000000000000 : ℝ) * (fun a b c x y z : ℝ => 2 * b * (y^2 + y + 2)
    * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 -
    461.364417856444 * z - 4331.1) x * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 -
    71.048668 * z^2 - 461.364417856444 * z - 4331.1) z - a * x^6 * y^3 * (fun z : ℝ => z^7 - z^6 - z^5 -
    3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 - 461.364417856444 * z - 4331.1) z - c * z^6 * y^3
    * (fun z : ℝ => z^7 - z^6 - z^5 - 3.024334 * z^4 - 12.975666 * z^3 - 71.048668 * z^2 -
    461.364417856444 * z - 4331.1) x) 2 3 4 (t + 13.69) (t + 14.10) (t + 14.38) := by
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

theorem tail (hL : H1) (hU : H2) {k : ℕ} (hk : 500_000 ≤ k) :
    Nat.primeCounting (2 * k) + Nat.primeCounting (4 * k) < 2 * Nat.primeCounting (3 * k) := by
  refine tail_of_certificate hL hU (m := 13) (loA := 0.69) (hiB := 1.10) (loC := 1.38)
    hk (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · refine ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_three_lt_d9], ?_⟩
    norm_num only [Nat.cast_ofNat]
    rw [Real.log_four_eq]
    linarith [Real.log_two_gt_d9]
  · intro t ht
    convert numerator_two ht using 1; norm_num

private theorem reversal_iff_difference (a k : ℕ) :
    (2 * π ((a + 1) * k) < π (a * k) + π ((a + 2) * k)) ↔
      Nat.primeCounting ((a + 1) * k) - Nat.primeCounting (a * k) <
      Nat.primeCounting ((a + 2) * k) - Nat.primeCounting ((a + 1) * k) := by
  have hLeft := Nat.monotone_primeCounting (Nat.mul_le_mul_right k (show a ≤ a + 1 by omega))
  have hRight := Nat.monotone_primeCounting (Nat.mul_le_mul_right k (show a + 1 ≤ a + 2 by omega))
  omega

theorem count_primes_Icc_succ_eq {lower upper : ℕ} (h : lower ≤ upper) :
    ((Finset.Icc (lower + 1) upper).filter Nat.Prime).card =
      Nat.primeCounting upper - Nat.primeCounting lower := by
  have hsub : lower.primesLE ⊆ upper.primesLE := by
    intro p hp
    obtain ⟨hp', hpP⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp'.trans h, hpP⟩
  have hs : (Finset.Icc (lower + 1) upper).filter Nat.Prime =
      upper.primesLE \ lower.primesLE := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hlo, hup⟩, hprime⟩
      exact ⟨⟨hup, hprime⟩, fun hp => (Nat.not_le_of_lt hlo) hp.1⟩
    · rintro ⟨⟨hup, hprime⟩, hnot⟩
      exact ⟨⟨Nat.lt_of_not_ge (fun hp => hnot ⟨hp, hprime⟩), hup⟩, hprime⟩
  rw [hs, Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

private theorem reversal_iff_intervals (a k : ℕ) :
    (2 * π ((a + 1) * k) < π (a * k) + π ((a + 2) * k)) ↔
      ((Finset.Icc (a * k + 1) ((a + 1) * k)).filter Nat.Prime).card <
      ((Finset.Icc ((a + 1) * k + 1) ((a + 2) * k)).filter Nat.Prime).card := by
  rw [count_primes_Icc_succ_eq (Nat.mul_le_mul_right k (by omega : a ≤ a + 1)),
    count_primes_Icc_succ_eq (Nat.mul_le_mul_right k (by omega : a + 1 ≤ a + 2))]
  exact reversal_iff_difference a k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a342071.main := by
  intro hL hU hFinite
  have equiv (k : ℕ) : (2 * π (3 * k) < π (2 * k) + π (4 * k)) ↔
      OMA.S_oeis_a342071.primesIn (2 * k + 1) (3 * k) <
      OMA.S_oeis_a342071.primesIn (3 * k + 1) (4 * k) := by
    simpa only [OMA.S_oeis_a342071.primesIn, one_mul] using reversal_iff_intervals 2 k
  obtain ⟨witness, small⟩ := hFinite
  refine ⟨(equiv 3977).1 witness, ?_⟩
  intro k hk
  have reverse := (equiv k).2 hk
  change k ≤ 3977
  by_contra! h
  by_cases hCutoff : k < 500000
  · exact small k h hCutoff reverse
  · exact (not_lt_of_gt (tail hL hU (k := k) (by omega))) reverse

end

end OMA.R_oeis_a342071_R1
