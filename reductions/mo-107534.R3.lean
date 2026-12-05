import OMAStatements.S_mo_107534

/-!
# An effective curvature region for ratios of finite power sums

Write N=n+1. A fourth-order trapezoid estimate proves strict positivity of the
second derivative throughout p >= 7/2 and 128*(p+1)^3 <= N^2. The theorem
effective_curvature is unconditional and includes exponents growing with n.

The normalized errors for the three logarithmic grid moments admit bounds
(p+1)^3/N^2, (p+1)^2/N^2 and (p+1)/N^2. Their simultaneous use preserves the
positive leading term after cancellation. H1 keeps the existing low-strip
target. H2 covers the bounded middle exponents. H3 covers the range between
the new bound and the previously verified linear tail.

The finite-ratio identities, small grids, nonpositive region, high-exponent
tail, fourth-order cell formula and logarithmic polynomial regularity are
from signed reduction 907b37c9d532e326a0cf39b0ad6cb95ff2265710 in
https://github.com/lefttosolve2/open-math-agents/pull/133110, Apache-2.0.
The scaled-moment cancellation was also recorded in note 646699.
-/
-- uses note #678583
-- uses note #646699

open Finset
section
namespace PowerSumTail
lemma gap_sum_pos (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    0 < ∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1))) := by
  apply sum_pos
  · intro k hk
    exact Real.exp_pos _
  · exact ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩

lemma hasDerivAt_gap_moment (n j : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∑ k ∈ Icc 1 n,
      Real.exp (y * (Real.log k - Real.log ((n : ℝ) + 1))) *
        (Real.log ((n : ℝ) + 1) - Real.log k) ^ j)
      (-∑ k ∈ Icc 1 n,
        Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1))) *
          (Real.log ((n : ℝ) + 1) - Real.log k) ^ (j + 1)) x := by
  rw [← sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro k hk
  have he := ((hasDerivAt_id x).mul_const
    (Real.log k - Real.log ((n : ℝ) + 1))).exp
  have hm := he.mul_const ((Real.log ((n : ℝ) + 1) - Real.log k) ^ j)
  exact hm.congr_deriv (by dsimp only [id_eq]; ring)

lemma hasDerivAt_gap_sum (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∑ k ∈ Icc 1 n,
      Real.exp (y * (Real.log k - Real.log ((n : ℝ) + 1))))
      (-∑ k ∈ Icc 1 n,
        Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1))) *
          (Real.log ((n : ℝ) + 1) - Real.log k)) x := by
  simpa using hasDerivAt_gap_moment n 0 x

lemma hasDerivAt_log_gap_quotient (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (fun y : ℝ =>
      Real.log ((∑ k ∈ Icc 1 n, Real.exp (y * (Real.log k - Real.log ((n : ℝ) + 1)))) + 1) -
      Real.log (∑ k ∈ Icc 1 n, Real.exp (y * (Real.log k - Real.log ((n : ℝ) + 1)))))
      ((-∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1))) *
          (Real.log ((n : ℝ) + 1) - Real.log k)) /
          ((∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1)))) + 1) -
        (-∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1))) *
          (Real.log ((n : ℝ) + 1) - Real.log k)) /
          (∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1))))) x := by
  have hs := hasDerivAt_gap_sum n x
  have hpos := gap_sum_pos n hn x
  exact ((hs.add_const 1).log (by positivity)).sub (hs.log hpos.ne')

lemma hasDerivAt_dlog_gap_quotient (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    let w := fun (y : ℝ) (k : ℕ) => Real.exp (y * (Real.log k - Real.log ((n : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
    let S := fun y => ∑ k ∈ Icc 1 n, w y k
    let M1 := fun y => ∑ k ∈ Icc 1 n, w y k * g k
    let M2 := fun y => ∑ k ∈ Icc 1 n, w y k * g k ^ 2
    HasDerivAt (fun y : ℝ => (-M1 y) / (S y + 1) - (-M1 y) / S y)
      (((1 + 2 * S x) * M1 x ^ 2 - S x * (1 + S x) * M2 x) /
        (S x ^ 2 * (S x + 1) ^ 2)) x := by
  dsimp only
  let S := fun y => ∑ k ∈ Icc 1 n, Real.exp (y * (Real.log k - Real.log ((n : ℝ) + 1)))
  let M1 := fun y => ∑ k ∈ Icc 1 n, Real.exp (y * (Real.log k - Real.log ((n : ℝ) + 1))) *
    (Real.log ((n : ℝ) + 1) - Real.log k)
  let M2 := fun y => ∑ k ∈ Icc 1 n, Real.exp (y * (Real.log k - Real.log ((n : ℝ) + 1))) *
    (Real.log ((n : ℝ) + 1) - Real.log k) ^ 2
  have hs : HasDerivAt S (-M1 x) x := hasDerivAt_gap_sum n x
  have hm : HasDerivAt M1 (-M2 x) x := by
    simpa [M1, M2] using hasDerivAt_gap_moment n 1 x
  have hpos : 0 < S x := gap_sum_pos n hn x
  have hpos1 : S x + 1 ≠ 0 := by positivity
  have he := ((hm.neg).div (hs.add_const 1) hpos1).sub ((hm.neg).div hs hpos.ne')
  change HasDerivAt (fun y => (-M1 y) / (S y + 1) - (-M1 y) / S y)
    (((1 + 2 * S x) * M1 x ^ 2 - S x * (1 + S x) * M2 x) /
      (S x ^ 2 * (S x + 1) ^ 2)) x
  apply he.congr_deriv
  simp only [Pi.neg_apply]
  field_simp
  ring

lemma gap_sum_eq_power_sum (n : ℕ) (x : ℝ) :
    (∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1)))) =
      (∑ k ∈ Icc 1 n, (k : ℝ) ^ x) / ((n : ℝ) + 1) ^ x := by
  rw [sum_div]
  apply sum_congr rfl
  intro k hk
  have hk0 : (0 : ℝ) < k := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hk).1
  rw [Real.rpow_def_of_pos hk0, Real.rpow_def_of_pos (by positivity : 0 < (n : ℝ) + 1)]
  rw [mul_comm (Real.log (k : ℝ)) x, mul_comm (Real.log ((n : ℝ) + 1)) x,
    ← Real.exp_sub, ← mul_sub]

lemma log_power_ratio_eq (n : ℕ) (hn : 1 ≤ n) :
    (fun x : ℝ => Real.log ((∑ k ∈ Icc 1 (n + 1), (k : ℝ) ^ x) /
      (∑ k ∈ Icc 1 n, (k : ℝ) ^ x))) =
    (fun x : ℝ =>
      Real.log ((∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1)))) + 1) -
      Real.log (∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1))))) := by
  funext x
  let S := ∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1)))
  have hS : 0 < S := gap_sum_pos n hn x
  have hsum : (∑ k ∈ Icc 1 n, (k : ℝ) ^ x) = S * ((n : ℝ) + 1) ^ x := by
    dsimp only [S]
    rw [gap_sum_eq_power_sum]
    field_simp
  have hnpow : ((n : ℝ) + 1) ^ x ≠ 0 := (Real.rpow_pos_of_pos (by positivity) x).ne'
  have he : (∑ k ∈ Icc 1 (n + 1), (k : ℝ) ^ x) / (∑ k ∈ Icc 1 n, (k : ℝ) ^ x) =
      (S + 1) / S := by
    rw [sum_Icc_succ_top (by omega), hsum]
    push_cast
    field_simp
  change Real.log _ = Real.log (S + 1) - Real.log S
  rw [he, Real.log_div (by positivity) hS.ne']

lemma convex_log_ratio_of_moments (n : ℕ) (hn : 1 ≤ n)
    (hPhi : ∀ x : ℝ,
      let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1)))
      let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
      let S := ∑ k ∈ Icc 1 n, w k
      0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 n, w k * g k) ^ 2 -
        S * (1 + S) * (∑ k ∈ Icc 1 n, w k * g k ^ 2)) :
    ConvexOn ℝ Set.univ (fun x : ℝ => Real.log
      ((∑ k ∈ Icc 1 (n + 1), (k : ℝ) ^ x) / (∑ k ∈ Icc 1 n, (k : ℝ) ^ x))) := by
  rw [log_power_ratio_eq n hn]
  let w := fun (x : ℝ) (k : ℕ) => Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1)))
  let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
  let S := fun x => ∑ k ∈ Icc 1 n, w x k
  let M1 := fun x => ∑ k ∈ Icc 1 n, w x k * g k
  let M2 := fun x => ∑ k ∈ Icc 1 n, w x k * g k ^ 2
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (f' := fun x => (-M1 x) / (S x + 1) - (-M1 x) / S x)
    (f'' := fun x => ((1 + 2 * S x) * M1 x ^ 2 - S x * (1 + S x) * M2 x) /
      (S x ^ 2 * (S x + 1) ^ 2)) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_log_gap_quotient n hn x).continuousAt.continuousWithinAt
  · intro x hx
    exact (hasDerivAt_log_gap_quotient n hn x).hasDerivWithinAt
  · intro x hx
    exact (hasDerivAt_dlog_gap_quotient n hn x).hasDerivWithinAt
  · intro x hx
    exact div_nonneg (hPhi x) (by positivity)


end PowerSumTail

namespace PowerSumTwo

lemma core_nonneg (z : ℝ) (hz : 0 ≤ z) : 0 ≤ 49*z^5-144*z^3+171 := by
  by_cases h : z ≤ 8/5
  · have hsq := mul_nonneg hz (sq_nonneg (7*z^2-72/7))
    nlinarith
  · have ht : 0 ≤ z-8/5 := by linarith
    have h0 : 0 ≤ 49*(z-8/5)^5 := by positivity
    have h1 : 0 ≤ 392*(z-8/5)^4 := by positivity
    have h2 : 0 ≤ (5560/5:ℝ)*(z-8/5)^3 := by positivity
    have h3 : 0 ≤ (32872/25:ℝ)*(z-8/5)^2 := by positivity
    have h4 : 0 ≤ (62464/125:ℝ)*(z-8/5) := by positivity
    nlinarith

lemma polynomial_nonneg (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ (1+z^5)*(361+122*z^5+49*(z^5)^2)-144*z^5*z^8 := by
  have h := mul_nonneg (pow_nonneg hz 10) (core_nonneg z hz)
  have h5 := pow_nonneg hz 5
  nlinarith only [h,h5]

lemma numerator_nonneg (a b A B : ℝ) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hba : 19*a ≤ 12*b)
    (hF : 0 ≤ (1+A)*(361+122*A+49*A^2)-144*A*B) :
    0 ≤ (1+A)*(b^2+(2*b*(b-a)-a^2)*A+(b-a)^2*A^2)-a^2*A*B := by
  have hb : 0 ≤ b := by linarith
  have hc : 0 ≤ b-a := by linarith
  have hbb : 361*a^2 ≤ 144*b^2 := by
    have h := mul_nonneg (show 0 ≤ 12*b-19*a by linarith)
      (show 0 ≤ 12*b+19*a by positivity)
    nlinarith only [h]
  have hcc : 49*a^2 ≤ 144*(b-a)^2 := by
    have h := mul_nonneg (show 0 ≤ 12*(b-a)-7*a by linarith)
      (show 0 ≤ 12*(b-a)+7*a by positivity)
    nlinarith only [h]
  have hbc : 122*a^2 ≤ 144*(2*b*(b-a)-a^2) := by
    have h := mul_le_mul (show 19*a ≤ 12*b by exact hba)
      (show 7*a ≤ 12*(b-a) by linarith)
      (show 0 ≤ 7*a by positivity) (show 0 ≤ 12*b by positivity)
    nlinarith only [h]
  have h1 := mul_le_mul_of_nonneg_right hbc hA
  have h2 := mul_le_mul_of_nonneg_right hcc (sq_nonneg A)
  have hi : a^2*(361+122*A+49*A^2) ≤
      144*(b^2+(2*b*(b-a)-a^2)*A+(b-a)^2*A^2) := by
    nlinarith only [hbb,h1,h2]
  have hj := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1+A by positivity)
  have hk := mul_nonneg (sq_nonneg a) hF
  nlinarith only [hj,hk]

lemma log_two_three_lower : 19 * Real.log 2 ≤ 12 * Real.log 3 := by
  have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)^19)
    (by norm_num : (2:ℝ)^19 ≤ 3^12)
  simpa [Real.log_pow] using h

lemma log_two_three_upper : 5 * Real.log 3 ≤ 8 * Real.log 2 := by
  have h := Real.log_le_log (by norm_num : 0 < (3:ℝ)^5)
    (by norm_num : (3:ℝ)^5 ≤ 2^8)
  simpa [Real.log_pow] using h

lemma exp_numerator_nonneg (x : ℝ) :
    let a := Real.log 2
    let b := Real.log 3
    let A := Real.exp (x*a)
    let B := Real.exp (x*b)
    0 ≤ (1+A)*(b^2+(2*b*(b-a)-a^2)*A+(b-a)^2*A^2)-a^2*A*B := by
  dsimp only
  apply numerator_nonneg _ _ _ _ (Real.log_nonneg (by norm_num))
    (Real.exp_nonneg _) log_two_three_lower
  let A := Real.exp (x*Real.log 2)
  let B := Real.exp (x*Real.log 3)
  change 0 ≤ (1+A)*(361+122*A+49*A^2)-144*A*B
  have hA : 0 ≤ A := Real.exp_nonneg _
  by_cases hx : x ≤ 0
  · have hBA : B ≤ A := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (Real.log_le_log (by norm_num) (by norm_num : (2:ℝ)≤3)) hx)
    have h := mul_le_mul_of_nonneg_left hBA hA
    nlinarith [sq_nonneg A, mul_nonneg (sq_nonneg A) hA]
  · have hx : 0 ≤ x := by linarith
    let z := Real.exp (x*Real.log 2/5)
    have hz : 0 ≤ z := Real.exp_nonneg _
    have hAz : A = z^5 := by
      dsimp only [A,z]
      rw [←Real.exp_nat_mul]
      congr 1
      ring
    have hBz : B ≤ z^8 := by
      dsimp only [B,z]
      rw [←Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left log_two_three_upper hx
      nlinarith only [h]
    rw [hAz]
    have h := mul_le_mul_of_nonneg_left hBz (show 0 ≤ 144*z^5 by positivity)
    have hpoly := polynomial_nonneg z hz
    nlinarith only [h,hpoly]

theorem exp_gap_moment_two (x : ℝ) :
    let w := fun k : ℕ => Real.exp (x*(Real.log k-Real.log (3:ℝ)))
    let g := fun k : ℕ => Real.log 3-Real.log k
    let S := ∑ k ∈ Finset.Icc 1 2, w k
    0 ≤ (1+2*S)*(∑ k ∈ Finset.Icc 1 2, w k*g k)^2-
      S*(1+S)*(∑ k ∈ Finset.Icc 1 2, w k*(g k)^2) := by
  dsimp only
  have hI : Finset.Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  rw [hI]
  norm_num only [Finset.sum_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    not_false_eq_true, Finset.sum_singleton, Nat.cast_one, Nat.cast_ofNat, Real.log_one,
    zero_sub, mul_neg, sub_zero]
  have h1 : Real.exp (-(x * Real.log 3)) = 1 / Real.exp (x * Real.log 3) := by
    rw [Real.exp_neg, one_div]
  have h2 : Real.exp (x * (Real.log 2-Real.log 3)) =
      Real.exp (x*Real.log 2) / Real.exp (x*Real.log 3) := by
    rw [mul_sub,Real.exp_sub]
  rw [h1,h2]
  have hb : Real.exp (x*Real.log 3) ≠ 0 := (Real.exp_pos _).ne'
  convert (div_nonneg (exp_numerator_nonneg x)
    (pow_nonneg (Real.exp_nonneg (x*Real.log 3)) 3)) using 1
  congr 1
  field_simp [hb]
  ring

end PowerSumTwo

namespace PowerSumThreeSmall

lemma polynomial_nonneg (z : ℝ) (hz : 1 ≤ z) :
    0 ≤ (1156:ℝ)*z^0+(2023:ℝ)*z^7+(903:ℝ)*z^11+(1156:ℝ)*z^14+(752:ℝ)*z^18+(-204:ℝ)*z^22+(-302:ℝ)*z^25+(187:ℝ)*z^29+(-100:ℝ)*z^32+(49:ℝ)*z^33 := by
  have hz0 : 0 ≤ z-1 := by linarith
  have hp : 0 ≤
      (5620:ℝ)*(z-1)^0 +
      (45616:ℝ)*(z-1)^1 +
      (226870:ℝ)*(z-1)^2 +
      (700098:ℝ)*(z-1)^3 +
      (1365028:ℝ)*(z-1)^4 +
      (1498770:ℝ)*(z-1)^5 +
      (1638063:ℝ)*(z-1)^6 +
      (12847289:ℝ)*(z-1)^7 +
      (75782508:ℝ)*(z-1)^8 +
      (278187922:ℝ)*(z-1)^9 +
      (744870631:ℝ)*(z-1)^10 +
      (1584854917:ℝ)*(z-1)^11 +
      (2822963465:ℝ)*(z-1)^12 +
      (4372842705:ℝ)*(z-1)^13 +
      (6072513316:ℝ)*(z-1)^14 +
      (7730630936:ℝ)*(z-1)^15 +
      (9123781049:ℝ)*(z-1)^16 +
      (9973625985:ℝ)*(z-1)^17 +
      (10000228002:ℝ)*(z-1)^18 +
      (9076104310:ℝ)*(z-1)^19 +
      (7362585111:ℝ)*(z-1)^20 +
      (5282407007:ℝ)*(z-1)^21 +
      (3323246336:ℝ)*(z-1)^22 +
      (1819349100:ℝ)*(z-1)^23 +
      (860157535:ℝ)*(z-1)^24 +
      (348179179:ℝ)*(z-1)^25 +
      (119394450:ℝ)*(z-1)^26 +
      (34209154:ℝ)*(z-1)^27 +
      (8038887:ℝ)*(z-1)^28 +
      (1509267:ℝ)*(z-1)^29 +
      (217744:ℝ)*(z-1)^30 +
      (22672:ℝ)*(z-1)^31 +
      (1517:ℝ)*(z-1)^32 +
      (49:ℝ)*(z-1)^33 := by positivity
  have he : (1156:ℝ)*z^0+(2023:ℝ)*z^7+(903:ℝ)*z^11+(1156:ℝ)*z^14+(752:ℝ)*z^18+(-204:ℝ)*z^22+(-302:ℝ)*z^25+(187:ℝ)*z^29+(-100:ℝ)*z^32+(49:ℝ)*z^33 =
      (5620:ℝ)*(z-1)^0 +
      (45616:ℝ)*(z-1)^1 +
      (226870:ℝ)*(z-1)^2 +
      (700098:ℝ)*(z-1)^3 +
      (1365028:ℝ)*(z-1)^4 +
      (1498770:ℝ)*(z-1)^5 +
      (1638063:ℝ)*(z-1)^6 +
      (12847289:ℝ)*(z-1)^7 +
      (75782508:ℝ)*(z-1)^8 +
      (278187922:ℝ)*(z-1)^9 +
      (744870631:ℝ)*(z-1)^10 +
      (1584854917:ℝ)*(z-1)^11 +
      (2822963465:ℝ)*(z-1)^12 +
      (4372842705:ℝ)*(z-1)^13 +
      (6072513316:ℝ)*(z-1)^14 +
      (7730630936:ℝ)*(z-1)^15 +
      (9123781049:ℝ)*(z-1)^16 +
      (9973625985:ℝ)*(z-1)^17 +
      (10000228002:ℝ)*(z-1)^18 +
      (9076104310:ℝ)*(z-1)^19 +
      (7362585111:ℝ)*(z-1)^20 +
      (5282407007:ℝ)*(z-1)^21 +
      (3323246336:ℝ)*(z-1)^22 +
      (1819349100:ℝ)*(z-1)^23 +
      (860157535:ℝ)*(z-1)^24 +
      (348179179:ℝ)*(z-1)^25 +
      (119394450:ℝ)*(z-1)^26 +
      (34209154:ℝ)*(z-1)^27 +
      (8038887:ℝ)*(z-1)^28 +
      (1509267:ℝ)*(z-1)^29 +
      (217744:ℝ)*(z-1)^30 +
      (22672:ℝ)*(z-1)^31 +
      (1517:ℝ)*(z-1)^32 +
      (49:ℝ)*(z-1)^33 := by ring
  rw [he]
  exact hp

lemma p_nonneg_small (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hA1 : A ≤ 1) (hBA : B ≤ A) :
    0 ≤ 49*B^3-100*A^3*B-302*A^2*B+187*A*B^2+752*A*B+1156*A^2-204*B^2+903*B+2023*A+1156 := by
  have hAs : A^2 ≤ 1 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hAs (mul_nonneg hA hB)
  have h2 := mul_le_mul_of_nonneg_right hA1 (mul_nonneg hA hB)
  have h3 := mul_le_mul_of_nonneg_right hBA hB
  have h4 := mul_nonneg hA (sq_nonneg B)
  have h5 := pow_nonneg hB 3
  nlinarith only [h1,h2,h3,h4,h5,sq_nonneg A,hB,hA,mul_nonneg hA hB]

lemma p_monotone (A B V : ℝ) (hA : 1 ≤ A) (hVA : A ≤ V)
    (hVs : A^3 ≤ V^2) (hBV : V ≤ B) :
    49*V^3-100*A^3*V-302*A^2*V+187*A*V^2+752*A*V+1156*A^2-204*V^2+903*V+2023*A+1156 ≤
    49*B^3-100*A^3*B-302*A^2*B+187*A*B^2+752*A*B+1156*A^2-204*B^2+903*B+2023*A+1156 := by
  have hV : 0 ≤ V := by linarith
  have hB : 0 ≤ B := by linarith
  have hAV := mul_le_mul_of_nonneg_left hVA (show 0 ≤ A by linarith)
  have hV1 := mul_le_mul_of_nonneg_right hA hV
  have hd : 0 ≤ 147*V^2+(374*A-408)*V-100*A^3-302*A^2+752*A+903 := by
    have hs := sq_nonneg (47*V-204)
    nlinarith only [hVs,hAV,hV1,hA,hs]
  have he : 0 ≤ 49*B+98*V+187*A-204 := by linarith
  have hdiff := mul_nonneg (show 0 ≤ B-V by linarith) he
  have hc : 0 ≤ 49*(B^2+B*V+V^2)+(187*A-204)*(B+V)-100*A^3-302*A^2+752*A+903 := by
    nlinarith only [hd,hdiff]
  have hprod := mul_nonneg (show 0 ≤ B-V by linarith) hc
  nlinarith only [hprod]

lemma exp_p_nonneg (x : ℝ) :
    let A := Real.exp (x*Real.log 2)
    let B := Real.exp (x*Real.log 3)
    0 ≤ 49*B^3-100*A^3*B-302*A^2*B+187*A*B^2+752*A*B+1156*A^2-204*B^2+903*B+2023*A+1156 := by
  dsimp only
  let A := Real.exp (x*Real.log 2)
  let B := Real.exp (x*Real.log 3)
  change 0 ≤ 49*B^3-100*A^3*B-302*A^2*B+187*A*B^2+752*A*B+1156*A^2-204*B^2+903*B+2023*A+1156
  have ha : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hA : 0 ≤ A := Real.exp_nonneg _
  have hB : 0 ≤ B := Real.exp_nonneg _
  by_cases hx : x ≤ 0
  · apply p_nonneg_small A B hA hB
    · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx ha)
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (Real.log_le_log (by norm_num) (by norm_num : (2:ℝ)≤3)) hx
  · have hx : 0 ≤ x := by linarith
    let z := Real.exp (x*Real.log 2/7)
    have hz : 1 ≤ z := Real.one_le_exp_iff.mpr (by positivity)
    have hAz : A = z^7 := by
      dsimp only [A,z]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hl : 11*Real.log 2 ≤ 7*Real.log 3 := by
      have h := Real.log_le_log (by norm_num : 0<(2:ℝ)^11)
        (by norm_num : (2:ℝ)^11≤3^7)
      simpa [Real.log_pow] using h
    have hBz : z^11 ≤ B := by
      dsimp only [B,z]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hl hx
      nlinarith only [h]
    have hmono := p_monotone (z^7) B (z^11) (one_le_pow₀ hz)
      (pow_le_pow_right₀ hz (by norm_num : 7≤11))
      (by simpa only [← pow_mul] using (pow_le_pow_right₀ hz (by norm_num : 21≤22))) hBz
    rw [hAz]
    have hp := polynomial_nonneg z hz
    nlinarith only [hmono,hp]

lemma numerator_nonneg (a b A B : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hba : 17*b ≤ 27*a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : 0 ≤ 49*B^3-100*A^3*B-302*A^2*B+187*A*B^2+752*A*B+1156*A^2-204*B^2+903*B+2023*A+1156) :
    0 ≤ A^2*((2*a+a*A+(2*a-b)*B)^2-(1+A+B)*(4*a^2+a^2*A+(2*a-b)^2*B))+
      (1+A+B)*(2*(2*a+a*A+(2*a-b)*B)^2-
        (1+A+B)*(4*a^2+a^2*A+(2*a-b)^2*B)) := by
  have hb : 0 ≤ b := by linarith
  have hbb : 289*b^2 ≤ 729*a^2 := by
    have h := mul_nonneg (show 0 ≤ 27*a-17*b by linarith)
      (show 0 ≤ 27*a+17*b by positivity)
    nlinarith only [h]
  have habb : 17*a*b ≤ 27*a^2 := by
    have h := mul_le_mul_of_nonneg_left hba ha
    nlinarith only [h]
  have hc : 289*(b-a)^2 ≤ 100*a^2 := by
    have h := mul_nonneg (show 0 ≤ 10*a-17*(b-a) by linarith)
      (show 0 ≤ 10*a+17*(b-a) by linarith)
    nlinarith only [h]
  have hd : 49*a^2 ≤ 289*(2*a-b)^2 := by
    have h := mul_nonneg (show 0 ≤ 17*(2*a-b)-7*a by linarith)
      (show 0 ≤ 17*(2*a-b)+7*a by linarith)
    nlinarith only [h]
  have h1 := mul_le_mul_of_nonneg_right hc (show 0 ≤ A^3*B by positivity)
  have h2 := mul_le_mul_of_nonneg_right hbb (show 0 ≤ A^2*B by positivity)
  have h3 := mul_le_mul_of_nonneg_right habb (show 0 ≤ A*B^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_right habb (show 0 ≤ A*B by positivity)
  have h5 := mul_le_mul_of_nonneg_right hbb (show 0 ≤ A*B by positivity)
  have h6 := mul_le_mul_of_nonneg_right hd (show 0 ≤ B^3 by positivity)
  have h7 := mul_le_mul_of_nonneg_right habb (sq_nonneg B)
  have h8 := mul_le_mul_of_nonneg_right habb hB
  have h9 := mul_le_mul_of_nonneg_right hbb hB
  have hp' := mul_nonneg (sq_nonneg a) hp
  nlinarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,hp']

lemma exp_numerator_nonneg (x : ℝ) :
    let a := Real.log 2
    let b := Real.log 3
    let A := Real.exp (x*a)
    let B := Real.exp (x*b)
    0 ≤ A^2*((2*a+a*A+(2*a-b)*B)^2-(1+A+B)*(4*a^2+a^2*A+(2*a-b)^2*B))+
      (1+A+B)*(2*(2*a+a*A+(2*a-b)*B)^2-
        (1+A+B)*(4*a^2+a^2*A+(2*a-b)^2*B)) := by
  dsimp only
  apply numerator_nonneg _ _ _ _ (Real.log_nonneg (by norm_num))
    (Real.log_le_log (by norm_num) (by norm_num : (2:ℝ)≤3))
    ?_ (Real.exp_nonneg _) (Real.exp_nonneg _) (exp_p_nonneg x)
  have h := Real.log_le_log (by norm_num : 0<(3:ℝ)^17)
    (by norm_num : (3:ℝ)^17≤2^27)
  simpa [Real.log_pow] using h

theorem exp_gap_moment_three (x : ℝ) :
    let w := fun k : ℕ => Real.exp (x*(Real.log k-Real.log (4:ℝ)))
    let g := fun k : ℕ => Real.log 4-Real.log k
    let S := ∑ k ∈ Finset.Icc 1 3, w k
    0 ≤ (1+2*S)*(∑ k ∈ Finset.Icc 1 3, w k*g k)^2-
      S*(1+S)*(∑ k ∈ Finset.Icc 1 3, w k*(g k)^2) := by
  dsimp only
  have hI : Finset.Icc 1 3 = ({1,2,3} : Finset ℕ) := by decide
  rw [hI]
  norm_num only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    Nat.cast_one, Nat.cast_ofNat, Real.log_one, zero_sub, mul_neg, sub_zero]
  have hlog4 : Real.log 4 = 2*Real.log 2 := by
    have h := Real.log_pow (2:ℝ) 2
    norm_num at h
    exact h
  have hC : Real.exp (x*Real.log 4) = (Real.exp (x*Real.log 2))^2 := by
    rw [hlog4, ← Real.exp_nat_mul]
    congr 1
    ring
  have h1 : Real.exp (-(x*Real.log 4)) = 1/(Real.exp (x*Real.log 2))^2 := by
    rw [Real.exp_neg,hC,one_div]
  have h2 : Real.exp (x*(Real.log 2-Real.log 4)) =
      Real.exp (x*Real.log 2)/(Real.exp (x*Real.log 2))^2 := by
    rw [mul_sub,Real.exp_sub,hC]
  have h3 : Real.exp (x*(Real.log 3-Real.log 4)) =
      Real.exp (x*Real.log 3)/(Real.exp (x*Real.log 2))^2 := by
    rw [mul_sub,Real.exp_sub,hC]
  rw [h1,h2,h3,hlog4]
  have hA : Real.exp (x*Real.log 2) ≠ 0 := (Real.exp_pos _).ne'
  convert (div_nonneg (exp_numerator_nonneg x)
    (pow_nonneg (Real.exp_nonneg (x*Real.log 2)) 6)) using 1
  congr 1
  field_simp [hA]
  ring

end PowerSumThreeSmall

namespace PowerSumRiemann
open Finset

lemma hasDerivAt_exp_log (p t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => Real.exp (p*Real.log t))
      (p*Real.exp ((p-1)*Real.log t)) t := by
  have h := (Real.hasDerivAt_exp (p*Real.log t)).comp t
    ((Real.hasDerivAt_log ht.ne').const_mul p)
  have he : Real.exp ((p-1)*Real.log t) = Real.exp (p*Real.log t)/t := by
    rw [sub_mul,one_mul,Real.exp_sub,Real.exp_log ht]
  convert h using 1 <;> try rfl
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,pow_one,Nat.cast_ofNat]
  rw [he]
  ring

lemma weighted_sum (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Icc 1 n, (((n:ℝ)+1-k)*f k+k*f (k+1)) =
      n*∑ k ∈ Icc 1 (n+1), f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    push_cast
    have hs : ∑ k ∈ Icc 1 n, (((n:ℝ)+1+1-k)*f k+k*f (k+1)) =
        (∑ k ∈ Icc 1 n, (((n:ℝ)+1-k)*f k+k*f (k+1)))+
          ∑ k ∈ Icc 1 n, f k := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      ring
    rw [hs,ih]
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1+1)]
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    ring


lemma convex_sum_step (n : ℕ) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioc 0 1) f) :
    ((n:ℝ)+1)*(∑ k ∈ Icc 1 n, f ((k:ℝ)/(n+1))) ≤
      n*(∑ k ∈ Icc 1 (n+1), f ((k:ℝ)/(n+2))) := by
  have hn0 : 0 < (n:ℝ)+1 := by positivity
  have hn2 : 0 < (n:ℝ)+2 := by positivity
  have hs : (∑ k ∈ Icc 1 n, f ((k:ℝ)/(n+1))) ≤
      ∑ k ∈ Icc 1 n,
        ((((n:ℝ)+1-k)/(n+1))*f ((k:ℝ)/(n+2))+
        ((k:ℝ)/(n+1))*f (((k:ℝ)+1)/(n+2))) := by
    apply sum_le_sum
    intro k hk
    have hk0 : 0 < (k:ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hk).2
    have hleft : (k:ℝ)/(n+2) ∈ Set.Ioc (0:ℝ) 1 := by
      constructor
      · positivity
      · exact (div_le_one hn2).mpr (by linarith)
    have hright : ((k:ℝ)+1)/(n+2) ∈ Set.Ioc (0:ℝ) 1 := by
      constructor
      · positivity
      · exact (div_le_one hn2).mpr (by linarith)
    have ha : 0 ≤ ((n:ℝ)+1-k)/(n+1) := div_nonneg (by linarith) hn0.le
    have hb : 0 ≤ (k:ℝ)/(n+1) := by positivity
    have hab : ((n:ℝ)+1-k)/(n+1)+(k:ℝ)/(n+1)=1 := by field_simp;ring
    have h := hf.2 hleft hright ha hb hab
    have he : (((n:ℝ)+1-k)/(n+1))*((k:ℝ)/(n+2))+
        ((k:ℝ)/(n+1))*(((k:ℝ)+1)/(n+2))=(k:ℝ)/(n+1) := by
      field_simp
      ring
    simpa only [smul_eq_mul,he] using h
  have he : (∑ k ∈ Icc 1 n,
        ((((n:ℝ)+1-k)/(n+1))*f ((k:ℝ)/(n+2))+
        ((k:ℝ)/(n+1))*f (((k:ℝ)+1)/(n+2)))) =
      (n*(∑ k ∈ Icc 1 (n+1), f ((k:ℝ)/(n+2))))/(n+1) := by
    calc
      _ = (1/((n:ℝ)+1)) * (∑ k ∈ Icc 1 n,
          (((n:ℝ)+1-k)*f ((k:ℝ)/(n+2))+(k:ℝ)*f (((k:ℝ)+1)/(n+2)))) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        ring
      _ = _ := by
        have hw := weighted_sum n (fun k => f ((k:ℝ)/(n+2)))
        push_cast at hw
        rw [hw]
        ring
  rw [he] at hs
  have h := (le_div_iff₀ hn0).mp hs
  simpa only [mul_comm] using h

lemma convex_exp_log (x : ℝ) (hx : x ≤ 0) :
    ConvexOn ℝ (Set.Ioc 0 1) (fun t : ℝ => Real.exp (x*Real.log t)) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc 0 1)
    (f' := fun t : ℝ => x*Real.exp ((x-1)*Real.log t))
    (f'' := fun t : ℝ => x*(x-1)*Real.exp ((x-2)*Real.log t))
  · intro t ht
    exact (hasDerivAt_exp_log x t ht.1).continuousAt.continuousWithinAt
  · intro t ht
    exact (hasDerivAt_exp_log x t (interior_subset ht).1).hasDerivWithinAt
  · intro t ht
    have h := (hasDerivAt_exp_log (x-1) t (interior_subset ht).1).const_mul x
    convert h.hasDerivWithinAt using 1 <;> try rfl
    have he : x-1-1=x-2 := by ring
    rw [he]
    ring
  · intro t ht
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hx (by linarith)) (Real.exp_nonneg _)

lemma right_sum_step (m : ℕ) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioc 0 1) f)
    (hf1 : f 1=1) (hfge : ∀ t ∈ Set.Ioc (0:ℝ) 1, 1≤f t) :
    (∑ k ∈ Icc 1 (m+1), f ((k:ℝ)/(m+1)))/(m+1) ≤
      (∑ k ∈ Icc 1 (m+2), f ((k:ℝ)/(m+2)))/(m+2) := by
  have hm1 : 0 < (m:ℝ)+1 := by positivity
  have hm2 : 0 < (m:ℝ)+2 := by positivity
  have ht := convex_sum_step m f hf
  have hB : (m:ℝ)+1 ≤ ∑ k ∈ Icc 1 (m+1), f ((k:ℝ)/(m+2)) := by
    calc
      (m:ℝ)+1 = ∑ k ∈ Icc 1 (m+1), (1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro k hk
        apply hfge
        constructor
        · apply div_pos
          · exact_mod_cast (mem_Icc.mp hk).1
          · exact hm2
        · apply (div_le_one hm2).mpr
          have hk1 : (k:ℝ) ≤ m+1 := by exact_mod_cast (mem_Icc.mp hk).2
          linarith
  rw [sum_Icc_succ_top (by omega : 1 ≤ m+1)]
  rw [sum_Icc_succ_top (by omega : 1 ≤ m+2)]
  norm_num only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_assoc,one_add_one_eq_two] at *
  rw [div_self hm1.ne',hf1,div_self hm2.ne',hf1]
  apply (div_le_div_iff₀ hm1 hm2).mpr
  have hp := mul_le_mul_of_nonneg_right ht hm2.le
  have hd : 0 ≤ ((m:ℝ)+1)*
      (((m:ℝ)+1)*((∑ k ∈ Icc 1 (m+1), f ((k:ℝ)/(m+2)))+1)-
        ((m:ℝ)+2)*((∑ k ∈ Icc 1 m, f ((k:ℝ)/(m+1)))+1)) := by
    nlinarith only [hp,hB]
  have hh := nonneg_of_mul_nonneg_right hd hm1
  nlinarith only [hh]

lemma normalized_right_sum_step (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : x ≤ 0) :
    (∑ k ∈ Icc 1 n, Real.exp (x*(Real.log k-Real.log (n:ℝ))))/n ≤
      (∑ k ∈ Icc 1 (n+1), Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))))/(n+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have ht := right_sum_step m (fun t : ℝ => Real.exp (x*Real.log t)) (convex_exp_log x hx)
    (by simp) (by
      intro t ht
      apply Real.one_le_exp_iff.mpr
      exact mul_nonneg_of_nonpos_of_nonpos hx (Real.log_nonpos ht.1.le ht.2))
  have hconv : ∀ j : ℕ, 1 ≤ j → (∑ k ∈ Icc 1 j, Real.exp (x*Real.log ((k:ℝ)/j))) =
      ∑ k ∈ Icc 1 j, Real.exp (x*(Real.log k-Real.log j)) := by
    intro j hj
    apply sum_congr rfl
    intro k hk
    rw [Real.log_div]
    · exact_mod_cast (show k≠0 by have h := (mem_Icc.mp hk).1; omega)
    · exact_mod_cast (show j≠0 by omega)
  have hconv1 := hconv (m+1) (by omega)
  have hconv2 := hconv (m+2) (by omega)
  norm_num only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hconv1 hconv2
  rw [hconv1,hconv2] at ht
  simpa only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using ht


lemma power_sum_ratio_antitone (x : ℝ) (hx : x ≤ 0) :
    AntitoneOn (fun n : ℕ => Real.exp ((x+1)*Real.log n)/
      (∑ k ∈ Icc 1 n, Real.exp (x*Real.log k))) (Set.Ici 1) := by
  apply antitoneOn_nat_Ici_of_succ_le
  intro n hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : 0 < (n:ℝ)+1 := by positivity
  have hspos : ∀ m : ℕ, 1 ≤ m → 0 < ∑ k ∈ Icc 1 m, Real.exp (x*Real.log k) := by
    intro m hm
    apply sum_pos
    · intro k hk
      exact Real.exp_pos _
    · exact ⟨1,mem_Icc.mpr ⟨le_rfl,hm⟩⟩
  have hS0 := hspos n hn
  have hS1 := hspos (n+1) (by omega)
  have hd0 : 0 < (n:ℝ)*Real.exp (x*Real.log n) := mul_pos hn0 (Real.exp_pos _)
  have hd1 : 0 < ((n:ℝ)+1)*Real.exp (x*Real.log ((n:ℝ)+1)) := mul_pos hn1 (Real.exp_pos _)
  have he : ∀ m : ℕ, (∑ k ∈ Icc 1 m, Real.exp (x*(Real.log k-Real.log m))) =
      (∑ k ∈ Icc 1 m, Real.exp (x*Real.log k))/Real.exp (x*Real.log m) := by
    intro m
    simp_rw [mul_sub,Real.exp_sub]
    rw [sum_div]
  have ht := normalized_right_sum_step n hn x hx
  have he1 := he (n+1)
  norm_num only [Nat.cast_add,Nat.cast_one] at he1
  rw [he n,he1,div_div,div_div] at ht
  have ht' := (div_le_div_iff₀
    (show 0 < Real.exp (x*Real.log n)*(n:ℝ) by positivity)
    (show 0 < Real.exp (x*Real.log ((n:ℝ)+1))*((n:ℝ)+1) by positivity)).mp ht
  have hp0 : Real.exp ((x+1)*Real.log n) = (n:ℝ)*Real.exp (x*Real.log n) := by
    rw [add_mul,one_mul,Real.exp_add,Real.exp_log hn0]
    ring
  have hp1 : Real.exp ((x+1)*Real.log ((n:ℝ)+1)) =
      ((n:ℝ)+1)*Real.exp (x*Real.log ((n:ℝ)+1)) := by
    rw [add_mul,one_mul,Real.exp_add,Real.exp_log hn1]
    ring
  norm_num only [Nat.cast_add,Nat.cast_one] at hS1 ⊢
  apply (div_le_div_iff₀ hS1 hS0).mpr
  rw [hp0,hp1]
  nlinarith only [ht']

end PowerSumRiemann

namespace PowerSumMonotone


lemma sum_Icc_succ (f : ℕ→ℝ) (n : ℕ) :
    (∑ k ∈ Icc 1 (n+1),f k)=(∑ k ∈ Icc 1 n,f k)+f (n+1) := by
  rw [Finset.sum_Icc_succ_top (by omega : 1≤n+1)]

lemma mass_nonneg (w : ℕ→ℝ) (hw : ∀ k,1≤k→0≤w k) (n : ℕ) : 0 ≤ (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n := by
  exact sum_nonneg (fun k hk => hw k (mem_Icc.mp hk).1)

lemma gapSecond_eq (w t : ℕ→ℝ) (n : ℕ) :
    (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n=(fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n*(t (n+1))^2-2*t (n+1)*(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * t k) w t n+(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t k)^2) w t n := by
  simp only [mul_sum,sum_mul,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  ring

lemma variance_bound_of_monotone_ratio (w t : ℕ→ℝ)
    (hw : ∀ k,1≤k→0<w k) (hm : Monotone ((fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) w t)) (n : ℕ) :
    (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n*(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t k)^2) w t n-((fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * t k) w t n)^2 ≤ ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n)^2*(fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) w t n/2 := by
  have hmass (m : ℕ) := mass_nonneg w (fun k hk => (hw k hk).le) m
  have hden (m : ℕ) : 0 < (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w m+w (m+1)/2 := by
    have := hw (m+1) (by omega)
    linarith [hmass m]
  have hrat (m : ℕ) : (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t m=((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w m+w (m+1)/2)*(fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) w t m := by
    dsimp []
    simpa only [mul_comm] using (div_mul_cancel₀ ((fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t m) (hden m).ne').symm
  induction n with
  | zero => simp []
  | succ n ih =>
    have hs : (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w (n+1)=(fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n+w (n+1) := sum_Icc_succ w n
    have ht : (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * t k) w t (n+1)=(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * t k) w t n+w (n+1)*t (n+1) := sum_Icc_succ _ n
    have hu : (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t k)^2) w t (n+1)=(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t k)^2) w t n+w (n+1)*(t (n+1))^2 := sum_Icc_succ _ n
    have hg := gapSecond_eq w t n
    have hr := hrat n
    have hmono := hm (show n≤n+1 by omega)
    have hstep : (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w (n+1)*(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t k)^2) w t (n+1)-((fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * t k) w t (n+1))^2 =
        (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n*(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t k)^2) w t n-((fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * t k) w t n)^2+w (n+1)*(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n := by
      rw [hs,ht,hu,hg]
      ring
    have hb : (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w (n+1)*(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t k)^2) w t (n+1)-((fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * t k) w t (n+1))^2 ≤
        ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w (n+1))^2*(fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) w t n/2 := by
      rw [hstep,hr,hs]
      nlinarith only [ih]
    exact hb.trans (by nlinarith only [mul_le_mul_of_nonneg_left hmono (sq_nonneg ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w (n+1)))])

lemma ratio_mul (w t : ℕ→ℝ) (m : ℕ) (c : ℝ) (hc : c≠0) :
    (fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) (fun k => c*w k) t m=(fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) w t m := by
  dsimp []
  simp only [mul_assoc,←mul_sum]
  rw [show c*(∑ k ∈ Icc 1 m,w k)+c*w (m+1)/2 =
    c*((∑ k ∈ Icc 1 m,w k)+w (m+1)/2) by ring]
  exact mul_div_mul_left _ _ hc

lemma ratio_exp_normalize (x L : ℝ) (m : ℕ) :
    (fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) (fun k => Real.exp (x*(Real.log k-L))) (fun k => Real.log k) m =
      (∑ k ∈ Icc 1 m,Real.exp (x*(Real.log k-Real.log (m+1:ℕ)))*
        (Real.log (m+1:ℕ)-Real.log k)^2)/
      ((∑ k ∈ Icc 1 m,Real.exp (x*(Real.log k-Real.log (m+1:ℕ))))+1/2) := by
  let c := Real.exp (x*(Real.log (m+1:ℕ)-L))
  have hc : c≠0 := (Real.exp_pos _).ne'
  have hw : (fun k : ℕ => Real.exp (x*(Real.log k-L))) =
      (fun k : ℕ => c*Real.exp (x*(Real.log k-Real.log (m+1:ℕ)))) := by
    funext k
    dsimp [c]
    rw [←Real.exp_add]
    congr 1
    ring
  rw [hw,ratio_mul (fun k : ℕ => Real.exp (x*(Real.log k-Real.log (m+1:ℕ)))) (fun k => Real.log k) m c hc]
  simp []

lemma moment_bound_of_monotone_ratio (w t : ℕ→ℝ)
    (hw : ∀ k,1≤k→0<w k) (hm : Monotone ((fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) w t)) (n : ℕ) :
    0≤(w (n+1)+2*(fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n)*(∑ k ∈ Icc 1 n,w k*(t (n+1)-t k))^2-
      (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n*(w (n+1)+(fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n)*(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n := by
  have hvar := variance_bound_of_monotone_ratio w t hw hm n
  have hS := mass_nonneg w (fun k hk => (hw k hk).le) n
  have hwN := hw (n+1) (by omega)
  have hden : 0 < (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n+w (n+1)/2 := by linarith
  have hrat : (fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) w t n=(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n/((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n+w (n+1)/2) := rfl
  rw [hrat] at hvar
  have hmul := mul_le_mul_of_nonneg_right hvar (le_of_lt hden)
  have hid : (((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n)^2*((fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n/((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n+w (n+1)/2))/2)*
      ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n+w (n+1)/2)=((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n)^2*(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n/2 := by
    field_simp [hden.ne']
  rw [hid] at hmul
  have hfirst : (∑ k ∈ Icc 1 n,w k*(t (n+1)-t k))=
      (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n*t (n+1)-(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * t k) w t n := by
    simp [mul_sub,sum_sub_distrib,sum_mul]
  rw [hfirst]
  rw [gapSecond_eq] at hmul ⊢
  nlinarith only [hmul]

lemma exp_gap_moment_of_monotone_ratio (x : ℝ)
    (hm : Monotone (fun m : ℕ =>
      (∑ k ∈ Icc 1 m,Real.exp (x*(Real.log k-Real.log (m+1:ℕ)))*
        (Real.log (m+1:ℕ)-Real.log k)^2)/
      ((∑ k ∈ Icc 1 m,Real.exp (x*(Real.log k-Real.log (m+1:ℕ))))+1/2)))
    (n : ℕ) (_hn : 1≤n) :
    let w := fun k : ℕ => Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))
    let g := fun k : ℕ => Real.log ((n:ℝ)+1)-Real.log k
    let S := ∑ k ∈ Icc 1 n,w k
    0≤(1+2*S)*(∑ k ∈ Icc 1 n,w k*g k)^2-
      S*(1+S)*(∑ k ∈ Icc 1 n,w k*g k^2) := by
  let w := fun k : ℕ => Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))
  have hmono : Monotone ((fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) w (fun k => Real.log k)) := by
    intro a b hab
    dsimp only [w]
    have hNormA := ratio_exp_normalize x (Real.log ((n:ℝ)+1)) a
    have hNormB := ratio_exp_normalize x (Real.log ((n:ℝ)+1)) b
    dsimp only at hNormA hNormB
    rw [hNormA,hNormB]
    exact hm hab
  have h := moment_bound_of_monotone_ratio w (fun k => Real.log k)
    (fun _ _ => Real.exp_pos _) hmono n
  simpa [w] using h

lemma variance_bound_of_bounded_ratio (w t : ℕ→ℝ)
    (hw : ∀ k,1≤k→0<w k) (n : ℕ) (hm : MonotoneOn ((fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) w t) (Set.Iic n)) :
    (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n*(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t k)^2) w t n-((fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * t k) w t n)^2 ≤ ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n)^2*(fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) w t n/2 := by
  have hmass (m : ℕ) := mass_nonneg w (fun k hk => (hw k hk).le) m
  have hden (m : ℕ) : 0 < (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w m+w (m+1)/2 := by
    have := hw (m+1) (by omega)
    linarith [hmass m]
  have hrat (m : ℕ) : (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t m=((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w m+w (m+1)/2)*(fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) w t m := by
    dsimp []
    simpa only [mul_comm] using (div_mul_cancel₀ ((fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t m) (hden m).ne').symm
  revert hm
  induction n with
  | zero => intro hm; simp []
  | succ n ih =>
    intro hm
    have hmold : MonotoneOn ((fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) w t) (Set.Iic n) := by
      intro a ha b hb hab
      exact hm (show a≤n+1 by exact ha.trans (Nat.le_succ n))
        (show b≤n+1 by exact hb.trans (Nat.le_succ n)) hab
    have ih := ih hmold
    have hs : (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w (n+1)=(fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n+w (n+1) := sum_Icc_succ w n
    have ht : (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * t k) w t (n+1)=(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * t k) w t n+w (n+1)*t (n+1) := sum_Icc_succ _ n
    have hu : (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t k)^2) w t (n+1)=(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t k)^2) w t n+w (n+1)*(t (n+1))^2 := sum_Icc_succ _ n
    have hg := gapSecond_eq w t n
    have hr := hrat n
    have hmono := hm (show n≤n+1 by omega) (show n+1≤n+1 by omega) (show n≤n+1 by omega)
    have hstep : (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w (n+1)*(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t k)^2) w t (n+1)-((fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * t k) w t (n+1))^2 =
        (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n*(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t k)^2) w t n-((fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * t k) w t n)^2+w (n+1)*(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n := by
      rw [hs,ht,hu,hg]
      ring
    have hb : (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w (n+1)*(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t k)^2) w t (n+1)-((fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * t k) w t (n+1))^2 ≤
        ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w (n+1))^2*(fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) w t n/2 := by
      rw [hstep,hr,hs]
      nlinarith only [ih]
    exact hb.trans (by nlinarith only [mul_le_mul_of_nonneg_left hmono (sq_nonneg ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w (n+1)))])

lemma moment_bound_of_bounded_ratio (w t : ℕ→ℝ)
    (hw : ∀ k,1≤k→0<w k) (n : ℕ) (hm : MonotoneOn ((fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) w t) (Set.Iic n)) :
    0≤(w (n+1)+2*(fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n)*(∑ k ∈ Icc 1 n,w k*(t (n+1)-t k))^2-
      (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n*(w (n+1)+(fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n)*(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n := by
  have hvar := variance_bound_of_bounded_ratio w t hw n hm
  have hS := mass_nonneg w (fun k hk => (hw k hk).le) n
  have hwN := hw (n+1) (by omega)
  have hden : 0 < (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n+w (n+1)/2 := by linarith
  have hrat : (fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) w t n=(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n/((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n+w (n+1)/2) := rfl
  rw [hrat] at hvar
  have hmul := mul_le_mul_of_nonneg_right hvar (le_of_lt hden)
  have hid : (((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n)^2*((fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n/((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n+w (n+1)/2))/2)*
      ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n+w (n+1)/2)=((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n)^2*(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n/2 := by
    field_simp [hden.ne']
  rw [hid] at hmul
  have hfirst : (∑ k ∈ Icc 1 n,w k*(t (n+1)-t k))=
      (fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n*t (n+1)-(fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * t k) w t n := by
    simp [mul_sub,sum_sub_distrib,sum_mul]
  rw [hfirst]
  rw [gapSecond_eq] at hmul ⊢
  nlinarith only [hmul]

lemma exp_gap_moment_of_bounded_ratio (x : ℝ) (n : ℕ)
    (hm : MonotoneOn (fun m : ℕ =>
      (∑ k ∈ Icc 1 m,Real.exp (x*(Real.log k-Real.log (m+1:ℕ)))*
        (Real.log (m+1:ℕ)-Real.log k)^2)/
      ((∑ k ∈ Icc 1 m,Real.exp (x*(Real.log k-Real.log (m+1:ℕ))))+1/2)) (Set.Iic n))
    (_hn : 1≤n) :
    let w := fun k : ℕ => Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))
    let g := fun k : ℕ => Real.log ((n:ℝ)+1)-Real.log k
    let S := ∑ k ∈ Icc 1 n,w k
    0≤(1+2*S)*(∑ k ∈ Icc 1 n,w k*g k)^2-
      S*(1+S)*(∑ k ∈ Icc 1 n,w k*g k^2) := by
  let w := fun k : ℕ => Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))
  have hmono : MonotoneOn ((fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) w (fun k => Real.log k)) (Set.Iic n) := by
    intro a ha b hb hab
    dsimp only [w]
    have hNormA := ratio_exp_normalize x (Real.log ((n:ℝ)+1)) a
    have hNormB := ratio_exp_normalize x (Real.log ((n:ℝ)+1)) b
    dsimp only at hNormA hNormB
    rw [hNormA,hNormB]
    exact hm ha hb hab
  have h := moment_bound_of_bounded_ratio w (fun k => Real.log k)
    (fun _ _ => Real.exp_pos _) n hmono
  simpa [w] using h

end PowerSumMonotone
namespace PowerSumOrder

lemma abel_Icc (c f : ℕ    →    ℝ) (n : ℕ) :
    (∑ i ∈ Icc 1 n,c i*f i)=(∑ i ∈ Icc 1 n,c i)*f (n+1)+
      ∑ i ∈ Icc 1 n,(∑ j ∈ Icc 1 i,c j)*(f i-f (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1    ≤    n+1),sum_Icc_succ_top (by omega : 1    ≤    n+1),
      sum_Icc_succ_top (by omega : 1    ≤    n+1),sum_Icc_succ_top (by omega : 1    ≤    n+1),ih]
    ring

lemma sum_nonneg_of_cumulative (c f : ℕ    →    ℝ) (n : ℕ)
    (hc : ∀ i,1    ≤    i    →    i    ≤    n    →    0    ≤    ∑ j ∈ Icc 1 i,c j)
    (hf : ∀ i,1    ≤    i    →    i    ≤    n    →    f (i+1)    ≤    f i) (hzero : f (n+1)=0) :
    0    ≤    ∑ i ∈ Icc 1 n,c i*f i := by
  rw [abel_Icc,hzero,mul_zero,zero_add]
  exact sum_nonneg (fun i hi => mul_nonneg (hc i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
    (sub_nonneg.mpr (hf i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)))

lemma cumulative_interpolated (w : ℕ    →    ℝ) (N i : ℕ) (hN : 1     ≤     N) :
    (∑ j ∈ Icc 1 i,(fun (w : ℕ → ℝ) (N i : ℕ) => ((N:ℝ)-i)/N*w i + ((i:ℝ)-1)/N*w (i-1)) w N j)=
      (∑ j ∈ Icc 1 i,w j)-(i:ℝ)/N*w i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_Icc_succ_top (by omega : 1    ≤    i+1),sum_Icc_succ_top (by omega : 1    ≤    i+1),ih]
    dsimp []
    simp only [Nat.cast_add,Nat.cast_one]
    have hN0 : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
    ring

lemma cumulative_order_of_ratio (w : ℕ    →    ℝ) (N : ℕ) (hN : 1    ≤    N)
    (hw : ∀ k,1    ≤    k    →    0 < w k)
    (hdec : w (N+1)    ≤    w N)
    (hratio : ∀ i,1    ≤    i    →    i    ≤    N    →
      (N:ℝ)*w N/(∑ k ∈ Icc 1 N,w k)     ≤     (i:ℝ)*w i/(∑ k ∈ Icc 1 i,w k))
    (i : ℕ) (hi : 1    ≤    i) (hiN : i    ≤    N) :
    0    ≤    ∑ j ∈ Icc 1 i, (((∑ k ∈ Icc 1 (N-1),w k)+w N/2)*w j-
      ((∑ k ∈ Icc 1 N,w k)+w (N+1)/2)*(fun (w : ℕ → ℝ) (N i : ℕ) => ((N:ℝ)-i)/N*w i + ((i:ℝ)-1)/N*w (i-1)) w N j) := by
  let A := fun m : ℕ => ∑ k ∈ Icc 1 m,w k
  have hA (m : ℕ) (hm : 1    ≤    m) : 0 < A m := by
    exact sum_pos (fun k hk => hw k (mem_Icc.mp hk).1) ⟨1,mem_Icc.mpr ⟨le_rfl,hm⟩⟩
  have hN0 : (0:ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hAi := hA i hi
  have hAN := hA N hN
  have hwN := hw N hN
  have hwN1 := hw (N+1) (by omega)
  have hANeq : A N=A (N-1)+w N := by
    have he : N-1+1=N := by omega
    dsimp [A]
    rw [←he,sum_Icc_succ_top (by omega : 1    ≤    N-1+1)]
    simp only [he]
  have hratio' := (div_le_div_iff₀ hAN hAi).mp (hratio i hi hiN)
  have hcoeff : (N:ℝ)*(w N+w (N+1))/(2*(A N+w (N+1)/2))     ≤
      (N:ℝ)*w N/A N := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2*(A N+w (N+1)/2)) hAN).mpr
    nlinarith [mul_nonneg hN0.le (mul_nonneg hAN.le (sub_nonneg.mpr hdec)),
      mul_nonneg hN0.le (mul_nonneg hwN.le hwN1.le)]
  have hc := hcoeff.trans (hratio i hi hiN)
  have hcross := (div_le_div_iff₀ (by positivity : 0 < 2*(A N+w (N+1)/2)) hAi).mp hc
  rw [sum_sub_distrib,←mul_sum,←mul_sum,cumulative_interpolated w N i hN]
  change 0    ≤    (A (N-1)+w N/2)*A i-(A N+w (N+1)/2)*(A i-(i:ℝ)/N*w i)
  have hid : (A (N-1)+w N/2)*A i-(A N+w (N+1)/2)*(A i-(i:ℝ)/N*w i) =
      ((A N+w (N+1)/2)*(i:ℝ)*w i-(N:ℝ)*A i*(w N+w (N+1))/2)/N := by
    rw [hANeq]
    field_simp
    ring
  rw [hid]
  apply div_nonneg _ hN0.le
  nlinarith only [hcross]

lemma weighted_interpolation_sum (w f : ℕ   →   ℝ) (N n : ℕ) :
    (∑ j ∈ Icc 1 (n+1),(fun (w : ℕ → ℝ) (N i : ℕ) => ((N:ℝ)-i)/N*w i + ((i:ℝ)-1)/N*w (i-1)) w N j*f j)=
      (∑ j ∈ Icc 1 n,w j*(((N:ℝ)-j)/N*f j+(j:ℝ)/N*f (j+1)))+
      ((N:ℝ)-(n+1))/N*w (n+1)*f (n+1) := by
  induction n with
  | zero => simp []
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1   ≤   n+1+1),ih,
      sum_Icc_succ_top (by omega : 1   ≤   n+1)]
    dsimp []
    push_cast
    ring

lemma weighted_convex_interpolation (w : ℕ   →   ℝ) (n : ℕ)
    (hw : ∀ k,1   ≤   k   →   0   ≤   w k) (f : ℝ   →   ℝ)
    (hf : ConvexOn ℝ (Set.Ioc 0 1) f) :
    (∑ k ∈ Icc 1 n,w k*f ((k:ℝ)/(n+1)))    ≤
      ∑ j ∈ Icc 1 (n+1),(fun (w : ℕ → ℝ) (N i : ℕ) => ((N:ℝ)-i)/N*w i + ((i:ℝ)-1)/N*w (i-1)) w (n+1) j*f ((j:ℝ)/(n+2)) := by
  have hn0 : 0 < (n:ℝ)+1 := by positivity
  have hn2 : 0 < (n:ℝ)+2 := by positivity
  have hs : (∑ k ∈ Icc 1 n,w k*f ((k:ℝ)/(n+1)))    ≤
      ∑ k ∈ Icc 1 n,w k*((((n:ℝ)+1-k)/(n+1))*f ((k:ℝ)/(n+2))+
        ((k:ℝ)/(n+1))*f (((k:ℝ)+1)/(n+2))) := by
    apply sum_le_sum
    intro k hk
    have hk0 : 0 < (k:ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
    have hkn : (k:ℝ)   ≤   n := by exact_mod_cast (mem_Icc.mp hk).2
    have hl : (k:ℝ)/(n+2) ∈ Set.Ioc (0:ℝ) 1 := by
      constructor
      · positivity
      · exact (div_le_one hn2).mpr (by linarith)
    have hr : ((k:ℝ)+1)/(n+2) ∈ Set.Ioc (0:ℝ) 1 := by
      constructor
      · positivity
      · exact (div_le_one hn2).mpr (by linarith)
    have ha : 0   ≤   ((n:ℝ)+1-k)/(n+1) := div_nonneg (by linarith) hn0.le
    have hb : 0   ≤   (k:ℝ)/(n+1) := by positivity
    have hab : ((n:ℝ)+1-k)/(n+1)+(k:ℝ)/(n+1)=1 := by field_simp;ring
    have h := hf.2 hl hr ha hb hab
    have he : (((n:ℝ)+1-k)/(n+1))*((k:ℝ)/(n+2))+
        ((k:ℝ)/(n+1))*(((k:ℝ)+1)/(n+2))=(k:ℝ)/(n+1) := by field_simp;ring
    exact mul_le_mul_of_nonneg_left (by simpa only [smul_eq_mul,he] using h)
      (hw k (mem_Icc.mp hk).1)
  have he := weighted_interpolation_sum w (fun k => f ((k:ℝ)/(n+2))) (n+1) n
  push_cast at he
  simp only [sub_self,zero_div,zero_mul,add_zero] at he
  calc
    _ ≤ _ := hs
    _ = _ := by simpa only [Nat.cast_add,Nat.cast_one] using he.symm

lemma weighted_ratio_monotone (w : ℕ  →  ℝ)
    (hw : ∀ k,1  ≤  k  →  0 < w k) (hdec : ∀ N,1  ≤  N  →  w (N+1)  ≤  w N)
    (hratio : ∀ i N : ℕ,1  ≤  i  →  i  ≤  N  →
      (N:ℝ)*w N/(∑ k ∈ Icc 1 N,w k)   ≤   (i:ℝ)*w i/(∑ k ∈ Icc 1 i,w k))
    (f : ℝ  →  ℝ) (hf : ConvexOn ℝ (Set.Ioc 0 1) f)
    (hfdec : AntitoneOn f (Set.Ioc 0 1)) (hf1 : f 1=0) :
    Monotone (fun n : ℕ => (∑ k ∈ Icc 1 n,w k*f ((k:ℝ)/(n+1)))/
      ((∑ k ∈ Icc 1 n,w k)+w (n+1)/2)) := by
  apply monotone_nat_of_le_succ
  intro n
  let D := (∑ k ∈ Icc 1 n,w k)+w (n+1)/2
  let E := (∑ k ∈ Icc 1 (n+1),w k)+w (n+2)/2
  let F := fun j : ℕ => f ((j:ℝ)/(n+2))
  have hsum (m : ℕ) : 0  ≤  ∑ k ∈ Icc 1 m,w k :=
    sum_nonneg (fun k hk => (hw k (mem_Icc.mp hk).1).le)
  have hD : 0 < D := by have := hw (n+1) (by omega);dsimp [D];linarith [hsum n]
  have hE : 0 < E := by have := hw (n+2) (by omega);dsimp [E];linarith [hsum (n+1)]
  have hc (i : ℕ) (hi : 1  ≤  i) (hiN : i  ≤  n+1) :
      0  ≤  ∑ j ∈ Icc 1 i,(D*w j-E*(fun (w : ℕ → ℝ) (N i : ℕ) => ((N:ℝ)-i)/N*w i + ((i:ℝ)-1)/N*w (i-1)) w (n+1) j) := by
    have h := cumulative_order_of_ratio w (n+1) (by omega) hw (hdec (n+1) (by omega))
      (fun i hi hiN => hratio i (n+1) hi hiN) i hi hiN
    simpa [D,E,Nat.add_assoc] using h
  have hF (i : ℕ) (hi : 1  ≤  i) (hiN : i  ≤  n+1) : F (i+1)  ≤  F i := by
    have hi0 : 0 < (i:ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hi
    have hiR : (i:ℝ)  ≤  (n:ℝ)+1 := by exact_mod_cast hiN
    have hn2 : 0 < (n:ℝ)+2 := by positivity
    apply hfdec
    · exact ⟨by positivity,(div_le_one hn2).mpr (by linarith)⟩
    · push_cast
      exact ⟨by positivity,(div_le_one hn2).mpr (by linarith)⟩
    · push_cast
      exact (div_le_div_iff_of_pos_right hn2).mpr (by linarith)
  have hFzero : F (n+1+1)=0 := by
    dsimp [F]
    rw [show ((n+1+1:ℕ):ℝ)=(n:ℝ)+2 by push_cast;ring,div_self (by positivity : (n:ℝ)+2≠0)]
    exact hf1
  have hAbel := sum_nonneg_of_cumulative
    (fun j => D*w j-E*(fun (w : ℕ → ℝ) (N i : ℕ) => ((N:ℝ)-i)/N*w i + ((i:ℝ)-1)/N*w (i-1)) w (n+1) j) F (n+1) hc hF hFzero
  have hcompare : E*(∑ j ∈ Icc 1 (n+1),(fun (w : ℕ → ℝ) (N i : ℕ) => ((N:ℝ)-i)/N*w i + ((i:ℝ)-1)/N*w (i-1)) w (n+1) j*F j)   ≤
      D*(∑ j ∈ Icc 1 (n+1),w j*F j) := by
    have hid : (∑ j ∈ Icc 1 (n+1),(D*w j-E*(fun (w : ℕ → ℝ) (N i : ℕ) => ((N:ℝ)-i)/N*w i + ((i:ℝ)-1)/N*w (i-1)) w (n+1) j)*F j)=
        D*(∑ j ∈ Icc 1 (n+1),w j*F j)-
        E*(∑ j ∈ Icc 1 (n+1),(fun (w : ℕ → ℝ) (N i : ℕ) => ((N:ℝ)-i)/N*w i + ((i:ℝ)-1)/N*w (i-1)) w (n+1) j*F j) := by
      simp only [mul_sum,←sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      ring
    rw [hid] at hAbel
    linarith
  have hconv := weighted_convex_interpolation w n (fun k hk => (hw k hk).le) f hf
  have hbound : E*(∑ k ∈ Icc 1 n,w k*f ((k:ℝ)/(n+1)))   ≤
      D*(∑ k ∈ Icc 1 (n+1),w k*f ((k:ℝ)/(n+2))) :=
    (mul_le_mul_of_nonneg_left hconv hE.le).trans hcompare
  exact (div_le_div_iff₀ hD hE).mpr (by simpa [mul_comm,add_assoc,show (1:ℝ)+1=2 by norm_num] using hbound)

lemma convex_log_sq : ConvexOn ℝ (Set.Ioc 0 1) (fun t : ℝ => (Real.log t)^2) := by
  have hc : ConvexOn ℝ (Set.Ioc 0 1) (fun t : ℝ => -Real.log t) :=
    (neg_convexOn_iff.mpr strictConcaveOn_log_Ioi.concaveOn).subset (fun t ht => ht.1) (convex_Ioc 0 1)
  have h := hc.pow (fun t ht => neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)) 2
  have he : ((fun t : ℝ => -Real.log t)^2)=(fun t : ℝ => (Real.log t)^2) := by
    funext t
    simp
  rwa [he] at h

lemma antitone_log_sq : AntitoneOn (fun t : ℝ => (Real.log t)^2) (Set.Ioc 0 1) := by
  intro a ha b hb hab
  have hl := Real.log_le_log ha.1 hab
  have ha0 := Real.log_nonpos ha.1.le ha.2
  have hb0 := Real.log_nonpos hb.1.le hb.2
  nlinarith

lemma raw_gap_ratio_monotone (x : ℝ) (hx : x  ≤  0) :
    Monotone ((fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) (fun k : ℕ => Real.exp (x*Real.log k))
      (fun k => Real.log k)) := by
  have hR := PowerSumRiemann.power_sum_ratio_antitone x hx
  have hratio (i N : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) :
      (N:ℝ)*Real.exp (x*Real.log N)/(∑ k ∈ Icc 1 N,Real.exp (x*Real.log k))  ≤
      (i:ℝ)*Real.exp (x*Real.log i)/(∑ k ∈ Icc 1 i,Real.exp (x*Real.log k)) := by
    have h := hR hi (show 1 ≤ N by omega) hiN
    have he (j : ℕ) (hj : 1 ≤ j) : Real.exp ((x+1)*Real.log j)=(j:ℝ)*Real.exp (x*Real.log j) := by
      rw [add_mul,one_mul,Real.exp_add,Real.exp_log (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hj)]
      ring
    simpa only [he i hi,he N (by omega)] using h
  have hdec (N : ℕ) (hN : 1 ≤ N) : Real.exp (x*Real.log (N+1:ℕ)) ≤ Real.exp (x*Real.log N) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ hx
    apply Real.log_le_log
    · exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
    · exact_mod_cast Nat.le_succ N
  have h := weighted_ratio_monotone (fun k : ℕ => Real.exp (x*Real.log k))
    (fun _ _ => Real.exp_pos _) hdec hratio (fun t : ℝ => (Real.log t)^2)
    convex_log_sq antitone_log_sq (by simp)
  have he (m : ℕ) : (fun (w t : ℕ → ℝ) (n : ℕ) => (fun (w t : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k * (t (n+1)-t k)^2) w t n / ((fun (w : ℕ → ℝ) (n : ℕ) => ∑ k ∈ Finset.Icc 1 n, w k) w n + w (n+1)/2)) (fun k : ℕ => Real.exp (x*Real.log k))
      (fun k => Real.log k) m=
      (∑ k ∈ Icc 1 m,Real.exp (x*Real.log k)*(Real.log ((k:ℝ)/(m+1)))^2)/
      ((∑ k ∈ Icc 1 m,Real.exp (x*Real.log k))+Real.exp (x*Real.log (m+1:ℕ))/2) := by
    dsimp []
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [Real.log_div]
    · push_cast
      ring
    · exact_mod_cast (show k≠0 by have := (mem_Icc.mp hk).1;omega)
    · positivity
  intro a b hab
  rw [he a,he b]
  simpa only [Nat.cast_add,Nat.cast_one] using h hab

lemma exp_gap_moment_nonpositive (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : x ≤ 0) :
    let w := fun k : ℕ => Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))
    let g := fun k : ℕ => Real.log ((n:ℝ)+1)-Real.log k
    let S := ∑ k ∈ Icc 1 n,w k
    0 ≤ (1+2*S)*(∑ k ∈ Icc 1 n,w k*g k)^2-
      S*(1+S)*(∑ k ∈ Icc 1 n,w k*g k^2) := by
  apply PowerSumMonotone.exp_gap_moment_of_monotone_ratio x _ n hn
  intro a b hab
  have hmono := raw_gap_ratio_monotone x hx
  have h := hmono hab
  have ha := PowerSumMonotone.ratio_exp_normalize x 0 a
  have hb := PowerSumMonotone.ratio_exp_normalize x 0 b
  simp only [sub_zero] at ha hb
  dsimp only at h
  rwa [ha,hb] at h

end PowerSumOrder
end
section
namespace PowerSumTailFour
open Finset

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma sq_le_exp (v : ℝ) (hv : 0 ≤ v) : v^2 ≤ Real.exp v := by
  have h1 : v ≤ Real.exp (v/2) := by
    calc
      v ≤ 2*Real.exp (v/2-1) := by linarith [Real.add_one_le_exp (v/2-1)]
      _ ≤ Real.exp 1*Real.exp (v/2-1) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_nonneg _)
      _ = Real.exp (v/2) := by rw [← Real.exp_add]; congr 1; ring
  have h2 := mul_self_le_mul_self hv h1
  simp_rw [← pow_two] at h2
  rw [← Real.exp_nat_mul] at h2
  convert h2 using 1
  congr 1
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma hasDerivAt_exp_log (p t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => Real.exp (p*Real.log t))
      (p*Real.exp ((p-1)*Real.log t)) t := by
  have h := (Real.hasDerivAt_exp (p*Real.log t)).comp t
    ((Real.hasDerivAt_log ht.ne').const_mul p)
  have he : Real.exp ((p-1)*Real.log t) = Real.exp (p*Real.log t)/t := by
    rw [sub_mul,one_mul,Real.exp_sub,Real.exp_log ht]
  convert h using 1 <;> try rfl

  rw [he]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma hasDerivAt_moment_difference (x E t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => Real.exp (x*Real.log t)*((Real.log t)^2-E))
      (Real.exp ((x-1)*Real.log t)*(x*((Real.log t)^2-E)+2*Real.log t)) t := by
  have h := (hasDerivAt_exp_log x t ht).mul
    (((Real.hasDerivAt_log ht.ne').pow 2).sub_const E)
  have he : Real.exp ((x-1)*Real.log t) = Real.exp (x*Real.log t)/t := by
    rw [sub_mul,one_mul,Real.exp_sub,Real.exp_log ht]
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply,Nat.cast_ofNat]
  rw [he]
  field_simp [ht.ne']
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma hasDerivAt_moment_difference_first (x E t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => Real.exp ((x-1)*Real.log t)*(x*((Real.log t)^2-E)+2*Real.log t))
      (Real.exp ((x-2)*Real.log t)*
        (x*(x-1)*((Real.log t)^2-E)+(4*x-2)*Real.log t+2)) t := by
  have h := (hasDerivAt_exp_log (x-1) t ht).mul
    ((((Real.hasDerivAt_log ht.ne').pow 2).sub_const E).const_mul x |>.add
      ((Real.hasDerivAt_log ht.ne').const_mul 2))
  have he : Real.exp ((x-1)*Real.log t) = Real.exp ((x-2)*Real.log t)*t := by
    calc
      Real.exp ((x-1)*Real.log t) = Real.exp ((x-2)*Real.log t+Real.log t) := by congr 1; ring
      _ = Real.exp ((x-2)*Real.log t)*Real.exp (Real.log t) := Real.exp_add _ _
      _ = Real.exp ((x-2)*Real.log t)*t := by rw [Real.exp_log ht]
  have he2 : x-1-1=x-2 := by ring
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply,Pi.add_apply,Nat.cast_ofNat]
  rw [he2,he]
  field_simp [ht.ne']
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma weighted_sum (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, (((n:ℝ)+1-k)*f k+k*f (k+1)) =
      n*∑ k ∈ Finset.Icc 1 (n+1), f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    push_cast
    have hs : ∑ k ∈ Finset.Icc 1 n, (((n:ℝ)+1+1-k)*f k+k*f (k+1)) =
        (∑ k ∈ Finset.Icc 1 n, (((n:ℝ)+1-k)*f k+k*f (k+1)))+
          ∑ k ∈ Finset.Icc 1 n, f k := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      ring
    rw [hs,ih]
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1+1)]
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    ring


set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma convex_sum_step_on (n : ℕ) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioc 0 (((n:ℝ)+1)/(n+2))) f) :
    ((n:ℝ)+1)*(∑ k ∈ Finset.Icc 1 n, f ((k:ℝ)/(n+1))) ≤
      n*(∑ k ∈ Finset.Icc 1 (n+1), f ((k:ℝ)/(n+2))) := by
  have hn0 : 0 < (n:ℝ)+1 := by positivity
  have hn2 : 0 < (n:ℝ)+2 := by positivity
  have hs : (∑ k ∈ Finset.Icc 1 n, f ((k:ℝ)/(n+1))) ≤
      ∑ k ∈ Finset.Icc 1 n,
        ((((n:ℝ)+1-k)/(n+1))*f ((k:ℝ)/(n+2))+
        ((k:ℝ)/(n+1))*f (((k:ℝ)+1)/(n+2))) := by
    apply sum_le_sum
    intro k hk
    have hk0 : 0 < (k:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hknNat : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast hknNat
    have hleft : (k:ℝ)/(n+2) ∈ Set.Ioc (0:ℝ) (((n:ℝ)+1)/(n+2)) := by
      constructor
      · positivity
      · exact (div_le_div_iff₀ hn2 hn2).mpr (by nlinarith)
    have hright : ((k:ℝ)+1)/(n+2) ∈ Set.Ioc (0:ℝ) (((n:ℝ)+1)/(n+2)) := by
      constructor
      · positivity
      · exact (div_le_div_iff₀ hn2 hn2).mpr (by nlinarith)
    have ha : 0 ≤ ((n:ℝ)+1-k)/(n+1) := div_nonneg (by linarith) hn0.le
    have hb : 0 ≤ (k:ℝ)/(n+1) := by positivity
    have hab : ((n:ℝ)+1-k)/(n+1)+(k:ℝ)/(n+1)=1 := by field_simp;ring
    have h := hf.2 hleft hright ha hb hab
    have he : (((n:ℝ)+1-k)/(n+1))*((k:ℝ)/(n+2))+
        ((k:ℝ)/(n+1))*(((k:ℝ)+1)/(n+2))=(k:ℝ)/(n+1) := by
      field_simp
      ring
    simpa only [smul_eq_mul,he] using h
  have he : (∑ k ∈ Finset.Icc 1 n,
        ((((n:ℝ)+1-k)/(n+1))*f ((k:ℝ)/(n+2))+
        ((k:ℝ)/(n+1))*f (((k:ℝ)+1)/(n+2)))) =
      (n*(∑ k ∈ Finset.Icc 1 (n+1), f ((k:ℝ)/(n+2))))/(n+1) := by
    calc
      _ = (1/((n:ℝ)+1)) * (∑ k ∈ Finset.Icc 1 n,
          (((n:ℝ)+1-k)*f ((k:ℝ)/(n+2))+(k:ℝ)*f (((k:ℝ)+1)/(n+2)))) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        ring
      _ = _ := by
        have hw := weighted_sum n (fun k => f ((k:ℝ)/(n+2)))
        push_cast at hw
        rw [hw]
        ring
  rw [he] at hs
  have h := (le_div_iff₀ hn0).mp hs
  simpa only [mul_comm] using h

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma geometric_seventh_bound (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1/7:ℝ)^(n+1-k) ≤ 1/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    have he : (∑ k ∈ Finset.Icc 1 n, (1/7:ℝ)^(n+1+1-k)) =
        (1/7:ℝ)*(∑ k ∈ Finset.Icc 1 n, (1/7:ℝ)^(n+1-k)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).2
      rw [show n+1+1-k=(n+1-k)+1 by omega,pow_succ]
      ring
    rw [he]
    norm_num
    linarith

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma log_gap_lower (n k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
    ((n:ℝ)+1-k)/(n+1) ≤ Real.log ((n:ℝ)+1)-Real.log k := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hn : 0 < (n:ℝ)+1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hk0 hn)
  rw [Real.log_div hk0.ne' hn.ne'] at h
  have he : ((n:ℝ)+1-k)/(n+1)=1-(k:ℝ)/(n+1) := by field_simp
  rw [he]
  linarith

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma scaled_gap_point_bound (x u : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u) :
    x^2*(Real.exp (-x*u)*u^2) ≤ 4*Real.exp (-x*u/2) := by
  have h := sq_le_exp (x*u/2) (by positivity)
  have ht := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-x*u))
  have he : Real.exp (-x*u)*Real.exp (x*u/2)=Real.exp (-x*u/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at ht
  nlinarith only [ht]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma scaled_gap_sum_bound (n : ℕ) (x : ℝ) (hx : 4*((n:ℝ)+1) ≤ x) :
    x^2*(∑ k ∈ Finset.Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))*
      (Real.log ((n:ℝ)+1)-Real.log k)^2) ≤ 2/3 := by
  have hn0 : 0 < (n:ℝ)+1 := by positivity
  have hx0 : 0 ≤ x := by linarith
  have hs : x^2*(∑ k ∈ Finset.Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))*
      (Real.log ((n:ℝ)+1)-Real.log k)^2) ≤
      4*(∑ k ∈ Finset.Icc 1 n, (1/7:ℝ)^(n+1-k)) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro k hk
    have hk0 : 0 < (k:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hknNat : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast hknNat
    have hu : 0 ≤ Real.log ((n:ℝ)+1)-Real.log k :=
      sub_nonneg.mpr (Real.log_le_log hk0 (by linarith))
    have hp := scaled_gap_point_bound x (Real.log ((n:ℝ)+1)-Real.log k) hx0 hu
    have hq : Real.exp (-x*(Real.log ((n:ℝ)+1)-Real.log k)/2) ≤ (1/7:ℝ)^(n+1-k) := by
      have hu2 := log_gap_lower n k hk
      have he1 : 2*((n:ℝ)+1-k) ≤ x*(Real.log ((n:ℝ)+1)-Real.log k)/2 := by
        have h := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ (n:ℝ)+1 by positivity)
        have ht := mul_le_mul_of_nonneg_right hx hu
        have hcancel : ((n:ℝ)+1)*(((n:ℝ)+1-k)/(n+1))=(n:ℝ)+1-k := by field_simp
        rw [hcancel] at h
        nlinarith only [h,ht]
      have he2 : Real.exp (-x*(Real.log ((n:ℝ)+1)-Real.log k)/2) ≤ Real.exp (-2*((n:ℝ)+1-k)) := by
        apply Real.exp_le_exp.mpr
        linarith
      have he3 : Real.exp (-2*((n:ℝ)+1-k)) = (Real.exp (-2))^(n+1-k) := by
        rw [← Real.exp_nat_mul]
        congr 1
        rw [Nat.cast_sub (by omega : k ≤ n+1),Nat.cast_add,Nat.cast_one]
        ring
      have he4 : Real.exp (-2) ≤ (1/7:ℝ) := by
        rw [Real.exp_neg]
        exact (inv_le_comm₀ (Real.exp_pos 2) (by norm_num)).mpr
          (by
            have he : Real.exp 2=(Real.exp 1)^2 := by
              rw [show (2:ℝ)=1+1 by ring,Real.exp_add]; ring
            rw [he]
            nlinarith [Real.exp_one_gt_d9])
      exact he2.trans (he3 ▸ pow_le_pow_left₀ (Real.exp_nonneg _) he4 _)
    have he : x*(Real.log k-Real.log ((n:ℝ)+1)) = -x*(Real.log ((n:ℝ)+1)-Real.log k) := by ring
    rw [he]
    linarith
  have hg := geometric_seventh_bound n
  linarith

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma scaled_gap_ratio_bound (n : ℕ) (x : ℝ) (hx : 4*((n:ℝ)+1) ≤ x) :
    x^2*((∑ k ∈ Finset.Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))*
      (Real.log ((n:ℝ)+1)-Real.log k)^2) /
      ((∑ k ∈ Finset.Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))))+(1/2:ℝ))) ≤ 4/3 := by
  have hs : 0 ≤ ∑ k ∈ Finset.Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))) :=
    sum_nonneg (fun _ _ => Real.exp_nonneg _)
  have hD : 0 < (∑ k ∈ Finset.Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))))+(1/2:ℝ) := by linarith
  rw [← mul_div_assoc,div_le_iff₀ hD]
  have ht := scaled_gap_sum_bound n x hx
  linarith

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma convex_moment_difference_on (n : ℕ) (x E : ℝ)
    (hx : 4*((n:ℝ)+2) ≤ x) (hx24 : 24≤x) (hE0 : 0 ≤ E) (hE : x^2*E ≤ 4/3) :
    ConvexOn ℝ (Set.Ioc 0 (((n:ℝ)+1)/(n+2)))
      (fun t : ℝ => Real.exp (x*Real.log t)*((Real.log t)^2-E)) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc 0 (((n:ℝ)+1)/(n+2)))
    (f' := fun t : ℝ => Real.exp ((x-1)*Real.log t)*(x*((Real.log t)^2-E)+2*Real.log t))
    (f'' := fun t : ℝ => Real.exp ((x-2)*Real.log t)*
      (x*(x-1)*((Real.log t)^2-E)+(4*x-2)*Real.log t+2))
  · intro t ht
    exact (hasDerivAt_moment_difference x E t ht.1).continuousAt.continuousWithinAt
  · intro t ht
    exact (hasDerivAt_moment_difference x E t (interior_subset ht).1).hasDerivWithinAt
  · intro t ht
    exact (hasDerivAt_moment_difference_first x E t (interior_subset ht).1).hasDerivWithinAt
  · intro t ht
    have ht0 : 0<t := (interior_subset ht).1
    have htr : t≤((n:ℝ)+1)/(n+2) := (interior_subset ht).2
    have hn2 : 0 < (n:ℝ)+2 := by positivity
    have hnn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    have ht1 : t≤1 := htr.trans ((div_le_one hn2).mpr (by linarith))
    let u := -Real.log t
    have hu : 0≤u := neg_nonneg.mpr (Real.log_nonpos ht0.le ht1)
    have hulow : 1/((n:ℝ)+2) ≤ u := by
      have hlog := Real.log_le_sub_one_of_pos ht0
      have hprod := (le_div_iff₀ hn2).mp htr
      apply (div_le_iff₀ hn2).mpr
      have hh := mul_le_mul_of_nonneg_right hlog hn2.le
      try dsimp only [u,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
      nlinarith only [hh,hprod]
    have hx12 : 24 ≤ x := hx24
    have hx0 : 0≤x := by linarith
    have hy : 4≤x*u := by
      have hp := mul_le_mul_of_nonneg_left hulow hn2.le
      have hq := mul_le_mul_of_nonneg_right hx hu
      have he : ((n:ℝ)+2)*(1/((n:ℝ)+2))=1 := by field_simp
      rw [he] at hp
      nlinarith only [hp,hq]
    have hcoef : (23/24:ℝ)*x^2 ≤ x*(x-1) := by
      have hp := mul_nonneg hx0 (show 0≤x-24 by linarith)
      nlinarith only [hp]
    have hfirst := mul_le_mul_of_nonneg_right hcoef (sq_nonneg u)
    have hbound : x*(x-1)*E ≤ 4/3 := by
      have hp := mul_nonneg hx0 hE0
      nlinarith only [hp,hE]
    have hpoly : 0 ≤ (23/24:ℝ)*(x*u)^2-4*(x*u)+2/3 := by
      have hsq := sq_nonneg (x*u-4)
      nlinarith only [hsq,hy]
    apply mul_nonneg (Real.exp_nonneg _)
    try dsimp only [u,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq] at hfirst hpoly hu
    nlinarith only [hfirst,hbound,hpoly,hu]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma difference_sum (n : ℕ) (x E : ℝ) :
    (∑ k ∈ Finset.Icc 1 n, Real.exp (x*Real.log ((k:ℝ)/(n+1)))*
      ((Real.log ((k:ℝ)/(n+1)))^2-E)) =
    (∑ k ∈ Finset.Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))*
      (Real.log ((n:ℝ)+1)-Real.log k)^2)-
    E*(∑ k ∈ Finset.Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))) := by
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hn0 : 0 < (n:ℝ)+1 := by positivity
  rw [Real.log_div hk0.ne' hn0.ne']
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma gap_ratio_step_linear (n : ℕ) (x : ℝ) (hx : 4*((n:ℝ)+2) ≤ x) (hx24 : 24≤x) :
    (∑ k ∈ Finset.Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))*
      (Real.log ((n:ℝ)+1)-Real.log k)^2) /
      ((∑ k ∈ Finset.Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))))+(1/2:ℝ)) ≤
    (∑ k ∈ Finset.Icc 1 (n+1), Real.exp (x*(Real.log k-Real.log ((n:ℝ)+2)))*
      (Real.log ((n:ℝ)+2)-Real.log k)^2) /
      ((∑ k ∈ Finset.Icc 1 (n+1), Real.exp (x*(Real.log k-Real.log ((n:ℝ)+2))))+(1/2:ℝ)) := by
  let U := fun m : ℕ => ∑ k ∈ Finset.Icc 1 m,
    Real.exp (x*(Real.log k-Real.log ((m:ℝ)+1)))*
      (Real.log ((m:ℝ)+1)-Real.log k)^2
  let S := fun m : ℕ => ∑ k ∈ Finset.Icc 1 m,
    Real.exp (x*(Real.log k-Real.log ((m:ℝ)+1)))
  let E := U n/(S n+(1/2:ℝ))
  have hS : ∀ m, 0 ≤ S m := by intro m; exact sum_nonneg (fun k hk => Real.exp_nonneg _)
  have hU : ∀ m, 0 ≤ U m := by intro m; exact sum_nonneg (fun k hk => by positivity)
  have hD : 0 < S n+(1/2:ℝ) := by positivity
  have hE0 : 0 ≤ E := div_nonneg (hU n) hD.le
  have hE : x^2*E ≤ 4/3 := scaled_gap_ratio_bound n x (by linarith)
  have hrel : U n = E*(S n+(1/2:ℝ)) := by
    exact (div_mul_cancel₀ (U n) hD.ne').symm
  have hc := convex_moment_difference_on n x E hx hx24 hE0 hE
  have ht := convex_sum_step_on n _ hc
  rw [difference_sum] at ht
  have he := difference_sum (n+1) x E
  norm_num only [Nat.cast_add,Nat.cast_one,add_assoc] at he
  rw [he] at ht
  have ht' : ((n:ℝ)+1)*(U n-E*S n) ≤ n*(U (n+1)-E*S (n+1)) := by
    simpa only [U,S,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using ht
  have hnew : E*(S (n+1)+(1/2:ℝ)) ≤ U (n+1) := by
    by_cases hn : n=0
    · subst n
      have hEzero : E=0 := by simp [E,U,S]
      rw [hEzero]
      simpa using hU 1
    · have hn0 : 0 < (n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      by_contra! hbad
      have hh := mul_lt_mul_of_pos_left hbad hn0
      nlinarith only [ht',hrel,hE0,hh]
  have hDn : 0 < S (n+1)+(1/2:ℝ) := by linarith [hS (n+1)]
  have hr := (le_div_iff₀ hDn).mpr hnew
  simpa only [E,U,S,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using hr



set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
theorem gap_ratio_monotoneOn (n : ℕ) (x : ℝ) (hx : 4*((n:ℝ)+2) ≤ x) (hx24 : 24≤x) :
    MonotoneOn (fun m : ℕ =>
      (∑ k ∈ Finset.Icc 1 m, Real.exp (x*(Real.log k-Real.log ((m+1:ℕ):ℝ)))*
        (Real.log ((m+1:ℕ):ℝ)-Real.log k)^2) /
        ((∑ k ∈ Finset.Icc 1 m, Real.exp (x*(Real.log k-Real.log ((m+1:ℕ):ℝ))))+(1/2:ℝ)))
      (Set.Iic n) := by
  apply monotoneOn_of_le_succ Set.ordConnected_Iic
  intro m hm hmem hsucc
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast hmem
  have hxm : 4*((m:ℝ)+2) ≤ x := by linarith
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.succ_eq_add_one,
    Order.succ_eq_add_one,add_assoc,one_add_one_eq_two] using gap_ratio_step_linear m x hxm hx24

end PowerSumTailFour

namespace PowerSumTailFour
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma exp_gap_moment_tail_four (n : ℕ) (hn : 4≤n) (x : ℝ) (hx : 4*((n:ℝ)+2)≤x) :
    let w := fun k : ℕ => Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))
    let g := fun k : ℕ => Real.log ((n:ℝ)+1)-Real.log k
    let S := ∑ k∈Finset.Icc 1 n,w k
    0≤(1+2*S)*(∑ k∈Finset.Icc 1 n,w k*g k)^2-
      S*(1+S)*(∑ k∈Finset.Icc 1 n,w k*g k^2) := by
  have hnR : (4:ℝ)≤n := by exact_mod_cast hn
  exact _root_.PowerSumMonotone.exp_gap_moment_of_bounded_ratio x n
    (gap_ratio_monotoneOn n x hx (by linarith)) (by omega)
end PowerSumTailFour
end
section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace PowerSumRealEndpoint

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma continuousOn_rpow_mul_log (r : ℝ) (hr : 0 < r) :
    ContinuousOn (fun t : ℝ => t^r*Real.log t) (Ici 0) := by
  have h : Continuous (fun t : ℝ => (1/r)*(t^r*Real.log (t^r))) :=
    continuous_const.mul (Real.continuous_mul_log.comp (Real.continuous_rpow_const hr.le))
  refine h.continuousOn.congr ?_
  intro t ht
  dsimp only
  by_cases ht0 : t = 0
  · subst t
    simp [Real.zero_rpow hr.ne']
  · rw [Real.log_rpow (lt_of_le_of_ne ht (Ne.symm ht0)) r]
    field_simp
    <;> ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma continuousOn_rpow_mul_log_sq (r : ℝ) (hr : 0 < r) :
    ContinuousOn (fun t : ℝ => t^r*Real.log t^2) (Ici 0) := by
  have h : Continuous (fun t : ℝ => (2/r)^2*(t^(r/2)*Real.log (t^(r/2)))^2) :=
    continuous_const.mul ((Real.continuous_mul_log.comp
      (Real.continuous_rpow_const (by linarith : 0 ≤ r/2))).pow 2)
  refine h.continuousOn.congr ?_
  intro t ht
  dsimp only
  by_cases ht0 : t = 0
  · subst t
    simp [Real.zero_rpow hr.ne',Real.zero_rpow (show r/2 ≠ 0 by linarith)]
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    rw [Real.log_rpow htp]
    have hp : (t^(r/2))^2 = t^r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
      congr 1
      norm_num
    rw [mul_pow,pow_two (r/2*Real.log t)]
    field_simp
    nlinarith [hp]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma continuousOn_log_polynomial (r A B C : ℝ) (hr : 0 < r) :
    ContinuousOn (fun t : ℝ => t^r*(A*Real.log t^2+B*Real.log t+C)) (Ici 0) := by
  have h := (((continuousOn_rpow_mul_log_sq r hr).const_mul A).add
    ((continuousOn_rpow_mul_log r hr).const_mul B)).add
      ((Real.continuous_rpow_const hr.le).continuousOn.const_mul C)
  convert! h using 1
  funext t
  try simp only [Pi.add_apply]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma tendsto_log_polynomial (r A B C : ℝ) (hr : 0 < r) :
    Tendsto (fun t : ℝ => t^r*(A*Real.log t^2+B*Real.log t+C)) (𝓝[>] 0) (𝓝 0) := by
  have h := (continuousOn_log_polynomial r A B C hr) 0 (by simp)
  have hz : (0:ℝ)^r*(A*Real.log 0^2+B*Real.log 0+C)=0 := by simp [Real.zero_rpow hr.ne']
  rw [ContinuousWithinAt,hz] at h
  exact h.mono_left (nhdsWithin_mono 0 (fun t ht => (show 0 < t from ht).le))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma deriv_log_polynomial (r A B C t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => t^r*(A*Real.log t^2+B*Real.log t+C))
      (t^(r-1)*(r*A*Real.log t^2+(2*A+r*B)*Real.log t+(B+r*C))) t := by
  have h := (Real.hasDerivAt_rpow_const (p := r) (Or.inl ht.ne')).mul
    (((((Real.hasDerivAt_log ht.ne').pow 2).const_mul A).add
      ((Real.hasDerivAt_log ht.ne').const_mul B)).add_const C)
  convert! h using 1 <;> first | rfl | (simp only [Pi.pow_apply,Pi.add_apply]; rw [Real.rpow_sub_one ht.ne']; field_simp <;> ring)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma intervalIntegrable_rpow_log_sq (r : ℝ) (hr : -1 < r) :
    IntervalIntegrable (fun t : ℝ => t^r*Real.log t^2) volume 0 1 := by
  let q := r+1
  have hq : 0 < q := by try dsimp only [q,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; linarith
  have hq0 : q ≠ 0 := hq.ne'
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := fun t : ℝ => t^q*((1/q)*Real.log t^2+(-2/q^2)*Real.log t+2/q^3))
  · rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact (continuousOn_log_polynomial q (1/q) (-2/q^2) (2/q^3) hq).mono
      (fun t ht => ht.1)
  · intro t ht
    simp only [min_eq_left (by norm_num : (0:ℝ) ≤ 1),max_eq_right (by norm_num : (0:ℝ) ≤ 1)] at ht
    have hd := deriv_log_polynomial q (1/q) (-2/q^2) (2/q^3) t ht.1
    convert! hd using 1 <;> first | rfl | (rw [show q-1=r by try dsimp only [q,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring]; field_simp [hq0] <;> ring)
  · intro t ht
    have ht0 : 0 ≤ t := by simpa using ht.1.le
    exact mul_nonneg (Real.rpow_nonneg ht0 r) (sq_nonneg _)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma intervalIntegrable_rpow_log (r : ℝ) (hr : -1 < r) :
    IntervalIntegrable (fun t : ℝ => t^r*Real.log t) volume 0 1 := by
  let q := r+1
  have hq : 0 < q := by try dsimp only [q,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; linarith
  have hq0 : q ≠ 0 := hq.ne'
  have hneg : IntervalIntegrable (fun t : ℝ => -(t^r*Real.log t)) volume 0 1 := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (g := fun t : ℝ => -(t^q*((1/q)*Real.log t-1/q^2)))
    · rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      have hc := (continuousOn_log_polynomial q 0 (1/q) (-1/q^2) hq).neg
      simpa only [Pi.neg_apply,zero_mul,zero_add,div_eq_mul_inv,neg_mul,sub_eq_add_neg] using! hc.mono (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun t ht => ht.1)
    · intro t ht
      simp only [min_eq_left (by norm_num : (0:ℝ) ≤ 1),max_eq_right (by norm_num : (0:ℝ) ≤ 1)] at ht
      have hd := (deriv_log_polynomial q 0 (1/q) (-1/q^2) t ht.1).neg
      convert! hd using 1 <;> first | (funext t; change -(t^q*((1/q)*Real.log t-1/q^2)) = -(t^q*(0*Real.log t^2+1/q*Real.log t+ -1/q^2)); ring) | (rw [show q-1=r by try dsimp only [q,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring]; field_simp [hq0] <;> ring)
    · intro t ht
      simp only [min_eq_left (by norm_num : (0:ℝ) ≤ 1),max_eq_right (by norm_num : (0:ℝ) ≤ 1)] at ht
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht.1.le r) (Real.log_nonpos ht.1.le ht.2.le))
  convert! hneg.neg using 1
  funext t
  change t^r*Real.log t = -(-(t^r*Real.log t))
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma intervalIntegrable_log_polynomial (r A B C : ℝ) (hr : -1 < r) :
    IntervalIntegrable (fun t : ℝ => t^r*(A*Real.log t^2+B*Real.log t+C)) volume 0 1 := by
  have h := (((intervalIntegrable_rpow_log_sq r hr).const_mul A).add
    ((intervalIntegrable_rpow_log r hr).const_mul B)).add
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < r)).const_mul C)
  convert! h using 1
  funext t
  try simp only [Pi.add_apply]
  ring

end PowerSumRealEndpoint
end
section
open MeasureTheory Finset Set intervalIntegral
namespace TrapezoidFourth

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma hd0 (a b t : ℝ) : HasDerivAt ((fun (a b t : ℝ) => (t-a)^2*(t-b)^2) a b) ((fun (a b t : ℝ) => 2*((t-a)*(t-b)^2)+2*((t-a)^2*(t-b))) a b t) t := by
  have ha := (hasDerivAt_id t).sub_const a
  have hb := (hasDerivAt_id t).sub_const b
  exact ((ha.pow 2).mul (hb.pow 2)).congr_deriv (by try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma hd1 (a b t : ℝ) : HasDerivAt ((fun (a b t : ℝ) => 2*((t-a)*(t-b)^2)+2*((t-a)^2*(t-b))) a b) ((fun (a b t : ℝ) => 2*(t-b)^2+8*((t-a)*(t-b))+2*(t-a)^2) a b t) t := by
  have ha := (hasDerivAt_id t).sub_const a
  have hb := (hasDerivAt_id t).sub_const b
  exact (((ha.mul (hb.pow 2)).const_mul 2).add
    (((ha.pow 2).mul hb).const_mul 2)).congr_deriv (by try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma hd2 (a b t : ℝ) : HasDerivAt ((fun (a b t : ℝ) => 2*(t-b)^2+8*((t-a)*(t-b))+2*(t-a)^2) a b) ((fun (a b t : ℝ) => 12*(2*t-a-b)) a b t) t := by
  have ha := (hasDerivAt_id t).sub_const a
  have hb := (hasDerivAt_id t).sub_const b
  exact ((((hb.pow 2).const_mul 2).add ((ha.mul hb).const_mul 8)).add
    ((ha.pow 2).const_mul 2)).congr_deriv (by try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma hd3 (a b t : ℝ) : HasDerivAt ((fun (a b t : ℝ) => 12*(2*t-a-b)) a b) 24 t := by
  exact (((((hasDerivAt_id t).const_mul 2).sub_const a).sub_const b).const_mul 12).congr_deriv (by ring)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma local_error (a b : ℝ) (hab : a ≤ b) (f0 f1 f2 f3 f4 : ℝ → ℝ)
    (hc0 : ContinuousOn f0 (Set.Icc a b)) (hc1 : ContinuousOn f1 (Set.Icc a b))
    (hc2 : ContinuousOn f2 (Set.Icc a b)) (hc3 : ContinuousOn f3 (Set.Icc a b))
    (hd01 : ∀ t ∈ Set.Ioo a b, HasDerivAt f0 (f1 t) t)
    (hd12 : ∀ t ∈ Set.Ioo a b, HasDerivAt f1 (f2 t) t)
    (hd23 : ∀ t ∈ Set.Ioo a b, HasDerivAt f2 (f3 t) t)
    (hd34 : ∀ t ∈ Set.Ioo a b, HasDerivAt f3 (f4 t) t)
    (hi4 : IntervalIntegrable f4 volume a b) :
    trapezoidal_error f0 1 a b = (b-a)^2/12*(f1 b-f1 a)-
      (1/24:ℝ)*(∫ t in a..b, (fun (a b t : ℝ) => (t-a)^2*(t-b)^2) a b t*f4 t) := by
  have hp0 : Continuous ((fun (a b t : ℝ) => (t-a)^2*(t-b)^2) a b) := by dsimp only; fun_prop
  have hp1 : Continuous ((fun (a b t : ℝ) => 2*((t-a)*(t-b)^2)+2*((t-a)^2*(t-b))) a b) := by dsimp only; fun_prop
  have hp2 : Continuous ((fun (a b t : ℝ) => 2*(t-b)^2+8*((t-a)*(t-b))+2*(t-a)^2) a b) := by dsimp only; fun_prop
  have hp3 : Continuous ((fun (a b t : ℝ) => 12*(2*t-a-b)) a b) := by dsimp only; fun_prop
  have hi1 : IntervalIntegrable f1 volume a b := hc1.intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable f2 volume a b := hc2.intervalIntegrable_of_Icc hab
  have hi3 : IntervalIntegrable f3 volume a b := hc3.intervalIntegrable_of_Icc hab
  have e0 := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=(fun (a b t : ℝ) => (t-a)^2*(t-b)^2) a b) (u':=(fun (a b t : ℝ) => 2*((t-a)*(t-b)^2)+2*((t-a)^2*(t-b))) a b) (v:=f3) (v':=f4)
    hp0.continuousOn (by simpa only [Set.uIcc_of_le hab] using hc3)
    (fun t _ => hd0 a b t) (by simpa only [min_eq_left hab,max_eq_right hab] using hd34)
    (hp1.intervalIntegrable a b) hi4
  have e1 := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=(fun (a b t : ℝ) => 2*((t-a)*(t-b)^2)+2*((t-a)^2*(t-b))) a b) (u':=(fun (a b t : ℝ) => 2*(t-b)^2+8*((t-a)*(t-b))+2*(t-a)^2) a b) (v:=f2) (v':=f3)
    hp1.continuousOn (by simpa only [Set.uIcc_of_le hab] using hc2)
    (fun t _ => hd1 a b t) (by simpa only [min_eq_left hab,max_eq_right hab] using hd23)
    (hp2.intervalIntegrable a b) hi3
  have e2 := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=(fun (a b t : ℝ) => 2*(t-b)^2+8*((t-a)*(t-b))+2*(t-a)^2) a b) (u':=(fun (a b t : ℝ) => 12*(2*t-a-b)) a b) (v:=f1) (v':=f2)
    hp2.continuousOn (by simpa only [Set.uIcc_of_le hab] using hc1)
    (fun t _ => hd2 a b t) (by simpa only [min_eq_left hab,max_eq_right hab] using hd12)
    (hp3.intervalIntegrable a b) hi2
  have e3 := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=(fun (a b t : ℝ) => 12*(2*t-a-b)) a b) (u':=fun _ => 24) (v:=f0) (v':=f1)
    hp3.continuousOn (by simpa only [Set.uIcc_of_le hab] using hc0)
    (fun t _ => hd3 a b t) (by simpa only [min_eq_left hab,max_eq_right hab] using hd01)
    intervalIntegrable_const hi1
  norm_num only [sub_self,zero_pow,mul_zero,zero_mul,add_zero,sub_zero] at e0 e1
  have hp2a : (fun (a b t : ℝ) => 2*(t-b)^2+8*((t-a)*(t-b))+2*(t-a)^2) a b a=2*(b-a)^2 := by try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring
  have hp2b : (fun (a b t : ℝ) => 2*(t-b)^2+8*((t-a)*(t-b))+2*(t-a)^2) a b b=2*(b-a)^2 := by try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring
  have hp3a : (fun (a b t : ℝ) => 12*(2*t-a-b)) a b a= -12*(b-a) := by try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring
  have hp3b : (fun (a b t : ℝ) => 12*(2*t-a-b)) a b b=12*(b-a) := by try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring
  rw [hp2a,hp2b] at e2
  rw [hp3a,hp3b,intervalIntegral.integral_const_mul] at e3
  try dsimp only [trapezoidal_error,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  rw [trapezoidal_integral_one]
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  linear_combination e0/24-e1/24+e2/24-e3/24

end TrapezoidFourth

namespace TrapezoidFourth
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma uniform_cell_kernel (N : ℕ) (hN : 0 < N) (i : ℕ) (t : ℝ)
    (ht : (i:ℝ)/N ≤ t) (hT : t ≤ ((i:ℝ)+1)/N) :
    (fun (a b t : ℝ) => (t-a)^2*(t-b)^2) ((i:ℝ)/N) (((i:ℝ)+1)/N) t =
      (Int.fract ((N:ℝ)*t))^2*(1-Int.fract ((N:ℝ)*t))^2/(N:ℝ)^4 := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hlo : (i:ℝ) ≤ (N:ℝ)*t := by simpa only [mul_comm] using (div_le_iff₀ hN0).mp ht
  have hhi : (N:ℝ)*t ≤ (i:ℝ)+1 := by simpa only [mul_comm] using (le_div_iff₀ hN0).mp hT
  by_cases he : (N:ℝ)*t=(i:ℝ)+1
  · have ht' : t=((i:ℝ)+1)/N := (eq_div_iff (ne_of_gt hN0)).mpr (by nlinarith [he])
    rw [he,ht']
    have hf : Int.fract ((i:ℝ)+1)=0 := by norm_cast; simp
    rw [hf]
    try simp []
  · have hhi' : (N:ℝ)*t < (i:ℝ)+1 := lt_of_le_of_ne hhi he
    have hs : 0 ≤ (N:ℝ)*t-i ∧ (N:ℝ)*t-i < 1 := by constructor <;> linarith
    have hf : Int.fract ((N:ℝ)*t)=(N:ℝ)*t-i := by
      rw [← Int.fract_sub_intCast ((N:ℝ)*t) (i:ℤ)]
      simpa only [Int.cast_natCast] using Int.fract_eq_self.mpr hs
    rw [hf]
    try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    field_simp
    <;> ring
end TrapezoidFourth

namespace TrapezoidFourth
open Finset
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma kernel_continuous : Continuous (fun t : ℝ => (Int.fract t)^2*(1-Int.fract t)^2) := by
  have h : Continuous (fun t : ℝ => t^2*(1-t)^2) := by fun_prop
  simpa only [Function.comp_def] using h.continuousOn.comp_fract'' (by norm_num)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma telescope (f : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, (f (i+1)-f i))=f N-f 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih]; ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma composite_error (N : ℕ) (hN : 0 < N) (f0 f1 f2 f3 f4 : ℝ → ℝ)
    (hc0 : ContinuousOn f0 (Set.Icc 0 1)) (hc1 : ContinuousOn f1 (Set.Icc 0 1))
    (hc2 : ContinuousOn f2 (Set.Icc 0 1)) (hc3 : ContinuousOn f3 (Set.Icc 0 1))
    (hd01 : ∀ t ∈ Set.Ioo 0 1, HasDerivAt f0 (f1 t) t)
    (hd12 : ∀ t ∈ Set.Ioo 0 1, HasDerivAt f1 (f2 t) t)
    (hd23 : ∀ t ∈ Set.Ioo 0 1, HasDerivAt f2 (f3 t) t)
    (hd34 : ∀ t ∈ Set.Ioo 0 1, HasDerivAt f3 (f4 t) t)
    (hi4 : IntervalIntegrable f4 volume 0 1) :
    trapezoidal_error f0 N 0 1 = (f1 1-f1 0)/(12*(N:ℝ)^2)-
      (1/24:ℝ)*(∫ t in 0..1,
        ((Int.fract ((N:ℝ)*t))^2*(1-Int.fract ((N:ℝ)*t))^2/(N:ℝ)^4)*f4 t) := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  let a : ℕ → ℝ := fun i => (i:ℝ)/N
  let K : ℝ → ℝ := fun t =>
    ((Int.fract ((N:ℝ)*t))^2*(1-Int.fract ((N:ℝ)*t))^2/(N:ℝ)^4)*f4 t
  have ha (i : ℕ) (hi : i ≤ N) : a i ∈ Set.Icc 0 1 := by
    try dsimp only [a,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    constructor
    · positivity
    · exact (div_le_one hN0).mpr (by exact_mod_cast hi)
  have hstep (i : ℕ) : a (i+1)-a i=(1:ℝ)/N := by try dsimp only [a,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; push_cast; ring
  have ham (i : ℕ) : a i ≤ a (i+1) := by rw [← sub_nonneg,hstep]; positivity
  have hKc : Continuous (fun t : ℝ =>
      (Int.fract ((N:ℝ)*t))^2*(1-Int.fract ((N:ℝ)*t))^2/(N:ℝ)^4) :=
    (kernel_continuous.comp (by fun_prop)).div_const _
  have hKi : IntervalIntegrable K volume 0 1 := hi4.continuousOn_mul hKc.continuousOn
  have hint (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 1) (i : ℕ) (hi : i < N) :
      IntervalIntegrable f volume (a i) (a (i+1)) := by
    apply hf.mono _ le_rfl
    rw [Set.uIcc_of_le (ham i),Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc (ha i hi.le).1 (ha (i+1) (by omega)).2
  have he (i : ℕ) (hi : i ∈ range N) :
      trapezoidal_error f0 1 (a i) (a (i+1)) =
      ((1:ℝ)/N)^2/12*(f1 (a (i+1))-f1 (a i))-
        (1/24:ℝ)*(∫ t in a i..a (i+1), K t) := by
    have hi' := mem_range.mp hi
    have hs : Set.Icc (a i) (a (i+1)) ⊆ Set.Icc 0 1 := Icc_subset_Icc (ha i hi'.le).1 (ha (i+1) (by omega)).2
    have hso : Set.Ioo (a i) (a (i+1)) ⊆ Set.Ioo 0 1 := fun t ht =>
      ⟨lt_of_le_of_lt (ha i hi'.le).1 ht.1,lt_of_lt_of_le ht.2 (ha (i+1) (by omega)).2⟩
    have hh := local_error (a i) (a (i+1)) (ham i) f0 f1 f2 f3 f4
      (hc0.mono hs) (hc1.mono hs) (hc2.mono hs) (hc3.mono hs)
      (fun t ht => hd01 t (hso ht)) (fun t ht => hd12 t (hso ht))
      (fun t ht => hd23 t (hso ht)) (fun t ht => hd34 t (hso ht)) (hint f4 hi4 i hi')
    have heq : (∫ t in a i..a (i+1), (fun (a b t : ℝ) => (t-a)^2*(t-b)^2) (a i) (a (i+1)) t*f4 t)=
        ∫ t in a i..a (i+1), K t := by
      apply integral_congr
      intro t ht
      have ht' : t ∈ Set.Icc (a i) (a (i+1)) := by simpa only [Set.uIcc_of_le (ham i)] using ht
      try dsimp only [K,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
      congr 1
      convert uniform_cell_kernel N hN i t ht'.1 (by simpa [a,Nat.cast_add,Nat.cast_one] using ht'.2) using 1
      simp [a,Nat.cast_add,Nat.cast_one]
    rw [hstep,heq] at hh
    exact hh
  have hsum := Finset.sum_congr rfl he
  have hleft : (∑ i ∈ range N,trapezoidal_error f0 1 (a i) (a (i+1)))=
      trapezoidal_error f0 N 0 1 := by
    have hh := sum_trapezoidal_error_adjacent_intervals (f:=f0) (a:=0) (h:=(1:ℝ)/N) hN
      (by simpa [ne_of_gt hN0] using (hc0.intervalIntegrable_of_Icc (by norm_num : (0:ℝ)≤1) : IntervalIntegrable f0 volume 0 1))
    simpa [a,div_eq_mul_inv,Nat.cast_add,Nat.cast_one,ne_of_gt hN0] using hh
  have htel := telescope (fun i => f1 (a i)) N
  have haN : a N=1 := by try dsimp only [a,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; exact div_self (ne_of_gt hN0)
  have ha0 : a 0=0 := by simp [a]
  rw [haN,ha0] at htel
  have hright : (∑ i ∈ range N,∫ t in a i..a (i+1), K t)=∫ t in 0..1,K t := by
    rw [sum_integral_adjacent_intervals (fun i hi => hint K hKi i hi),haN,ha0]
  rw [hleft,sum_sub_distrib,←mul_sum,←mul_sum,htel,hright] at hsum
  try dsimp only [K,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq] at hsum
  rw [hsum]
  congr 1
  field_simp
  <;> ring

end TrapezoidFourth
end

namespace PowerSumCurvatureRegion
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
open OMA.S_mo_107534

set_option maxHeartbeats 2400000 in
lemma continuous_q : Continuous (fun (x : ℝ) => Int.fract x * (1 - Int.fract x)) := by
  let q := fun (x : ℝ) => Int.fract x * (1 - Int.fract x)
  change
    Continuous q
  have h : Continuous (fun t : ℝ => t*(1-t)) := by fun_prop
  simpa only [q,Function.comp_def] using h.continuousOn.comp_fract'' (by norm_num)

set_option maxHeartbeats 2400000 in
lemma bound_integral_mul (g h : ℝ → ℝ) (C : ℝ) (hg : IntervalIntegrable g volume 0 1)
    (hc : Continuous h) (hb : ∀ x, |h x| ≤ C) :
    |∫ x in (0:ℝ)..1, g x * h x| ≤ (∫ x in (0:ℝ)..1, |g x|) * C := by
  refine (abs_integral_le_integral_abs (by norm_num : (0:ℝ) ≤ 1)).trans ?_
  rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_mono_on (by norm_num) (hg.mul_continuousOn hc.continuousOn).abs
    (hg.abs.mul_const _) (fun x _ => by rw [abs_mul]; gcongr; exact hb x)

set_option maxHeartbeats 2400000 in
lemma contF (p A B C : ℝ) (hp : 0 < p) : ContinuousOn ((fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) p A B C) (Icc 0 1) := by
  let F := fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)
  change
    ContinuousOn (F p A B C) (Icc 0 1)
  exact (PowerSumRealEndpoint.continuousOn_log_polynomial p A B C hp).mono (fun _ h => h.1)

set_option maxHeartbeats 2400000 in
lemma intF (p A B C : ℝ) (hp : -1 < p) : IntervalIntegrable ((fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) p A B C) volume 0 1 := by
  let F := fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)
  change
    IntervalIntegrable (F p A B C) volume 0 1
  exact PowerSumRealEndpoint.intervalIntegrable_log_polynomial p A B C hp

set_option maxHeartbeats 2400000 in
lemma derivF (p A B C t : ℝ) (ht : 0 < t) :
    HasDerivAt ((fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) p A B C) ((fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) (p-1) (p*A) (2*A+p*B) (B+p*C) t) t := by
  let F := fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)
  change
    HasDerivAt (F p A B C) (F (p-1) (p*A) (2*A+p*B) (B+p*C) t) t
  exact PowerSumRealEndpoint.deriv_log_polynomial p A B C t ht

set_option maxHeartbeats 2400000 in
lemma integral_derivF (r A B C : ℝ) (hr : 0 < r) :
    (∫ t in (0:ℝ)..1, (fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) (r-1) (r*A) (2*A+r*B) (B+r*C) t) = C := by
  let F := fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)
  change
    (∫ t in (0:ℝ)..1, F (r-1) (r*A) (2*A+r*B) (B+r*C) t) = C
  have h := integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ) ≤ 1)
    (contF r A B C hr) (fun t ht => derivF r A B C t ht.1)
    (intF (r-1) _ _ _ (by linarith))
  simpa [F, Real.zero_rpow hr.ne'] using h

set_option maxHeartbeats 2400000 in
lemma integral_poly (p A B C : ℝ) (hp : -1 < p) :
    (∫ t in (0:ℝ)..1, (fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) p A B C t) = 2*A/(p+1)^3 - B/(p+1)^2 + C/(p+1) := by
  let F := fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)
  change
    (∫ t in (0:ℝ)..1, F p A B C t) = 2*A/(p+1)^3 - B/(p+1)^2 + C/(p+1)
  let r := p+1
  have hr : 0 < r := by dsimp [r]; linarith
  let a := A/r
  let b := (B-2*a)/r
  let c := (C-b)/r
  have h := integral_derivF r a b c hr
  have e₁ : r*a=A := by dsimp [a]; field_simp
  have e₂ : 2*a+r*b=B := by dsimp [b]; field_simp <;> ring
  have e₃ : b+r*c=C := by dsimp [c]; field_simp <;> ring
  rw [show r-1=p by dsimp [r]; ring,e₁,e₂,e₃] at h
  rw [h]
  change c = 2*A/r^3-B/r^2+C/r
  dsimp [c,b,a]
  field_simp <;> ring

set_option maxHeartbeats 2400000 in
lemma exact_cancellation (a t u v w : ℝ) :
    2*(a+t*u)*(a^2+t*v)^2-((a+t*u)^2-t/4)*(2*a^3+t*w)
      = t * (fun (a t u v w : ℝ) => -2*a^4*u + 4*a^3*v - a^2*w + a^3/2 + t*(4*a^2*u*v + 2*a*v^2 - 2*a^3*u^2 - 2*a*u*w + w/4) + t^2*(2*u*v^2-u^2*w)) a t u v w := by
  let remainderPoly := fun (a t u v w : ℝ) => -2*a^4*u + 4*a^3*v - a^2*w + a^3/2 + t*(4*a^2*u*v + 2*a*v^2 - 2*a^3*u^2 - 2*a*u*w + w/4) + t^2*(2*u*v^2-u^2*w)
  change
    2*(a+t*u)*(a^2+t*v)^2-((a+t*u)^2-t/4)*(2*a^3+t*w)
          = t * remainderPoly a t u v w
  unfold remainderPoly
  ring

set_option maxHeartbeats 2400000 in
lemma sum_one (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, f k) = ∑ k ∈ range n, f (k+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), sum_range_succ, ih]

set_option maxHeartbeats 2400000 in
lemma raw_grid (n : ℕ) (p A B C : ℝ) :
    (fun (n : ℕ) (p A B C : ℝ) => ∑ k ∈ Icc 1 n, Real.exp (p*(Real.log k - Real.log ((n:ℝ)+1))) * (A*(Real.log ((n:ℝ)+1)-Real.log k)^2 - B*(Real.log ((n:ℝ)+1)-Real.log k) + C)) n p A B C = ∑ k ∈ Finset.Icc 1 n, (fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) p A B C ((k:ℝ)/((n:ℝ)+1)) := by
  let F := fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)
  let raw := fun (n : ℕ) (p A B C : ℝ) => ∑ k ∈ Icc 1 n, Real.exp (p*(Real.log k - Real.log ((n:ℝ)+1))) * (A*(Real.log ((n:ℝ)+1)-Real.log k)^2 - B*(Real.log ((n:ℝ)+1)-Real.log k) + C)
  change
    raw n p A B C = ∑ k ∈ Finset.Icc 1 n, F p A B C ((k:ℝ)/((n:ℝ)+1))
  apply sum_congr rfl
  intro k hk
  have hk' : 0 < k := (mem_Icc.mp hk).1
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk'
  have hn0 : 0 < (n:ℝ)+1 := by positivity
  dsimp only [F]
  rw [Real.rpow_def_of_pos (div_pos hk0 hn0), Real.log_div hk0.ne' hn0.ne',
    mul_comm (Real.log _ - _) p]
  ring

set_option maxHeartbeats 2400000 in
lemma grid_trap (n : ℕ) (p A B C : ℝ) (hp : 0<p) :
    ((n:ℝ)+1) * trapezoidal_integral ((fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) p A B C) (n+1) 0 1 = C/2 + (fun (n : ℕ) (p A B C : ℝ) => ∑ k ∈ Icc 1 n, Real.exp (p*(Real.log k - Real.log ((n:ℝ)+1))) * (A*(Real.log ((n:ℝ)+1)-Real.log k)^2 - B*(Real.log ((n:ℝ)+1)-Real.log k) + C)) n p A B C := by
  let F := fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)
  let raw := fun (n : ℕ) (p A B C : ℝ) => ∑ k ∈ Icc 1 n, Real.exp (p*(Real.log k - Real.log ((n:ℝ)+1))) * (A*(Real.log ((n:ℝ)+1)-Real.log k)^2 - B*(Real.log ((n:ℝ)+1)-Real.log k) + C)
  change
    ((n:ℝ)+1) * trapezoidal_integral (F p A B C) (n+1) 0 1 = C/2 + raw n p A B C
  have gr : raw n p A B C = ∑ k ∈ Finset.Icc 1 n, F p A B C ((k:ℝ)/((n:ℝ)+1)) := raw_grid n p A B C
  rw [gr, sum_one]
  have h0 : F p A B C 0 = 0 := by simp [F, Real.zero_rpow hp.ne']
  have h1 : F p A B C 1 = C := by simp [F]
  simp only [trapezoidal_integral, Nat.cast_add, Nat.cast_one, h0, h1, sub_zero, zero_add,
    mul_one, Nat.add_sub_cancel]
  field_simp

set_option maxHeartbeats 2400000 in
lemma second_formula (n : ℕ) (hn : 1 ≤ n) (p : ℝ) :
    deriv (deriv ((fun (n : ℕ) (p : ℝ) => Real.log (powerSum (n+1) p / powerSum n p)) n)) p =
      ((1+2*(fun (n : ℕ) (p A B C : ℝ) => ∑ k ∈ Icc 1 n, Real.exp (p*(Real.log k - Real.log ((n:ℝ)+1))) * (A*(Real.log ((n:ℝ)+1)-Real.log k)^2 - B*(Real.log ((n:ℝ)+1)-Real.log k) + C)) n p 0 0 1)*((fun (n : ℕ) (p A B C : ℝ) => ∑ k ∈ Icc 1 n, Real.exp (p*(Real.log k - Real.log ((n:ℝ)+1))) * (A*(Real.log ((n:ℝ)+1)-Real.log k)^2 - B*(Real.log ((n:ℝ)+1)-Real.log k) + C)) n p 0 (-1) 0)^2
        - (fun (n : ℕ) (p A B C : ℝ) => ∑ k ∈ Icc 1 n, Real.exp (p*(Real.log k - Real.log ((n:ℝ)+1))) * (A*(Real.log ((n:ℝ)+1)-Real.log k)^2 - B*(Real.log ((n:ℝ)+1)-Real.log k) + C)) n p 0 0 1*(1+(fun (n : ℕ) (p A B C : ℝ) => ∑ k ∈ Icc 1 n, Real.exp (p*(Real.log k - Real.log ((n:ℝ)+1))) * (A*(Real.log ((n:ℝ)+1)-Real.log k)^2 - B*(Real.log ((n:ℝ)+1)-Real.log k) + C)) n p 0 0 1)*(fun (n : ℕ) (p A B C : ℝ) => ∑ k ∈ Icc 1 n, Real.exp (p*(Real.log k - Real.log ((n:ℝ)+1))) * (A*(Real.log ((n:ℝ)+1)-Real.log k)^2 - B*(Real.log ((n:ℝ)+1)-Real.log k) + C)) n p 1 0 0) /
      (((fun (n : ℕ) (p A B C : ℝ) => ∑ k ∈ Icc 1 n, Real.exp (p*(Real.log k - Real.log ((n:ℝ)+1))) * (A*(Real.log ((n:ℝ)+1)-Real.log k)^2 - B*(Real.log ((n:ℝ)+1)-Real.log k) + C)) n p 0 0 1)^2 * ((fun (n : ℕ) (p A B C : ℝ) => ∑ k ∈ Icc 1 n, Real.exp (p*(Real.log k - Real.log ((n:ℝ)+1))) * (A*(Real.log ((n:ℝ)+1)-Real.log k)^2 - B*(Real.log ((n:ℝ)+1)-Real.log k) + C)) n p 0 0 1+1)^2) := by
  let raw := fun (n : ℕ) (p A B C : ℝ) => ∑ k ∈ Icc 1 n, Real.exp (p*(Real.log k - Real.log ((n:ℝ)+1))) * (A*(Real.log ((n:ℝ)+1)-Real.log k)^2 - B*(Real.log ((n:ℝ)+1)-Real.log k) + C)
  let ratioLog := fun (n : ℕ) (p : ℝ) => Real.log (powerSum (n+1) p / powerSum n p)
  change
    deriv (deriv (ratioLog n)) p =
          ((1+2*raw n p 0 0 1)*(raw n p 0 (-1) 0)^2
            - raw n p 0 0 1*(1+raw n p 0 0 1)*raw n p 1 0 0) /
          ((raw n p 0 0 1)^2 * (raw n p 0 0 1+1)^2)
  have e : ratioLog n = _ := PowerSumTail.log_power_ratio_eq n hn
  rw [e]
  have d := fun x => (PowerSumTail.hasDerivAt_log_gap_quotient n hn x).deriv
  rw [funext d]
  simpa [raw] using (PowerSumTail.hasDerivAt_dlog_gap_quotient n hn p).deriv

set_option maxHeartbeats 2400000 in
lemma reconstruct (n : ℕ) (p A B C L : ℝ) (hp : 0<p)
    (hL : (∫ x in (0:ℝ)..1, (fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) p A B C x) = L) :
    L + (1/((n:ℝ)+1)^2) * (fun (n : ℕ) (p A B C : ℝ) => ((n:ℝ)+1)^2 * trapezoidal_error ((fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) p A B C) (n+1) 0 1) n p A B C =
      (C/2 + (fun (n : ℕ) (p A B C : ℝ) => ∑ k ∈ Icc 1 n, Real.exp (p*(Real.log k - Real.log ((n:ℝ)+1))) * (A*(Real.log ((n:ℝ)+1)-Real.log k)^2 - B*(Real.log ((n:ℝ)+1)-Real.log k) + C)) n p A B C)/((n:ℝ)+1) := by
  let F := fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)
  let eA := fun (n : ℕ) (p A B C : ℝ) => ((n:ℝ)+1)^2 * trapezoidal_error (F p A B C) (n+1) 0 1
  let raw := fun (n : ℕ) (p A B C : ℝ) => ∑ k ∈ Icc 1 n, Real.exp (p*(Real.log k - Real.log ((n:ℝ)+1))) * (A*(Real.log ((n:ℝ)+1)-Real.log k)^2 - B*(Real.log ((n:ℝ)+1)-Real.log k) + C)
  change
    L + (1/((n:ℝ)+1)^2) * eA n p A B C =
          (C/2 + raw n p A B C)/((n:ℝ)+1)
  have h : ((n:ℝ)+1)*trapezoidal_integral (F p A B C) (n+1) 0 1 = C/2 + raw n p A B C := grid_trap n p A B C hp
  change (∫ x in (0:ℝ)..1, F p A B C x) = L at hL
  unfold eA trapezoidal_error
  rw [hL, ←h]
  field_simp <;> ring

set_option maxHeartbeats 2400000 in
lemma scaled_formula (N S V W a u v w : ℝ) (hn : 0<N) (hs : 0<S)
    (hA : a + (1/N^2)*u = (S+1/2)/N)
    (hB : a^2 + (1/N^2)*v = V/N)
    (hC : 2*a^3 + (1/N^2)*w = W/N) :
    N^3*(((1+2*S)*V^2-S*(1+S)*W)/(S^2*(S+1)^2)) =
    (fun (a t u v w : ℝ) => -2*a^4*u + 4*a^3*v - a^2*w + a^3/2 + t*(4*a^2*u*v + 2*a*v^2 - 2*a^3*u^2 - 2*a*u*w + w/4) + t^2*(2*u*v^2-u^2*w)) a (1/N^2) u v w / ((a+(1/N^2)*u)^2 - (1/N^2)/4)^2 := by
  let remainderPoly := fun (a t u v w : ℝ) => -2*a^4*u + 4*a^3*v - a^2*w + a^3/2 + t*(4*a^2*u*v + 2*a*v^2 - 2*a^3*u^2 - 2*a*u*w + w/4) + t^2*(2*u*v^2-u^2*w)
  change
    N^3*(((1+2*S)*V^2-S*(1+S)*W)/(S^2*(S+1)^2)) =
        remainderPoly a (1/N^2) u v w / ((a+(1/N^2)*u)^2 - (1/N^2)/4)^2
  let t := 1/N^2
  have moment := exact_cancellation a t u v w
  change 2*(a+(1/N^2)*u)*(a^2+(1/N^2)*v)^2 -
    ((a+(1/N^2)*u)^2-(1/N^2)/4)*(2*a^3+(1/N^2)*w) =
    (1/N^2)*remainderPoly a (1/N^2) u v w at moment
  rw [hA,hB,hC] at moment
  have d : ((S+1/2)/N)^2-(1/N^2)/4 = S*(S+1)/N^2 := by field_simp; ring
  rw [d] at moment
  rw [hA,d]
  have hs' : S+1 ≠ 0 := by positivity
  field_simp [hn.ne',hs.ne',hs'] at moment ⊢
  linear_combination moment

set_option maxHeartbeats 2400000 in
lemma fourth_error (n : ℕ) (p A B C : ℝ) (hp : 3<p) :
    |(fun (n : ℕ) (p A B C : ℝ) => ((n:ℝ)+1)^2 * trapezoidal_error ((fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) p A B C) (n+1) 0 1) n p A B C - (B+p*C)/12| ≤ (∫ t in (0:ℝ)..1, |(fun (p A B C : ℝ) => (fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) (p-4) ((fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)) p*A) ((fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)) p*B+2*(fun (p : ℝ) => (p-1)*(p-2)*(p-3) + p*(p-2)*(p-3) + p*(p-1)*(p-3) + p*(p-1)*(p-2)) p*A) ((fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)) p*C+(fun (p : ℝ) => (p-1)*(p-2)*(p-3) + p*(p-2)*(p-3) + p*(p-1)*(p-3) + p*(p-1)*(p-2)) p*B+(fun (p : ℝ) => 2*((p-2)*(p-3)+(p-1)*(p-3)+(p-1)*(p-2)+p*(p-3)+p*(p-2)+p*(p-1))) p*A)) p A B C t|)/(384*((n:ℝ)+1)^2) := by
  let q := fun (x : ℝ) => Int.fract x * (1 - Int.fract x)
  let F := fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)
  let eA := fun (n : ℕ) (p A B C : ℝ) => ((n:ℝ)+1)^2 * trapezoidal_error (F p A B C) (n+1) 0 1
  let prod4 := fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)
  let prod4' := fun (p : ℝ) => (p-1)*(p-2)*(p-3) + p*(p-2)*(p-3) + p*(p-1)*(p-3) + p*(p-1)*(p-2)
  let prod4'' := fun (p : ℝ) => 2*((p-2)*(p-3)+(p-1)*(p-3)+(p-1)*(p-2)+p*(p-3)+p*(p-2)+p*(p-1))
  let fourthF := fun (p A B C : ℝ) => F (p-4) (prod4 p*A) (prod4 p*B+2*prod4' p*A) (prod4 p*C+prod4' p*B+prod4'' p*A)
  change
    |eA n p A B C - (B+p*C)/12| ≤ (∫ t in (0:ℝ)..1, |fourthF p A B C t|)/(384*((n:ℝ)+1)^2)
  let N := n+1
  have hN : 0<N := Nat.succ_pos n
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hNN : (N:ℝ) = (n:ℝ)+1 := by simp [N]
  let a1 := (p)*A
  let b1 := 2*A+(p)*B
  let c1 := B+(p)*C
  let a2 := (p-1)*a1
  let b2 := 2*a1+(p-1)*b1
  let c2 := b1+(p-1)*c1
  let a3 := (p-1-1)*a2
  let b3 := 2*a2+(p-1-1)*b2
  let c3 := b2+(p-1-1)*c2
  let a4 := (p-1-1-1)*a3
  let b4 := 2*a3+(p-1-1-1)*b3
  let c4 := b3+(p-1-1-1)*c3
  have h := TrapezoidFourth.composite_error N hN (F p A B C)
    (F (p-1) a1 b1 c1) (F (p-1-1) a2 b2 c2) (F (p-1-1-1) a3 b3 c3) (F (p-1-1-1-1) a4 b4 c4)
    (contF _ _ _ _ (by linarith)) (contF _ _ _ _ (by linarith)) (contF _ _ _ _ (by linarith))
    (contF _ _ _ _ (by linarith)) (fun x hx => derivF _ _ _ _ x hx.1)
    (fun x hx => derivF _ _ _ _ x hx.1) (fun x hx => derivF _ _ _ _ x hx.1)
    (fun x hx => derivF _ _ _ _ x hx.1) (intF _ _ _ _ (by linarith))
  have h4 : F (p-1-1-1-1) a4 b4 c4 = fourthF p A B C := by
    funext t
    dsimp [F, fourthF, prod4, prod4', prod4'', a4,b4,c4,a3,b3,c3,a2,b2,c2,a1,b1,c1]
    rw [show p-1-1-1-1=p-4 by ring]
    ring
  rw [h4] at h
  have h0 : F (p-1) a1 b1 c1 0 = 0 := by simp [F, Real.zero_rpow (by linarith : p-1 ≠ 0)]
  have h1 : F (p-1) a1 b1 c1 1 = B+p*C := by simp [F,c1]
  rw [h0,h1,sub_zero] at h
  let K := fun t : ℝ => (q ((N:ℝ)*t))^2
  have ck : Continuous K := (continuous_q.comp (continuous_const.mul continuous_id)).pow 2
  have bk (x : ℝ) : |K x|≤1/16 := by
    let z := Int.fract ((N:ℝ)*x)
    have h0 := Int.fract_nonneg ((N:ℝ)*x)
    have h1 := Int.fract_lt_one ((N:ℝ)*x)
    have hn : 0 ≤ z*(1-z) := mul_nonneg h0 (sub_nonneg.mpr h1.le)
    have hu : z*(1-z) ≤ 1/4 := by nlinarith [sq_nonneg (z-1/2)]
    change |(z*(1-z))^2| ≤ 1/16
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ hn hu 2).trans_eq (by norm_num)
  have hi : IntervalIntegrable (fourthF p A B C) volume 0 1 := intF _ _ _ _ (by linarith)
  have b := bound_integral_mul (fourthF p A B C) K (1/16) hi ck bk
  let J := ∫ t in (0:ℝ)..1, fourthF p A B C t*K t
  have he : (∫ t in (0:ℝ)..1,
      ((Int.fract ((N:ℝ)*t))^2*(1-Int.fract ((N:ℝ)*t))^2/(N:ℝ)^4)*fourthF p A B C t) =
      J/(N:ℝ)^4 := by
    dsimp [J]
    rw [←intervalIntegral.integral_div]
    apply integral_congr
    intro t _
    dsimp [K,q]
    ring
  rw [he] at h
  have e : eA n p A B C - (B+p*C)/12 = -J/(24*(N:ℝ)^2) := by
    unfold eA
    rw [←hNN, h]
    field_simp <;> ring
  rw [e, ←hNN, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 24*(N:ℝ)^2)]
  calc
    |J|/(24*(N:ℝ)^2) ≤ ((∫ t in (0:ℝ)..1, |fourthF p A B C t|)*(1/16))/(24*(N:ℝ)^2) :=
      div_le_div_of_nonneg_right b (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 2400000 in
lemma abs_poly_integral (r A B C U V W : ℝ) (hr : -1<r) (hA : |A|≤U) (hB : |B|≤V) (hC : |C|≤W) :
    (∫ t in (0:ℝ)..1, |(fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) r A B C t|) ≤ 2*U/(r+1)^3+V/(r+1)^2+W/(r+1) := by
  let F := fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)
  change
    (∫ t in (0:ℝ)..1, |F r A B C t|) ≤ 2*U/(r+1)^3+V/(r+1)^2+W/(r+1)
  have major : (∫ t in (0:ℝ)..1, |F r A B C t|) ≤ ∫ t in (0:ℝ)..1, F r U (-V) W t := by
    apply intervalIntegral.integral_mono_on (by norm_num) (intF _ _ _ _ hr).abs (intF _ _ _ _ hr)
    intro x hx
    have hlog := Real.log_nonpos hx.1 hx.2
    simp only [F,abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.1 r)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.1 r)
    calc
      _ ≤ |A*Real.log x^2| + |B*Real.log x| + |C| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |A| *Real.log x^2 + |B| *(-Real.log x)+|C| := by
        simp only [abs_mul, abs_of_nonneg (sq_nonneg (Real.log x)), abs_of_nonpos hlog]
      _ ≤ U*Real.log x^2 + V*(-Real.log x) + W := by gcongr <;> linarith
      _ = _ := by ring
  rw [integral_poly _ _ _ _ hr] at major
  convert major using 1 <;> ring

set_option maxHeartbeats 2400000 in
lemma rational_majorants (p : ℝ) (hp : 7/2 ≤ p) :
    (fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)) p/(p-3) ≤ 384*(p+1)^3 ∧
    (fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)) p/(p-3)^2+(fun (p : ℝ) => (p-1)*(p-2)*(p-3) + p*(p-2)*(p-3) + p*(p-1)*(p-3) + p*(p-1)*(p-2)) p/(p-3) ≤ 384*(p+1)^2 ∧
    2*(fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)) p/(p-3)^3+(2*(fun (p : ℝ) => (p-1)*(p-2)*(p-3) + p*(p-2)*(p-3) + p*(p-1)*(p-3) + p*(p-1)*(p-2)) p)/(p-3)^2+(fun (p : ℝ) => 2*((p-2)*(p-3)+(p-1)*(p-3)+(p-1)*(p-2)+p*(p-3)+p*(p-2)+p*(p-1))) p/(p-3) ≤ 384*(p+1) := by
  let prod4 := fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)
  let prod4' := fun (p : ℝ) => (p-1)*(p-2)*(p-3) + p*(p-2)*(p-3) + p*(p-1)*(p-3) + p*(p-1)*(p-2)
  let prod4'' := fun (p : ℝ) => 2*((p-2)*(p-3)+(p-1)*(p-3)+(p-1)*(p-2)+p*(p-3)+p*(p-2)+p*(p-1))
  change
    prod4 p/(p-3) ≤ 384*(p+1)^3 ∧
        prod4 p/(p-3)^2+prod4' p/(p-3) ≤ 384*(p+1)^2 ∧
        2*prod4 p/(p-3)^3+(2*prod4' p)/(p-3)^2+prod4'' p/(p-3) ≤ 384*(p+1)
  have h : 0 < p-3 := by linarith
  simp only [prod4,prod4',prod4'']
  refine ⟨?_,?_,?_⟩ <;> rw [←sub_nonneg] <;> field_simp
  all_goals obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le hp
  all_goals ring_nf; positivity

set_option maxHeartbeats 2400000 in
lemma moment_majorants (p : ℝ) (hp : 7/2 ≤ p) :
    (∫ t in (0:ℝ)..1, |(fun (p A B C : ℝ) => (fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) (p-4) ((fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)) p*A) ((fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)) p*B+2*(fun (p : ℝ) => (p-1)*(p-2)*(p-3) + p*(p-2)*(p-3) + p*(p-1)*(p-3) + p*(p-1)*(p-2)) p*A) ((fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)) p*C+(fun (p : ℝ) => (p-1)*(p-2)*(p-3) + p*(p-2)*(p-3) + p*(p-1)*(p-3) + p*(p-1)*(p-2)) p*B+(fun (p : ℝ) => 2*((p-2)*(p-3)+(p-1)*(p-3)+(p-1)*(p-2)+p*(p-3)+p*(p-2)+p*(p-1))) p*A)) p 0 0 1 t|) ≤ 384*(p+1)^3 ∧
    (∫ t in (0:ℝ)..1, |(fun (p A B C : ℝ) => (fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) (p-4) ((fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)) p*A) ((fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)) p*B+2*(fun (p : ℝ) => (p-1)*(p-2)*(p-3) + p*(p-2)*(p-3) + p*(p-1)*(p-3) + p*(p-1)*(p-2)) p*A) ((fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)) p*C+(fun (p : ℝ) => (p-1)*(p-2)*(p-3) + p*(p-2)*(p-3) + p*(p-1)*(p-3) + p*(p-1)*(p-2)) p*B+(fun (p : ℝ) => 2*((p-2)*(p-3)+(p-1)*(p-3)+(p-1)*(p-2)+p*(p-3)+p*(p-2)+p*(p-1))) p*A)) p 0 (-1) 0 t|) ≤ 384*(p+1)^2 ∧
    (∫ t in (0:ℝ)..1, |(fun (p A B C : ℝ) => (fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) (p-4) ((fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)) p*A) ((fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)) p*B+2*(fun (p : ℝ) => (p-1)*(p-2)*(p-3) + p*(p-2)*(p-3) + p*(p-1)*(p-3) + p*(p-1)*(p-2)) p*A) ((fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)) p*C+(fun (p : ℝ) => (p-1)*(p-2)*(p-3) + p*(p-2)*(p-3) + p*(p-1)*(p-3) + p*(p-1)*(p-2)) p*B+(fun (p : ℝ) => 2*((p-2)*(p-3)+(p-1)*(p-3)+(p-1)*(p-2)+p*(p-3)+p*(p-2)+p*(p-1))) p*A)) p 1 0 0 t|) ≤ 384*(p+1) := by
  let F := fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)
  let prod4 := fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)
  let prod4' := fun (p : ℝ) => (p-1)*(p-2)*(p-3) + p*(p-2)*(p-3) + p*(p-1)*(p-3) + p*(p-1)*(p-2)
  let prod4'' := fun (p : ℝ) => 2*((p-2)*(p-3)+(p-1)*(p-3)+(p-1)*(p-2)+p*(p-3)+p*(p-2)+p*(p-1))
  let fourthF := fun (p A B C : ℝ) => F (p-4) (prod4 p*A) (prod4 p*B+2*prod4' p*A) (prod4 p*C+prod4' p*B+prod4'' p*A)
  change
    (∫ t in (0:ℝ)..1, |fourthF p 0 0 1 t|) ≤ 384*(p+1)^3 ∧
        (∫ t in (0:ℝ)..1, |fourthF p 0 (-1) 0 t|) ≤ 384*(p+1)^2 ∧
        (∫ t in (0:ℝ)..1, |fourthF p 1 0 0 t|) ≤ 384*(p+1)
  have h1 : 0≤p-1 := by linarith
  have h2 : 0≤p-2 := by linarith
  have h3 : 0≤p-3 := by linarith
  have h0 : 0≤p := by linarith
  have hd : 0≤prod4 p := by unfold prod4; positivity
  have hD : 0≤prod4' p := by unfold prod4'; positivity
  have hDD : 0≤prod4'' p := by unfold prod4''; positivity
  have hr : -1<p-4 := by linarith
  have e : p-4+1=p-3 := by ring
  have ⟨mu,mv,mw⟩ := rational_majorants p hp
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ mu
    simpa [fourthF,F,prod4,prod4',prod4'',e] using abs_poly_integral (p-4) 0 0 (prod4 p) 0 0 (prod4 p) hr (by simp)
      (by simp) (by simp [abs_of_nonneg hd])
  · apply le_trans _ mv
    simpa [fourthF,F,prod4,prod4',prod4'',e] using abs_poly_integral (p-4) 0 (-prod4 p) (-prod4' p) 0 (prod4 p) (prod4' p)
      hr (by simp) (by simp [abs_of_nonneg hd]) (by simp [abs_of_nonneg hD])
  · apply le_trans _ mw
    simpa [fourthF,F,prod4,prod4',prod4'',e] using abs_poly_integral (p-4) (prod4 p) (2*prod4' p) (prod4'' p) (prod4 p)
      (2*prod4' p) (prod4'' p) hr (by simp [abs_of_nonneg hd]) (by rw [abs_of_nonneg (by positivity)])
      (by simp [abs_of_nonneg hDD])

set_option maxHeartbeats 2400000 in
lemma quantitative_moments (n : ℕ) (p : ℝ) (hp : 7/2 ≤ p) :
    |(fun (n : ℕ) (p A B C : ℝ) => ((n:ℝ)+1)^2 * trapezoidal_error ((fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) p A B C) (n+1) 0 1) n p 0 0 1 - p/12| ≤ (p+1)^3/((n:ℝ)+1)^2 ∧
    |(fun (n : ℕ) (p A B C : ℝ) => ((n:ℝ)+1)^2 * trapezoidal_error ((fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) p A B C) (n+1) 0 1) n p 0 (-1) 0 + 1/12| ≤ (p+1)^2/((n:ℝ)+1)^2 ∧
    |(fun (n : ℕ) (p A B C : ℝ) => ((n:ℝ)+1)^2 * trapezoidal_error ((fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)) p A B C) (n+1) 0 1) n p 1 0 0| ≤ (p+1)/((n:ℝ)+1)^2 := by
  let F := fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)
  let eA := fun (n : ℕ) (p A B C : ℝ) => ((n:ℝ)+1)^2 * trapezoidal_error (F p A B C) (n+1) 0 1
  let prod4 := fun (p : ℝ) => p*(p-1)*(p-2)*(p-3)
  let prod4' := fun (p : ℝ) => (p-1)*(p-2)*(p-3) + p*(p-2)*(p-3) + p*(p-1)*(p-3) + p*(p-1)*(p-2)
  let prod4'' := fun (p : ℝ) => 2*((p-2)*(p-3)+(p-1)*(p-3)+(p-1)*(p-2)+p*(p-3)+p*(p-2)+p*(p-1))
  let fourthF := fun (p A B C : ℝ) => F (p-4) (prod4 p*A) (prod4 p*B+2*prod4' p*A) (prod4 p*C+prod4' p*B+prod4'' p*A)
  change
    |eA n p 0 0 1 - p/12| ≤ (p+1)^3/((n:ℝ)+1)^2 ∧
        |eA n p 0 (-1) 0 + 1/12| ≤ (p+1)^2/((n:ℝ)+1)^2 ∧
        |eA n p 1 0 0| ≤ (p+1)/((n:ℝ)+1)^2
  have hp' : 3<p := by linarith
  have ⟨mu,mv,mw⟩ := moment_majorants p hp
  have aux (A B C U : ℝ) (h : (∫ t in (0:ℝ)..1, |fourthF p A B C t|) ≤ 384*U) :
      |eA n p A B C - (B+p*C)/12| ≤ U/((n:ℝ)+1)^2 := by
    apply (fourth_error n p A B C hp').trans
    calc
      _ ≤ 384*U/(384*((n:ℝ)+1)^2) := div_le_div_of_nonneg_right h (by positivity)
      _ = _ := by field_simp
  refine ⟨by simpa using aux 0 0 1 _ mu, ?_, by simpa using aux 1 0 0 _ mw⟩
  simpa [neg_div] using aux 0 (-1) 0 _ mv

set_option maxHeartbeats 2400000 in
lemma bounded_product {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
  rw [abs_mul]
  simpa using mul_le_mul hx hy (abs_nonneg _) (by norm_num : (0:ℝ)  ≤  1)

set_option maxHeartbeats 2400000 in
lemma normalized_positive (s ρ z U V W : ℝ) (hs : 4 ≤ s)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/128) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hU : |s*U-(s-1)/12| ≤ ρ) (hV : |s*(V+1/12)| ≤ ρ) (hW : |s*W| ≤ ρ) :
    0 < s*(-2*U+4*V-W+1/2) + ρ*(4*U*V+2*V^2-2*U^2-2*U*W+W/4)
      + ρ*z*(2*U*V^2-U^2*W) := by
  obtain ⟨ul,uu⟩ := abs_le.mp hU
  obtain ⟨vl,vu⟩ := abs_le.mp hV
  obtain ⟨wl,wu⟩ := abs_le.mp hW
  have hbase : 1/6-7*ρ  ≤  s*(-2*U+4*V-W+1/2) := by nlinarith
  have hs0 : 0 < s := by linarith
  have bound (x : ℝ) (lo : -s  ≤  s*x) (hi : s*x  ≤  s) : |x| ≤ 1 := by
    rw [abs_le]
    exact ⟨(mul_le_mul_iff_right₀ hs0).mp (by nlinarith), (mul_le_mul_iff_right₀ hs0).mp (by nlinarith)⟩
  have hbu := bound U (by nlinarith) (by nlinarith)
  have hbv := bound V (by nlinarith) (by nlinarith)
  have hbw := bound W (by nlinarith) (by nlinarith)
  have hU2 : |U^2| ≤ 1 := by simpa [pow_two] using bounded_product hbu hbu
  have hV2 : |V^2| ≤ 1 := by simpa [pow_two] using bounded_product hbv hbv
  have hlin : -11  ≤  4*U*V+2*V^2-2*U^2-2*U*W+W/4 := by
    nlinarith [(abs_le.mp (bounded_product hbu hbv)).1, (abs_le.mp hU2).2,
      (abs_le.mp (bounded_product hbu hbw)).2, (abs_le.mp hbw).1, sq_nonneg V]
  have hquad : -3  ≤  2*U*V^2-U^2*W := by
    nlinarith [(abs_le.mp (bounded_product hbu hV2)).1, (abs_le.mp (bounded_product hU2 hbw)).2]
  have h₁ := mul_le_mul_of_nonneg_left hlin hr
  have h₂ := mul_le_mul_of_nonneg_left hquad (mul_nonneg hr hz)
  have hzρ : ρ*z  ≤  ρ := mul_le_of_le_one_right hr hz'
  nlinarith

set_option maxHeartbeats 2400000 in
lemma positive_remainder (N s u v w : ℝ) (hN : 0 < N) (hs : 4 ≤ s) (hR : 128*s^3 ≤ N^2)
    (hU : |u-(s-1)/12| ≤ s^3/N^2) (hV : |v+1/12| ≤ s^2/N^2) (hW : |w| ≤ s/N^2) :
    0 < (fun (a t u v w : ℝ) => -2*a^4*u + 4*a^3*v - a^2*w + a^3/2 + t*(4*a^2*u*v + 2*a*v^2 - 2*a^3*u^2 - 2*a*u*w + w/4) + t^2*(2*u*v^2-u^2*w)) (1/s) (1/N^2) u v w := by
  let remainderPoly := fun (a t u v w : ℝ) => -2*a^4*u + 4*a^3*v - a^2*w + a^3/2 + t*(4*a^2*u*v + 2*a*v^2 - 2*a^3*u^2 - 2*a*u*w + w/4) + t^2*(2*u*v^2-u^2*w)
  change
    0 < remainderPoly (1/s) (1/N^2) u v w
  let ρ := s^3/N^2
  let z := s^2/N^2
  have hs0 : 0 < s := by linarith
  have hr : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hr' : ρ ≤ 1/128 := by apply (div_le_iff₀ (sq_pos_of_pos hN)).mpr; linarith
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : z ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hN)).mpr
    nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ s-1 by linarith)]
  have hU' : |s*(u/s)-(s-1)/12| ≤ ρ := by rw [show s*(u/s)=u by field_simp]; exact hU
  have hV' : |s*(v+1/12)| ≤ ρ := by
    rw [abs_mul,abs_of_pos hs0]
    exact (mul_le_mul_of_nonneg_left hV hs0.le).trans_eq (by dsimp [ρ]; ring)
  have hW' : |s*(s*w)| ≤ ρ := by
    rw [abs_mul,abs_mul,abs_of_pos hs0]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hs0.le) hs0.le).trans_eq
      (by dsimp [ρ]; ring)
  have H := normalized_positive s ρ z (u/s) v (s*w) hs hr hr' hz hz' hU' hV' hW'
  have e : s*(-2*(u/s)+4*v-s*w+1/2) + ρ*(4*(u/s)*v+2*v^2-2*(u/s)^2-2*(u/s)*(s*w)+(s*w)/4)
      + ρ*z*(2*(u/s)*v^2-(u/s)^2*(s*w)) = s^4*remainderPoly (1/s) (1/N^2) u v w := by
    dsimp [ρ,z,remainderPoly]
    field_simp <;> ring
  rw [e] at H
  exact pos_of_mul_pos_right H (by positivity)

set_option maxHeartbeats 2400000 in
theorem effective_curvature (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp : 7/2 ≤ p)
    (hR : 128*(p+1)^3 ≤ ((n:ℝ)+1)^2) :
    0 < deriv (deriv ((fun (n : ℕ) (p : ℝ) => Real.log (powerSum (n+1) p / powerSum n p)) n)) p := by
  let F := fun (p A B C t : ℝ) => t^p*(A*Real.log t^2+B*Real.log t+C)
  let remainderPoly := fun (a t u v w : ℝ) => -2*a^4*u + 4*a^3*v - a^2*w + a^3/2 + t*(4*a^2*u*v + 2*a*v^2 - 2*a^3*u^2 - 2*a*u*w + w/4) + t^2*(2*u*v^2-u^2*w)
  let eA := fun (n : ℕ) (p A B C : ℝ) => ((n:ℝ)+1)^2 * trapezoidal_error (F p A B C) (n+1) 0 1
  let raw := fun (n : ℕ) (p A B C : ℝ) => ∑ k ∈ Icc 1 n, Real.exp (p*(Real.log k - Real.log ((n:ℝ)+1))) * (A*(Real.log ((n:ℝ)+1)-Real.log k)^2 - B*(Real.log ((n:ℝ)+1)-Real.log k) + C)
  let ratioLog := fun (n : ℕ) (p : ℝ) => Real.log (powerSum (n+1) p / powerSum n p)
  change
    0 < deriv (deriv (ratioLog n)) p
  let N := (n:ℝ)+1
  let a := 1/(p+1)
  let u := eA n p 0 0 1
  let v := eA n p 0 (-1) 0
  let w := eA n p 1 0 0
  let S := raw n p 0 0 1
  let V := raw n p 0 (-1) 0
  let W := raw n p 1 0 0
  have hN : 0 < N := by dsimp [N]; positivity
  have hS : 0 < S := by simpa [S,raw] using PowerSumTail.gap_sum_pos n hn p
  have ⟨hU,hV,hW⟩ := quantitative_moments n p hp
  change |u-p/12| ≤ (p+1)^3/N^2 at hU
  have hpos : 0 < remainderPoly a (1/N^2) u v w :=
    positive_remainder N (p+1) u v w hN (by linarith) hR (by simpa using hU) hV hW
  have H (A B C : ℝ) := integral_poly p A B C (by linarith)
  have hA : a+(1/N^2)*u=(S+1/2)/N := by
    have h := reconstruct n p 0 0 1 a (by linarith) (by simpa [a] using H 0 0 1)
    change a+(1/N^2)*u=(1/2+S)/N at h
    simpa only [add_comm (1/2:ℝ) S] using h
  have hB : a^2+(1/N^2)*v=V/N := by
    have h := reconstruct n p 0 (-1) 0 (a^2) (by linarith) (by simpa [a,div_pow,div_eq_mul_inv] using H 0 (-1) 0)
    change a^2+(1/N^2)*v=(0/2+V)/N at h
    simpa only [zero_div,zero_add] using h
  have hC : 2*a^3+(1/N^2)*w=W/N := by
    have h := reconstruct n p 1 0 0 (2*a^3) (by linarith) (by simpa [a,div_pow,div_eq_mul_inv] using H 1 0 0)
    change 2*a^3+(1/N^2)*w=(0/2+W)/N at h
    simpa only [zero_div,zero_add] using h
  have hden : (a+(1/N^2)*u)^2 -(1/N^2)/4 = S*(S+1)/N^2 := by rw [hA]; field_simp; ring
  have hden' : 0 < (a+(1/N^2)*u)^2 -(1/N^2)/4 := by rw [hden]; positivity
  have h := scaled_formula N S V W a u v w hN hS hA hB hC
  have h' := div_pos hpos (sq_pos_of_pos hden')
  rw [←h] at h'
  rw [second_formula n hn p]
  exact pos_of_mul_pos_right h' (by positivity)

end PowerSumCurvatureRegion

namespace OMA.R_mo_107534_R3

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
  let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1)))
  let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
  let S := ∑ k ∈ Finset.Icc 1 n, w k
  0 ≤ (1 + 2 * S) * (∑ k ∈ Finset.Icc 1 n, w k * g k) ^ 2 -
    S * (1 + S) * (∑ k ∈ Finset.Icc 1 n, w k * g k ^ 2)

def H2 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ x : ℝ, 1 < x → x < 7/2 →
  let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1)))
  let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
  let S := ∑ k ∈ Finset.Icc 1 n, w k
  0 ≤ (1 + 2 * S) * (∑ k ∈ Finset.Icc 1 n, w k * g k) ^ 2 -
    S * (1 + S) * (∑ k ∈ Finset.Icc 1 n, w k * g k ^ 2)

def H3 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ x : ℝ, 7/2 ≤ x → x < 4*((n:ℝ)+2) →
    ((n:ℝ)+1)^2 < 128*(x+1)^3 →
  let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1)))
  let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
  let S := ∑ k ∈ Finset.Icc 1 n, w k
  0 ≤ (1 + 2 * S) * (∑ k ∈ Finset.Icc 1 n, w k * g k) ^ 2 -
    S * (1 + S) * (∑ k ∈ Finset.Icc 1 n, w k * g k ^ 2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_107534.main := by
  intro h1 h2 h3 n hn
  apply PowerSumTail.convex_log_ratio_of_moments n (by omega)
  intro x
  by_cases hn2 : n=2
  · subst n
    simpa only [Nat.cast_ofNat, show (2:ℝ)+1=3 by norm_num] using PowerSumTwo.exp_gap_moment_two x
  by_cases hn3 : n=3
  · subst n
    simpa only [Nat.cast_ofNat, show (3:ℝ)+1=4 by norm_num] using PowerSumThreeSmall.exp_gap_moment_three x
  have hn4 : 4 ≤ n := by omega
  by_cases hxn : x ≤ 0
  · exact PowerSumOrder.exp_gap_moment_nonpositive n (by omega) x hxn
  by_cases hxl : 4*((n:ℝ)+2) ≤ x
  · exact PowerSumTailFour.exp_gap_moment_tail_four n hn4 x hxl
  by_cases hx1 : x ≤ 1
  · exact h1 n hn4 x (by linarith) hx1
  by_cases hx2 : x < 7/2
  · exact h2 n hn4 x (by linarith) hx2
  by_cases hw : ((n:ℝ)+1)^2 < 128*(x+1)^3
  · exact h3 n hn4 x (by linarith) (by linarith) hw
  have he := PowerSumCurvatureRegion.effective_curvature n (by omega) x (le_of_not_gt hx2) (le_of_not_gt hw)
  have hf := PowerSumCurvatureRegion.second_formula n (by omega) x
  rw [hf] at he
  dsimp only at he ⊢
  simp only [zero_mul, sub_zero, zero_sub, add_zero, zero_add, mul_one, one_mul, neg_one_mul, neg_neg] at he
  apply le_of_not_gt
  intro hneg
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hneg.le (by positivity))) he

end OMA.R_mo_107534_R3
