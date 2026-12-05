import OMAStatements.S_mo_107534

/-!
An analytic reduction of power-sum ratio log-convexity. This file proves all
nonpositive exponents, all real exponents for n = 2 or 3, all nonnegative
exponents for n = 4 or 5, exponent 2 for every n, the uniform interval
99/25 <= x <= 4, and the tail x >= 4*(n+2).

H1 remains the exact original strip 0 <= x <= 1 for n >= 4, so existing
checked H1 proofs retain their target. H2-H4 are the intervening upper strips
for n >= 6. Auxiliary analytic functions are expanded throughout.
Credit: @matteson.
-/

namespace OMA.R_mo_107534_R2

/-- The remaining positive strip below exponent one. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
  let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1)))
  let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
  let S := ∑ k ∈ Finset.Icc 1 n, w k
  0 ≤ (1 + 2 * S) * (∑ k ∈ Finset.Icc 1 n, w k * g k) ^ 2 -
    S * (1 + S) * (∑ k ∈ Finset.Icc 1 n, w k * g k ^ 2)

/-- The remaining strip between exponents one and two for n at least six. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → ∀ x : ℝ, 1 ≤ x → x < 2 →
  let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1)))
  let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
  let S := ∑ k ∈ Finset.Icc 1 n, w k
  0 ≤ (1 + 2 * S) * (∑ k ∈ Finset.Icc 1 n, w k * g k) ^ 2 -
    S * (1 + S) * (∑ k ∈ Finset.Icc 1 n, w k * g k ^ 2)

/-- The remaining strip above exponent two and below the checked near-four interval. -/
def H3 : Prop := ∀ n : ℕ, 6 ≤ n → ∀ x : ℝ, 2 < x → x < 99/25 →
  let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1)))
  let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
  let S := ∑ k ∈ Finset.Icc 1 n, w k
  0 ≤ (1 + 2 * S) * (∑ k ∈ Finset.Icc 1 n, w k * g k) ^ 2 -
    S * (1 + S) * (∑ k ∈ Finset.Icc 1 n, w k * g k ^ 2)

/-- The remaining strip above exponent four and below the checked linear tail. -/
def H4 : Prop := ∀ n : ℕ, 6 ≤ n → ∀ x : ℝ, 4 < x → x < 4*((n : ℝ)+2) →
  let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1)))
  let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
  let S := ∑ k ∈ Finset.Icc 1 n, w k
  0 ≤ (1 + 2 * S) * (∑ k ∈ Finset.Icc 1 n, w k * g k) ^ 2 -
    S * (1 + S) * (∑ k ∈ Finset.Icc 1 n, w k * g k ^ 2)

end OMA.R_mo_107534_R2

open Finset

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
namespace PowerSumLinear
open Finset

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


lemma convex_sum_step_on (n : ℕ) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioc 0 (((n:ℝ)+1)/(n+2))) f) :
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
    have hknNat : k ≤ n := (mem_Icc.mp hk).2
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

lemma geometric_half_bound (n : ℕ) :
    ∑ k ∈ Icc 1 n, (1/2:ℝ)^(n+1-k) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    have he : (∑ k ∈ Icc 1 n, (1/2:ℝ)^(n+1+1-k)) =
        (1/2:ℝ)*(∑ k ∈ Icc 1 n, (1/2:ℝ)^(n+1-k)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      have hk1 := (mem_Icc.mp hk).2
      rw [show n+1+1-k=(n+1-k)+1 by omega,pow_succ]
      ring
    rw [he]
    norm_num
    linarith

lemma log_gap_lower (n k : ℕ) (hk : k ∈ Icc 1 n) :
    ((n:ℝ)+1-k)/(n+1) ≤ Real.log ((n:ℝ)+1)-Real.log k := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
  have hn : 0 < (n:ℝ)+1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hk0 hn)
  rw [Real.log_div hk0.ne' hn.ne'] at h
  have he : ((n:ℝ)+1-k)/(n+1)=1-(k:ℝ)/(n+1) := by field_simp
  rw [he]
  linarith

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

lemma scaled_gap_sum_bound (n : ℕ) (x : ℝ) (hx : 2*((n:ℝ)+1) ≤ x) :
    x^2*(∑ k ∈ Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))*
      (Real.log ((n:ℝ)+1)-Real.log k)^2) ≤ 4 := by
  have hn0 : 0 < (n:ℝ)+1 := by positivity
  have hx0 : 0 ≤ x := by linarith
  have hs : x^2*(∑ k ∈ Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))*
      (Real.log ((n:ℝ)+1)-Real.log k)^2) ≤
      4*(∑ k ∈ Icc 1 n, (1/2:ℝ)^(n+1-k)) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro k hk
    have hk0 : 0 < (k:ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
    have hknNat : k ≤ n := (mem_Icc.mp hk).2
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast hknNat
    have hu : 0 ≤ Real.log ((n:ℝ)+1)-Real.log k :=
      sub_nonneg.mpr (Real.log_le_log hk0 (by linarith))
    have hp := scaled_gap_point_bound x (Real.log ((n:ℝ)+1)-Real.log k) hx0 hu
    have hq : Real.exp (-x*(Real.log ((n:ℝ)+1)-Real.log k)/2) ≤ (1/2:ℝ)^(n+1-k) := by
      have hu2 := log_gap_lower n k hk
      have he1 : ((n:ℝ)+1-k) ≤ x*(Real.log ((n:ℝ)+1)-Real.log k)/2 := by
        have h := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ (n:ℝ)+1 by positivity)
        have ht := mul_le_mul_of_nonneg_right hx hu
        have hcancel : ((n:ℝ)+1)*(((n:ℝ)+1-k)/(n+1))=(n:ℝ)+1-k := by field_simp
        rw [hcancel] at h
        nlinarith only [h,ht]
      have he2 : Real.exp (-x*(Real.log ((n:ℝ)+1)-Real.log k)/2) ≤ Real.exp (-((n:ℝ)+1-k)) := by
        apply Real.exp_le_exp.mpr
        linarith
      have he3 : Real.exp (-((n:ℝ)+1-k)) = (Real.exp (-1))^(n+1-k) := by
        rw [← Real.exp_nat_mul]
        congr 1
        rw [Nat.cast_sub (by omega : k ≤ n+1),Nat.cast_add,Nat.cast_one]
        ring
      have he4 : Real.exp (-1) ≤ (1/2:ℝ) := by
        rw [Real.exp_neg]
        exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr
          (by linarith [Real.add_one_le_exp 1])
      exact he2.trans (he3 ▸ pow_le_pow_left₀ (Real.exp_nonneg _) he4 _)
    have he : x*(Real.log k-Real.log ((n:ℝ)+1)) = -x*(Real.log ((n:ℝ)+1)-Real.log k) := by ring
    rw [he]
    linarith
  have hg := geometric_half_bound n
  linarith

lemma scaled_gap_ratio_bound (n : ℕ) (x : ℝ) (hx : 2*((n:ℝ)+1) ≤ x) :
    x^2*((∑ k ∈ Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))*
      (Real.log ((n:ℝ)+1)-Real.log k)^2) /
      ((∑ k ∈ Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))))+(1/2:ℝ))) ≤ 8 := by
  have hs : 0 ≤ ∑ k ∈ Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))) :=
    sum_nonneg (fun _ _ => Real.exp_nonneg _)
  have hD : 0 < (∑ k ∈ Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))))+(1/2:ℝ) := by linarith
  rw [← mul_div_assoc,div_le_iff₀ hD]
  have ht := scaled_gap_sum_bound n x hx
  linarith

lemma convex_moment_difference_on (n : ℕ) (x E : ℝ)
    (hx : 6*((n:ℝ)+2) ≤ x) (hE0 : 0 ≤ E) (hE : x^2*E ≤ 8) :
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
      dsimp only [u]
      nlinarith only [hh,hprod]
    have hx12 : 12 ≤ x := by linarith
    have hx0 : 0≤x := by linarith
    have hy : 6≤x*u := by
      have hp := mul_le_mul_of_nonneg_left hulow hn2.le
      have hq := mul_le_mul_of_nonneg_right hx hu
      have he : ((n:ℝ)+2)*(1/((n:ℝ)+2))=1 := by field_simp
      rw [he] at hp
      nlinarith only [hp,hq]
    have hcoef : (11/12:ℝ)*x^2 ≤ x*(x-1) := by
      have hp := mul_nonneg hx0 (show 0≤x-12 by linarith)
      nlinarith only [hp]
    have hfirst := mul_le_mul_of_nonneg_right hcoef (sq_nonneg u)
    have hbound : x*(x-1)*E ≤ 8 := by
      have hp := mul_nonneg hx0 hE0
      nlinarith only [hp,hE]
    have hpoly : 0 ≤ (11/12:ℝ)*(x*u)^2-4*(x*u)-6 := by
      have hsq := sq_nonneg (x*u-6)
      nlinarith only [hsq,hy]
    apply mul_nonneg (Real.exp_nonneg _)
    dsimp only [u] at hfirst hpoly hu
    nlinarith only [hfirst,hbound,hpoly,hu]

lemma difference_sum (n : ℕ) (x E : ℝ) :
    (∑ k ∈ Icc 1 n, Real.exp (x*Real.log ((k:ℝ)/(n+1)))*
      ((Real.log ((k:ℝ)/(n+1)))^2-E)) =
    (∑ k ∈ Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))*
      (Real.log ((n:ℝ)+1)-Real.log k)^2)-
    E*(∑ k ∈ Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))) := by
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
  have hn0 : 0 < (n:ℝ)+1 := by positivity
  rw [Real.log_div hk0.ne' hn0.ne']
  ring

lemma gap_ratio_step_linear (n : ℕ) (x : ℝ) (hx : 6*((n:ℝ)+2) ≤ x) :
    (∑ k ∈ Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))*
      (Real.log ((n:ℝ)+1)-Real.log k)^2) /
      ((∑ k ∈ Icc 1 n, Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1))))+(1/2:ℝ)) ≤
    (∑ k ∈ Icc 1 (n+1), Real.exp (x*(Real.log k-Real.log ((n:ℝ)+2)))*
      (Real.log ((n:ℝ)+2)-Real.log k)^2) /
      ((∑ k ∈ Icc 1 (n+1), Real.exp (x*(Real.log k-Real.log ((n:ℝ)+2))))+(1/2:ℝ)) := by
  let U := fun m : ℕ => ∑ k ∈ Icc 1 m,
    Real.exp (x*(Real.log k-Real.log ((m:ℝ)+1)))*
      (Real.log ((m:ℝ)+1)-Real.log k)^2
  let S := fun m : ℕ => ∑ k ∈ Icc 1 m,
    Real.exp (x*(Real.log k-Real.log ((m:ℝ)+1)))
  let E := U n/(S n+(1/2:ℝ))
  have hS : ∀ m, 0 ≤ S m := by intro m; exact sum_nonneg (fun k hk => Real.exp_nonneg _)
  have hU : ∀ m, 0 ≤ U m := by intro m; exact sum_nonneg (fun k hk => by positivity)
  have hD : 0 < S n+(1/2:ℝ) := by positivity
  have hE0 : 0 ≤ E := div_nonneg (hU n) hD.le
  have hE : x^2*E ≤ 8 := scaled_gap_ratio_bound n x (by linarith)
  have hrel : U n = E*(S n+(1/2:ℝ)) := by
    exact (div_mul_cancel₀ (U n) hD.ne').symm
  have hc := convex_moment_difference_on n x E hx hE0 hE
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



theorem gap_ratio_monotoneOn (n : ℕ) (x : ℝ) (hx : 6*((n:ℝ)+2) ≤ x) :
    MonotoneOn (fun m : ℕ =>
      (∑ k ∈ Icc 1 m, Real.exp (x*(Real.log k-Real.log ((m+1:ℕ):ℝ)))*
        (Real.log ((m+1:ℕ):ℝ)-Real.log k)^2) /
        ((∑ k ∈ Icc 1 m, Real.exp (x*(Real.log k-Real.log ((m+1:ℕ):ℝ))))+(1/2:ℝ)))
      (Set.Iic n) := by
  apply monotoneOn_of_le_succ Set.ordConnected_Iic
  intro m hm hmem hsucc
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast hmem
  have hxm : 6*((m:ℝ)+2) ≤ x := by linarith
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.succ_eq_add_one,
    Order.succ_eq_add_one,add_assoc,one_add_one_eq_two] using gap_ratio_step_linear m x hxm

end PowerSumLinear


namespace PowerSumUpperRegions
open MeasureTheory Set
open Set Filter MeasureTheory
open scoped Topology
namespace PowerSumFourEndpoint

end PowerSumFourEndpoint
open MeasureTheory Set
namespace PeanoKernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma kernel_continuous :
    Continuous (fun t : ℝ => (Int.fract t)^2*(1-Int.fract t)^2) := by
  have h : Continuous (fun t : ℝ => t^2*(1-t)^2) := by fun_prop
  simpa only [Function.comp_def] using h.continuousOn.comp_fract'' (by norm_num)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma kernel_periodic :
    Function.Periodic (fun t : ℝ => (Int.fract t)^2*(1-Int.fract t)^2) 1 := by
  intro t
  simp only [Int.fract_add_one]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma unit_integral (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ t in 0..s, (Int.fract t)^2*(1-Int.fract t)^2) =
      s^3/3-s^4/2+s^5/5 := by
  have heq : (∫ t in 0..s, (Int.fract t)^2*(1-Int.fract t)^2) =
      ∫ t in 0..s, t^2*(1-t)^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc 0 s := by simpa only [Set.uIcc_of_le hs] using ht
    dsimp only
    by_cases h1 : t = 1
    · subst t
      norm_num
    · rw [Int.fract_eq_self.mpr ⟨ht'.1, lt_of_le_of_ne (ht'.2.trans hs1) h1⟩]
  rw [heq]
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => t^3/3-t^4/2+t^5/5)
      (t^2*(1-t)^2) t := by
    convert (((((hasDerivAt_id t).pow 3).div_const 3).sub
      (((hasDerivAt_id t).pow 4).div_const 2)).add
      (((hasDerivAt_id t).pow 5).div_const 5)) using 1 <;> first | rfl | (simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]; norm_num; ring)
  have hc : Continuous (fun t : ℝ => t^2*(1-t)^2) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ht => hd t)
    (hc.intervalIntegrable 0 s)
  simpa using h

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma integer_integral (m : ℤ) :
    (∫ t in 0..(m:ℝ), (Int.fract t)^2*(1-Int.fract t)^2) = (m:ℝ)/30 := by
  have h := kernel_periodic.intervalIntegral_add_zsmul_eq m 0
    (fun a b => kernel_continuous.intervalIntegrable a b)
  have hu := unit_integral 1 (by norm_num) (by norm_num)
  norm_num at hu
  simpa only [zero_add, zsmul_eq_mul, mul_one, hu, div_eq_mul_inv, one_mul] using h

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma prefix_integral (m : ℤ) (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ t in 0..((m:ℝ)+s), (Int.fract t)^2*(1-Int.fract t)^2) =
      (m:ℝ)/30+s^3/3-s^4/2+s^5/5 := by
  have ht : (∫ t in (m:ℝ)..(m:ℝ)+s, (Int.fract t)^2*(1-Int.fract t)^2) =
      s^3/3-s^4/2+s^5/5 := by
    have h := intervalIntegral.integral_comp_add_left
      (fun t : ℝ => (Int.fract t)^2*(1-Int.fract t)^2) (a := 0) (b := s) (m:ℝ)
    simp only [Int.fract_intCast_add, add_zero] at h
    rw [← h]
    exact unit_integral s hs hs1
  have h := intervalIntegral.integral_add_adjacent_intervals
    (kernel_continuous.intervalIntegrable (μ := volume) 0 (m:ℝ))
    (kernel_continuous.intervalIntegrable (μ := volume) (m:ℝ) ((m:ℝ)+s))
  rw [integer_integral, ht] at h
  linarith

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma prefix_derivative_sign (y : ℝ) (hy : 0 ≤ y) :
    y*((Int.fract y)^2*(1-Int.fract y)^2)-
      5*(∫ t in 0..y, (Int.fract t)^2*(1-Int.fract t)^2) ≤ 0 := by
  let s := Int.fract y
  let m := Int.floor y
  have hs : 0 ≤ s := Int.fract_nonneg y
  have hs1 : s ≤ 1 := (Int.fract_lt_one y).le
  have hm : 0 ≤ (m:ℝ) := by exact_mod_cast (Int.floor_nonneg.mpr hy)
  have hy' : y = (m:ℝ)+s := (Int.floor_add_fract y).symm
  have heq := prefix_integral m s hs hs1
  rw [← hy'] at heq
  change y*(s^2*(1-s)^2)-5*(∫ t in 0..y, (Int.fract t)^2*(1-Int.fract t)^2) ≤ 0
  rw [heq, hy']
  have hp0 : 0 ≤ s*(1-s) := mul_nonneg hs (by linarith)
  have hp1 : s*(1-s) ≤ 1/4 := by nlinarith [sq_nonneg (s-1/2)]
  have hp2 : s^2*(1-s)^2 ≤ 1/16 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/4-s*(1-s) by linarith)
      (show 0 ≤ 1/4+s*(1-s) by linarith)]
  have hneg : (m:ℝ)*(s^2*(1-s)^2-1/6)+s^3*(-2/3+s/2) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos hm (by linarith))
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs 3) (by linarith))
  nlinarith only [hneg]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma prefix_ratio_deriv (y : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun y : ℝ =>
      (∫ t in 0..y, (Int.fract t)^2*(1-Int.fract t)^2)/y^5)
      ((y*((Int.fract y)^2*(1-Int.fract y)^2)-
        5*(∫ t in 0..y, (Int.fract t)^2*(1-Int.fract t)^2))/y^6) y := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (kernel_continuous.intervalIntegrable 0 y)
    kernel_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    kernel_continuous.continuousAt
  have h := h.div ((hasDerivAt_id y).pow 5) (pow_ne_zero 5 hy)
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply, id_eq, Nat.reduceSub]
  field_simp [hy]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma prefix_ratio_antitone :
    AntitoneOn (fun y : ℝ =>
      (∫ t in 0..y, (Int.fract t)^2*(1-Int.fract t)^2)/y^5) (Ioi 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi (0:ℝ))
    (f' := fun y => (y*((Int.fract y)^2*(1-Int.fract y)^2)-
      5*(∫ t in 0..y, (Int.fract t)^2*(1-Int.fract t)^2))/y^6)
  · intro y hy
    exact (prefix_ratio_deriv y (ne_of_gt hy)).continuousAt.continuousWithinAt
  · intro y hy
    exact (prefix_ratio_deriv y (ne_of_gt (interior_subset hy))).hasDerivWithinAt
  · intro y hy
    exact div_nonpos_of_nonpos_of_nonneg
      (prefix_derivative_sign y (le_of_lt (interior_subset hy))) (by positivity)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma cumulative_dilation_antitone (a n m : ℝ) (ha : 0 ≤ a) (hn : 0 < n) (hnm : n ≤ m) :
    (∫ t in 0..a, (Int.fract (m*t))^2*(1-Int.fract (m*t))^2/m^4) ≤
      ∫ t in 0..a, (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4 := by
  by_cases ha0 : a = 0
  · subst a
    simp
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hm : 0 < m := hn.trans_le hnm
  have heq (v : ℝ) (hv : 0 < v) :
      (∫ t in 0..a, (Int.fract (v*t))^2*(1-Int.fract (v*t))^2/v^4) =
        a^5*((∫ t in 0..(v*a), (Int.fract t)^2*(1-Int.fract t)^2)/(v*a)^5) := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_mul_left
        (fun t : ℝ => (Int.fract t)^2*(1-Int.fract t)^2) hv.ne']
    simp only [mul_zero, smul_eq_mul]
    field_simp [hv.ne', ha0] <;> ring
  rw [heq m hm, heq n hn]
  exact mul_le_mul_of_nonneg_left
    (prefix_ratio_antitone (mul_pos hn ha') (mul_pos hm ha')
      (mul_le_mul_of_nonneg_right hnm ha)) (pow_nonneg ha 5)
end PeanoKernel

namespace PeanoKernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma weighted_unit_integral (a b c : ℝ) :
    (∫ t in (0:ℝ)..1, (a+b*t+c*t^2)*(Int.fract t)^2*(1-Int.fract t)^2) =
      a/30+b/60+c/105 := by
  have heq : (∫ t in (0:ℝ)..1, (a+b*t+c*t^2)*(Int.fract t)^2*(1-Int.fract t)^2) =
      ∫ t in (0:ℝ)..1, (a+b*t+c*t^2)*t^2*(1-t)^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := by simpa using ht
    dsimp only
    by_cases h1 : t = 1
    · subst t; norm_num
    · rw [Int.fract_eq_self.mpr ⟨ht'.1,lt_of_le_of_ne ht'.2 h1⟩]
  rw [heq]
  have h0 (t : ℝ) : HasDerivAt (fun t : ℝ => t^3/3-t^4/2+t^5/5)
      (t^2*(1-t)^2) t := by
    convert (((((hasDerivAt_id t).pow 3).div_const 3).sub
      (((hasDerivAt_id t).pow 4).div_const 2)).add
      (((hasDerivAt_id t).pow 5).div_const 5)) using 1 <;>
      first | rfl | (simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq]; norm_num; ring)
  have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => t^4/4-2*t^5/5+t^6/6)
      (t^3*(1-t)^2) t := by
    convert (((((hasDerivAt_id t).pow 4).div_const 4).sub
      ((((hasDerivAt_id t).pow 5).const_mul 2).div_const 5)).add
      (((hasDerivAt_id t).pow 6).div_const 6)) using 1 <;>
      first | rfl | (simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq]; norm_num; ring)
  have h2 (t : ℝ) : HasDerivAt (fun t : ℝ => t^5/5-t^6/3+t^7/7)
      (t^4*(1-t)^2) t := by
    convert (((((hasDerivAt_id t).pow 5).div_const 5).sub
      (((hasDerivAt_id t).pow 6).div_const 3)).add
      (((hasDerivAt_id t).pow 7).div_const 7)) using 1 <;>
      first | rfl | (simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq]; norm_num; ring)
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ =>
      a*(t^3/3-t^4/2+t^5/5)+b*(t^4/4-2*t^5/5+t^6/6)+c*(t^5/5-t^6/3+t^7/7))
      ((a+b*t+c*t^2)*t^2*(1-t)^2) t := by
    convert (((h0 t).const_mul a).add ((h1 t).const_mul b)).add ((h2 t).const_mul c) using 1 <;>
      first | rfl | ring
  have hc : Continuous (fun t : ℝ => (a+b*t+c*t^2)*t^2*(1-t)^2) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ht => hd t)
    (hc.intervalIntegrable (0:ℝ) 1)
  convert h using 1 <;> norm_num <;> ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma cell_moments (n : ℕ) :
    (∫ t in (n:ℝ)..(n:ℝ)+1, t*(Int.fract t)^2*(1-Int.fract t)^2) = (n:ℝ)/30+1/60 ∧
    (∫ t in (n:ℝ)..(n:ℝ)+1, t^2*(Int.fract t)^2*(1-Int.fract t)^2) =
      (n:ℝ)^2/30+(n:ℝ)/30+1/105 := by
  have hshift1 := intervalIntegral.integral_comp_add_left
    (fun t : ℝ => t*(Int.fract t)^2*(1-Int.fract t)^2) (a := 0) (b := 1) (n:ℝ)
  have hshift2 := intervalIntegral.integral_comp_add_left
    (fun t : ℝ => t^2*(Int.fract t)^2*(1-Int.fract t)^2) (a := 0) (b := 1) (n:ℝ)
  simp only [add_zero,Int.fract_natCast_add] at hshift1 hshift2
  constructor
  · rw [← hshift1]
    convert weighted_unit_integral (n:ℝ) 1 0 using 1 <;> norm_num
  · rw [← hshift2]
    convert weighted_unit_integral ((n:ℝ)^2) (2*(n:ℝ)) 1 using 1
    · congr 1; funext t; ring
    · ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma integer_moments (n : ℕ) :
    (∫ t in (0:ℝ)..(n:ℝ), t*(Int.fract t)^2*(1-Int.fract t)^2) = (n:ℝ)^2/60 ∧
    (∫ t in (0:ℝ)..(n:ℝ), t^2*(Int.fract t)^2*(1-Int.fract t)^2) = (n:ℝ)^3/90-(n:ℝ)/630 := by
  have hc1 : Continuous (fun t : ℝ => t*(Int.fract t)^2*(1-Int.fract t)^2) := by
    convert continuous_id.mul kernel_continuous using 1 <;> funext t <;> dsimp <;> ring
  have hc2 : Continuous (fun t : ℝ => t^2*(Int.fract t)^2*(1-Int.fract t)^2) := by
    convert (continuous_id.pow 2).mul kernel_continuous using 1 <;> funext t <;> dsimp <;> ring
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hc1.intervalIntegrable (μ := volume) (0:ℝ) n) (hc1.intervalIntegrable (n:ℝ) (n+1))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hc2.intervalIntegrable (μ := volume) (0:ℝ) n) (hc2.intervalIntegrable (n:ℝ) (n+1))
    rw [ih.1,(cell_moments n).1] at h1
    rw [ih.2,(cell_moments n).2] at h2
    push_cast
    constructor <;> linarith

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma quadratic_weight_integral (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in (0:ℝ)..1, (Int.fract ((n:ℝ)*t))^2*(1-Int.fract ((n:ℝ)*t))^2/
      (n:ℝ)^4*(t*(1-t))) = 1/(180*(n:ℝ)^4)+1/(630*(n:ℝ)^6) := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ => t*(Int.fract t)^2*(1-Int.fract t)^2) (a := 0) (b := 1) hn0
  have h2 := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ => t^2*(Int.fract t)^2*(1-Int.fract t)^2) (a := 0) (b := 1) hn0
  simp only [mul_zero,mul_one,smul_eq_mul] at h1 h2
  rw [(integer_moments n).1] at h1
  rw [(integer_moments n).2] at h2
  have heq : (fun t : ℝ => (Int.fract ((n:ℝ)*t))^2*(1-Int.fract ((n:ℝ)*t))^2/
      (n:ℝ)^4*(t*(1-t))) =
      (fun t : ℝ => ((n:ℝ)*t*(Int.fract ((n:ℝ)*t))^2*(1-Int.fract ((n:ℝ)*t))^2)/(n:ℝ)^5-
        (((n:ℝ)*t)^2*(Int.fract ((n:ℝ)*t))^2*(1-Int.fract ((n:ℝ)*t))^2)/(n:ℝ)^6) := by
    funext t
    field_simp [hn0] <;> ring
  have hc : Continuous (fun t : ℝ => (Int.fract ((n:ℝ)*t))^2*(1-Int.fract ((n:ℝ)*t))^2) :=
    kernel_continuous.comp (by fun_prop)
  have hI1 : IntervalIntegrable (fun t : ℝ => ((n:ℝ)*t*(Int.fract ((n:ℝ)*t))^2*
      (1-Int.fract ((n:ℝ)*t))^2)/(n:ℝ)^5) volume 0 1 := by
    apply Continuous.intervalIntegrable
    convert ((continuous_const.mul continuous_id).mul hc).div_const ((n:ℝ)^5) using 1 <;>
      first | rfl | (funext t; dsimp; ring)
  have hI2 : IntervalIntegrable (fun t : ℝ => (((n:ℝ)*t)^2*(Int.fract ((n:ℝ)*t))^2*
      (1-Int.fract ((n:ℝ)*t))^2)/(n:ℝ)^6) volume 0 1 := by
    apply Continuous.intervalIntegrable
    convert (((continuous_const.mul continuous_id).pow 2).mul hc).div_const ((n:ℝ)^6) using 1 <;>
      first | rfl | (funext t; dsimp; ring)
  have hsub := intervalIntegral.integral_sub hI1 hI2
  rw [heq,hsub,intervalIntegral.integral_div,intervalIntegral.integral_div,h1,h2]
  field_simp [hn0]
  ring

end PeanoKernel

open Set
namespace PowerSumFourPeano

end PowerSumFourPeano

open Set MeasureTheory Filter
open scoped Topology
namespace CumulativeKernelComparison

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma weighted_cutoff_lower (a b : ℝ) (hab : a ≤ b)
    (C Cp R Rp : ℝ → ℝ)
    (hC : ContinuousOn C (Icc a b)) (hR : ContinuousOn R (Icc a b))
    (hCd : ∀ t ∈ Set.Ioo a b, HasDerivAt C (Cp t) t)
    (hRd : ∀ t ∈ Set.Ioo a b, HasDerivAt R (Rp t) t)
    (hCi : IntervalIntegrable Cp volume a b) (hRi : IntervalIntegrable Rp volume a b)
    (hCn : ∀ t ∈ Icc a b, 0 ≤ C t) (hRb : 0 ≤ R b)
    (hRpn : ∀ t ∈ Icc a b, Rp t ≤ 0) :
    -(C a*R a) ≤ ∫ t in a..b, Cp t*R t := by
  have hi : 0 ≤ ∫ t in a..b, -(Rp t*C t) :=
    intervalIntegral.integral_nonneg hab (fun t ht =>
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hRpn t ht) (hCn t ht)))
  rw [intervalIntegral.integral_neg] at hi
  have hb := mul_nonneg hRb (hCn b (right_mem_Icc.mpr hab))
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=R) (u':=Rp) (v:=C) (v':=Cp)
    (by simpa only [Set.uIcc_of_le hab] using hR)
    (by simpa only [Set.uIcc_of_le hab] using hC)
    (by simpa only [min_eq_left hab,max_eq_right hab] using hRd)
    (by simpa only [min_eq_left hab,max_eq_right hab] using hCd) hRi hCi
  simp_rw [mul_comm (R _) (Cp _)] at he
  nlinarith

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma integral_nonneg_of_cutoff_bounds (b : ℝ) (hb : 0 < b) (f boundary : ℝ → ℝ)
    (hbound : ∀ a, 0 < a → a < b → -boundary a ≤ ∫ t in a..b, f t)
    (hzero : Tendsto boundary (𝓝[>] 0) (𝓝 0))
    (hlim : Tendsto (fun a => ∫ t in a..b, f t) (𝓝[>] 0) (𝓝 (∫ t in 0..b, f t))) :
    0 ≤ ∫ t in 0..b, f t := by
  have hs : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Set.Ioo 0 b := Ioo_mem_nhdsGT hb
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), -boundary a ≤ ∫ t in a..b, f t := by
    filter_upwards [hs] with a ha
    exact hbound a ha.1 ha.2
  have hh := le_of_tendsto_of_tendsto hzero.neg hlim he
  simpa using hh

end CumulativeKernelComparison
namespace PowerSumFourPeano
open Set MeasureTheory Filter
open scoped Topology

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma continuous_kernel (n : ℝ) : Continuous ((fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n) :=
  (PeanoKernel.kernel_continuous.comp (by fun_prop)).div_const _

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma kernel_nonneg (n t : ℝ) : 0 ≤ (fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t := by try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; positivity

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma kernel_le_square (n t : ℝ) (hn : 0 < n) (ht : 0 ≤ t) :
    (fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t ≤ t^2/n^2 := by
  have hz : 0 ≤ n*t := mul_nonneg hn.le ht
  have hf0 := Int.fract_nonneg (n*t)
  have hf1 := (Int.fract_lt_one (n*t)).le
  have hfl : Int.fract (n*t) ≤ n*t := by
    have hi : (0:ℝ) ≤ (⌊n*t⌋:ℤ) := by exact_mod_cast Int.floor_nonneg.mpr hz
    try dsimp only [Int.fract,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    linarith
  have hs : (Int.fract (n*t))^2 ≤ (n*t)^2 := by nlinarith
  have hs1 : (1-Int.fract (n*t))^2 ≤ 1 := by nlinarith
  have hp : (Int.fract (n*t))^2*(1-Int.fract (n*t))^2 ≤ (n*t)^2 := by
    calc
      _ ≤ (Int.fract (n*t))^2*1 := mul_le_mul_of_nonneg_left hs1 (sq_nonneg _)
      _ ≤ (n*t)^2 := by simpa using hs
  have hid : t^2/n^2=(n*t)^2/n^4 := by field_simp <;> ring
  rw [hid]
  exact (div_le_div_iff_of_pos_right (pow_pos hn 4)).mpr hp

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma cumulative_nonneg (n a : ℝ) (ha : 0 ≤ a) : 0 ≤ (fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t) n a := by
  exact intervalIntegral.integral_nonneg ha (fun t _ => kernel_nonneg n t)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma cumulative_le_cube (n a : ℝ) (hn : 0 < n) (ha : 0 ≤ a) :
    (fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t) n a ≤ a^3/(3*n^2) := by
  have hk : IntervalIntegrable ((fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n) volume 0 a := (continuous_kernel n).intervalIntegrable 0 a
  have hp : Continuous (fun t : ℝ => t^2/n^2) := by fun_prop
  have hi := intervalIntegral.integral_mono_on ha hk (hp.intervalIntegrable 0 a)
    (fun t ht => kernel_le_square n t hn ht.1)
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => t^3/(3*n^2)) (t^2/n^2) t := by
    exact (((hasDerivAt_id t).pow 3).div_const (3*n^2)).congr_deriv (by dsimp; field_simp <;> ring)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hp.intervalIntegrable 0 a)
  exact hi.trans_eq (by simpa using he)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma cumulative_difference_nonneg (n m a : ℝ) (hn : 0 < n) (hnm : n ≤ m) (ha : 0 ≤ a) :
    0 ≤ (fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t) n a-(fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t) m a := by
  exact sub_nonneg.mpr (PeanoKernel.cumulative_dilation_antitone a n m ha hn hnm)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma cumulative_deriv (n a : ℝ) : HasDerivAt ((fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t) n) ((fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n a) a := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuous_kernel n).intervalIntegrable 0 a)
    (continuous_kernel n).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_kernel n).continuousAt

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma cutoff_integral_tendsto (b : ℝ) (hb : 0 < b) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 b) :
    Tendsto (fun a => ∫ t in a..b,f t) (𝓝[>] 0) (𝓝 (∫ t in 0..b,f t)) := by
  have hc := intervalIntegral.continuousOn_primitive_interval_left
    ((intervalIntegrable_iff').mp hf)
  have h := hc 0 (by simp : (0:ℝ) ∈ uIcc 0 b)
  have he : (𝓝[>] (0:ℝ)) ≤ 𝓝[uIcc 0 b] 0 := by
    apply nhdsWithin_le_of_mem
    filter_upwards [Ioo_mem_nhdsGT hb] with a ha
    exact ⟨by simpa [min_eq_left hb.le] using ha.1.le,
      by simpa [max_eq_right hb.le] using ha.2.le⟩
  exact h.mono_left he

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma kernel_reflect (n : ℕ) (t : ℝ) : (fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n (1-t)=(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t := by
  have he : (n:ℝ)*(1-t)=-(n*t)+(n:ℤ) := by push_cast; ring
  dsimp only; rw [he,Int.fract_add_intCast]
  by_cases h : Int.fract ((n:ℝ)*t)=0
  · have hh : Int.fract (-((n:ℝ)*t))=0 := Int.fract_neg_eq_zero.mpr h
    simp [hh,h]
  · rw [Int.fract_neg h]
    try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma integral_eq_twice_half (f : ℝ → ℝ) (hi : IntervalIntegrable f volume 0 1)
    (hs : ∀ t,f (1-t)=f t) :
    (∫ t in (0:ℝ)..1,f t)=2*(∫ t in (0:ℝ)..(1/2),f t) := by
  have hh : (1/2:ℝ) ∈ uIcc (0:ℝ) 1 := by norm_num
  have h0 := hi.mono_set (uIcc_subset_uIcc (left_mem_uIcc) hh)
  have h1 := hi.mono_set (uIcc_subset_uIcc hh (right_mem_uIcc))
  have he := intervalIntegral.integral_comp_sub_left f (a:=(0:ℝ)) (b:=(1/2:ℝ)) 1
  norm_num only [show (1:ℝ)-1/2=1/2 by norm_num,sub_zero] at he
  have hr : (∫t in (0:ℝ)..(1/2),f (1-t))=∫t in (0:ℝ)..(1/2),f t := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact hs t
  rw [hr] at he
  rw [←intervalIntegral.integral_add_adjacent_intervals h0 h1,←he]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma quadratic_kernel_difference_half_nonneg (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    0 ≤ ∫ t in (0:ℝ)..(1/2),((fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t-(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) m t)*(t*(1-t)) := by
  have hm : 1 ≤ m := le_trans hn hnm
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hnm0 : (n:ℝ) ≤ m := by exact_mod_cast hnm
  have hp : Continuous (fun t : ℝ => ((fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t-(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) m t)*(t*(1-t))) := by
    exact ((continuous_kernel n).sub (continuous_kernel m)).mul (by fun_prop)
  have hh := integral_eq_twice_half _ (hp.intervalIntegrable 0 1) (fun t => by
    rw [kernel_reflect,kernel_reflect]
    ring)
  have hiN := PeanoKernel.quadratic_weight_integral n hn
  have hiM := PeanoKernel.quadratic_weight_integral m hm
  change (∫ t in (0:ℝ)..1,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t*(t*(1-t)))=_ at hiN
  change (∫ t in (0:ℝ)..1,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) m t*(t*(1-t)))=_ at hiM
  have hcN : Continuous (fun t : ℝ => (fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t*(t*(1-t))) := (continuous_kernel n).mul (by fun_prop)
  have hcM : Continuous (fun t : ℝ => (fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) m t*(t*(1-t))) := (continuous_kernel m).mul (by fun_prop)
  have he : (∫ t in (0:ℝ)..1,((fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t-(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) m t)*(t*(1-t)))=
      (1/(180*(n:ℝ)^4)+1/(630*(n:ℝ)^6))-(1/(180*(m:ℝ)^4)+1/(630*(m:ℝ)^6)) := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (hcN.intervalIntegrable 0 1) (hcM.intervalIntegrable 0 1),hiN,hiM]
  have h4 : 1/(180*(m:ℝ)^4)≤1/(180*(n:ℝ)^4) := by
    apply one_div_le_one_div_of_le
    · positivity
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn0.le hnm0 4) (by norm_num)
  have h6 : 1/(630*(m:ℝ)^6)≤1/(630*(n:ℝ)^6) := by
    apply one_div_le_one_div_of_le
    · positivity
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn0.le hnm0 6) (by norm_num)
  linarith

end PowerSumFourPeano

namespace PowerSumFourPeano
open Set Filter
open scoped Topology

end PowerSumFourPeano
namespace PowerSumFourPeano
open Set MeasureTheory Filter
open scoped Topology

end PowerSumFourPeano

open Set MeasureTheory intervalIntegral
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
namespace PowerSumFourPeano
open PowerSumFourEndpoint
end PowerSumFourPeano
open Set
namespace NearFourModel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma exp_v_mul_v_sub_one (v : ℝ) : -1 ≤ Real.exp v*(v-1) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-v)) (Real.exp_nonneg v)
  rw [← Real.exp_add] at h
  simp only [add_neg_cancel,Real.exp_zero] at h
  nlinarith

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma exp_linear_lower (a B C u : ℝ) (ha : 0 < a) (hB : 0 < B) :
    -(B/a)*Real.exp (a*C/B-1) ≤ Real.exp (a*u)*(B*u-C) := by
  let v := a*u-a*C/B+1
  let m := a*C/B-1
  have he : Real.exp (a*u) = Real.exp m*Real.exp v := by
    rw [← Real.exp_add]
    congr 1
    try dsimp only [m,v,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    ring
  have hh := mul_le_mul_of_nonneg_left (exp_v_mul_v_sub_one v)
    (mul_nonneg (div_nonneg hB.le ha.le) (Real.exp_nonneg m))
  calc
    _ = (B/a*Real.exp m)*(-1) := by try dsimp only [m,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring
    _ ≤ (B/a*Real.exp m)*(Real.exp v*(v-1)) := hh
    _ = Real.exp (a*u)*(B*u-C) := by
      rw [he]
      try dsimp only [v,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
      field_simp [ha.ne',hB.ne']
      <;> ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma exp_7_sixths_le : Real.exp ((7:ℝ)/6) ≤ 10/3 := by
  have h := Real.exp_bound_div_one_sub_of_interval (x := (7:ℝ)/768) (by norm_num) (by norm_num)
  norm_num only [show (1:ℝ)-(7:ℝ)/768=761/768 by norm_num,one_div_div] at h
  have hp := pow_le_pow_left₀ (Real.exp_nonneg _) h 128
  rw [← Real.exp_nat_mul] at hp
  simp only [Nat.cast_ofNat,show (128:ℝ)*(7/768)=7/6 by norm_num] at hp
  have hrat : ((768:ℝ)/761)^128 ≤ 10/3 := by
    rw [div_pow]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<761^128)).mpr
    have hh : (3:ℝ)*768^128 ≤ 10*761^128 := by
      exact_mod_cast (show 3*768^128 ≤ 10*761^128 by decide +kernel)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by norm_num)).mpr
    simpa only [mul_comm] using hh
  exact hp.trans hrat

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma exp_309_twohundred_le : Real.exp ((309:ℝ)/200) ≤ 47/10 := by
  have h := Real.exp_bound_div_one_sub_of_interval (x := (309:ℝ)/102400) (by norm_num) (by norm_num)
  norm_num only [show (1:ℝ)-(309:ℝ)/102400=102091/102400 by norm_num,one_div_div] at h
  have hp := pow_le_pow_left₀ (Real.exp_nonneg _) h 512
  rw [← Real.exp_nat_mul] at hp
  simp only [Nat.cast_ofNat,show (512:ℝ)*(309/102400)=309/200 by norm_num] at hp
  have hrat : ((102400:ℝ)/102091)^512 ≤ 47/10 := by
    rw [div_pow]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<102091^512)).mpr
    have hh : (10:ℝ)*102400^512 ≤ 47*102091^512 := by
      exact_mod_cast (show 10*102400^512 ≤ 47*102091^512 by decide +kernel)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by norm_num)).mpr
    simpa only [mul_comm] using hh
  exact hp.trans hrat

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma model_zero (u : ℝ) : -80 ≤ Real.exp (2*u)*(48*u-52) := by
  have h := exp_linear_lower 2 48 52 u (by norm_num) (by norm_num)
  norm_num only [show (48:ℝ)/2=24 by norm_num,show (2:ℝ)*52/48-1=7/6 by norm_num] at h
  nlinarith [exp_7_sixths_le]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma model_one_twentyfifth (u : ℝ) :
    -104 ≤ Real.exp (((51:ℝ)/25)*u)*((22:ℝ)/25*u^2+(1092:ℝ)/25*u-(278:ℝ)/5) := by
  have hp : 45*u-(11219:ℝ)/200 ≤ (22:ℝ)/25*u^2+(1092:ℝ)/25*u-(278:ℝ)/5 := by
    nlinarith [sq_nonneg (u-3/4)]
  have hm := mul_le_mul_of_nonneg_left hp (Real.exp_nonneg (((51:ℝ)/25)*u))
  have h := exp_linear_lower (51/25) 45 (11219/200) u (by norm_num) (by norm_num)
  have he : Real.exp ((51:ℝ)/25*(11219/200)/45-1) ≤ 47/10 := by
    exact (Real.exp_le_exp.mpr (by norm_num : (51:ℝ)/25*(11219/200)/45-1 ≤ 309/200)).trans exp_309_twohundred_le
  norm_num only [show (45:ℝ)/(51/25)=375/17 by norm_num] at h
  nlinarith

end NearFourModel

namespace NearFourModel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma deriv_G (e u : ℝ) : HasDerivAt (fun e => (fun (e u : ℝ) => Real.exp ((2+e)*u)*(fun (e u : ℝ) => 48*u-52+e*(fun (u : ℝ) => 22*u^2-108*u-90) u) e u+80+600*e) e u) ((fun (e u : ℝ) => Real.exp ((2+e)*u)*(u*(fun (e u : ℝ) => 48*u-52+e*(fun (u : ℝ) => 22*u^2-108*u-90) u) e u+(fun (u : ℝ) => 22*u^2-108*u-90) u)+600) e u) e := by
  have hE := ((((hasDerivAt_const e (2:ℝ)).add (hasDerivAt_id e)).mul_const u).exp)
  have hP := (hasDerivAt_const e (48*u-52)).add ((hasDerivAt_id e).mul_const ((fun (u : ℝ) => 22*u^2-108*u-90) u))
  have hh := ((hE.mul hP).add_const 80).add ((hasDerivAt_id e).const_mul 600)
  convert! hh using 1 <;> first | rfl | (try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma deriv_G1 (e u : ℝ) : HasDerivAt (fun e => (fun (e u : ℝ) => Real.exp ((2+e)*u)*(u*(fun (e u : ℝ) => 48*u-52+e*(fun (u : ℝ) => 22*u^2-108*u-90) u) e u+(fun (u : ℝ) => 22*u^2-108*u-90) u)+600) e u) ((fun (e u : ℝ) => Real.exp ((2+e)*u)*u*(u*(fun (e u : ℝ) => 48*u-52+e*(fun (u : ℝ) => 22*u^2-108*u-90) u) e u+2*(fun (u : ℝ) => 22*u^2-108*u-90) u)) e u) e := by
  have hE := ((((hasDerivAt_const e (2:ℝ)).add (hasDerivAt_id e)).mul_const u).exp)
  have hP := (hasDerivAt_const e (48*u-52)).add ((hasDerivAt_id e).mul_const ((fun (u : ℝ) => 22*u^2-108*u-90) u))
  have hQ := (hP.const_mul u).add_const ((fun (u : ℝ) => 22*u^2-108*u-90) u)
  have hh := (hE.mul hQ).add_const 600
  convert! hh using 1 <;> first | rfl | (try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma G2_nonpos (e u : ℝ) (he : 0 ≤ e) (hu : 0 ≤ u) (hU : u ≤ 13/10) : (fun (e u : ℝ) => Real.exp ((2+e)*u)*u*(u*(fun (e u : ℝ) => 48*u-52+e*(fun (u : ℝ) => 22*u^2-108*u-90) u) e u+2*(fun (u : ℝ) => 22*u^2-108*u-90) u)) e u ≤ 0 := by
  have hu2 : u^2 ≤ (13/10)*u := by nlinarith [mul_nonneg hu (show 0 ≤ 13/10-u by linarith)]
  have hb : (fun (u : ℝ) => 22*u^2-108*u-90) u ≤ 0 := by try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; nlinarith
  have hp : (fun (e u : ℝ) => 48*u-52+e*(fun (u : ℝ) => 22*u^2-108*u-90) u) e u ≤ 48*u-52 := by
    have hh := mul_nonpos_of_nonneg_of_nonpos he hb
    try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hp hu
  have hq : u*(fun (e u : ℝ) => 48*u-52+e*(fun (u : ℝ) => 22*u^2-108*u-90) u) e u+2*(fun (u : ℝ) => 22*u^2-108*u-90) u ≤ 0 := by try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_nonneg _) hu) hq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma G_concave (u : ℝ) (hu : 0 ≤ u) (hU : u ≤ 13/10) :
    ConcaveOn ℝ (Icc (0:ℝ) (1/25)) (fun e => (fun (e u : ℝ) => Real.exp ((2+e)*u)*(fun (e u : ℝ) => 48*u-52+e*(fun (u : ℝ) => 22*u^2-108*u-90) u) e u+80+600*e) e u) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := fun e => (fun (e u : ℝ) => Real.exp ((2+e)*u)*(u*(fun (e u : ℝ) => 48*u-52+e*(fun (u : ℝ) => 22*u^2-108*u-90) u) e u+(fun (u : ℝ) => 22*u^2-108*u-90) u)+600) e u) (f'' := fun e => (fun (e u : ℝ) => Real.exp ((2+e)*u)*u*(u*(fun (e u : ℝ) => 48*u-52+e*(fun (u : ℝ) => 22*u^2-108*u-90) u) e u+2*(fun (u : ℝ) => 22*u^2-108*u-90) u)) e u)
  · exact (continuous_iff_continuousAt.mpr (fun e => (deriv_G e u).continuousAt)).continuousOn
  · intro e he
    exact (deriv_G e u).hasDerivWithinAt
  · intro e he
    exact (deriv_G1 e u).hasDerivWithinAt
  · intro e he
    exact G2_nonpos e u (interior_subset he).1 hu hU

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma model_uniform (e u : ℝ) (he : 0 ≤ e) (hE : e ≤ 1/25) (hu : 0 ≤ u) :
    -(80+600*e) ≤ Real.exp ((2+e)*u)*(22*e*u^2+(48-108*e)*u-52-90*e) := by
  have hG : 0 ≤ (fun (e u : ℝ) => Real.exp ((2+e)*u)*(fun (e u : ℝ) => 48*u-52+e*(fun (u : ℝ) => 22*u^2-108*u-90) u) e u+80+600*e) e u := by
    by_cases hU : u ≤ 13/10
    · have hc := G_concave u hu hU
      have h0 : 0 ≤ (fun (e u : ℝ) => Real.exp ((2+e)*u)*(fun (e u : ℝ) => 48*u-52+e*(fun (u : ℝ) => 22*u^2-108*u-90) u) e u+80+600*e) 0 u := by
        have hh := model_zero u
        simpa [] using (show 0 ≤ Real.exp (2*u)*(48*u-52)+80 by linarith)
      have h1 : 0 ≤ (fun (e u : ℝ) => Real.exp ((2+e)*u)*(fun (e u : ℝ) => 48*u-52+e*(fun (u : ℝ) => 22*u^2-108*u-90) u) e u+80+600*e) (1/25) u := by
        have hh := model_one_twentyfifth u
        have heq : (fun (e u : ℝ) => Real.exp ((2+e)*u)*(fun (e u : ℝ) => 48*u-52+e*(fun (u : ℝ) => 22*u^2-108*u-90) u) e u+80+600*e) (1/25) u = Real.exp (((51:ℝ)/25)*u)*((22:ℝ)/25*u^2+(1092:ℝ)/25*u-(278:ℝ)/5)+104 := by
          try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
          norm_num
          ring
        rw [heq]
        linarith
      have hh := hc.2 (left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1/25))
        (right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1/25))
        (show 0 ≤ 1-25*e by linarith) (show 0 ≤ 25*e by positivity)
        (show (1-25*e)+(25*e)=1 by ring)
      simp only [smul_eq_mul,mul_zero,zero_add,show (25*e)*(1/25)=e by ring] at hh
      have h0p := mul_nonneg (show 0 ≤ 1-25*e by linarith) h0
      have h1p := mul_nonneg (show 0 ≤ 25*e by positivity) h1
      dsimp only at h0p h1p ⊢
      simp only [mul_zero,zero_mul,add_zero,zero_add] at hh h0p h1p ⊢
      exact (add_nonneg h0p h1p).trans hh
    · have hulo : 13/10 ≤ u := le_of_not_ge hU
      have hmul := mul_le_mul_of_nonneg_right hE hu
      have hp : 0 ≤ (fun (e u : ℝ) => 48*u-52+e*(fun (u : ℝ) => 22*u^2-108*u-90) u) e u := by
        try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
        nlinarith [mul_nonneg he (sq_nonneg u)]
      try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
      positivity
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq] at hG
  nlinarith
end NearFourModel

namespace PowerSumNearFour
end PowerSumNearFour
namespace PowerSumNearFour
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coefficient_model_bounds (p : ℝ) (hp : 99/25 ≤ p) (hP : p ≤ 4) :
    22 ≤ (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p ∧ (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p ≤ 24 ∧ 47 ≤ (fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p ∧
      22*(4-p) ≤ (fun (p : ℝ) => p^6-15*p^5+85*p^4-225*p^3+274*p^2-120*p) p ∧ (fun (p : ℝ) => 6*p^5-75*p^4+340*p^3-675*p^2+548*p-120) p ≤ -24+54*(4-p) ∧ -52-90*(4-p) ≤ (fun (p : ℝ) => 30*p^4-300*p^3+1020*p^2-1350*p+548) p := by
  let e := 4-p
  have he0 : 0 ≤ e := by try dsimp only [e,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; linarith
  have he : e ≤ 1/25 := by try dsimp only [e,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; linarith
  have he1 : e ≤ 1 := by linarith
  have he2 : e^2 ≤ e/25 := by nlinarith [mul_nonneg he0 (sub_nonneg.mpr he)]
  have he2one : e^2 ≤ 1/25 := by nlinarith
  have he3 : e^3 ≤ e^2 := by nlinarith [mul_nonneg (sq_nonneg e) (sub_nonneg.mpr he1)]
  have he4 : e^4 ≤ e^2/25 := by nlinarith [mul_nonneg (sq_nonneg e) (sub_nonneg.mpr he2one)]
  have he5 : e^5 ≤ e^2 := by
    have hle : e^3 ≤ 1 := le_trans he3 (by linarith)
    nlinarith [mul_nonneg (sq_nonneg e) (sub_nonneg.mpr hle)]
  have ha4 : (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p=e^4-10*e^3+35*e^2-50*e+24 := by try dsimp only [e,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring
  have hb4 : (fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p= -4*e^3+30*e^2-70*e+50 := by try dsimp only [e,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring
  have ha6 : (fun (p : ℝ) => p^6-15*p^5+85*p^4-225*p^3+274*p^2-120*p) p=e^6-9*e^5+25*e^4-15*e^3-26*e^2+24*e := by try dsimp only [e,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring
  have hb6 : (fun (p : ℝ) => 6*p^5-75*p^4+340*p^3-675*p^2+548*p-120) p= -6*e^5+45*e^4-100*e^3+45*e^2+52*e-24 := by try dsimp only [e,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring
  have hc6 : (fun (p : ℝ) => 30*p^4-300*p^3+1020*p^2-1350*p+548) p=30*e^4-180*e^3+300*e^2-90*e-52 := by try dsimp only [e,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring
  change 22 ≤ (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p ∧ (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p ≤ 24 ∧ 47 ≤ (fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p ∧ 22*e ≤ (fun (p : ℝ) => p^6-15*p^5+85*p^4-225*p^3+274*p^2-120*p) p ∧ (fun (p : ℝ) => 6*p^5-75*p^4+340*p^3-675*p^2+548*p-120) p ≤ -24+54*e ∧ -52-90*e ≤ (fun (p : ℝ) => 30*p^4-300*p^3+1020*p^2-1350*p+548) p
  rw [ha4,hb4,ha6,hb6,hc6]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals nlinarith [pow_nonneg he0 3,pow_nonneg he0 4,pow_nonneg he0 5,pow_nonneg he0 6,sq_nonneg e]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma sixth_lower (p t : ℝ) (hp : 99/25 ≤ p) (hP : p ≤ 4)
    (ht : 0 < t) (hT : t ≤ 1) : -(80+600*(4-p)) ≤ (fun (p t : ℝ) => Real.exp ((p-6)*Real.log t)*((fun (p : ℝ) => p^6-15*p^5+85*p^4-225*p^3+274*p^2-120*p) p*(Real.log t)^2+2*(fun (p : ℝ) => 6*p^5-75*p^4+340*p^3-675*p^2+548*p-120) p*Real.log t+(fun (p : ℝ) => 30*p^4-300*p^3+1020*p^2-1350*p+548) p)) p t := by
  rcases coefficient_model_bounds p hp hP with ⟨ha4,hA4,hb4,ha6,hb6,hc6⟩
  let e := 4-p
  let u := -Real.log t
  have he : 0 ≤ e := by try dsimp only [e,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; linarith
  have hE : e ≤ 1/25 := by try dsimp only [e,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; linarith
  have hu : 0 ≤ u := by try dsimp only [u,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; exact neg_nonneg.mpr (Real.log_nonpos ht.le hT)
  have hmodel := NearFourModel.model_uniform e u he hE hu
  have h1 := mul_le_mul_of_nonneg_right ha6 (sq_nonneg u)
  have h2 := mul_le_mul_of_nonneg_right hb6 hu
  have hq : 22*e*u^2+(48-108*e)*u-52-90*e ≤ (fun (p : ℝ) => p^6-15*p^5+85*p^4-225*p^3+274*p^2-120*p) p*u^2-2*(fun (p : ℝ) => 6*p^5-75*p^4+340*p^3-675*p^2+548*p-120) p*u+(fun (p : ℝ) => 30*p^4-300*p^3+1020*p^2-1350*p+548) p := by
    try dsimp only [e,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq] at *
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hq (Real.exp_nonneg ((2+e)*u))
  have hs : (fun (p t : ℝ) => Real.exp ((p-6)*Real.log t)*((fun (p : ℝ) => p^6-15*p^5+85*p^4-225*p^3+274*p^2-120*p) p*(Real.log t)^2+2*(fun (p : ℝ) => 6*p^5-75*p^4+340*p^3-675*p^2+548*p-120) p*Real.log t+(fun (p : ℝ) => 30*p^4-300*p^3+1020*p^2-1350*p+548) p)) p t=Real.exp ((2+e)*u)*((fun (p : ℝ) => p^6-15*p^5+85*p^4-225*p^3+274*p^2-120*p) p*u^2-2*(fun (p : ℝ) => 6*p^5-75*p^4+340*p^3-675*p^2+548*p-120) p*u+(fun (p : ℝ) => 30*p^4-300*p^3+1020*p^2-1350*p+548) p) := by
    try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    have hh : (p-6)*Real.log t=(2+e)*u := by try dsimp only [e,u,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring
    rw [hh]
    try dsimp only [u,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    ring
  rw [hs]
  exact hmodel.trans hm

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma fourth_half_lower (p : ℝ) (hp : 99/25 ≤ p) (hP : p ≤ 4) :
    (80+600*(4-p))/8 ≤ (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1/2) := by
  rcases coefficient_model_bounds p hp hP with ⟨ha,hA,hb,_,_,_⟩
  let e := 4-p
  let L := Real.log 2
  let U : ℝ := 1733/2500
  have hl : (6931:ℝ)/10000 ≤ L := by try dsimp only [L,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; linarith [Real.log_two_gt_d9]
  have hL : L ≤ U := by try dsimp only [L,U,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; linarith [Real.log_two_lt_d9]
  have hln : 0 ≤ L := by linarith
  have he0 : 0 ≤ e := by try dsimp only [e,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; linarith
  have he : e ≤ 1/25 := by try dsimp only [e,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; linarith
  have hsum : 0 ≤ L+U := by try dsimp only [U,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; linarith
  have hA0 : 0 ≤ (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p := by linarith
  have hprod := mul_le_mul_of_nonneg_right hA hsum
  have hcoef : 0 ≤ 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p-(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*(L+U) := by try dsimp only [U,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq] at *; nlinarith
  have hnon := mul_nonneg (sub_nonneg.mpr hL) hcoef
  have hq : (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*U^2-2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*U+(fun (p : ℝ) => 12*p^2-36*p+22) p ≤ (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*L^2-2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*L+(fun (p : ℝ) => 12*p^2-36*p+22) p := by nlinarith
  have ha4 : (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p=e^4-10*e^3+35*e^2-50*e+24 := by try dsimp only [e,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring
  have hb4 : (fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p= -4*e^3+30*e^2-70*e+50 := by try dsimp only [e,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring
  have hc4 : (fun (p : ℝ) => 12*p^2-36*p+22) p=12*e^2-60*e+70 := by try dsimp only [e,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring
  have hbern : (80+600*e)/8 ≤ (1+(6931:ℝ)/10000*e)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*U^2-2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*U+(fun (p : ℝ) => 12*p^2-36*p+22) p) := by
    rw [ha4,hb4,hc4]
    try dsimp only [U,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    have hid : (1+(6931:ℝ)/10000*e)*((e^4-10*e^3+35*e^2-50*e+24)*(1733/2500)^2-
        2*(-4*e^3+30*e^2-70*e+50)*(1733/2500)+(12*e^2-60*e+70))-(80+600*e)/8 =
      (1728617:ℝ)/781250*(1-25*e)^5+
      (1742695169427:ℝ)/976562500000*5*(25*e)*(1-25*e)^4+
      (10592267398773:ℝ)/7812500000000*10*(25*e)^2*(1-25*e)^3+
      (1809470619620163:ℝ)/1953125000000000*10*(25*e)^3*(1-25*e)^2+
      (6059382683696141:ℝ)/12207031250000000*5*(25*e)^4*(1-25*e)+
      (625289648575831:ℝ)/9536743164062500*(25*e)^5 := by ring
    have hh : 0 ≤ 1-25*e := by linarith
    have hright : 0 ≤ (1728617:ℝ)/781250*(1-25*e)^5+
      (1742695169427:ℝ)/976562500000*5*(25*e)*(1-25*e)^4+
      (10592267398773:ℝ)/7812500000000*10*(25*e)^2*(1-25*e)^3+
      (1809470619620163:ℝ)/1953125000000000*10*(25*e)^3*(1-25*e)^2+
      (6059382683696141:ℝ)/12207031250000000*5*(25*e)^4*(1-25*e)+
      (625289648575831:ℝ)/9536743164062500*(25*e)^5 := by positivity
    linarith
  have hq0 : 0 ≤ (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*U^2-2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*U+(fun (p : ℝ) => 12*p^2-36*p+22) p := by
    have hmul : 0 < 1+(6931:ℝ)/10000*e := by positivity
    have hpos : 0 < (80+600*e)/8 := by positivity
    exact nonneg_of_mul_nonneg_left (by simpa only [mul_comm] using hpos.le.trans hbern) hmul
  have hexp : 1+(6931:ℝ)/10000*e ≤ Real.exp (e*L) := by
    have hh := Real.add_one_le_exp (e*L)
    have hp := mul_le_mul_of_nonneg_left hl he0
    linarith
  have hm := mul_le_mul hexp hq hq0 (Real.exp_nonneg _)
  have heq : (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1/2)=Real.exp (e*L)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*L^2-2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*L+(fun (p : ℝ) => 12*p^2-36*p+22) p) := by
    try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    have hh : Real.log ((1:ℝ)/2)= -Real.log 2 := by rw [Real.log_div (by norm_num) (by norm_num)]; simp
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<1/2),hh]
    try dsimp only [e,L,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    congr 1 <;> ring
  rw [heq]
  exact hbern.trans hm
end PowerSumNearFour

namespace PowerSumNearFour
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma deriv_log_polynomial (r A B C t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => t^r*(A*Real.log t^2+B*Real.log t+C))
      (t^(r-1)*(r*A*Real.log t^2+(2*A+r*B)*Real.log t+(B+r*C))) t := by
  have h := (Real.hasDerivAt_rpow_const (p := r) (Or.inl ht.ne')).mul
    (((((Real.hasDerivAt_log ht.ne').pow 2).const_mul A).add
      ((Real.hasDerivAt_log ht.ne').const_mul B)).add_const C)
  convert h using 1 <;> first | rfl | (simp only [Pi.pow_apply,Pi.add_apply]; rw [Real.rpow_sub_one ht.ne']; field_simp <;> ring)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma fourth_deriv (p t : ℝ) (ht : 0 < t) : HasDerivAt ((fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p) ((fun (p t : ℝ) => t^(p-5)*((fun (p : ℝ) => (p-4)*(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) p*Real.log t^2+2*(fun (p : ℝ) => (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p+(p-4)*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) p*Real.log t+(fun (p : ℝ) => 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p+(p-4)*(fun (p : ℝ) => 12*p^2-36*p+22) p) p)) p t) t := by
  have h := deriv_log_polynomial (p-4) ((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) (2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) ((fun (p : ℝ) => 12*p^2-36*p+22) p) t ht
  rw [show p-4-1=p-5 by ring] at h
  apply h.congr_deriv
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma fifth_deriv (p t : ℝ) (ht : 0 < t) : HasDerivAt ((fun (p t : ℝ) => t^(p-5)*((fun (p : ℝ) => (p-4)*(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) p*Real.log t^2+2*(fun (p : ℝ) => (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p+(p-4)*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) p*Real.log t+(fun (p : ℝ) => 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p+(p-4)*(fun (p : ℝ) => 12*p^2-36*p+22) p) p)) p) ((fun (p t : ℝ) => t^(p-6)*((fun (p : ℝ) => p^6-15*p^5+85*p^4-225*p^3+274*p^2-120*p) p*Real.log t^2+2*(fun (p : ℝ) => 6*p^5-75*p^4+340*p^3-675*p^2+548*p-120) p*Real.log t+(fun (p : ℝ) => 30*p^4-300*p^3+1020*p^2-1350*p+548) p)) p t) t := by
  have h := deriv_log_polynomial (p-5) ((fun (p : ℝ) => (p-4)*(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) p) (2*(fun (p : ℝ) => (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p+(p-4)*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) p) ((fun (p : ℝ) => 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p+(p-4)*(fun (p : ℝ) => 12*p^2-36*p+22) p) p) t ht
  rw [show p-5-1=p-6 by ring] at h
  apply h.congr_deriv
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma sixthR_lower (p t : ℝ) (hp : 99/25 ≤ p) (hP : p ≤ 4)
    (ht : 0 < t) (hT : t ≤ 1) : -(80+600*(4-p)) ≤ (fun (p t : ℝ) => t^(p-6)*((fun (p : ℝ) => p^6-15*p^5+85*p^4-225*p^3+274*p^2-120*p) p*Real.log t^2+2*(fun (p : ℝ) => 6*p^5-75*p^4+340*p^3-675*p^2+548*p-120) p*Real.log t+(fun (p : ℝ) => 30*p^4-300*p^3+1020*p^2-1350*p+548) p)) p t := by
  simpa only [Real.rpow_def_of_pos ht,mul_comm (Real.log t) (p-6)] using sixth_lower p t hp hP ht hT

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma remainder_deriv (p t : ℝ) (ht : 0 < t) (hT : t < 1) :
    HasDerivAt ((fun (p t : ℝ) => (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t-(80+600*(4-p))*t*(1-t)) p) ((fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-5)*((fun (p : ℝ) => (p-4)*(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) p*Real.log t^2+2*(fun (p : ℝ) => (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p+(p-4)*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) p*Real.log t+(fun (p : ℝ) => 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p+(p-4)*(fun (p : ℝ) => 12*p^2-36*p+22) p) p)) p t-(fun (p t : ℝ) => t^(p-5)*((fun (p : ℝ) => (p-4)*(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) p*Real.log t^2+2*(fun (p : ℝ) => (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p+(p-4)*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) p*Real.log t+(fun (p : ℝ) => 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p+(p-4)*(fun (p : ℝ) => 12*p^2-36*p+22) p) p)) p (1-t)-(80+600*(4-p))*(1-2*t)) p t) t := by
  have hm := (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
  have hr := (fourth_deriv p (1-t) (by linarith)).comp t hm
  have h := ((fourth_deriv p t ht).add hr).sub (((hasDerivAt_id t).mul hm).const_mul (80+600*(4-p)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    ring
  · filter_upwards [] with y
    try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma remainderDeriv_deriv (p t : ℝ) (ht : 0 < t) (hT : t < 1) :
    HasDerivAt ((fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-5)*((fun (p : ℝ) => (p-4)*(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) p*Real.log t^2+2*(fun (p : ℝ) => (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p+(p-4)*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) p*Real.log t+(fun (p : ℝ) => 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p+(p-4)*(fun (p : ℝ) => 12*p^2-36*p+22) p) p)) p t-(fun (p t : ℝ) => t^(p-5)*((fun (p : ℝ) => (p-4)*(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) p*Real.log t^2+2*(fun (p : ℝ) => (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p+(p-4)*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) p*Real.log t+(fun (p : ℝ) => 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p+(p-4)*(fun (p : ℝ) => 12*p^2-36*p+22) p) p)) p (1-t)-(80+600*(4-p))*(1-2*t)) p) ((fun (p t : ℝ) => t^(p-6)*((fun (p : ℝ) => p^6-15*p^5+85*p^4-225*p^3+274*p^2-120*p) p*Real.log t^2+2*(fun (p : ℝ) => 6*p^5-75*p^4+340*p^3-675*p^2+548*p-120) p*Real.log t+(fun (p : ℝ) => 30*p^4-300*p^3+1020*p^2-1350*p+548) p)) p t+(fun (p t : ℝ) => t^(p-6)*((fun (p : ℝ) => p^6-15*p^5+85*p^4-225*p^3+274*p^2-120*p) p*Real.log t^2+2*(fun (p : ℝ) => 6*p^5-75*p^4+340*p^3-675*p^2+548*p-120) p*Real.log t+(fun (p : ℝ) => 30*p^4-300*p^3+1020*p^2-1350*p+548) p)) p (1-t)+(2*(80+600*(4-p)))) t := by
  have hm := (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
  have hr := (fifth_deriv p (1-t) (by linarith)).comp t hm
  have h := ((fifth_deriv p t ht).sub hr).sub
    (((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).const_mul 2)).const_mul (80+600*(4-p)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [] with y
    rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma remainderDeriv_monotone (p : ℝ) (hp : 99/25 ≤ p) (hP : p ≤ 4) :
    MonotoneOn ((fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-5)*((fun (p : ℝ) => (p-4)*(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) p*Real.log t^2+2*(fun (p : ℝ) => (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p+(p-4)*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) p*Real.log t+(fun (p : ℝ) => 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p+(p-4)*(fun (p : ℝ) => 12*p^2-36*p+22) p) p)) p t-(fun (p t : ℝ) => t^(p-5)*((fun (p : ℝ) => (p-4)*(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) p*Real.log t^2+2*(fun (p : ℝ) => (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p+(p-4)*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) p*Real.log t+(fun (p : ℝ) => 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p+(p-4)*(fun (p : ℝ) => 12*p^2-36*p+22) p) p)) p (1-t)-(80+600*(4-p))*(1-2*t)) p) (Set.Ioo 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro t ht
    exact (remainderDeriv_deriv p t ht.1 ht.2).continuousAt.continuousWithinAt
  · intro t ht
    have ht' := interior_subset ht
    exact (remainderDeriv_deriv p t ht'.1 ht'.2).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := interior_subset ht
    rw [(remainderDeriv_deriv p t ht'.1 ht'.2).deriv]
    have h1 := sixthR_lower p t hp hP ht'.1 ht'.2.le
    have h2 := sixthR_lower p (1-t) hp hP (by linarith [ht'.2]) (by linarith [ht'.1])
    linarith

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma remainderDeriv_nonpos (p t : ℝ) (hp : 99/25 ≤ p) (hP : p ≤ 4)
    (ht : 0 < t) (hT : t ≤ 1/2) : (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-5)*((fun (p : ℝ) => (p-4)*(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) p*Real.log t^2+2*(fun (p : ℝ) => (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p+(p-4)*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) p*Real.log t+(fun (p : ℝ) => 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p+(p-4)*(fun (p : ℝ) => 12*p^2-36*p+22) p) p)) p t-(fun (p t : ℝ) => t^(p-5)*((fun (p : ℝ) => (p-4)*(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) p*Real.log t^2+2*(fun (p : ℝ) => (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p+(p-4)*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) p*Real.log t+(fun (p : ℝ) => 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p+(p-4)*(fun (p : ℝ) => 12*p^2-36*p+22) p) p)) p (1-t)-(80+600*(4-p))*(1-2*t)) p t ≤ 0 := by
  have h := remainderDeriv_monotone p hp hP ⟨ht,by linarith⟩ (by norm_num : (1/2:ℝ) ∈ Set.Ioo 0 1) hT
  have he : (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-5)*((fun (p : ℝ) => (p-4)*(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) p*Real.log t^2+2*(fun (p : ℝ) => (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p+(p-4)*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) p*Real.log t+(fun (p : ℝ) => 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p+(p-4)*(fun (p : ℝ) => 12*p^2-36*p+22) p) p)) p t-(fun (p t : ℝ) => t^(p-5)*((fun (p : ℝ) => (p-4)*(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) p*Real.log t^2+2*(fun (p : ℝ) => (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p+(p-4)*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) p*Real.log t+(fun (p : ℝ) => 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p+(p-4)*(fun (p : ℝ) => 12*p^2-36*p+22) p) p)) p (1-t)-(80+600*(4-p))*(1-2*t)) p (1/2)=0 := by norm_num []
  exact h.trans_eq he

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma remainder_antitone (p : ℝ) (hp : 99/25 ≤ p) (hP : p ≤ 4) :
    AntitoneOn ((fun (p t : ℝ) => (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t-(80+600*(4-p))*t*(1-t)) p) (Set.Ioc 0 (1/2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 (1/2:ℝ))
  · intro t ht
    exact (remainder_deriv p t ht.1 (by linarith [ht.2])).continuousAt.continuousWithinAt
  · intro t ht
    have ht' := interior_subset ht
    exact (remainder_deriv p t ht'.1 (by linarith [ht'.2])).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := interior_subset ht
    rw [(remainder_deriv p t ht'.1 (by linarith [ht'.2])).deriv]
    exact remainderDeriv_nonpos p t hp hP ht'.1 ht'.2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma remainder_half_nonneg (p : ℝ) (hp : 99/25 ≤ p) (hP : p ≤ 4) :
    0 ≤ (fun (p t : ℝ) => (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t-(80+600*(4-p))*t*(1-t)) p (1/2) := by
  have h := fourth_half_lower p hp hP
  norm_num only [show (1:ℝ)-1/2=1/2 by norm_num]
  linarith

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma remainder_nonneg (p t : ℝ) (hp : 99/25 ≤ p) (hP : p ≤ 4)
    (ht : 0 < t) (hT : t ≤ 1/2) : 0 ≤ (fun (p t : ℝ) => (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t-(80+600*(4-p))*t*(1-t)) p t := by
  have h := remainder_antitone p hp hP ⟨ht,hT⟩ (by norm_num : (1/2:ℝ) ∈ Set.Ioc 0 (1/2)) hT
  exact (remainder_half_nonneg p hp hP).trans h


end PowerSumNearFour
open Set Filter MeasureTheory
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

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma g0_continuous (p : ℝ) (hp : 3 < p) : ContinuousOn ((fun (p t : ℝ) => t^p*Real.log t^2) p) (Icc 0 1) := by
  simpa [] using! (continuousOn_log_polynomial p 1 0 0 (by linarith)).mono
    (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun t ht => ht.1)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma g1_continuous (p : ℝ) (hp : 3 < p) : ContinuousOn ((fun (p t : ℝ) => t^(p-1)*(p*Real.log t^2+2*Real.log t)) p) (Icc 0 1) := by
  simpa [] using! (continuousOn_log_polynomial (p-1) p 2 0 (by linarith)).mono
    (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun t ht => ht.1)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma g2_continuous (p : ℝ) (hp : 3 < p) : ContinuousOn ((fun (p t : ℝ) => t^(p-2)*(p*(p-1)*Real.log t^2+(4*p-2)*Real.log t+2)) p) (Icc 0 1) := by
  exact (continuousOn_log_polynomial (p-2) (p*(p-1)) (4*p-2) 2 (by linarith)).mono
    (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun t ht => ht.1)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma g3_continuous (p : ℝ) (hp : 3 < p) : ContinuousOn ((fun (p t : ℝ) => t^(p-3)*(p*(p-1)*(p-2)*Real.log t^2+(6*p^2-12*p+4)*Real.log t+6*p-6)) p) (Icc 0 1) := by
  convert! (continuousOn_log_polynomial (p-3) (p*(p-1)*(p-2)) (6*p^2-12*p+4) (6*p-6) (by linarith)).mono
    (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun t ht => ht.1) using 1
  funext t
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma g0_deriv (p t : ℝ) (ht : 0 < t) : HasDerivAt ((fun (p t : ℝ) => t^p*Real.log t^2) p) ((fun (p t : ℝ) => t^(p-1)*(p*Real.log t^2+2*Real.log t)) p t) t := by
  simpa [] using! deriv_log_polynomial p 1 0 0 t ht
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma g1_deriv (p t : ℝ) (ht : 0 < t) : HasDerivAt ((fun (p t : ℝ) => t^(p-1)*(p*Real.log t^2+2*Real.log t)) p) ((fun (p t : ℝ) => t^(p-2)*(p*(p-1)*Real.log t^2+(4*p-2)*Real.log t+2)) p t) t := by
  have h := deriv_log_polynomial (p-1) p 2 0 t ht
  convert! h using 1 <;> first | (funext t; try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring) | (try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; rw [show p-1-1=p-2 by ring]; ring)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma g2_deriv (p t : ℝ) (ht : 0 < t) : HasDerivAt ((fun (p t : ℝ) => t^(p-2)*(p*(p-1)*Real.log t^2+(4*p-2)*Real.log t+2)) p) ((fun (p t : ℝ) => t^(p-3)*(p*(p-1)*(p-2)*Real.log t^2+(6*p^2-12*p+4)*Real.log t+6*p-6)) p t) t := by
  have h := deriv_log_polynomial (p-2) (p*(p-1)) (4*p-2) 2 t ht
  convert! h using 1 <;> first | rfl | (try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; rw [show p-2-1=p-3 by ring]; ring)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma g3_deriv (p t : ℝ) (ht : 0 < t) : HasDerivAt ((fun (p t : ℝ) => t^(p-3)*(p*(p-1)*(p-2)*Real.log t^2+(6*p^2-12*p+4)*Real.log t+6*p-6)) p) ((fun (p t : ℝ) => t^(p-4)*(p*(p-1)*(p-2)*(p-3)*Real.log t^2+(8*p^3-36*p^2+44*p-12)*Real.log t+(12*p^2-36*p+22))) p t) t := by
  have h := deriv_log_polynomial (p-3) (p*(p-1)*(p-2)) (6*p^2-12*p+4) (6*p-6) t ht
  convert! h using 1 <;> first | (funext t; try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring) | (try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; rw [show p-3-1=p-4 by ring]; ring)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma g4_integrable (p : ℝ) (hp : 3 < p) : IntervalIntegrable ((fun (p t : ℝ) => t^(p-4)*(p*(p-1)*(p-2)*(p-3)*Real.log t^2+(8*p^3-36*p^2+44*p-12)*Real.log t+(12*p^2-36*p+22))) p) volume 0 1 := by
  exact intervalIntegrable_log_polynomial (p-4) (p*(p-1)*(p-2)*(p-3))
    (8*p^3-36*p^2+44*p-12) (12*p^2-36*p+22) (by linarith)

end PowerSumRealEndpoint
namespace PowerSumNearFour
open Set MeasureTheory Filter PowerSumFourPeano
open scoped Topology

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma fourth_eq_g4 (p : ℝ) : (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p=(fun (p t : ℝ) => t^(p-4)*(p*(p-1)*(p-2)*(p-3)*Real.log t^2+(8*p^3-36*p^2+44*p-12)*Real.log t+(12*p^2-36*p+22))) p := by
  funext t
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma fourth_integrable (p : ℝ) (hp : 3 < p) : IntervalIntegrable ((fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p) volume 0 1 := by
  rw [fourth_eq_g4]
  exact PowerSumRealEndpoint.g4_integrable p hp

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma remainder_integrable (p : ℝ) (hp : 3 < p) : IntervalIntegrable ((fun (p t : ℝ) => (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t-(80+600*(4-p))*t*(1-t)) p) volume 0 1 := by
  have hr : IntervalIntegrable (fun t => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) volume 0 1 := by
    simpa using ((fourth_integrable p hp).comp_sub_left 1).symm
  have hc : Continuous (fun t : ℝ => (80+600*(4-p))*t*(1-t)) := by fun_prop
  exact ((fourth_integrable p hp).add hr).sub (hc.intervalIntegrable 0 1)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma remainder_continuousOn (p a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    ContinuousOn ((fun (p t : ℝ) => (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t-(80+600*(4-p))*t*(1-t)) p) (Icc a b) := by
  intro t ht
  exact (remainder_deriv p t (lt_of_lt_of_le ha ht.1) (lt_of_le_of_lt ht.2 hb)).continuousAt.continuousWithinAt

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma remainderDeriv_continuousOn (p a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    ContinuousOn ((fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-5)*((fun (p : ℝ) => (p-4)*(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) p*Real.log t^2+2*(fun (p : ℝ) => (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p+(p-4)*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) p*Real.log t+(fun (p : ℝ) => 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p+(p-4)*(fun (p : ℝ) => 12*p^2-36*p+22) p) p)) p t-(fun (p t : ℝ) => t^(p-5)*((fun (p : ℝ) => (p-4)*(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) p*Real.log t^2+2*(fun (p : ℝ) => (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p+(p-4)*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) p*Real.log t+(fun (p : ℝ) => 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p+(p-4)*(fun (p : ℝ) => 12*p^2-36*p+22) p) p)) p (1-t)-(80+600*(4-p))*(1-2*t)) p) (Icc a b) := by
  intro t ht
  exact (remainderDeriv_deriv p t (lt_of_lt_of_le ha ht.1) (lt_of_le_of_lt ht.2 hb)).continuousAt.continuousWithinAt

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma weighted_difference_cutoff (p n m a : ℝ) (hp : 99/25 ≤ p) (hP : p ≤ 4)
    (hn : 0 < n) (hnm : n ≤ m) (ha : 0 < a) (ha2 : a ≤ 1/2) :
    -(((fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t) n a-(fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t) m a)*(fun (p t : ℝ) => (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t-(80+600*(4-p))*t*(1-t)) p a) ≤
      ∫t in a..(1/2:ℝ),((fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t-(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) m t)*(fun (p t : ℝ) => (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t-(80+600*(4-p))*t*(1-t)) p t := by
  apply CumulativeKernelComparison.weighted_cutoff_lower a (1/2) ha2
    (fun t => (fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t) n t-(fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t) m t) (fun t => (fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t-(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) m t)
    ((fun (p t : ℝ) => (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t-(80+600*(4-p))*t*(1-t)) p) ((fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-5)*((fun (p : ℝ) => (p-4)*(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) p*Real.log t^2+2*(fun (p : ℝ) => (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p+(p-4)*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) p*Real.log t+(fun (p : ℝ) => 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p+(p-4)*(fun (p : ℝ) => 12*p^2-36*p+22) p) p)) p t-(fun (p t : ℝ) => t^(p-5)*((fun (p : ℝ) => (p-4)*(fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) p*Real.log t^2+2*(fun (p : ℝ) => (fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p+(p-4)*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) p*Real.log t+(fun (p : ℝ) => 2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p+(p-4)*(fun (p : ℝ) => 12*p^2-36*p+22) p) p)) p (1-t)-(80+600*(4-p))*(1-2*t)) p)
  · exact ((continuous_iff_continuousAt.mpr (fun t => (cumulative_deriv n t).continuousAt)).sub
      (continuous_iff_continuousAt.mpr (fun t => (cumulative_deriv m t).continuousAt))).continuousOn
  · exact remainder_continuousOn p a (1/2) ha (by norm_num)
  · intro t ht
    exact (cumulative_deriv n t).sub (cumulative_deriv m t)
  · intro t ht
    exact remainder_deriv p t (by linarith [ht.1]) (by linarith [ht.2])
  · exact ((continuous_kernel n).sub (continuous_kernel m)).intervalIntegrable a (1/2)
  · exact (remainderDeriv_continuousOn p a (1/2) ha (by norm_num)).intervalIntegrable_of_Icc ha2
  · intro t ht
    exact cumulative_difference_nonneg n m t hn hnm (by linarith [ht.1])
  · exact remainder_half_nonneg p hp hP
  · intro t ht
    exact remainderDeriv_nonpos p t hp hP (by linarith [ht.1]) ht.2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma cube_fourth_limit (p : ℝ) (hp : 3 < p) :
    Tendsto (fun t : ℝ => t^3*(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t) (𝓝[>] 0) (𝓝 0) := by
  have h := PowerSumRealEndpoint.tendsto_log_polynomial (p-1) ((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p) (2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p) ((fun (p : ℝ) => 12*p^2-36*p+22) p) (by linarith)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  have he : t^3*t^(p-4)=t^(p-1) := by
    rw [←Real.rpow_natCast,←Real.rpow_add ht0]
    congr 1
    ring
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  rw [←mul_assoc,he]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma cube_remainder_limit (p : ℝ) (hp : 3 < p) :
    Tendsto (fun t : ℝ => t^3*(fun (p t : ℝ) => (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t-(80+600*(4-p))*t*(1-t)) p t) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ => t^3*(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)-(80+600*(4-p))*t^4*(1-t)) 0 := by
    dsimp only
    fun_prop (disch := norm_num)
  have hh : Tendsto (fun t : ℝ => t^3*(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)-(80+600*(4-p))*t^4*(1-t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have h := (cube_fourth_limit p hp).add hh
  convert h using 1 <;> first | (funext t; try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring) | simp

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma cumulative_remainder_limit (p n m : ℝ) (hp : 99/25 ≤ p) (hP : p ≤ 4)
    (hn : 0 < n) (hnm : n ≤ m) :
    Tendsto (fun t : ℝ => ((fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t) n t-(fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t) m t)*(fun (p t : ℝ) => (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t-(80+600*(4-p))*t*(1-t)) p t) (𝓝[>] 0) (𝓝 0) := by
  have he : ∀ᶠt : ℝ in 𝓝[>] 0,0 < t ∧ t ≤ 1/2 := Ioc_mem_nhdsGT (by norm_num)
  have hlim : Tendsto (fun t : ℝ => (t^3/(3*n^2))*(fun (p t : ℝ) => (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t-(80+600*(4-p))*t*(1-t)) p t) (𝓝[>] 0) (𝓝 0) := by
    convert (cube_remainder_limit p (by linarith)).div_const (3*n^2) using 1 <;> first | (funext t; ring) | simp
  apply squeeze_zero' _ _ hlim
  · filter_upwards [he] with t ht
    exact mul_nonneg (cumulative_difference_nonneg n m t hn hnm ht.1.le) (remainder_nonneg p t hp hP ht.1 ht.2)
  · filter_upwards [he] with t ht
    have hb := (sub_le_self ((fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t) n t) (cumulative_nonneg m t ht.1.le)).trans (cumulative_le_cube n t hn ht.1.le)
    exact mul_le_mul_of_nonneg_right hb (remainder_nonneg p t hp hP ht.1 ht.2)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma weighted_difference_integrable (p n m : ℝ) (hp : 3 < p) :
    IntervalIntegrable (fun t => ((fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t-(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) m t)*(fun (p t : ℝ) => (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t-(80+600*(4-p))*t*(1-t)) p t) volume 0 (1/2) := by
  have hr := (remainder_integrable p hp).mono_set (show uIcc (0:ℝ) (1/2) ⊆ uIcc 0 1 by
    simp only [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2),Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    intro t ht
    constructor <;> linarith [ht.1,ht.2])
  exact hr.continuousOn_mul ((continuous_kernel n).sub (continuous_kernel m)).continuousOn

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma weighted_difference_nonneg (p n m : ℝ) (hp : 99/25 ≤ p) (hP : p ≤ 4)
    (hn : 0 < n) (hnm : n ≤ m) :
    0 ≤ ∫t in (0:ℝ)..(1/2),((fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t-(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) m t)*(fun (p t : ℝ) => (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t-(80+600*(4-p))*t*(1-t)) p t := by
  apply CumulativeKernelComparison.integral_nonneg_of_cutoff_bounds (1/2) (by norm_num)
    (fun t => ((fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t-(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) m t)*(fun (p t : ℝ) => (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t-(80+600*(4-p))*t*(1-t)) p t)
    (fun t => ((fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t) n t-(fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t) m t)*(fun (p t : ℝ) => (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t-(80+600*(4-p))*t*(1-t)) p t)
  · intro a ha hA
    exact weighted_difference_cutoff p n m a hp hP hn hnm ha hA.le
  · exact cumulative_remainder_limit p n m hp hP hn hnm
  · exact cutoff_integral_tendsto (1/2) (by norm_num) _ (weighted_difference_integrable p n m (by linarith))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma symmetric_integral (p : ℝ) (hp : 3 < p) (n : ℕ) :
    (∫t in (0:ℝ)..1,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t*(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t)=
      ∫t in (0:ℝ)..(1/2),(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t*(fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t := by
  have hi : IntervalIntegrable (fun t => (fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t*(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t) volume 0 1 :=
    (fourth_integrable p hp).continuousOn_mul (continuous_kernel n).continuousOn
  have hh : (1/2:ℝ) ∈ uIcc (0:ℝ) 1 := by norm_num
  have h0 := hi.mono_set (uIcc_subset_uIcc (left_mem_uIcc) hh)
  have h1 := hi.mono_set (uIcc_subset_uIcc hh (right_mem_uIcc))
  rw [←intervalIntegral.integral_add_adjacent_intervals h0 h1]
  have he := intervalIntegral.integral_comp_sub_left
    (fun t => (fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t*(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t) (a:=(0:ℝ)) (b:=(1/2:ℝ)) 1
  norm_num only [show (1:ℝ)-1/2=1/2 by norm_num,sub_zero] at he
  rw [←he]
  have hr : IntervalIntegrable (fun t => (fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n (1-t)*(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) volume 0 (1/2) := by
    convert (h1.comp_sub_left 1).symm using 1 <;> norm_num
  rw [←intervalIntegral.integral_add h0 hr]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  have hkr := kernel_reflect n t
  dsimp only at hkr
  rw [hkr]
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma kernel_fourth_integral_antitone (p : ℝ) (hp : 99/25 ≤ p) (hP : p ≤ 4)
    (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    (∫t in (0:ℝ)..1,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) m t*(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t) ≤ ∫t in (0:ℝ)..1,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t*(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t := by
  have hp3 : 3 < p := by linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hnm0 : (n:ℝ) ≤ m := by exact_mod_cast hnm
  have hw := weighted_difference_nonneg p n m hp hP hn0 hnm0
  have hq := quadratic_kernel_difference_half_nonneg n m hn hnm
  have hI (k : ℕ) : IntervalIntegrable (fun t => (fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) k t*(fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t) volume 0 (1/2) := by
    have hr := (remainder_integrable p hp3).continuousOn_mul (continuous_kernel k).continuousOn
    have hc : Continuous (fun t : ℝ => (fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) k t*((80+600*(4-p))*t*(1-t))) := (continuous_kernel k).mul (by fun_prop)
    have hh : IntervalIntegrable (fun t => (fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) k t*(fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t) volume 0 1 := by
      convert hr.add (hc.intervalIntegrable 0 1) using 1
      funext t
      try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
      ring
    exact hh.mono_set (by norm_num [Set.uIcc_of_le]; intro t ht; constructor <;> linarith [ht.1,ht.2])
  have hqC : Continuous (fun t : ℝ => ((fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t-(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) m t)*(t*(1-t))) :=
    ((continuous_kernel n).sub (continuous_kernel m)).mul (by fun_prop)
  have he : (∫t in (0:ℝ)..(1/2),(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t*(fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t)-
      (∫t in (0:ℝ)..(1/2),(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) m t*(fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t)=
      (∫t in (0:ℝ)..(1/2),((fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t-(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) m t)*(fun (p t : ℝ) => (fun (p t : ℝ) => (fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t+(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p (1-t)) p t-(80+600*(4-p))*t*(1-t)) p t)+
      (80+600*(4-p))*(∫t in (0:ℝ)..(1/2),((fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t-(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) m t)*(t*(1-t))) := by
    rw [←intervalIntegral.integral_sub (hI n) (hI m),←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add (weighted_difference_integrable p n m hp3) ((hqC.intervalIntegrable 0 (1/2)).const_mul (80+600*(4-p)))]
    apply intervalIntegral.integral_congr
    intro t ht
    try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    ring
  rw [symmetric_integral p hp3,symmetric_integral p hp3]
  have hD : 0 ≤ 80+600*(4-p) := by linarith
  have hqD := mul_nonneg hD hq
  linarith

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma trapezoid_g0_error (p : ℝ) (hp : 3 < p) (n : ℕ) (hn : 1 ≤ n) :
    trapezoidal_integral ((fun (p t : ℝ) => t^p*Real.log t^2) p) n 0 1-(∫t in (0:ℝ)..1,(fun (p t : ℝ) => t^p*Real.log t^2) p t)=
      -(1/24:ℝ)*(∫t in (0:ℝ)..1,(fun (n t : ℝ) => (Int.fract (n*t))^2*(1-Int.fract (n*t))^2/n^4) n t*(fun (p t : ℝ) => t^(p-4)*((fun (p : ℝ) => p^4-6*p^3+11*p^2-6*p) p*Real.log t^2+2*(fun (p : ℝ) => 4*p^3-18*p^2+22*p-6) p*Real.log t+(fun (p : ℝ) => 12*p^2-36*p+22) p)) p t) := by
  have he := TrapezoidFourth.composite_error n (by omega)
    ((fun (p t : ℝ) => t^p*Real.log t^2) p) ((fun (p t : ℝ) => t^(p-1)*(p*Real.log t^2+2*Real.log t)) p) ((fun (p t : ℝ) => t^(p-2)*(p*(p-1)*Real.log t^2+(4*p-2)*Real.log t+2)) p)
    ((fun (p t : ℝ) => t^(p-3)*(p*(p-1)*(p-2)*Real.log t^2+(6*p^2-12*p+4)*Real.log t+6*p-6)) p) ((fun (p t : ℝ) => t^(p-4)*(p*(p-1)*(p-2)*(p-3)*Real.log t^2+(8*p^3-36*p^2+44*p-12)*Real.log t+(12*p^2-36*p+22))) p)
    (PowerSumRealEndpoint.g0_continuous p hp) (PowerSumRealEndpoint.g1_continuous p hp)
    (PowerSumRealEndpoint.g2_continuous p hp) (PowerSumRealEndpoint.g3_continuous p hp)
    (fun t ht => PowerSumRealEndpoint.g0_deriv p t ht.1)
    (fun t ht => PowerSumRealEndpoint.g1_deriv p t ht.1)
    (fun t ht => PowerSumRealEndpoint.g2_deriv p t ht.1)
    (fun t ht => PowerSumRealEndpoint.g3_deriv p t ht.1)
    (PowerSumRealEndpoint.g4_integrable p hp)
  rw [←fourth_eq_g4] at he
  simpa only [trapezoidal_error,neg_mul,Real.log_one,Real.log_zero,
    zero_pow (by norm_num : 2 ≠ 0),mul_zero,zero_mul,add_zero,zero_add,sub_self,zero_div,zero_sub] using he

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma trapezoid_g0_monotone (p : ℝ) (hp : 99/25 ≤ p) (hP : p ≤ 4)
    (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    trapezoidal_integral ((fun (p t : ℝ) => t^p*Real.log t^2) p) n 0 1 ≤
      trapezoidal_integral ((fun (p t : ℝ) => t^p*Real.log t^2) p) m 0 1 := by
  have en := trapezoid_g0_error p (by linarith) n hn
  have em := trapezoid_g0_error p (by linarith) m (le_trans hn hnm)
  have hi := kernel_fourth_integral_antitone p hp hP n m hn hnm
  linarith

end PowerSumNearFour
open MeasureTheory Set
namespace PeanoKernelTwo

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma kernel_continuous :
    Continuous (fun t : ℝ => (Int.fract t)*(1-Int.fract t)) := by
  have h : Continuous (fun t : ℝ => t*(1-t)) := by fun_prop
  simpa only [Function.comp_def] using h.continuousOn.comp_fract'' (by norm_num)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma kernel_periodic :
    Function.Periodic (fun t : ℝ => (Int.fract t)*(1-Int.fract t)) 1 := by
  intro t
  simp only [Int.fract_add_one]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma unit_integral (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ t in 0..s, (Int.fract t)*(1-Int.fract t)) =
      s^2/2-s^3/3 := by
  have heq : (∫ t in 0..s, (Int.fract t)*(1-Int.fract t)) =
      ∫ t in 0..s, t*(1-t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc 0 s := by simpa only [Set.uIcc_of_le hs] using ht
    dsimp only
    by_cases h1 : t = 1
    · subst t
      norm_num
    · rw [Int.fract_eq_self.mpr ⟨ht'.1, lt_of_le_of_ne (ht'.2.trans hs1) h1⟩]
  rw [heq]
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => t^2/2-t^3/3) (t*(1-t)) t := by
    convert (((hasDerivAt_id t).pow 2).div_const 2).sub (((hasDerivAt_id t).pow 3).div_const 3) using 1 <;> first | rfl | (simp only [Pi.pow_apply,id_eq]; norm_num; ring)
  have hc : Continuous (fun t : ℝ => t*(1-t)) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ht => hd t)
    (hc.intervalIntegrable 0 s)
  simpa using h

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma integer_integral (m : ℤ) :
    (∫ t in 0..(m:ℝ), (Int.fract t)*(1-Int.fract t)) = (m:ℝ)/6 := by
  have h := kernel_periodic.intervalIntegral_add_zsmul_eq m 0
    (fun a b => kernel_continuous.intervalIntegrable a b)
  have hu := unit_integral 1 (by norm_num) (by norm_num)
  norm_num at hu
  simpa only [zero_add, zsmul_eq_mul, mul_one, hu, div_eq_mul_inv, one_mul] using h

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma prefix_integral (m : ℤ) (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ t in 0..((m:ℝ)+s), (Int.fract t)*(1-Int.fract t)) =
      (m:ℝ)/6+s^2/2-s^3/3 := by
  have ht : (∫ t in (m:ℝ)..(m:ℝ)+s, (Int.fract t)*(1-Int.fract t)) =
      s^2/2-s^3/3 := by
    have h := intervalIntegral.integral_comp_add_left
      (fun t : ℝ => (Int.fract t)*(1-Int.fract t)) (a := 0) (b := s) (m:ℝ)
    simp only [Int.fract_intCast_add, add_zero] at h
    rw [← h]
    exact unit_integral s hs hs1
  have h := intervalIntegral.integral_add_adjacent_intervals
    (kernel_continuous.intervalIntegrable (μ := volume) 0 (m:ℝ))
    (kernel_continuous.intervalIntegrable (μ := volume) (m:ℝ) ((m:ℝ)+s))
  rw [integer_integral, ht] at h
  linarith

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma prefix_derivative_sign (y : ℝ) (hy : 0 ≤ y) :
    y*((Int.fract y)*(1-Int.fract y))-
      3*(∫ t in 0..y, (Int.fract t)*(1-Int.fract t)) ≤ 0 := by
  let s := Int.fract y
  let m := Int.floor y
  have hs : 0 ≤ s := Int.fract_nonneg y
  have hs1 : s ≤ 1 := (Int.fract_lt_one y).le
  have hm : 0 ≤ (m:ℝ) := by exact_mod_cast (Int.floor_nonneg.mpr hy)
  have hy' : y = (m:ℝ)+s := (Int.floor_add_fract y).symm
  have heq := prefix_integral m s hs hs1
  rw [← hy'] at heq
  change y*(s*(1-s))-3*(∫ t in 0..y, (Int.fract t)*(1-Int.fract t)) ≤ 0
  rw [heq,hy']
  have hp : s*(1-s) ≤ 1/4 := by nlinarith [sq_nonneg (s-1/2)]
  have hh := mul_nonpos_of_nonneg_of_nonpos hm (show s*(1-s)-1/2 ≤ 0 by linarith)
  nlinarith [sq_nonneg s]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma prefix_ratio_deriv (y : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun y : ℝ =>
      (∫ t in 0..y, (Int.fract t)*(1-Int.fract t))/y^3)
      ((y*((Int.fract y)*(1-Int.fract y))-
        3*(∫ t in 0..y, (Int.fract t)*(1-Int.fract t)))/y^4) y := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (kernel_continuous.intervalIntegrable 0 y)
    kernel_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    kernel_continuous.continuousAt
  have h := h.div ((hasDerivAt_id y).pow 3) (pow_ne_zero 3 hy)
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply, id_eq, Nat.reduceSub]
  field_simp [hy]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma prefix_ratio_antitone :
    AntitoneOn (fun y : ℝ =>
      (∫ t in 0..y, (Int.fract t)*(1-Int.fract t))/y^3) (Ioi 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi (0:ℝ))
    (f' := fun y => (y*((Int.fract y)*(1-Int.fract y))-
      3*(∫ t in 0..y, (Int.fract t)*(1-Int.fract t)))/y^4)
  · intro y hy
    exact (prefix_ratio_deriv y (ne_of_gt hy)).continuousAt.continuousWithinAt
  · intro y hy
    exact (prefix_ratio_deriv y (ne_of_gt (interior_subset hy))).hasDerivWithinAt
  · intro y hy
    exact div_nonpos_of_nonpos_of_nonneg
      (prefix_derivative_sign y (le_of_lt (interior_subset hy))) (by positivity)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma cumulative_dilation_antitone (a n m : ℝ) (ha : 0 ≤ a) (hn : 0 < n) (hnm : n ≤ m) :
    (∫ t in 0..a, (Int.fract (m*t))*(1-Int.fract (m*t))/m^2) ≤
      ∫ t in 0..a, (Int.fract (n*t))*(1-Int.fract (n*t))/n^2 := by
  by_cases ha0 : a = 0
  · subst a
    simp
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hm : 0 < m := hn.trans_le hnm
  have heq (v : ℝ) (hv : 0 < v) :
      (∫ t in 0..a, (Int.fract (v*t))*(1-Int.fract (v*t))/v^2) =
        a^3*((∫ t in 0..(v*a), (Int.fract t)*(1-Int.fract t))/(v*a)^3) := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_mul_left
        (fun t : ℝ => (Int.fract t)*(1-Int.fract t)) hv.ne']
    simp only [mul_zero, smul_eq_mul]
    field_simp [hv.ne', ha0] <;> ring
  rw [heq m hm, heq n hn]
  exact mul_le_mul_of_nonneg_left
    (prefix_ratio_antitone (mul_pos hn ha') (mul_pos hm ha')
      (mul_le_mul_of_nonneg_right hnm ha)) (pow_nonneg ha 3)
end PeanoKernelTwo

open Set MeasureTheory Filter
open scoped Topology

namespace PowerSumDenominator
open Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma continuous_kernel (n : ℝ) : Continuous ((fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n) :=
  (PeanoKernelTwo.kernel_continuous.comp (by fun_prop)).div_const _
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma cumulative_deriv (n a : ℝ) : HasDerivAt ((fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n t) n) ((fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n a) a := by
  exact intervalIntegral.integral_hasDerivAt_right ((continuous_kernel n).intervalIntegrable 0 a)
    (continuous_kernel n).aestronglyMeasurable.stronglyMeasurableAtFilter (continuous_kernel n).continuousAt
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma cumulative_nonneg (n m a : ℝ) (hn : 0 < n) (hnm : n ≤ m) (ha : 0 ≤ a) :
    0 ≤ (fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n t) n a-(fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n t) m a :=
  sub_nonneg.mpr (PeanoKernelTwo.cumulative_dilation_antitone a n m ha hn hnm)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma half_power_comparison (n m r : ℝ) (hn : 0 < n) (hnm : n ≤ m) (hr : 1 ≤ r) :
    (∫ t in (0:ℝ)..(1/2),(fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) m t*(t^r+(1-t)^r)) ≤
      ∫ t in (0:ℝ)..(1/2),(fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n t*(t^r+(1-t)^r) := by
  let C := fun t => (fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n t) n t-(fun (n a : ℝ) => ∫ t in 0..a,(fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n t) m t
  let Cp := fun t => (fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n t-(fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) m t
  let R := fun t : ℝ => t^r+(1-t)^r
  let Rp := fun t : ℝ => r*(t^(r-1)-(1-t)^(r-1))
  have hCc : Continuous C := by
    exact continuous_iff_continuousAt.mpr (fun t => ((cumulative_deriv n t).sub (cumulative_deriv m t)).continuousAt)
  have hCpc : Continuous Cp := (continuous_kernel n).sub (continuous_kernel m)
  have hRc : Continuous R := by
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ r)).add
      ((Real.continuous_rpow_const (by linarith : 0 ≤ r)).comp (continuous_const.sub continuous_id))
  have hRpc : Continuous Rp := by
    exact continuous_const.mul ((Real.continuous_rpow_const (by linarith : 0 ≤ r-1)).sub
      ((Real.continuous_rpow_const (by linarith : 0 ≤ r-1)).comp (continuous_const.sub continuous_id)))
  have hRd (t : ℝ) : HasDerivAt R (Rp t) t := by
    have h0 := Real.hasDerivAt_rpow_const (x := t) (p := r) (Or.inr hr)
    have h1 := (Real.hasDerivAt_rpow_const (x := 1-t) (p := r) (Or.inr hr)).comp t
      ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))
    convert h0.add h1 using 1 <;> first | rfl | (try dsimp only [Rp,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring)
  have hh := CumulativeKernelComparison.weighted_cutoff_lower 0 (1/2) (by norm_num)
    C Cp R Rp hCc.continuousOn hRc.continuousOn
    (fun t ht => (cumulative_deriv n t).sub (cumulative_deriv m t))
    (fun t ht => hRd t)
    (hCpc.intervalIntegrable 0 (1/2)) (hRpc.intervalIntegrable 0 (1/2))
    (fun t ht => cumulative_nonneg n m t hn hnm ht.1)
    (by try dsimp only [R,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; positivity)
    (by
      intro t ht
      try dsimp only [Rp,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
      apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
      apply sub_nonpos.mpr
      exact Real.rpow_le_rpow ht.1 (by linarith [ht.2]) (by linarith))
  have hCn : C 0=0 := by simp [C]
  rw [hCn,zero_mul,neg_zero] at hh
  have hiN := (continuous_kernel n).mul hRc
  have hiM := (continuous_kernel m).mul hRc
  have he : (∫ t in (0:ℝ)..(1/2),Cp t*R t) =
      (∫ t in (0:ℝ)..(1/2),(fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n t*R t)-(∫ t in (0:ℝ)..(1/2),(fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) m t*R t) := by
    simp only [Cp,sub_mul]
    exact intervalIntegral.integral_sub (hiN.intervalIntegrable 0 (1/2)) (hiM.intervalIntegrable 0 (1/2))
  rw [he] at hh
  exact sub_nonneg.mp hh

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma kernel_reflect (n : ℕ) (t : ℝ) : (fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n (1-t)=(fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n t := by
  have he : (n:ℝ)*(1-t)=-(n*t)+(n:ℤ) := by push_cast; ring
  dsimp only; rw [he,Int.fract_add_intCast]
  by_cases h : Int.fract ((n:ℝ)*t)=0
  · have hh : Int.fract (-((n:ℝ)*t))=0 := Int.fract_neg_eq_zero.mpr h
    simp [hh,h]
  · rw [Int.fract_neg h]
    try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma symmetric_integral (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (∫ t in (0:ℝ)..1,(fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n t*t^r) =
      ∫ t in (0:ℝ)..(1/2),(fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n t*(t^r+(1-t)^r) := by
  have hc := (continuous_kernel n).mul (Real.continuous_rpow_const hr)
  have hi : IntervalIntegrable (fun t : ℝ => (fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n t*t^r) volume 0 1 := hc.intervalIntegrable 0 1
  have hh : (1/2:ℝ) ∈ uIcc (0:ℝ) 1 := by norm_num
  have h0 := hi.mono_set (uIcc_subset_uIcc (left_mem_uIcc) hh)
  have h1 := hi.mono_set (uIcc_subset_uIcc hh (right_mem_uIcc))
  rw [← intervalIntegral.integral_add_adjacent_intervals h0 h1]
  have he := intervalIntegral.integral_comp_sub_left
    (fun t => (fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n t*t^r) (a:=(0:ℝ)) (b:=(1/2:ℝ)) 1
  norm_num only [show (1:ℝ)-1/2=1/2 by norm_num,sub_zero] at he
  rw [← he]
  have hir : IntervalIntegrable (fun t : ℝ => (fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n (1-t)*(1-t)^r) volume 0 (1/2) := by
    convert (h1.comp_sub_left 1).symm using 1 <;> norm_num
  rw [← intervalIntegral.integral_add h0 hir]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  have hkr := kernel_reflect n t
  dsimp only at hkr
  rw [hkr]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma kernel_power_antitone (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (r : ℝ) (hr : 1 ≤ r) :
    (∫ t in (0:ℝ)..1,(fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) m t*t^r) ≤ ∫ t in (0:ℝ)..1,(fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) n t*t^r := by
  rw [symmetric_integral m r (by linarith),symmetric_integral n r (by linarith)]
  apply half_power_comparison
  · exact_mod_cast (by omega : 0 < n)
  · exact_mod_cast hnm
  · exact hr
end PowerSumDenominator
open Set MeasureTheory intervalIntegral Finset
namespace TrapezoidSecond
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma hd0 (a b t : ℝ) : HasDerivAt ((fun (a b t : ℝ) => (t-a)*(b-t)) a b) ((fun (a b t : ℝ) => a+b-2*t) a b t) t := by
  convert ((hasDerivAt_id t).sub_const a).mul ((hasDerivAt_const t b).sub (hasDerivAt_id t)) using 1 <;> first | rfl | (try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma hd1 (a b t : ℝ) : HasDerivAt ((fun (a b t : ℝ) => a+b-2*t) a b) (-2) t := by
  convert (hasDerivAt_const t (a+b)).sub ((hasDerivAt_id t).const_mul 2) using 1 <;> first | rfl | ring
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma local_error (a b : ℝ) (hab : a ≤ b) (f0 f1 f2 : ℝ → ℝ)
    (hc0 : ContinuousOn f0 (Set.Icc a b)) (hc1 : ContinuousOn f1 (Set.Icc a b))
    (hd01 : ∀ t ∈ Set.Ioo a b, HasDerivAt f0 (f1 t) t)
    (hd12 : ∀ t ∈ Set.Ioo a b, HasDerivAt f1 (f2 t) t)
    (hi2 : IntervalIntegrable f2 volume a b) :
    trapezoidal_error f0 1 a b = (1/2:ℝ)*(∫ t in a..b, (fun (a b t : ℝ) => (t-a)*(b-t)) a b t*f2 t) := by
  have hp0 : Continuous ((fun (a b t : ℝ) => (t-a)*(b-t)) a b) := by dsimp only; fun_prop
  have hp1 : Continuous ((fun (a b t : ℝ) => a+b-2*t) a b) := by dsimp only; fun_prop
  have hi1 : IntervalIntegrable f1 volume a b := hc1.intervalIntegrable_of_Icc hab
  have e0 := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=(fun (a b t : ℝ) => (t-a)*(b-t)) a b) (u':=(fun (a b t : ℝ) => a+b-2*t) a b) (v:=f1) (v':=f2)
    hp0.continuousOn (by simpa only [Set.uIcc_of_le hab] using hc1)
    (fun t _ => hd0 a b t) (by simpa only [min_eq_left hab,max_eq_right hab] using hd12)
    (hp1.intervalIntegrable a b) hi2
  have e1 := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=(fun (a b t : ℝ) => a+b-2*t) a b) (u':=fun _ => -2) (v:=f0) (v':=f1)
    hp1.continuousOn (by simpa only [Set.uIcc_of_le hab] using hc0)
    (fun t _ => hd1 a b t) (by simpa only [min_eq_left hab,max_eq_right hab] using hd01)
    intervalIntegrable_const hi1
  simp only [sub_self,mul_zero,zero_mul,sub_zero,zero_sub] at e0
  have hp1a : (fun (a b t : ℝ) => a+b-2*t) a b a=b-a := by try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring
  have hp1b : (fun (a b t : ℝ) => a+b-2*t) a b b= -(b-a) := by try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; ring
  rw [hp1a,hp1b,intervalIntegral.integral_const_mul] at e1
  try dsimp only [trapezoidal_error,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  rw [trapezoidal_integral_one]
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  linear_combination -e0/2+e1/2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma uniform_cell_kernel (N : ℕ) (hN : 0 < N) (i : ℕ) (t : ℝ)
    (ht : (i:ℝ)/N ≤ t) (hT : t ≤ ((i:ℝ)+1)/N) :
    (fun (a b t : ℝ) => (t-a)*(b-t)) ((i:ℝ)/N) (((i:ℝ)+1)/N) t =
      (Int.fract ((N:ℝ)*t))*(1-Int.fract ((N:ℝ)*t))/(N:ℝ)^2 := by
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

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma kernel_continuous : Continuous (fun t : ℝ => (Int.fract t)*(1-Int.fract t)) := by
  have h : Continuous (fun t : ℝ => t*(1-t)) := by fun_prop
  simpa only [Function.comp_def] using h.continuousOn.comp_fract'' (by norm_num)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma composite_error (N : ℕ) (hN : 0 < N) (f0 f1 f2 : ℝ → ℝ)
    (hc0 : ContinuousOn f0 (Set.Icc 0 1)) (hc1 : ContinuousOn f1 (Set.Icc 0 1))
    (hd01 : ∀ t ∈ Set.Ioo 0 1, HasDerivAt f0 (f1 t) t)
    (hd12 : ∀ t ∈ Set.Ioo 0 1, HasDerivAt f1 (f2 t) t)
    (hi2 : IntervalIntegrable f2 volume 0 1) :
    trapezoidal_error f0 N 0 1 = (1/2:ℝ)*(∫ t in 0..1,
      ((Int.fract ((N:ℝ)*t))*(1-Int.fract ((N:ℝ)*t))/(N:ℝ)^2)*f2 t) := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  let a : ℕ → ℝ := fun i => (i:ℝ)/N
  let K : ℝ → ℝ := fun t => ((Int.fract ((N:ℝ)*t))*(1-Int.fract ((N:ℝ)*t))/(N:ℝ)^2)*f2 t
  have ha (i : ℕ) (hi : i ≤ N) : a i ∈ Set.Icc 0 1 := by
    try dsimp only [a,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    constructor
    · positivity
    · exact (div_le_one hN0).mpr (by exact_mod_cast hi)
  have hstep (i : ℕ) : a (i+1)-a i=(1:ℝ)/N := by try dsimp only [a,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; push_cast; ring
  have ham (i : ℕ) : a i ≤ a (i+1) := by rw [← sub_nonneg,hstep]; positivity
  have hKc : Continuous (fun t : ℝ => (Int.fract ((N:ℝ)*t))*(1-Int.fract ((N:ℝ)*t))/(N:ℝ)^2) :=
    (kernel_continuous.comp (by fun_prop)).div_const _
  have hKi : IntervalIntegrable K volume 0 1 := hi2.continuousOn_mul hKc.continuousOn
  have hint (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 1) (i : ℕ) (hi : i < N) :
      IntervalIntegrable f volume (a i) (a (i+1)) := by
    apply hf.mono _ le_rfl
    rw [Set.uIcc_of_le (ham i),Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact Icc_subset_Icc (ha i hi.le).1 (ha (i+1) (by omega)).2
  have he (i : ℕ) (hi : i ∈ range N) :
      trapezoidal_error f0 1 (a i) (a (i+1)) = (1/2:ℝ)*(∫ t in a i..a (i+1), K t) := by
    have hi' := mem_range.mp hi
    have hs : Set.Icc (a i) (a (i+1)) ⊆ Set.Icc 0 1 := Icc_subset_Icc (ha i hi'.le).1 (ha (i+1) (by omega)).2
    have hso : Set.Ioo (a i) (a (i+1)) ⊆ Set.Ioo 0 1 := fun t ht =>
      ⟨lt_of_le_of_lt (ha i hi'.le).1 ht.1,lt_of_lt_of_le ht.2 (ha (i+1) (by omega)).2⟩
    have hh := local_error (a i) (a (i+1)) (ham i) f0 f1 f2
      (hc0.mono hs) (hc1.mono hs) (fun t ht => hd01 t (hso ht))
      (fun t ht => hd12 t (hso ht)) (hint f2 hi2 i hi')
    have heq : (∫ t in a i..a (i+1), (fun (a b t : ℝ) => (t-a)*(b-t)) (a i) (a (i+1)) t*f2 t)= ∫ t in a i..a (i+1), K t := by
      apply integral_congr
      intro t ht
      have ht' : t ∈ Set.Icc (a i) (a (i+1)) := by simpa only [Set.uIcc_of_le (ham i)] using ht
      try dsimp only [K,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
      congr 1
      convert uniform_cell_kernel N hN i t ht'.1 (by simpa [a,Nat.cast_add,Nat.cast_one] using ht'.2) using 1
      simp [a,Nat.cast_add,Nat.cast_one]
    rw [heq] at hh
    exact hh
  have hsum := Finset.sum_congr rfl he
  have hleft : (∑ i ∈ range N,trapezoidal_error f0 1 (a i) (a (i+1)))= trapezoidal_error f0 N 0 1 := by
    have hh := sum_trapezoidal_error_adjacent_intervals (f:=f0) (a:=0) (h:=(1:ℝ)/N) hN
      (by simpa [ne_of_gt hN0] using (hc0.intervalIntegrable_of_Icc (by norm_num : (0:ℝ)≤1) : IntervalIntegrable f0 volume 0 1))
    simpa [a,div_eq_mul_inv,Nat.cast_add,Nat.cast_one,ne_of_gt hN0] using hh
  have haN : a N=1 := by try dsimp only [a,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; exact div_self (ne_of_gt hN0)
  have ha0 : a 0=0 := by simp [a]
  have hright : (∑ i ∈ range N,∫ t in a i..a (i+1), K t)=∫ t in 0..1,K t := by
    rw [sum_integral_adjacent_intervals (fun i hi => hint K hKi i hi),haN,ha0]
  rw [hleft,←mul_sum,hright] at hsum
  exact hsum
end TrapezoidSecond
namespace PowerSumPutAssembly
end PowerSumPutAssembly
namespace PowerSumDenominator
open Set MeasureTheory
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma power_error_formula (p : ℝ) (hp : 3 ≤ p) (N : ℕ) (hN : 1 ≤ N) :
    trapezoidal_error (fun t : ℝ => t^p) N 0 1 =
      (p*(p-1)/2)*(∫ t in (0:ℝ)..1,(fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) N t*t^(p-2)) := by
  have hc0 : Continuous (fun t : ℝ => t^p) := Real.continuous_rpow_const (by linarith)
  have hc1 : Continuous (fun t : ℝ => p*t^(p-1)) :=
    continuous_const.mul (Real.continuous_rpow_const (by linarith))
  have hc2 : Continuous (fun t : ℝ => p*(p-1)*t^(p-2)) :=
    continuous_const.mul (Real.continuous_rpow_const (by linarith))
  have hd0 (t : ℝ) : HasDerivAt (fun t : ℝ => t^p) (p*t^(p-1)) t :=
    Real.hasDerivAt_rpow_const (Or.inr (by linarith))
  have hd1 (t : ℝ) : HasDerivAt (fun t : ℝ => p*t^(p-1)) (p*(p-1)*t^(p-2)) t := by
    have hh := (Real.hasDerivAt_rpow_const (x := t) (p := p-1) (Or.inr (by linarith : 1 ≤ p-1))).const_mul p
    convert! hh using 1 <;> first | rfl | (rw [show p-1-1=p-2 by ring]; ring)
  have hh := TrapezoidSecond.composite_error N (by omega) (fun t : ℝ => t^p)
    (fun t : ℝ => p*t^(p-1)) (fun t : ℝ => p*(p-1)*t^(p-2))
    hc0.continuousOn hc1.continuousOn (fun t _ => hd0 t) (fun t _ => hd1 t)
    (hc2.intervalIntegrable 0 1)
  have he : (∫ t in (0:ℝ)..1,
      ((Int.fract ((N:ℝ)*t))*(1-Int.fract ((N:ℝ)*t))/(N:ℝ)^2)*(p*(p-1)*t^(p-2))) =
      (p*(p-1))*(∫ t in (0:ℝ)..1,(fun (n t : ℝ) => Int.fract (n*t)*(1-Int.fract (n*t))/n^2) N t*t^(p-2)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    ring
  rw [he] at hh
  linarith only [hh]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma trapezoid_power_antitone (p : ℝ) (hp : 3 ≤ p) (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) :
    trapezoidal_integral (fun t : ℝ => t^p) M 0 1 ≤ trapezoidal_integral (fun t : ℝ => t^p) N 0 1 := by
  have hM : 1 ≤ M := hN.trans hNM
  have h := mul_le_mul_of_nonneg_left (kernel_power_antitone N M hN hNM (p-2) (by linarith))
    (show 0 ≤ p*(p-1)/2 from div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))
  rw [← power_error_formula p hp M hM,← power_error_formula p hp N hN] at h
  try dsimp only [trapezoidal_error,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq] at h
  linarith

open Finset
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma sum_Icc_one_eq_range (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, f k) = ∑ k ∈ range n, f (k+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),sum_range_succ,ih]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma trapezoid_half_endpoint (f : ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N) (h0 : f 0 = 0) :
    trapezoidal_integral f N 0 1 =
      (∑ k ∈ Finset.Icc 1 N, (if k=N then (1/2:ℝ) else 1)*f ((k:ℝ)/N))/(N:ℝ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  rw [sum_Icc_succ_top (by omega : 1 ≤ n.succ)]
  have he : (∑ k ∈ Finset.Icc 1 n,(if k=n.succ then (1/2:ℝ) else 1)*f ((k:ℝ)/n.succ)) =
      ∑ k ∈ Finset.Icc 1 n,f ((k:ℝ)/n.succ) := by
    apply sum_congr rfl
    intro k hk
    have hne : k ≠ n.succ := by have := (mem_Icc.mp hk).2; omega
    simp only [hne,ite_false,one_mul]
  rw [he,sum_Icc_one_eq_range]
  simp only [Nat.succ_eq_add_one,trapezoidal_integral,h0,zero_add,zero_div,sub_zero,Nat.add_sub_cancel,
    Nat.cast_add,Nat.cast_one,mul_one,div_self hn,add_zero,ite_true]
  ring
end PowerSumDenominator

namespace PowerSumPutAssembly
open Finset
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma gridMass_power_trapezoid (p : ℝ) (hp : 0 < p) (N : ℕ) (hN : 1 ≤ N) :
    trapezoidal_integral (fun t : ℝ => t^p) N 0 1 = (fun (N : ℕ) (x : ℝ) => ∑ k∈Finset.Icc 1 N, (fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k)) N p/(N:ℝ)^(p+1) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hnP : (N:ℝ)^p ≠ 0 := (Real.rpow_pos_of_pos hn p).ne'
  rw [PowerSumDenominator.trapezoid_half_endpoint (fun t : ℝ => t^p) N hN (by simp [Real.zero_rpow hp.ne'])]
  rw [Real.rpow_add_one hn.ne']
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  simp only [Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hk).1)
  have hexp : Real.exp (p*Real.log k) = (k:ℝ)^p := by
    rw [Real.rpow_def_of_pos hk0]
    congr 1
    ring
  rw [Real.div_rpow hk0.le hn.le,hexp]
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  field_simp [hn.ne',hnP]
  <;> ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma gridMass_normalized_antitone (p : ℝ) (hp : 3 ≤ p) (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) :
    (fun (N : ℕ) (x : ℝ) => ∑ k∈Finset.Icc 1 N, (fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k)) M p/(M:ℝ)^(p+1) ≤ (fun (N : ℕ) (x : ℝ) => ∑ k∈Finset.Icc 1 N, (fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k)) N p/(N:ℝ)^(p+1) := by
  rw [← gridMass_power_trapezoid p (by linarith) M (hN.trans hNM),
    ← gridMass_power_trapezoid p (by linarith) N hN]
  exact PowerSumDenominator.trapezoid_power_antitone p hp N M hN hNM
end PowerSumPutAssembly
namespace PowerSumMonotone
open Finset

end PowerSumMonotone
namespace PowerSumPutAssembly
open Finset
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma gridMass_pos_near (N : ℕ) (hN : 1 ≤ N) (p : ℝ) : 0 < (fun (N : ℕ) (x : ℝ) => ∑ k∈Finset.Icc 1 N, (fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k)) N p := by
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  apply sum_pos
  · intro k hk
    apply mul_pos
    · try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
      split <;> norm_num
    · exact Real.exp_pos _
  · exact ⟨1,mem_Icc.mpr ⟨by omega,hN⟩⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma gridLog_nonneg_near (N : ℕ) (p : ℝ) : 0 ≤ (fun (N : ℕ) (x : ℝ) => ∑k∈Icc 1 N,((fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k))*(Real.log ((k:ℝ)/N))^2) N p := by
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  apply sum_nonneg
  intro k hk
  have he : 0 ≤ (fun (N k : ℕ) => if k=N then 1/2 else 1) N k := by try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; split <;> norm_num
  positivity

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma trapezoid_real_g0_eq_gridLog (p : ℝ) (hp : 0 < p) (N : ℕ) (hN : 1 ≤ N) :
    trapezoidal_integral ((fun (p t : ℝ) => t^p*Real.log t^2) p) N 0 1=(fun (N : ℕ) (x : ℝ) => ∑k∈Icc 1 N,((fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k))*(Real.log ((k:ℝ)/N))^2) N p/(N:ℝ)^(p+1) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hnP : (N:ℝ)^p ≠ 0 := (Real.rpow_pos_of_pos hn p).ne'
  rw [PowerSumDenominator.trapezoid_half_endpoint ((fun (p t : ℝ) => t^p*Real.log t^2) p) N hN
    (by try simp [])]
  rw [Real.rpow_add_one hn.ne']
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  simp only [sum_div]
  apply sum_congr rfl
  intro k hk
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hk).1)
  have hexp : Real.exp (p*Real.log k)=(k:ℝ)^p := by
    rw [Real.rpow_def_of_pos hk0]
    congr 1
    ring
  rw [Real.div_rpow hk0.le hn.le,hexp]
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  field_simp [hn.ne',hnP]
  <;> ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma ratio_of_numerator_near (p : ℝ) (hp : 3 ≤ p) (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M)
    (hnum : (fun (N : ℕ) (x : ℝ) => ∑k∈Icc 1 N,((fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k))*(Real.log ((k:ℝ)/N))^2) N p/(N:ℝ)^(p+1) ≤ (fun (N : ℕ) (x : ℝ) => ∑k∈Icc 1 N,((fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k))*(Real.log ((k:ℝ)/N))^2) M p/(M:ℝ)^(p+1)) :
    (fun (N : ℕ) (x : ℝ) => ∑k∈Icc 1 N,((fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k))*(Real.log ((k:ℝ)/N))^2) N p/(fun (N : ℕ) (x : ℝ) => ∑ k∈Finset.Icc 1 N, (fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k)) N p ≤ (fun (N : ℕ) (x : ℝ) => ∑k∈Icc 1 N,((fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k))*(Real.log ((k:ℝ)/N))^2) M p/(fun (N : ℕ) (x : ℝ) => ∑ k∈Finset.Icc 1 N, (fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k)) M p := by
  have hM : 1 ≤ M := hN.trans hNM
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hdN : 0 < (fun (N : ℕ) (x : ℝ) => ∑ k∈Finset.Icc 1 N, (fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k)) N p/(N:ℝ)^(p+1) := div_pos (gridMass_pos_near N hN p) (Real.rpow_pos_of_pos hn _)
  have hdM : 0 < (fun (N : ℕ) (x : ℝ) => ∑ k∈Finset.Icc 1 N, (fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k)) M p/(M:ℝ)^(p+1) := div_pos (gridMass_pos_near M hM p) (Real.rpow_pos_of_pos hm _)
  have h1 := div_le_div_of_nonneg_left
    (div_nonneg (gridLog_nonneg_near N p) (Real.rpow_nonneg hn.le (p+1))) hdM
    (gridMass_normalized_antitone p hp N M hN hNM)
  have h2 := (div_le_div_iff_of_pos_right hdM).mpr hnum
  have h := h1.trans h2
  simpa only [div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hn (p+1)).ne',
    div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hm (p+1)).ne'] using h

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma grid_log_near_four_monotone (p : ℝ) (hp : 99/25 ≤ p) (hP : p ≤ 4)
    (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) :
    (fun (N : ℕ) (x : ℝ) => ∑k∈Icc 1 N,((fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k))*(Real.log ((k:ℝ)/N))^2) N p/(fun (N : ℕ) (x : ℝ) => ∑ k∈Finset.Icc 1 N, (fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k)) N p ≤ (fun (N : ℕ) (x : ℝ) => ∑k∈Icc 1 N,((fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k))*(Real.log ((k:ℝ)/N))^2) M p/(fun (N : ℕ) (x : ℝ) => ∑ k∈Finset.Icc 1 N, (fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k)) M p := by
  apply ratio_of_numerator_near p (by linarith) N M hN hNM
  rw [←trapezoid_real_g0_eq_gridLog p (by linarith) N hN,
    ←trapezoid_real_g0_eq_gridLog p (by linarith) M (hN.trans hNM)]
  exact PowerSumNearFour.trapezoid_g0_monotone p hp hP N M hN hNM
end PowerSumPutAssembly
namespace PowerSumPutAssembly
open Finset
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma endpoint_sum_zero (N : ℕ) (F : ℕ→ℝ) (hF : F N=0) :
    (∑ k∈Finset.Icc 1 N,(fun (N k : ℕ) => if k=N then 1/2 else 1) N k*F k)=∑ k∈Finset.Icc 1 N,F k := by
  apply sum_congr rfl
  intro k hk
  by_cases h:k=N
  · subst k
    simp [hF]
  · simp [h]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma gridMass_succ (n : ℕ) (x : ℝ) : (fun (N : ℕ) (x : ℝ) => ∑ k∈Finset.Icc 1 N, (fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k)) (n+1) x =
    (∑ k∈Finset.Icc 1 n,Real.exp (x*Real.log k))+Real.exp (x*Real.log (n+1:ℕ))/2 := by
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  rw [sum_Icc_succ_top (by omega : 1≤n+1)]
  have he : (∑ k∈Finset.Icc 1 n,(fun (N k : ℕ) => if k=N then 1/2 else 1) (n+1) k*Real.exp (x*Real.log k)) =
      ∑ k∈Finset.Icc 1 n,Real.exp (x*Real.log k) := by
    apply sum_congr rfl
    intro k hk
    have hkn : k≠n+1 := by have := (Finset.mem_Icc.mp hk).2; omega
    simp [hkn]
  rw [he]
  simp only [ite_true]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma gridLog_succ (n : ℕ) (x : ℝ) : (fun (N : ℕ) (x : ℝ) => ∑k∈Icc 1 N,((fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k))*(Real.log ((k:ℝ)/N))^2) (n+1) x =
    ∑ k∈Finset.Icc 1 n,Real.exp (x*Real.log k)*(Real.log (n+1:ℕ)-Real.log k)^2 := by
  have hN : (0:ℝ)<(n+1:ℕ) := by positivity
  have hF : Real.exp (x*Real.log (n+1:ℕ))*(Real.log ((n+1:ℕ)/(n+1:ℕ)))^2=0 := by
    simp [div_self hN.ne']
  have he := endpoint_sum_zero (n+1)
    (fun k => Real.exp (x*Real.log k)*(Real.log ((k:ℝ)/(n+1:ℕ)))^2) hF
  have he' : (fun (N : ℕ) (x : ℝ) => ∑k∈Icc 1 N,((fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k))*(Real.log ((k:ℝ)/N))^2) (n+1) x =
      ∑ k∈Finset.Icc 1 (n+1),Real.exp (x*Real.log k)*(Real.log ((k:ℝ)/(n+1:ℕ)))^2 := by
    simpa only [mul_assoc] using he
  rw [he',sum_Icc_succ_top (by omega : 1≤n+1),hF,add_zero]
  apply sum_congr rfl
  intro k hk
  have hk0 : (0:ℝ)<k := by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 0<k)
  rw [Real.log_div hk0.ne' hN.ne']
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma normalized_ratio_grid (n : ℕ) (x : ℝ) :
    (∑ k∈Finset.Icc 1 n,Real.exp (x*(Real.log k-Real.log (n+1:ℕ)))*
      (Real.log (n+1:ℕ)-Real.log k)^2)/
      ((∑ k∈Finset.Icc 1 n,Real.exp (x*(Real.log k-Real.log (n+1:ℕ))))+1/2) =
        (fun (N : ℕ) (x : ℝ) => ∑k∈Icc 1 N,((fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k))*(Real.log ((k:ℝ)/N))^2) (n+1) x/(fun (N : ℕ) (x : ℝ) => ∑ k∈Finset.Icc 1 N, (fun (N k : ℕ) => if k=N then 1/2 else 1) N k*Real.exp (x*Real.log k)) (n+1) x := by
  have h := PowerSumMonotone.ratio_exp_normalize x 0 n
  simp only [sub_zero] at h
  rw [← h,gridLog_succ,gridMass_succ]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma exp_gap_moment_near_four (p : ℝ) (hp : 99/25 ≤ p) (hP : p ≤ 4) (n : ℕ) (hn : 1 ≤ n) :
    let w := fun k : ℕ => Real.exp (p*(Real.log k-Real.log ((n:ℝ)+1)))
    let g := fun k : ℕ => Real.log ((n:ℝ)+1)-Real.log k
    let S := ∑ k∈Finset.Icc 1 n,w k
    0≤(1+2*S)*(∑ k∈Finset.Icc 1 n,w k*g k)^2-
      S*(1+S)*(∑ k∈Finset.Icc 1 n,w k*g k^2) := by
  apply _root_.PowerSumMonotone.exp_gap_moment_of_monotone_ratio p _ n hn
  intro a b hab
  dsimp only
  rw [normalized_ratio_grid,normalized_ratio_grid]
  exact grid_log_near_four_monotone p hp hP (a+1) (b+1) (by omega) (by omega)
end PowerSumPutAssembly
open Finset
namespace PowerSumMonotone

end PowerSumMonotone

open MeasureTheory Set Finset
namespace HingeLogFour
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma primitive_deriv (t a : ℝ) (ha : 0 < a) :
    HasDerivAt ((fun (t a : ℝ) => (25/6:ℝ)*Real.log a-(Real.log a)^2
  -4*t*(2*Real.log a-(13/6:ℝ))/a
  +6*t^2*(Real.log a-(19/12:ℝ))/a^2
  -4*t^3*((2/3:ℝ)*Real.log a-(7/6:ℝ))/a^3
  +t^4*((1/2:ℝ)*Real.log a-(11/12:ℝ))/a^4) t) ((a-t)^4*(fun (a : ℝ) => ((25/6:ℝ)-2*Real.log a)/a^5) a) a := by
  have hl := Real.hasDerivAt_log ha.ne'
  have h1 := (hl.const_mul (25/6:ℝ)).sub (hl.pow 2)
  have h2 := (((hl.const_mul 2).sub_const (13/6:ℝ)).const_mul (4*t)).div (hasDerivAt_id a) ha.ne'
  have h3 := ((hl.sub_const (19/12:ℝ)).const_mul (6*t^2)).div ((hasDerivAt_id a).pow 2) (pow_ne_zero _ ha.ne')
  have h4 := (((hl.const_mul (2/3:ℝ)).sub_const (7/6:ℝ)).const_mul (4*t^3)).div ((hasDerivAt_id a).pow 3) (pow_ne_zero _ ha.ne')
  have h5 := (((hl.const_mul (1/2:ℝ)).sub_const (11/12:ℝ)).const_mul (t^4)).div ((hasDerivAt_id a).pow 4) (pow_ne_zero _ ha.ne')
  convert (((h1.sub h2).add h3).sub h4).add h5 using 1 <;> try rfl
  all_goals simp only [id_eq,Pi.pow_apply,Nat.cast_ofNat]
  all_goals field_simp [ha.ne']
  all_goals ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma integral_kernel (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (∫ a in t..1,(a-t)^4*(fun (a : ℝ) => ((25/6:ℝ)-2*Real.log a)/a^5) a)=(Real.log t)^2-(fun (t : ℝ) => (1-t)^2+(1-t)^3+(11/12:ℝ)*(1-t)^4) t := by
  have hcont : ContinuousOn (fun a : ℝ => (a-t)^4*(fun (a : ℝ) => ((25/6:ℝ)-2*Real.log a)/a^5) a) (Icc t 1) := by
    intro a ha
    have ha0 : 0 < a := ht.trans_le ha.1
    have hane : a≠0 := ha0.ne'
    apply ContinuousAt.continuousWithinAt
    try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    have ha3 : a^5≠0 := pow_ne_zero 5 hane
    fun_prop (disch := assumption)
  have hint := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ht1 hcont
  have hderiv (a : ℝ) (ha : a ∈ uIcc t 1) : HasDerivAt ((fun (t a : ℝ) => (25/6:ℝ)*Real.log a-(Real.log a)^2
  -4*t*(2*Real.log a-(13/6:ℝ))/a
  +6*t^2*(Real.log a-(19/12:ℝ))/a^2
  -4*t^3*((2/3:ℝ)*Real.log a-(7/6:ℝ))/a^3
  +t^4*((1/2:ℝ)*Real.log a-(11/12:ℝ))/a^4) t) ((a-t)^4*(fun (a : ℝ) => ((25/6:ℝ)-2*Real.log a)/a^5) a) a := by
    have ha' : a ∈ Icc t 1 := by simpa only [Set.uIcc_of_le ht1] using ha
    exact primitive_deriv t a (ht.trans_le ha'.1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq] at h
  norm_num at h
  convert h using 1
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  field_simp [ht.ne']
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma hinge_continuous (t e : ℝ) (he : 0 < e) :
    ContinuousOn (fun a : ℝ => (max (a-t) 0)^4*(fun (a : ℝ) => ((25/6:ℝ)-2*Real.log a)/a^5) a) (Icc e 1) := by
  intro a ha
  have ha0 : 0 < a := he.trans_le ha.1
  have hane : a ≠ 0 := ha0.ne'
  apply ContinuousAt.continuousWithinAt
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  have ha3 : a^5 ≠ 0 := pow_ne_zero 5 hane
  fun_prop (disch := assumption)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma log_sq_representation (e t : ℝ) (he : 0 < e) (het : e ≤ t) (ht : t ≤ 1) :
    (Real.log t)^2 = (fun (t : ℝ) => (1-t)^2+(1-t)^3+(11/12:ℝ)*(1-t)^4) t + ∫ a in e..1,(max (a-t) 0)^4*(fun (a : ℝ) => ((25/6:ℝ)-2*Real.log a)/a^5) a := by
  have ht0 := he.trans_le het
  have hc := hinge_continuous t e he
  have hI : IntervalIntegrable (fun a : ℝ => (max (a-t) 0)^4*(fun (a : ℝ) => ((25/6:ℝ)-2*Real.log a)/a^5) a) volume e 1 :=
    hc.intervalIntegrable_of_Icc (het.trans ht)
  have hleft : (∫ a in e..t,(max (a-t) 0)^4*(fun (a : ℝ) => ((25/6:ℝ)-2*Real.log a)/a^5) a)=0 := by
    trans ∫ a in e..t,(0:ℝ)
    · apply intervalIntegral.integral_congr
      intro a ha
      have ha' : a ∈ Icc e t := by simpa only [Set.uIcc_of_le het] using ha
      dsimp only
      rw [max_eq_right (sub_nonpos.mpr ha'.2)]
      simp
    · simp
  have hright : (∫ a in t..1,(max (a-t) 0)^4*(fun (a : ℝ) => ((25/6:ℝ)-2*Real.log a)/a^5) a)=(Real.log t)^2-(fun (t : ℝ) => (1-t)^2+(1-t)^3+(11/12:ℝ)*(1-t)^4) t := by
    rw [← integral_kernel t ht0 ht]
    apply intervalIntegral.integral_congr
    intro a ha
    have ha' : a ∈ Icc t 1 := by simpa only [Set.uIcc_of_le ht] using ha
    dsimp only
    rw [max_eq_left (sub_nonneg.mpr ha'.1)]
  have hIe : IntervalIntegrable (fun a : ℝ => (max (a-t) 0)^4*(fun (a : ℝ) => ((25/6:ℝ)-2*Real.log a)/a^5) a) volume e t := by
    apply hI.mono_set
    simp only [Set.uIcc_of_le het, Set.uIcc_of_le (het.trans ht)]
    exact Icc_subset_Icc_right ht
  have hIt : IntervalIntegrable (fun a : ℝ => (max (a-t) 0)^4*(fun (a : ℝ) => ((25/6:ℝ)-2*Real.log a)/a^5) a) volume t 1 := by
    apply hI.mono_set
    simp only [Set.uIcc_of_le ht, Set.uIcc_of_le (het.trans ht)]
    exact Icc_subset_Icc_left het
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hIe hIt
  rw [hleft,hright] at hsplit
  linarith

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma log_sq_order_of_hinges {ι : Type*} (s : Finset ι) (c z : ι → ℝ)
    (e : ℝ) (he : 0 < e) (he1 : e  ≤  1)
    (hz : ∀ i ∈ s, e  ≤  z i ∧ z i  ≤  1)
    (hbase : 0  ≤  ∑ i ∈ s,c i*(fun (t : ℝ) => (1-t)^2+(1-t)^3+(11/12:ℝ)*(1-t)^4) (z i))
    (h : ∀ a ∈ Icc e 1, 0  ≤  ∑ i ∈ s, c i*(max (a-z i) 0)^4) :
    0  ≤  ∑ i ∈ s, c i*(Real.log (z i))^2 := by
  have hker : ∀ a ∈ Icc e 1, 0  ≤  (fun (a : ℝ) => ((25/6:ℝ)-2*Real.log a)/a^5) a := by
    intro a ha
    have ha0 : 0 < a := he.trans_le ha.1
    have hlog : Real.log a  ≤  0 := Real.log_nonpos ha0.le ha.2
    exact div_nonneg (by linarith) (pow_nonneg ha0.le 5)
  have hint (i : ι) (hi : i ∈ s) :
      IntervalIntegrable (fun a : ℝ => c i*((max (a-z i) 0)^4*(fun (a : ℝ) => ((25/6:ℝ)-2*Real.log a)/a^5) a)) volume e 1 := by
    exact ((hinge_continuous (z i) e he).const_mul (c i)).intervalIntegrable_of_Icc he1
  have hsum : (∑ i ∈ s, c i*(Real.log (z i))^2) =
      (∑ i ∈ s, c i*(fun (t : ℝ) => (1-t)^2+(1-t)^3+(11/12:ℝ)*(1-t)^4) (z i)) +
        ∫ a in e..1, (∑ i ∈ s, c i*(max (a-z i) 0)^4)*(fun (a : ℝ) => ((25/6:ℝ)-2*Real.log a)/a^5) a := by
    calc
      _ = ∑ i ∈ s, (c i*(fun (t : ℝ) => (1-t)^2+(1-t)^3+(11/12:ℝ)*(1-t)^4) (z i) +
            ∫ a in e..1,c i*((max (a-z i) 0)^4*(fun (a : ℝ) => ((25/6:ℝ)-2*Real.log a)/a^5) a)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [log_sq_representation e (z i) he (hz i hi).1 (hz i hi).2,
          mul_add,intervalIntegral.integral_const_mul]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← intervalIntegral.integral_finsetSum hint]
        congr 1
        apply intervalIntegral.integral_congr
        intro a ha
        dsimp only
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  rw [hsum]
  apply add_nonneg
  · exact hbase
  · apply intervalIntegral.integral_nonneg he1
    intro a ha
    exact mul_nonneg (h a ha) (hker a ha)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma log_sq_comparison_of_hinges {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (w z : ι → ℝ) (v y : κ → ℝ) (e : ℝ) (he : 0 < e) (he1 : e  ≤  1)
    (hz : ∀ i ∈ s, e  ≤  z i ∧ z i  ≤  1)
    (hy : ∀ j ∈ t, e  ≤  y j ∧ y j  ≤  1)
    (hbase : (∑ i ∈ s,w i*(fun (t : ℝ) => (1-t)^2+(1-t)^3+(11/12:ℝ)*(1-t)^4) (z i))  ≤  ∑ j ∈ t,v j*(fun (t : ℝ) => (1-t)^2+(1-t)^3+(11/12:ℝ)*(1-t)^4) (y j))
    (h : ∀ a ∈ Icc e 1,
      (∑ i ∈ s, w i*(max (a-z i) 0)^4)  ≤ 
      ∑ j ∈ t, v j*(max (a-y j) 0)^4) :
    (∑ i ∈ s, w i*(Real.log (z i))^2)  ≤ 
      ∑ j ∈ t, v j*(Real.log (y j))^2 := by
  classical
  have hh := log_sq_order_of_hinges (s.disjSum t)
    (Sum.elim (fun i => -w i) v) (Sum.elim z y) e he he1
  have hz' : ∀ k ∈ s.disjSum t, e  ≤  Sum.elim z y k ∧ Sum.elim z y k  ≤  1 := by
    intro k hk
    cases k with
    | inl i => exact hz i (by simpa using hk)
    | inr j => exact hy j (by simpa using hk)
  have hm : ∀ a ∈ Icc e 1, 0  ≤  ∑ k ∈ s.disjSum t,
      Sum.elim (fun i => -w i) v k * (max (a-Sum.elim z y k) 0)^4 := by
    intro a ha
    simpa only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, neg_mul,
      Finset.sum_neg_distrib, neg_add_eq_sub] using sub_nonneg.mpr (h a ha)
  have hb : 0  ≤  ∑ k ∈ s.disjSum t,
      Sum.elim (fun i => -w i) v k * (fun (t : ℝ) => (1-t)^2+(1-t)^3+(11/12:ℝ)*(1-t)^4) (Sum.elim z y k) := by
    simpa only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, neg_mul,
      Finset.sum_neg_distrib, neg_add_eq_sub] using sub_nonneg.mpr hbase
  have hresult := hh hz' hb hm
  have heq : (∑ k ∈ s.disjSum t, Sum.elim (fun i => -w i) v k *
      (Real.log (Sum.elim z y k))^2) =
      (∑ j ∈ t, v j*(Real.log (y j))^2) - ∑ i ∈ s, w i*(Real.log (z i))^2 := by
    simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, neg_mul,
      Finset.sum_neg_distrib]
    ring
  rw [heq] at hresult
  exact sub_nonneg.mp hresult
end HingeLogFour
namespace PowerSumTwoExponent
open Finset Set

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma sum_polynomial (m : ℕ) (y : ℝ) :
    ∑ k ∈ Icc 1 m, (k:ℝ)^2*(y-k)^4 = (fun (m y : ℝ) => m*(m+1)/210 *
  (35*(2*m+1)*y^4 - 210*m*(m+1)*y^3 +
   42*(2*m+1)*(3*m^2+3*m-1)*y^2 -
   70*m*(m+1)*(2*m^2+2*m-1)*y +
   5*(2*m+1)*(3*m^4+6*m^3-3*m+1))) m y := by
  induction m with
  | zero => try simp []
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m+1),ih]
    try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    push_cast
    ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma hasDerivAt_polynomial_ratio (m y : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun y : ℝ => (fun (m y : ℝ) => m*(m+1)/210 *
  (35*(2*m+1)*y^4 - 210*m*(m+1)*y^3 +
   42*(2*m+1)*(3*m^2+3*m-1)*y^2 -
   70*m*(m+1)*(2*m^2+2*m-1)*y +
   5*(2*m+1)*(3*m^4+6*m^3-3*m+1))) m y/y^7) ((fun (m y : ℝ) => m*(m+1)/6 *
  ((m-1)*(1-6*(y-m)^2*(m+1-y)^2)+3*(y-m)^3*(4-3*(y-m)))) m y/y^8) y := by
  have h1 := ((hasDerivAt_id y).pow 4).const_mul (35*(2*m+1))
  have h2 := ((hasDerivAt_id y).pow 3).const_mul (210*m*(m+1))
  have h3 := ((hasDerivAt_id y).pow 2).const_mul (42*(2*m+1)*(3*m^2+3*m-1))
  have h4 := (hasDerivAt_id y).mul_const (70*m*(m+1)*(2*m^2+2*m-1))
  have h := ((((h1.sub h2).add h3).sub h4).add_const
    (5*(2*m+1)*(3*m^4+6*m^3-3*m+1))).const_mul (m*(m+1)/210)
  have h := h.div ((hasDerivAt_id y).pow 7) (pow_ne_zero 7 hy)
  simp only [Pi.sub_apply,Pi.pow_apply,Pi.add_apply,id_eq] at h
  convert h using 1 <;> try rfl
  · funext z
    simp only [Pi.div_apply,Pi.pow_apply,id_eq]
    ring
  · try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    norm_num only [Nat.cast_ofNat,Nat.reduceSub]
    field_simp [hy]
    ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma D_nonneg (m y : ℝ) (hm : 1 ≤ m) (hy : m ≤ y) (hy1 : y ≤ m+1) :
    0 ≤ (fun (m y : ℝ) => m*(m+1)/6 *
  ((m-1)*(1-6*(y-m)^2*(m+1-y)^2)+3*(y-m)^3*(4-3*(y-m)))) m y := by
  have hs : 0 ≤ y-m := by linarith
  have hs1 : y-m ≤ 1 := by linarith
  have hp0 : 0 ≤ (y-m)*(1-(y-m)) := mul_nonneg hs (by linarith)
  have hp1 : (y-m)*(1-(y-m)) ≤ 1/4 := by nlinarith [sq_nonneg (y-m-1/2)]
  have hp2 : ((y-m)*(1-(y-m)))^2 ≤ 1/16 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/4-(y-m)*(1-(y-m)) by linarith)
      (show 0 ≤ 1/4+(y-m)*(1-(y-m)) by linarith)]
  have hc : 0 ≤ 1-6*(y-m)^2*(m+1-y)^2 := by nlinarith
  try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
  exact mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (by linarith) hc)
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hs 3)) (by linarith)))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma polynomial_ratio_monotone (m : ℕ) (hm : 1 ≤ m) :
    MonotoneOn (fun y : ℝ =>
      (∑ k ∈ Icc 1 m, (k:ℝ)^2*(y-k)^4)/y^7) (Set.Icc (m:ℝ) (m+1)) := by
  simp_rw [sum_polynomial]
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (m:ℝ) (m+1))
    (f' := fun y => (fun (m y : ℝ) => m*(m+1)/6 *
  ((m-1)*(1-6*(y-m)^2*(m+1-y)^2)+3*(y-m)^3*(4-3*(y-m)))) m y/y^8)
  · intro y hy
    exact (hasDerivAt_polynomial_ratio m y (ne_of_gt (hm0.trans_le hy.1))).continuousAt.continuousWithinAt
  · intro y hy
    exact (hasDerivAt_polynomial_ratio m y (ne_of_gt (hm0.trans_le (interior_subset hy).1))).hasDerivWithinAt
  · intro y hy
    have h := interior_subset hy
    exact div_nonneg (D_nonneg m y (by exact_mod_cast hm) h.1 h.2)
      (pow_nonneg (hm0.le.trans h.1) 8)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma truncated_eq_polynomial (m : ℕ) (y : ℝ) (hy : (m:ℝ) ≤ y) :
    (∑ k ∈ Icc 1 m, (k:ℝ)^2*(max (y-k) 0)^4) =
      ∑ k ∈ Icc 1 m, (k:ℝ)^2*(y-k)^4 := by
  apply sum_congr rfl
  intro k hk
  have hkm : (k:ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hk).2
  rw [max_eq_left (by linarith)]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma truncated_succ_eq (m : ℕ) (y : ℝ) (hy : y ≤ (m:ℝ)+1) :
    (∑ k ∈ Icc 1 (m+1), (k:ℝ)^2*(max (y-k) 0)^4) =
      ∑ k ∈ Icc 1 m, (k:ℝ)^2*(max (y-k) 0)^4 := by
  rw [sum_Icc_succ_top (by omega : 1 ≤ m+1)]
  push_cast
  rw [max_eq_right (by linarith)]
  simp

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma truncated_ratio_monotone (m : ℕ) :
    MonotoneOn (fun y : ℝ =>
      (∑ k ∈ Icc 1 m, (k:ℝ)^2*(max (y-k) 0)^4)/y^7)
      (Set.Ioc 0 ((m:ℝ)+1)) := by
  induction m with
  | zero => intro a ha b hb hab; simp
  | succ m ih =>
    have hm0 : (0:ℝ) < m+1 := by positivity
    have hleft : MonotoneOn (fun y : ℝ =>
        (∑ k ∈ Icc 1 (m+1), (k:ℝ)^2*(max (y-k) 0)^4)/y^7)
        (Set.Ioc 0 ((m:ℝ)+1)) := by
      intro a ha b hb hab
      dsimp only
      rw [truncated_succ_eq m a ha.2,truncated_succ_eq m b hb.2]
      exact ih ha hb hab
    have hright : MonotoneOn (fun y : ℝ =>
        (∑ k ∈ Icc 1 (m+1), (k:ℝ)^2*(max (y-k) 0)^4)/y^7)
        (Set.Icc ((m:ℝ)+1) ((m:ℝ)+2)) := by
      intro a ha b hb hab
      dsimp only
      rw [truncated_eq_polynomial (m+1) a (by simpa using ha.1),
        truncated_eq_polynomial (m+1) b (by simpa using hb.1)]
      apply polynomial_ratio_monotone (m+1) (by omega) ?_ ?_ hab
      · simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using ha
      · simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using hb
    have hu := hleft.union_right hright
      (show IsGreatest (Set.Ioc (0:ℝ) (m+1)) (m+1) from ⟨⟨hm0,le_rfl⟩,fun _ h => h.2⟩)
      (show IsLeast (Set.Icc ((m:ℝ)+1) (m+2)) (m+1) from ⟨⟨le_rfl,by linarith⟩,fun _ h => h.1⟩)
    intro a ha b hb hab
    apply hu ?_ ?_ hab
    · by_cases h : a ≤ (m:ℝ)+1
      · exact Or.inl ⟨ha.1,h⟩
      · exact Or.inr ⟨by linarith,by simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using ha.2⟩
    · by_cases h : b ≤ (m:ℝ)+1
      · exact Or.inl ⟨hb.1,h⟩
      · exact Or.inr ⟨by linarith,by simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using hb.2⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma truncated_sum_stable (n m : ℕ) (hnm : n ≤ m) (y : ℝ) (hy : y ≤ n) :
    (∑ k ∈ Icc 1 m, (k:ℝ)^2*(max (y-k) 0)^4) =
      ∑ k ∈ Icc 1 n, (k:ℝ)^2*(max (y-k) 0)^4 := by
  symm
  apply sum_subset (Icc_subset_Icc_right hnm)
  intro k hk hkn
  have hkn' : n < k := by
    have hk1 := (Finset.mem_Icc.mp hk).1
    simp only [Finset.mem_Icc,not_and] at hkn
    exact Nat.lt_of_not_ge (hkn hk1)
  have hknR : (n:ℝ) < k := by exact_mod_cast hkn'
  rw [max_eq_right (by linarith)]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma normalized_truncated_sum (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (∑ k ∈ Icc 1 n, (k:ℝ)^2*(max (a-(k:ℝ)/n) 0)^4)/(n:ℝ)^3 =
      a^7*((∑ k ∈ Icc 1 m, (k:ℝ)^2*(max (a*n-k) 0)^4)/(a*n)^7) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  rw [truncated_sum_stable n m hnm (a*n) (by nlinarith)]
  have hs : (∑ k ∈ Icc 1 n, (k:ℝ)^2*(max (a*n-k) 0)^4) =
      (n:ℝ)^4*(∑ k ∈ Icc 1 n, (k:ℝ)^2*(max (a-(k:ℝ)/n) 0)^4) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have he : a*n-k=(a-(k:ℝ)/n)*n := by field_simp
    have hm : max ((a-(k:ℝ)/n)*n) 0 = max (a-(k:ℝ)/n) 0*n := by
      simpa only [zero_mul] using (max_mul_of_nonneg (a-(k:ℝ)/n) 0 hn0.le).symm
    rw [he,hm]
    ring
  rw [hs]
  field_simp [ha0.ne',hn0.ne']

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma quadratic_quartic_hinge_scaled_step (n : ℕ) (hn : 1 ≤ n)
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∑ k ∈ Icc 1 n, (k:ℝ)^2*(max (a-(k:ℝ)/n) 0)^4)/(n:ℝ)^3 ≤
      (∑ k ∈ Icc 1 (n+1), (k:ℝ)^2*(max (a-(k:ℝ)/(n+1)) 0)^4)/((n:ℝ)+1)^3 := by
  by_cases ha : a=0
  · subst a
    have hs : ∀ m : ℕ, (∑ k ∈ Icc 1 m, (k:ℝ)^2*(max (0-(k:ℝ)/m) 0)^4)=0 := by
      intro m
      apply sum_eq_zero
      intro k hk
      rw [max_eq_right (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) m)])]
      ring
    simp only [hs,zero_div]
    positivity
  · have ha : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
    rw [normalized_truncated_sum n (n+1) hn (by omega) a ha ha1]
    have hnew := normalized_truncated_sum (n+1) (n+1) (by omega) (by omega) a ha ha1
    norm_num only [Nat.cast_add,Nat.cast_one] at hnew
    rw [hnew]
    apply mul_le_mul_of_nonneg_left ?_ (pow_nonneg ha0 7)
    apply truncated_ratio_monotone (n+1)
    · constructor
      · positivity
      · push_cast
        nlinarith
    · constructor
      · positivity
      · push_cast
        nlinarith
    · nlinarith


set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma quadratic_quartic_hinge_step (n : ℕ) (hn : 1 ≤ n)
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∑ k ∈ Icc 1 n, (k:ℝ)^2*(max (a-(k:ℝ)/n) 0)^4)/
      ((n:ℝ)*(2*(n:ℝ)^2+1)/6) ≤
    (∑ k ∈ Icc 1 (n+1), (k:ℝ)^2*(max (a-(k:ℝ)/(n+1)) 0)^4)/
      (((n:ℝ)+1)*(2*((n:ℝ)+1)^2+1)/6) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM0 : 0 < (n:ℝ)+1 := by positivity
  have hscaled := quadratic_quartic_hinge_scaled_step n hn a ha0 ha1
  have hfac : (n:ℝ)^3/((n:ℝ)*(2*(n:ℝ)^2+1)/6) ≤
      ((n:ℝ)+1)^3/(((n:ℝ)+1)*(2*((n:ℝ)+1)^2+1)/6) := by
    have he0 : (n:ℝ)^3/((n:ℝ)*(2*(n:ℝ)^2+1)/6) =
        6*(n:ℝ)^2/(2*(n:ℝ)^2+1) := by field_simp <;> ring
    have he1 : ((n:ℝ)+1)^3/(((n:ℝ)+1)*(2*((n:ℝ)+1)^2+1)/6) =
        6*((n:ℝ)+1)^2/(2*((n:ℝ)+1)^2+1) := by field_simp <;> ring
    rw [he0,he1]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [sq_nonneg (n:ℝ)]
  have hpos : 0 ≤ ∑ k ∈ Icc 1 (n+1), (k:ℝ)^2*(max (a-(k:ℝ)/(n+1)) 0)^4 := by
    apply sum_nonneg
    intro k hk
    positivity
  calc
    _ = ((∑ k ∈ Icc 1 n, (k:ℝ)^2*(max (a-(k:ℝ)/n) 0)^4)/(n:ℝ)^3)*
        ((n:ℝ)^3/((n:ℝ)*(2*(n:ℝ)^2+1)/6)) := by field_simp
    _ ≤ ((∑ k ∈ Icc 1 (n+1), (k:ℝ)^2*(max (a-(k:ℝ)/(n+1)) 0)^4)/((n:ℝ)+1)^3)*
        (((n:ℝ)+1)^3/(((n:ℝ)+1)*(2*((n:ℝ)+1)^2+1)/6)) :=
      mul_le_mul hscaled hfac (by positivity) (div_nonneg hpos (by positivity))
    _ = _ := by field_simp

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma sum_endpoint_two (m : ℕ) (y : ℝ) :
    ∑ k ∈ Icc 1 m, (k:ℝ)^2*(y-k)^2 =
      (m:ℝ)*(m+1)/30 * (5*(2*m+1)*y^2-15*m*(m+1)*y+(2*m+1)*(3*m^2+3*m-1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m+1),ih]
    push_cast
    ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma sum_endpoint_three (m : ℕ) (y : ℝ) :
    ∑ k ∈ Icc 1 m, (k:ℝ)^2*(y-k)^3 =
      (m:ℝ)*(m+1)/60 * (10*(2*m+1)*y^3-45*m*(m+1)*y^2+
        6*(2*m+1)*(3*m^2+3*m-1)*y-5*m*(m+1)*(2*m^2+2*m-1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m+1),ih]
    push_cast
    ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma endpoint_two_formula (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Icc 1 n, (k:ℝ)^2*(1-(k:ℝ)/n)^2)/((n:ℝ)*(2*(n:ℝ)^2+1)/6) =
      (((n:ℝ)^2-1)*((n:ℝ)^2+1))/(5*(n:ℝ)^2*(2*(n:ℝ)^2+1)) := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hs : ∑ k ∈ Icc 1 n, (k:ℝ)^2*((n:ℝ)-k)^2 =
      (n:ℝ)^2*(∑ k ∈ Icc 1 n, (k:ℝ)^2*(1-(k:ℝ)/n)^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    field_simp <;> ring
  rw [sum_endpoint_two] at hs
  have he : (∑ k ∈ Icc 1 n, (k:ℝ)^2*(1-(k:ℝ)/n)^2) =
      ((n:ℝ)^4-1)/(30*(n:ℝ)) := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 hn0))
    rw [←hs]
    field_simp <;> ring
  rw [he]
  field_simp
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma endpoint_three_formula (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Icc 1 n, (k:ℝ)^2*(1-(k:ℝ)/n)^3)/((n:ℝ)*(2*(n:ℝ)^2+1)/6) =
      (((n:ℝ)^2-1)*((n:ℝ)^2+1))/(10*(n:ℝ)^2*(2*(n:ℝ)^2+1)) := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hs : ∑ k ∈ Icc 1 n, (k:ℝ)^2*((n:ℝ)-k)^3 =
      (n:ℝ)^3*(∑ k ∈ Icc 1 n, (k:ℝ)^2*(1-(k:ℝ)/n)^3) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    field_simp <;> ring
  rw [sum_endpoint_three] at hs
  have he : (∑ k ∈ Icc 1 n, (k:ℝ)^2*(1-(k:ℝ)/n)^3) =
      ((n:ℝ)^4-1)/(60*(n:ℝ)) := by
    apply (mul_left_cancel₀ (pow_ne_zero 3 hn0))
    rw [←hs]
    field_simp <;> ring
  rw [he]
  field_simp
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma endpoint_ratio_step (n : ℝ) (hn : 1 ≤ n) :
    ((n^2-1)*(n^2+1))/(n^2*(2*n^2+1)) ≤
      (((n+1)^2-1)*((n+1)^2+1))/((n+1)^2*(2*(n+1)^2+1)) := by
  have hn0 : 0 < n := by linarith
  have he : (((n+1)^2-1)*((n+1)^2+1))/((n+1)^2*(2*(n+1)^2+1)) -
      ((n^2-1)*(n^2+1))/(n^2*(2*n^2+1)) =
      (2*n+1)*(n^2+n+1)*(n^2+n+3)/(n^2*(n+1)^2*(2*n^2+1)*(2*n^2+4*n+3)) := by
    field_simp <;> ring
  have h : 0 ≤ (2*n+1)*(n^2+n+1)*(n^2+n+3)/(n^2*(n+1)^2*(2*n^2+1)*(2*n^2+4*n+3)) := by positivity
  linarith


set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma endpoint_two_step (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Icc 1 n, (k:ℝ)^2*(1-(k:ℝ)/n)^2)/((n:ℝ)*(2*(n:ℝ)^2+1)/6) ≤
    (∑ k ∈ Icc 1 (n+1), (k:ℝ)^2*(1-(k:ℝ)/(n+1))^2)/
      (((n:ℝ)+1)*(2*((n:ℝ)+1)^2+1)/6) := by
  rw [endpoint_two_formula n hn]
  have he := endpoint_two_formula (n+1) (by omega)
  push_cast at he
  rw [he]
  have hr := endpoint_ratio_step (n:ℝ) (by exact_mod_cast hn)
  convert div_le_div_of_nonneg_right hr (by norm_num : (0:ℝ) ≤ 5) using 1 <;> first | rfl | (field_simp <;> ring)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma endpoint_three_step (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Icc 1 n, (k:ℝ)^2*(1-(k:ℝ)/n)^3)/((n:ℝ)*(2*(n:ℝ)^2+1)/6) ≤
    (∑ k ∈ Icc 1 (n+1), (k:ℝ)^2*(1-(k:ℝ)/(n+1))^3)/
      (((n:ℝ)+1)*(2*((n:ℝ)+1)^2+1)/6) := by
  rw [endpoint_three_formula n hn]
  have he := endpoint_three_formula (n+1) (by omega)
  push_cast at he
  rw [he]
  have hr := endpoint_ratio_step (n:ℝ) (by exact_mod_cast hn)
  convert div_le_div_of_nonneg_right hr (by norm_num : (0:ℝ) ≤ 10) using 1 <;> first | rfl | (field_simp <;> ring)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma square_sum (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k:ℝ)^2 = (n:ℝ)*(n+1)*(2*n+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),ih]
    push_cast
    ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma half_endpoint_square_sum (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (if k=n then (1/2:ℝ) else 1)*(k:ℝ)^2 =
      (n:ℝ)*(2*(n:ℝ)^2+1)/6 := by
  have he : ∀ k : ℕ, (if k=n then (1/2:ℝ) else 1)*(k:ℝ)^2 =
      (k:ℝ)^2-(if k=n then (k:ℝ)^2/2 else 0) := by
    intro k
    split_ifs <;> ring
  simp_rw [he]
  rw [sum_sub_distrib,square_sum]
  simp only [sum_ite_eq',Finset.mem_Icc,hn,le_refl,and_self,ite_true]
  ring

end PowerSumTwoExponent
namespace PowerSumTwoExponentBridge
open Finset
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma base_sum {ι : Type*} (s : Finset ι) (w z : ι → ℝ) :
    (∑ i ∈ s,w i*(fun (t : ℝ) => (1-t)^2+(1-t)^3+(11/12:ℝ)*(1-t)^4) (z i)) =
      (∑ i ∈ s,w i*(1-z i)^2)+(∑ i ∈ s,w i*(1-z i)^3)+
        (11/12:ℝ)*(∑ i ∈ s,w i*(1-z i)^4) := by
  have he (i : ι) : w i*(fun (t : ℝ) => (1-t)^2+(1-t)^3+(11/12:ℝ)*(1-t)^4) (z i) =
      w i*(1-z i)^2+w i*(1-z i)^3+(11/12:ℝ)*(w i*(1-z i)^4) := by
    try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.mul_sum]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma log_sq_step (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Icc 1 n, (k:ℝ)^2*(Real.log ((k:ℝ)/n))^2)/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) n ≤
    (∑ k ∈ Icc 1 (n+1), (k:ℝ)^2*(Real.log ((k:ℝ)/(n+1)))^2)/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) (n+1) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hN0 : 0 < (n:ℝ)+1 := by positivity
  have hz : ∀ k ∈ Finset.Icc 1 n, 1/((n:ℝ)+1) ≤ (k:ℝ)/n ∧ (k:ℝ)/n ≤ 1 := by
    intro k hk
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    constructor
    · apply (div_le_div_iff₀ hN0 hn0).mpr
      nlinarith
    · exact (div_le_one hn0).mpr hkn
  have hy : ∀ k ∈ Finset.Icc 1 (n+1), 1/((n:ℝ)+1) ≤ (k:ℝ)/(n+1) ∧ (k:ℝ)/(n+1) ≤ 1 := by
    intro k hk
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkn : (k:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    constructor
    · exact div_le_div_of_nonneg_right hk1 hN0.le
    · exact (div_le_one hN0).mpr hkn
  have hh : ∀ a ∈ Set.Icc (1/((n:ℝ)+1)) 1,
      (∑ k ∈ Icc 1 n, ((k:ℝ)^2/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) n)*(max (a-(k:ℝ)/n) 0)^4) ≤
      ∑ k ∈ Icc 1 (n+1), ((k:ℝ)^2/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) (n+1))*(max (a-(k:ℝ)/(n+1)) 0)^4 := by
    intro a ha
    simpa only [Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div,← Finset.sum_div] using
      PowerSumTwoExponent.quadratic_quartic_hinge_step n hn a
        ((one_div_pos.mpr hN0).le.trans ha.1) ha.2
  have htwo : (∑ k ∈ Icc 1 n,((k:ℝ)^2/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) n)*(1-(k:ℝ)/n)^2) ≤
      ∑ k ∈ Icc 1 (n+1),((k:ℝ)^2/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) (n+1))*(1-(k:ℝ)/(n+1))^2 := by
    simpa only [Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div,← Finset.sum_div] using
      PowerSumTwoExponent.endpoint_two_step n hn
  have hthree : (∑ k ∈ Icc 1 n,((k:ℝ)^2/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) n)*(1-(k:ℝ)/n)^3) ≤
      ∑ k ∈ Icc 1 (n+1),((k:ℝ)^2/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) (n+1))*(1-(k:ℝ)/(n+1))^3 := by
    simpa only [Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div,← Finset.sum_div] using
      PowerSumTwoExponent.endpoint_three_step n hn
  have hfour := hh 1 ⟨(div_le_one hN0).mpr (by linarith),le_rfl⟩
  have he0 : (∑ k ∈ Icc 1 n,((k:ℝ)^2/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) n)*(max (1-(k:ℝ)/n) 0)^4) =
      ∑ k ∈ Icc 1 n,((k:ℝ)^2/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) n)*(1-(k:ℝ)/n)^4 := by
    apply sum_congr rfl
    intro k hk
    rw [max_eq_left (sub_nonneg.mpr (hz k hk).2)]
  have he1 : (∑ k ∈ Icc 1 (n+1),((k:ℝ)^2/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) (n+1))*(max (1-(k:ℝ)/(n+1)) 0)^4) =
      ∑ k ∈ Icc 1 (n+1),((k:ℝ)^2/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) (n+1))*(1-(k:ℝ)/(n+1))^4 := by
    apply sum_congr rfl
    intro k hk
    rw [max_eq_left (sub_nonneg.mpr (hy k hk).2)]
  rw [he0,he1] at hfour
  have hb : (∑ k ∈ Icc 1 n,((k:ℝ)^2/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) n)*(fun (t : ℝ) => (1-t)^2+(1-t)^3+(11/12:ℝ)*(1-t)^4) ((k:ℝ)/n)) ≤
      ∑ k ∈ Icc 1 (n+1),((k:ℝ)^2/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) (n+1))*(fun (t : ℝ) => (1-t)^2+(1-t)^3+(11/12:ℝ)*(1-t)^4) ((k:ℝ)/(n+1)) := by
    rw [base_sum,base_sum]
    exact add_le_add (add_le_add htwo hthree) (mul_le_mul_of_nonneg_left hfour (by norm_num))
  have hr := HingeLogFour.log_sq_comparison_of_hinges (Icc 1 n) (Icc 1 (n+1))
    (fun k => (k:ℝ)^2/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) n) (fun k => (k:ℝ)/n)
    (fun k => (k:ℝ)^2/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) (n+1)) (fun k => (k:ℝ)/(n+1))
    (1/((n:ℝ)+1)) (one_div_pos.mpr hN0)
    ((div_le_one hN0).mpr (by linarith)) hz hy hb hh
  simpa only [div_mul_eq_mul_div,← Finset.sum_div] using hr
end PowerSumTwoExponentBridge

namespace PowerSumTwoExponentBridge
open Finset
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma log_sq_monotone : Monotone (fun n : ℕ =>
    (∑ k ∈ Icc 1 n,(k:ℝ)^2*(Real.log ((k:ℝ)/n))^2)/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) n) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : n=0
  · subst n
    try simp []
  · simpa only [Nat.cast_add,Nat.cast_one] using log_sq_step n (by omega)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma normalized_ratio_two (n : ℕ) :
    (∑ k ∈ Icc 1 n,Real.exp (2*(Real.log k-Real.log (n+1:ℕ)))*
      (Real.log (n+1:ℕ)-Real.log k)^2)/
      ((∑ k ∈ Icc 1 n,Real.exp (2*(Real.log k-Real.log (n+1:ℕ))))+1/2) =
    (∑ k ∈ Icc 1 (n+1),(k:ℝ)^2*(Real.log ((k:ℝ)/(n+1:ℕ)))^2)/(fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) (n+1) := by
  have hN0 : (0:ℝ) < (n+1:ℕ) := by positivity
  have hpoint (k : ℕ) (hk : k∈Finset.Icc 1 n) :
      Real.exp (2*(Real.log k-Real.log (n+1:ℕ)))=((k:ℝ)/(n+1:ℕ))^2 := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0<k)
    rw [show 2*(Real.log (k:ℝ)-Real.log (n+1:ℕ)) =
      (Real.log k-Real.log (n+1:ℕ))+(Real.log k-Real.log (n+1:ℕ)) by ring]
    simp only [Real.exp_add,Real.exp_sub,Real.exp_log hk0,Real.exp_log hN0]
    ring
  have hs : (∑ k ∈ Icc 1 n,Real.exp (2*(Real.log k-Real.log (n+1:ℕ)))) =
      ((n:ℝ)*(n+1)*(2*n+1)/6)/(n+1:ℕ)^2 := by
    have he : (∑ k ∈ Icc 1 n,Real.exp (2*(Real.log k-Real.log (n+1:ℕ)))) =
        ∑ k ∈ Icc 1 n,(k:ℝ)^2/(n+1:ℕ)^2 := by
      apply sum_congr rfl
      intro k hk
      rw [hpoint k hk,div_pow]
    rw [he,←sum_div,PowerSumTwoExponent.square_sum]
  have hden : ((∑ k ∈ Icc 1 n,Real.exp (2*(Real.log k-Real.log (n+1:ℕ))))+1/2) =
      (fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) (n+1)/(n+1:ℕ)^2 := by
    rw [hs]
    try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]
    push_cast
    field_simp
    <;> ring
  have ht : (∑ k ∈ Icc 1 n,Real.exp (2*(Real.log k-Real.log (n+1:ℕ))) *
      (Real.log (n+1:ℕ)-Real.log k)^2) =
      (∑ k ∈ Icc 1 n,(k:ℝ)^2*(Real.log ((k:ℝ)/(n+1:ℕ)))^2)/(n+1:ℕ)^2 := by
    rw [sum_div]
    apply sum_congr rfl
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0<k)
    rw [hpoint k hk,Real.log_div hk0.ne' hN0.ne']
    ring
  rw [ht,hden,sum_Icc_succ_top (by omega : 1 ≤ n+1)]
  simp only [div_self hN0.ne',Real.log_one,zero_pow (by norm_num : 2≠0),mul_zero,add_zero]
  have hm : (fun (n : ℕ) => (n:ℝ)*(2*(n:ℝ)^2+1)/6) (n+1)≠0 := by try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq]; positivity
  field_simp [hN0.ne',hm]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma gap_ratio_monotone_two : Monotone (fun m : ℕ =>
    (∑ k ∈ Icc 1 m,Real.exp (2*(Real.log k-Real.log (m+1:ℕ)))*
      (Real.log (m+1:ℕ)-Real.log k)^2)/
      ((∑ k ∈ Icc 1 m,Real.exp (2*(Real.log k-Real.log (m+1:ℕ))))+1/2)) := by
  intro a b hab
  dsimp only
  rw [normalized_ratio_two,normalized_ratio_two]
  exact log_sq_monotone (Nat.succ_le_succ hab)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma exp_gap_moment_two (n : ℕ) (hn : 1 ≤ n) :
    let w := fun k : ℕ => Real.exp ((2:ℝ)*(Real.log k-Real.log ((n:ℝ)+1)))
    let g := fun k : ℕ => Real.log ((n:ℝ)+1)-Real.log k
    let S := ∑ k ∈ Icc 1 n,w k
    0 ≤ (1+2*S)*(∑ k ∈ Icc 1 n,w k*g k)^2-
      S*(1+S)*(∑ k ∈ Icc 1 n,w k*g k^2) :=
  _root_.PowerSumMonotone.exp_gap_moment_of_monotone_ratio 2 gap_ratio_monotone_two n hn
end PowerSumTwoExponentBridge

open Finset
namespace PowerSumMonotone

end PowerSumMonotone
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
namespace PowerSumFour
open Finset

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma log_bounds :
    (15849:ℝ)/10000 ≤ Real.log 3/Real.log 2 ∧
    Real.log 3/Real.log 2 ≤ (317:ℝ)/200 ∧
    (23219:ℝ)/10000 ≤ Real.log 5/Real.log 2 ∧
    Real.log 5/Real.log 2 ≤ (1161:ℝ)/500 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3l : 84*Real.log 2 ≤ 53*Real.log 3 := by
    have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)^84)
      (by exact_mod_cast (show (2:ℕ)^84 ≤ 3^53 by decide +kernel) : (2:ℝ)^84 ≤ 3^53)
    simpa [Real.log_pow] using h
  have h3u : 200*Real.log 3 ≤ 317*Real.log 2 := by
    have h := Real.log_le_log (by norm_num : 0 < (3:ℝ)^200)
      (by exact_mod_cast (show (3:ℕ)^200 ≤ 2^317 by decide +kernel) : (3:ℝ)^200 ≤ 2^317)
    simpa [Real.log_pow] using h
  have h5l : 339*Real.log 2 ≤ 146*Real.log 5 := by
    have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)^339)
      (by exact_mod_cast (show (2:ℕ)^339 ≤ 5^146 by decide +kernel) : (2:ℝ)^339 ≤ 5^146)
    simpa [Real.log_pow] using h
  have h5u : 205*Real.log 5 ≤ 476*Real.log 2 := by
    have h := Real.log_le_log (by norm_num : 0 < (5:ℝ)^205)
      (by exact_mod_cast (show (5:ℕ)^205 ≤ 2^476 by decide +kernel) : (5:ℝ)^205 ≤ 2^476)
    simpa [Real.log_pow] using h
  constructor
  · apply (le_div_iff₀ hl).2
    nlinarith only [h3l,hl]
  constructor
  · apply (div_le_iff₀ hl).2
    linarith only [h3u]
  constructor
  · apply (le_div_iff₀ hl).2
    nlinarith only [h5l,hl]
  · apply (div_le_iff₀ hl).2
    nlinarith only [h5u,hl]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma box_moments (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((15849:ℝ)/10000)^2 ≤ b^2 ∧ b^2 ≤ ((317:ℝ)/200)^2 ∧
    ((23219:ℝ)/10000)^2 ≤ c^2 ∧ c^2 ≤ ((1161:ℝ)/500)^2 ∧
    ((15849:ℝ)/10000)*((23219:ℝ)/10000) ≤ b*c ∧
    b*c ≤ ((317:ℝ)/200)*((1161:ℝ)/500) := by
  have hb : 0 ≤ b := by linarith
  have hc : 0 ≤ c := by linarith
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 15849/10000) hb0]
  · nlinarith [mul_self_le_mul_self hb hb1]
  · nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 23219/10000) hc0]
  · nlinarith [mul_self_le_mul_self hc hc1]
  · exact mul_le_mul hb0 hc0 (by norm_num) hb
  · exact mul_le_mul hb1 hc1 hc (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_1_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (539121961:ℝ)/100000000 ≤ (c)^(2:ℕ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_2_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (1052965883:ℝ)/100000000 ≤ ((-1:ℝ) + (((-2:ℝ)*c) + (3*(c)^(2:ℕ)))) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_3_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (630069383:ℝ)/100000000 ≤ (((-1:ℝ)*(b)^(2:ℕ)) + ((3*(c)^(2:ℕ)) + ((-2:ℝ)*b*c))) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_4_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (488565883:ℝ)/50000000 ≤ ((-4:ℝ) + (((-8:ℝ)*c) + (6*(c)^(2:ℕ)))) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_10_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (-1:ℝ) ≤ (-1:ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_6_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (382649383:ℝ)/50000000 ≤ (((-2:ℝ) + (((-4:ℝ)*c) + ((-2:ℝ)*(b)^(2:ℕ)))) + ((4*b) + ((6*(c)^(2:ℕ)) + ((-4:ℝ)*b*c)))) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_8_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (423053727:ℝ)/100000000 ≤ ((-1:ℝ) + (((-14:ℝ)*c) + (7*(c)^(2:ℕ)))) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_15_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (-100489:ℝ)/40000 ≤ ((-1:ℝ)*(b)^(2:ℕ)) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_9_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (145217883:ℝ)/100000000 ≤ ((3*(c)^(2:ℕ)) + ((-4:ℝ)*b*c)) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_12_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (205688149:ℝ)/100000000 ≤ (((-8:ℝ) + (((-12:ℝ)*c) + ((-3:ℝ)*(b)^(2:ℕ)))) + ((9*(c)^(2:ℕ)) + ((12*b) + ((-6:ℝ)*b*c)))) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_20_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (-4:ℝ) ≤ (-4:ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_16_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (-40234117:ℝ)/50000000 ≤ (4 + (((-16:ℝ)*c) + (6*(c)^(2:ℕ)))) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_30_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (-13697:ℝ)/40000 ≤ ((-1:ℝ) + (((-1:ℝ)*(b)^(2:ℕ)) + (2*b))) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_18_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (214777883:ℝ)/100000000 ≤ (((-1:ℝ) + ((-2:ℝ)*c)) + ((3*(c)^(2:ℕ)) + ((4*b) + ((-4:ℝ)*b*c)))) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_24_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (87809383:ℝ)/50000000 ≤ (((-2:ℝ) + (((-12:ℝ)*c) + ((-2:ℝ)*(b)^(2:ℕ)))) + ((6*(c)^(2:ℕ)) + ((12*b) + ((-4:ℝ)*b*c)))) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_40_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (-1:ℝ) ≤ (-1:ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_32_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (-4634117:ℝ)/100000000 ≤ (7 + (((-10:ℝ)*c) + (3*(c)^(2:ℕ)))) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_27_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (27119381:ℝ)/50000000 ≤ ((b)^(2:ℕ) + ((c)^(2:ℕ) + ((-2:ℝ)*b*c))) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_36_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (84337883:ℝ)/100000000 ≤ (((-4:ℝ) + ((-4:ℝ)*c)) + ((3*(c)^(2:ℕ)) + ((8*b) + ((-4:ℝ)*b*c)))) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_60_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (-1381:ℝ)/8000 ≤ ((-4:ℝ) + (((-1:ℝ)*(b)^(2:ℕ)) + (4*b))) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_48_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (40389383:ℝ)/100000000 ≤ ((((-1:ℝ)*(b)^(2:ℕ)) + ((-8:ℝ)*c)) + ((3*(c)^(2:ℕ)) + ((8*b) + ((-2:ℝ)*b*c)))) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_64_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (10321961:ℝ)/100000000 ≤ (4 + ((c)^(2:ℕ) + ((-4:ℝ)*c))) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma polynomial_nonneg (z : ℝ) (hz : 1 ≤ z) : 0 ≤ ((((((539121961:ℝ)/100000000)*z^(0:ℕ) + ((1052965883:ℝ)/100000000)*z^(12:ℕ)) + (((630069383:ℝ)/100000000)*z^(19:ℕ) + (((488565883:ℝ)/50000000)*z^(24:ℕ) + ((-1:ℝ))*z^(40:ℕ)))) + ((((382649383:ℝ)/50000000)*z^(31:ℕ) + (((423053727:ℝ)/100000000)*z^(36:ℕ) + ((-100489:ℝ)/40000)*z^(47:ℕ))) + (((145217883:ℝ)/100000000)*z^(38:ℕ) + (((205688149:ℝ)/100000000)*z^(43:ℕ) + ((-4:ℝ))*z^(52:ℕ))))) + (((((-40234117:ℝ)/50000000)*z^(48:ℕ) + ((-13697:ℝ)/40000)*z^(59:ℕ)) + (((214777883:ℝ)/100000000)*z^(50:ℕ) + (((87809383:ℝ)/50000000)*z^(55:ℕ) + ((-1:ℝ))*z^(64:ℕ)))) + ((((-4634117:ℝ)/100000000)*z^(60:ℕ) + (((27119381:ℝ)/50000000)*z^(57:ℕ) + ((84337883:ℝ)/100000000)*z^(62:ℕ))) + (((-1381:ℝ)/8000)*z^(71:ℕ) + (((40389383:ℝ)/100000000)*z^(67:ℕ) + ((10321961:ℝ)/100000000)*z^(72:ℕ)))))) := by
  have ht : 0 ≤ z-1 := by linarith
  have hp : 0 ≤ (((((((4330402305:ℝ)*(z-1)^(0:ℕ) + (83148966697:ℝ)*(z-1)^(1:ℕ)) + ((960738650360:ℝ)*(z-1)^(2:ℕ) + (7469967866659:ℝ)*(z-1)^(3:ℕ))) + (((41807147030769:ℝ)*(z-1)^(4:ℕ) + (170959374639294:ℝ)*(z-1)^(5:ℕ)) + ((535421277258162:ℝ)*(z-1)^(6:ℕ) + ((1960186353825966:ℝ)*(z-1)^(7:ℕ) + (15296165986595979:ℝ)*(z-1)^(8:ℕ))))) + ((((140691874098945063:ℝ)*(z-1)^(9:ℕ) + (1051766106790249902:ℝ)*(z-1)^(10:ℕ)) + ((6369308100397843917:ℝ)*(z-1)^(11:ℕ) + (32558529753708035549:ℝ)*(z-1)^(12:ℕ))) + (((145338754692677714756:ℝ)*(z-1)^(13:ℕ) + (580900896902683094535:ℝ)*(z-1)^(14:ℕ)) + ((2117433314280721353262:ℝ)*(z-1)^(15:ℕ) + ((7133628539847242989366:ℝ)*(z-1)^(16:ℕ) + (22420805328842648942893:ℝ)*(z-1)^(17:ℕ)))))) + (((((66136316745928314558841:ℝ)*(z-1)^(18:ℕ) + (183726462320629301913717:ℝ)*(z-1)^(19:ℕ)) + ((481470500633956634445148:ℝ)*(z-1)^(20:ℕ) + (1190976646731907590492794:ℝ)*(z-1)^(21:ℕ))) + (((2781232564202807763503315:ℝ)*(z-1)^(22:ℕ) + (6131907049609098784162460:ℝ)*(z-1)^(23:ℕ)) + ((12765712794780961629132166:ℝ)*(z-1)^(24:ℕ) + ((25102885597626002109303308:ℝ)*(z-1)^(25:ℕ) + (46648019192427356261994483:ℝ)*(z-1)^(26:ℕ))))) + ((((81962855979926392390909612:ℝ)*(z-1)^(27:ℕ) + (136248947112634171774277398:ℝ)*(z-1)^(28:ℕ)) + ((214402239317905937263254780:ℝ)*(z-1)^(29:ℕ) + (319539283658064682834648063:ℝ)*(z-1)^(30:ℕ))) + (((451226259354132541498550950:ℝ)*(z-1)^(31:ℕ) + (603901879337641698165522268:ℝ)*(z-1)^(32:ℕ)) + ((766151723929485555172598927:ℝ)*(z-1)^(33:ℕ) + ((921430750675721643263039280:ℝ)*(z-1)^(34:ℕ) + (1050473515576832592103966125:ℝ)*(z-1)^(35:ℕ))))))) + ((((((1135045252272882340624774172:ℝ)*(z-1)^(36:ℕ) + (1162087780352469901705287404:ℝ)*(z-1)^(37:ℕ)) + ((1126988597301674295491337466:ℝ)*(z-1)^(38:ℕ) + (1034857730003947228863429200:ℝ)*(z-1)^(39:ℕ))) + (((899329831644304605303772757:ℝ)*(z-1)^(40:ℕ) + (739270736880184996788449687:ℝ)*(z-1)^(41:ℕ)) + ((574480824706270867923249178:ℝ)*(z-1)^(42:ℕ) + ((421743017820039791904533193:ℝ)*(z-1)^(43:ℕ) + (292282666419271501558426760:ℝ)*(z-1)^(44:ℕ))))) + ((((191069035748604331788830978:ℝ)*(z-1)^(45:ℕ) + (117712393089315701673718387:ℝ)*(z-1)^(46:ℕ)) + ((68276310188819584269698080:ℝ)*(z-1)^(47:ℕ) + (37244211883967874484658491:ℝ)*(z-1)^(48:ℕ))) + (((19083619792304857529573000:ℝ)*(z-1)^(49:ℕ) + (9172516789157920256729546:ℝ)*(z-1)^(50:ℕ)) + ((4129395844315555124407658:ℝ)*(z-1)^(51:ℕ) + ((1738286117035366007552174:ℝ)*(z-1)^(52:ℕ) + (682919782995220450557180:ℝ)*(z-1)^(53:ℕ)))))) + (((((249864939618277991251145:ℝ)*(z-1)^(54:ℕ) + (84933979239526178330318:ℝ)*(z-1)^(55:ℕ)) + ((26749201950994051140112:ℝ)*(z-1)^(56:ℕ) + (7781084371886765883816:ℝ)*(z-1)^(57:ℕ))) + (((2083139608475427386545:ℝ)*(z-1)^(58:ℕ) + (511159527582543840940:ℝ)*(z-1)^(59:ℕ)) + ((114412833358986853516:ℝ)*(z-1)^(60:ℕ) + ((23229185794264070586:ℝ)*(z-1)^(61:ℕ) + (4249543172885863083:ℝ)*(z-1)^(62:ℕ))))) + ((((694906164335222160:ℝ)*(z-1)^(63:ℕ) + (100588416379782660:ℝ)*(z-1)^(64:ℕ)) + ((12733152244097857:ℝ)*(z-1)^(65:ℕ) + ((1387938442034749:ℝ)*(z-1)^(66:ℕ) + (127647362699667:ℝ)*(z-1)^(67:ℕ)))) + (((9632492069690:ℝ)*(z-1)^(68:ℕ) + (572704441540:ℝ)*(z-1)^(69:ℕ)) + ((25157294816:ℝ)*(z-1)^(70:ℕ) + ((725918692:ℝ)*(z-1)^(71:ℕ) + (10321961:ℝ)*(z-1)^(72:ℕ)))))))) := by positivity
  have he : (((((539121961:ℝ)*z^(0:ℕ) + (1052965883:ℝ)*z^(12:ℕ)) + ((630069383:ℝ)*z^(19:ℕ) + ((977131766:ℝ)*z^(24:ℕ) + (-100000000:ℝ)*z^(40:ℕ)))) + (((765298766:ℝ)*z^(31:ℕ) + ((423053727:ℝ)*z^(36:ℕ) + (-251222500:ℝ)*z^(47:ℕ))) + ((145217883:ℝ)*z^(38:ℕ) + ((205688149:ℝ)*z^(43:ℕ) + (-400000000:ℝ)*z^(52:ℕ))))) + ((((-80468234:ℝ)*z^(48:ℕ) + (-34242500:ℝ)*z^(59:ℕ)) + ((214777883:ℝ)*z^(50:ℕ) + ((175618766:ℝ)*z^(55:ℕ) + (-100000000:ℝ)*z^(64:ℕ)))) + (((-4634117:ℝ)*z^(60:ℕ) + ((54238762:ℝ)*z^(57:ℕ) + (84337883:ℝ)*z^(62:ℕ))) + ((-17262500:ℝ)*z^(71:ℕ) + ((40389383:ℝ)*z^(67:ℕ) + (10321961:ℝ)*z^(72:ℕ)))))) = (((((((4330402305:ℝ)*(z-1)^(0:ℕ) + (83148966697:ℝ)*(z-1)^(1:ℕ)) + ((960738650360:ℝ)*(z-1)^(2:ℕ) + (7469967866659:ℝ)*(z-1)^(3:ℕ))) + (((41807147030769:ℝ)*(z-1)^(4:ℕ) + (170959374639294:ℝ)*(z-1)^(5:ℕ)) + ((535421277258162:ℝ)*(z-1)^(6:ℕ) + ((1960186353825966:ℝ)*(z-1)^(7:ℕ) + (15296165986595979:ℝ)*(z-1)^(8:ℕ))))) + ((((140691874098945063:ℝ)*(z-1)^(9:ℕ) + (1051766106790249902:ℝ)*(z-1)^(10:ℕ)) + ((6369308100397843917:ℝ)*(z-1)^(11:ℕ) + (32558529753708035549:ℝ)*(z-1)^(12:ℕ))) + (((145338754692677714756:ℝ)*(z-1)^(13:ℕ) + (580900896902683094535:ℝ)*(z-1)^(14:ℕ)) + ((2117433314280721353262:ℝ)*(z-1)^(15:ℕ) + ((7133628539847242989366:ℝ)*(z-1)^(16:ℕ) + (22420805328842648942893:ℝ)*(z-1)^(17:ℕ)))))) + (((((66136316745928314558841:ℝ)*(z-1)^(18:ℕ) + (183726462320629301913717:ℝ)*(z-1)^(19:ℕ)) + ((481470500633956634445148:ℝ)*(z-1)^(20:ℕ) + (1190976646731907590492794:ℝ)*(z-1)^(21:ℕ))) + (((2781232564202807763503315:ℝ)*(z-1)^(22:ℕ) + (6131907049609098784162460:ℝ)*(z-1)^(23:ℕ)) + ((12765712794780961629132166:ℝ)*(z-1)^(24:ℕ) + ((25102885597626002109303308:ℝ)*(z-1)^(25:ℕ) + (46648019192427356261994483:ℝ)*(z-1)^(26:ℕ))))) + ((((81962855979926392390909612:ℝ)*(z-1)^(27:ℕ) + (136248947112634171774277398:ℝ)*(z-1)^(28:ℕ)) + ((214402239317905937263254780:ℝ)*(z-1)^(29:ℕ) + (319539283658064682834648063:ℝ)*(z-1)^(30:ℕ))) + (((451226259354132541498550950:ℝ)*(z-1)^(31:ℕ) + (603901879337641698165522268:ℝ)*(z-1)^(32:ℕ)) + ((766151723929485555172598927:ℝ)*(z-1)^(33:ℕ) + ((921430750675721643263039280:ℝ)*(z-1)^(34:ℕ) + (1050473515576832592103966125:ℝ)*(z-1)^(35:ℕ))))))) + ((((((1135045252272882340624774172:ℝ)*(z-1)^(36:ℕ) + (1162087780352469901705287404:ℝ)*(z-1)^(37:ℕ)) + ((1126988597301674295491337466:ℝ)*(z-1)^(38:ℕ) + (1034857730003947228863429200:ℝ)*(z-1)^(39:ℕ))) + (((899329831644304605303772757:ℝ)*(z-1)^(40:ℕ) + (739270736880184996788449687:ℝ)*(z-1)^(41:ℕ)) + ((574480824706270867923249178:ℝ)*(z-1)^(42:ℕ) + ((421743017820039791904533193:ℝ)*(z-1)^(43:ℕ) + (292282666419271501558426760:ℝ)*(z-1)^(44:ℕ))))) + ((((191069035748604331788830978:ℝ)*(z-1)^(45:ℕ) + (117712393089315701673718387:ℝ)*(z-1)^(46:ℕ)) + ((68276310188819584269698080:ℝ)*(z-1)^(47:ℕ) + (37244211883967874484658491:ℝ)*(z-1)^(48:ℕ))) + (((19083619792304857529573000:ℝ)*(z-1)^(49:ℕ) + (9172516789157920256729546:ℝ)*(z-1)^(50:ℕ)) + ((4129395844315555124407658:ℝ)*(z-1)^(51:ℕ) + ((1738286117035366007552174:ℝ)*(z-1)^(52:ℕ) + (682919782995220450557180:ℝ)*(z-1)^(53:ℕ)))))) + (((((249864939618277991251145:ℝ)*(z-1)^(54:ℕ) + (84933979239526178330318:ℝ)*(z-1)^(55:ℕ)) + ((26749201950994051140112:ℝ)*(z-1)^(56:ℕ) + (7781084371886765883816:ℝ)*(z-1)^(57:ℕ))) + (((2083139608475427386545:ℝ)*(z-1)^(58:ℕ) + (511159527582543840940:ℝ)*(z-1)^(59:ℕ)) + ((114412833358986853516:ℝ)*(z-1)^(60:ℕ) + ((23229185794264070586:ℝ)*(z-1)^(61:ℕ) + (4249543172885863083:ℝ)*(z-1)^(62:ℕ))))) + ((((694906164335222160:ℝ)*(z-1)^(63:ℕ) + (100588416379782660:ℝ)*(z-1)^(64:ℕ)) + ((12733152244097857:ℝ)*(z-1)^(65:ℕ) + ((1387938442034749:ℝ)*(z-1)^(66:ℕ) + (127647362699667:ℝ)*(z-1)^(67:ℕ)))) + (((9632492069690:ℝ)*(z-1)^(68:ℕ) + (572704441540:ℝ)*(z-1)^(69:ℕ)) + ((25157294816:ℝ)*(z-1)^(70:ℕ) + ((725918692:ℝ)*(z-1)^(71:ℕ) + (10321961:ℝ)*(z-1)^(72:ℕ)))))))) := by ring
  have hP : 0 ≤ (((((539121961:ℝ)*z^(0:ℕ) + (1052965883:ℝ)*z^(12:ℕ)) + ((630069383:ℝ)*z^(19:ℕ) + ((977131766:ℝ)*z^(24:ℕ) + (-100000000:ℝ)*z^(40:ℕ)))) + (((765298766:ℝ)*z^(31:ℕ) + ((423053727:ℝ)*z^(36:ℕ) + (-251222500:ℝ)*z^(47:ℕ))) + ((145217883:ℝ)*z^(38:ℕ) + ((205688149:ℝ)*z^(43:ℕ) + (-400000000:ℝ)*z^(52:ℕ))))) + ((((-80468234:ℝ)*z^(48:ℕ) + (-34242500:ℝ)*z^(59:ℕ)) + ((214777883:ℝ)*z^(50:ℕ) + ((175618766:ℝ)*z^(55:ℕ) + (-100000000:ℝ)*z^(64:ℕ)))) + (((-4634117:ℝ)*z^(60:ℕ) + ((54238762:ℝ)*z^(57:ℕ) + (84337883:ℝ)*z^(62:ℕ))) + ((-17262500:ℝ)*z^(71:ℕ) + ((40389383:ℝ)*z^(67:ℕ) + (10321961:ℝ)*z^(72:ℕ)))))) := by rw [he]; exact hp
  convert div_nonneg hP (by norm_num : (0:ℝ) ≤ 100000000) using 1 <;> first | rfl | ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma exp_floor_bound (x : ℝ) (hx : 0 ≤ x) (m e : ℕ) (hm : 1 ≤ m)
    (hp : 2^e ≤ m^12) :
    Real.exp (x*Real.log 2/12)^e ≤ Real.exp (x*Real.log m) := by
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 2^e)
    (by exact_mod_cast hp : (2:ℝ)^e ≤ (m:ℝ)^12)
  simp only [Real.log_pow,Nat.cast_ofNat] at hl
  rw [←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hl hx
  nlinarith only [h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma exp_ceil_bound (x : ℝ) (hx : 0 ≤ x) (m e : ℕ) (hm : 1 ≤ m)
    (hp : m^12 ≤ 2^e) :
    Real.exp (x*Real.log m) ≤ Real.exp (x*Real.log 2/12)^e := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hl := Real.log_le_log (pow_pos hm0 12)
    (by exact_mod_cast hp : (m:ℝ)^12 ≤ (2:ℝ)^e)
  simp only [Real.log_pow,Nat.cast_ofNat] at hl
  rw [←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hl hx
  nlinarith only [h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma exp_sum_nonneg (b c x : ℝ) (hx : 0 ≤ x)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    0 ≤ ((((((c)^(2:ℕ))*Real.exp (x*Real.log 1) + (((-1:ℝ) + (((-2:ℝ)*c) + (3*(c)^(2:ℕ)))))*Real.exp (x*Real.log 2)) + (((((-1:ℝ)*(b)^(2:ℕ)) + ((3*(c)^(2:ℕ)) + ((-2:ℝ)*b*c))))*Real.exp (x*Real.log 3) + ((((-4:ℝ) + (((-8:ℝ)*c) + (6*(c)^(2:ℕ)))))*Real.exp (x*Real.log 4) + ((-1:ℝ))*Real.exp (x*Real.log 10)))) + ((((((-2:ℝ) + (((-4:ℝ)*c) + ((-2:ℝ)*(b)^(2:ℕ)))) + ((4*b) + ((6*(c)^(2:ℕ)) + ((-4:ℝ)*b*c)))))*Real.exp (x*Real.log 6) + ((((-1:ℝ) + (((-14:ℝ)*c) + (7*(c)^(2:ℕ)))))*Real.exp (x*Real.log 8) + (((-1:ℝ)*(b)^(2:ℕ)))*Real.exp (x*Real.log 15))) + ((((3*(c)^(2:ℕ)) + ((-4:ℝ)*b*c)))*Real.exp (x*Real.log 9) + (((((-8:ℝ) + (((-12:ℝ)*c) + ((-3:ℝ)*(b)^(2:ℕ)))) + ((9*(c)^(2:ℕ)) + ((12*b) + ((-6:ℝ)*b*c)))))*Real.exp (x*Real.log 12) + ((-4:ℝ))*Real.exp (x*Real.log 20))))) + (((((4 + (((-16:ℝ)*c) + (6*(c)^(2:ℕ)))))*Real.exp (x*Real.log 16) + (((-1:ℝ) + (((-1:ℝ)*(b)^(2:ℕ)) + (2*b))))*Real.exp (x*Real.log 30)) + (((((-1:ℝ) + ((-2:ℝ)*c)) + ((3*(c)^(2:ℕ)) + ((4*b) + ((-4:ℝ)*b*c)))))*Real.exp (x*Real.log 18) + (((((-2:ℝ) + (((-12:ℝ)*c) + ((-2:ℝ)*(b)^(2:ℕ)))) + ((6*(c)^(2:ℕ)) + ((12*b) + ((-4:ℝ)*b*c)))))*Real.exp (x*Real.log 24) + ((-1:ℝ))*Real.exp (x*Real.log 40)))) + ((((7 + (((-10:ℝ)*c) + (3*(c)^(2:ℕ)))))*Real.exp (x*Real.log 32) + ((((b)^(2:ℕ) + ((c)^(2:ℕ) + ((-2:ℝ)*b*c))))*Real.exp (x*Real.log 27) + ((((-4:ℝ) + ((-4:ℝ)*c)) + ((3*(c)^(2:ℕ)) + ((8*b) + ((-4:ℝ)*b*c)))))*Real.exp (x*Real.log 36))) + ((((-4:ℝ) + (((-1:ℝ)*(b)^(2:ℕ)) + (4*b))))*Real.exp (x*Real.log 60) + ((((((-1:ℝ)*(b)^(2:ℕ)) + ((-8:ℝ)*c)) + ((3*(c)^(2:ℕ)) + ((8*b) + ((-2:ℝ)*b*c)))))*Real.exp (x*Real.log 48) + ((4 + ((c)^(2:ℕ) + ((-4:ℝ)*c))))*Real.exp (x*Real.log 64)))))) := by
  let z := Real.exp (x*Real.log 2/12)
  have hz : 1 ≤ z := Real.one_le_exp_iff.mpr (by positivity)
  have hp := polynomial_nonneg z hz
  have h1 : ((539121961:ℝ)/100000000)*z^(0:ℕ) ≤ ((c)^(2:ℕ))*Real.exp (x*Real.log 1) := by
    have he := exp_floor_bound x hx 1 0 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((539121961:ℝ)/100000000)*z^(0:ℕ) ≤ ((539121961:ℝ)/100000000)*Real.exp (x*Real.log 1) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_1_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h2 : ((1052965883:ℝ)/100000000)*z^(12:ℕ) ≤ (((-1:ℝ) + (((-2:ℝ)*c) + (3*(c)^(2:ℕ)))))*Real.exp (x*Real.log 2) := by
    have he := exp_floor_bound x hx 2 12 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((1052965883:ℝ)/100000000)*z^(12:ℕ) ≤ ((1052965883:ℝ)/100000000)*Real.exp (x*Real.log 2) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_2_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h3 : ((630069383:ℝ)/100000000)*z^(19:ℕ) ≤ ((((-1:ℝ)*(b)^(2:ℕ)) + ((3*(c)^(2:ℕ)) + ((-2:ℝ)*b*c))))*Real.exp (x*Real.log 3) := by
    have he := exp_floor_bound x hx 3 19 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((630069383:ℝ)/100000000)*z^(19:ℕ) ≤ ((630069383:ℝ)/100000000)*Real.exp (x*Real.log 3) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_3_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h4 : ((488565883:ℝ)/50000000)*z^(24:ℕ) ≤ (((-4:ℝ) + (((-8:ℝ)*c) + (6*(c)^(2:ℕ)))))*Real.exp (x*Real.log 4) := by
    have he := exp_floor_bound x hx 4 24 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((488565883:ℝ)/50000000)*z^(24:ℕ) ≤ ((488565883:ℝ)/50000000)*Real.exp (x*Real.log 4) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_4_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h10 : ((-1:ℝ))*z^(40:ℕ) ≤ ((-1:ℝ))*Real.exp (x*Real.log 10) := by
    have he := exp_ceil_bound x hx 10 40 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((-1:ℝ))*z^(40:ℕ) ≤ ((-1:ℝ))*Real.exp (x*Real.log 10) := by
      exact mul_le_mul_of_nonpos_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_10_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h6 : ((382649383:ℝ)/50000000)*z^(31:ℕ) ≤ ((((-2:ℝ) + (((-4:ℝ)*c) + ((-2:ℝ)*(b)^(2:ℕ)))) + ((4*b) + ((6*(c)^(2:ℕ)) + ((-4:ℝ)*b*c)))))*Real.exp (x*Real.log 6) := by
    have he := exp_floor_bound x hx 6 31 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((382649383:ℝ)/50000000)*z^(31:ℕ) ≤ ((382649383:ℝ)/50000000)*Real.exp (x*Real.log 6) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_6_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h8 : ((423053727:ℝ)/100000000)*z^(36:ℕ) ≤ (((-1:ℝ) + (((-14:ℝ)*c) + (7*(c)^(2:ℕ)))))*Real.exp (x*Real.log 8) := by
    have he := exp_floor_bound x hx 8 36 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((423053727:ℝ)/100000000)*z^(36:ℕ) ≤ ((423053727:ℝ)/100000000)*Real.exp (x*Real.log 8) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_8_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h15 : ((-100489:ℝ)/40000)*z^(47:ℕ) ≤ (((-1:ℝ)*(b)^(2:ℕ)))*Real.exp (x*Real.log 15) := by
    have he := exp_ceil_bound x hx 15 47 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((-100489:ℝ)/40000)*z^(47:ℕ) ≤ ((-100489:ℝ)/40000)*Real.exp (x*Real.log 15) := by
      exact mul_le_mul_of_nonpos_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_15_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h9 : ((145217883:ℝ)/100000000)*z^(38:ℕ) ≤ (((3*(c)^(2:ℕ)) + ((-4:ℝ)*b*c)))*Real.exp (x*Real.log 9) := by
    have he := exp_floor_bound x hx 9 38 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((145217883:ℝ)/100000000)*z^(38:ℕ) ≤ ((145217883:ℝ)/100000000)*Real.exp (x*Real.log 9) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_9_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h12 : ((205688149:ℝ)/100000000)*z^(43:ℕ) ≤ ((((-8:ℝ) + (((-12:ℝ)*c) + ((-3:ℝ)*(b)^(2:ℕ)))) + ((9*(c)^(2:ℕ)) + ((12*b) + ((-6:ℝ)*b*c)))))*Real.exp (x*Real.log 12) := by
    have he := exp_floor_bound x hx 12 43 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((205688149:ℝ)/100000000)*z^(43:ℕ) ≤ ((205688149:ℝ)/100000000)*Real.exp (x*Real.log 12) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_12_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h20 : ((-4:ℝ))*z^(52:ℕ) ≤ ((-4:ℝ))*Real.exp (x*Real.log 20) := by
    have he := exp_ceil_bound x hx 20 52 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((-4:ℝ))*z^(52:ℕ) ≤ ((-4:ℝ))*Real.exp (x*Real.log 20) := by
      exact mul_le_mul_of_nonpos_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_20_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h16 : ((-40234117:ℝ)/50000000)*z^(48:ℕ) ≤ ((4 + (((-16:ℝ)*c) + (6*(c)^(2:ℕ)))))*Real.exp (x*Real.log 16) := by
    have he := exp_ceil_bound x hx 16 48 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((-40234117:ℝ)/50000000)*z^(48:ℕ) ≤ ((-40234117:ℝ)/50000000)*Real.exp (x*Real.log 16) := by
      exact mul_le_mul_of_nonpos_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_16_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h30 : ((-13697:ℝ)/40000)*z^(59:ℕ) ≤ (((-1:ℝ) + (((-1:ℝ)*(b)^(2:ℕ)) + (2*b))))*Real.exp (x*Real.log 30) := by
    have he := exp_ceil_bound x hx 30 59 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((-13697:ℝ)/40000)*z^(59:ℕ) ≤ ((-13697:ℝ)/40000)*Real.exp (x*Real.log 30) := by
      exact mul_le_mul_of_nonpos_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_30_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h18 : ((214777883:ℝ)/100000000)*z^(50:ℕ) ≤ ((((-1:ℝ) + ((-2:ℝ)*c)) + ((3*(c)^(2:ℕ)) + ((4*b) + ((-4:ℝ)*b*c)))))*Real.exp (x*Real.log 18) := by
    have he := exp_floor_bound x hx 18 50 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((214777883:ℝ)/100000000)*z^(50:ℕ) ≤ ((214777883:ℝ)/100000000)*Real.exp (x*Real.log 18) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_18_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h24 : ((87809383:ℝ)/50000000)*z^(55:ℕ) ≤ ((((-2:ℝ) + (((-12:ℝ)*c) + ((-2:ℝ)*(b)^(2:ℕ)))) + ((6*(c)^(2:ℕ)) + ((12*b) + ((-4:ℝ)*b*c)))))*Real.exp (x*Real.log 24) := by
    have he := exp_floor_bound x hx 24 55 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((87809383:ℝ)/50000000)*z^(55:ℕ) ≤ ((87809383:ℝ)/50000000)*Real.exp (x*Real.log 24) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_24_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h40 : ((-1:ℝ))*z^(64:ℕ) ≤ ((-1:ℝ))*Real.exp (x*Real.log 40) := by
    have he := exp_ceil_bound x hx 40 64 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((-1:ℝ))*z^(64:ℕ) ≤ ((-1:ℝ))*Real.exp (x*Real.log 40) := by
      exact mul_le_mul_of_nonpos_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_40_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h32 : ((-4634117:ℝ)/100000000)*z^(60:ℕ) ≤ ((7 + (((-10:ℝ)*c) + (3*(c)^(2:ℕ)))))*Real.exp (x*Real.log 32) := by
    have he := exp_ceil_bound x hx 32 60 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((-4634117:ℝ)/100000000)*z^(60:ℕ) ≤ ((-4634117:ℝ)/100000000)*Real.exp (x*Real.log 32) := by
      exact mul_le_mul_of_nonpos_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_32_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h27 : ((27119381:ℝ)/50000000)*z^(57:ℕ) ≤ (((b)^(2:ℕ) + ((c)^(2:ℕ) + ((-2:ℝ)*b*c))))*Real.exp (x*Real.log 27) := by
    have he := exp_floor_bound x hx 27 57 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((27119381:ℝ)/50000000)*z^(57:ℕ) ≤ ((27119381:ℝ)/50000000)*Real.exp (x*Real.log 27) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_27_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h36 : ((84337883:ℝ)/100000000)*z^(62:ℕ) ≤ ((((-4:ℝ) + ((-4:ℝ)*c)) + ((3*(c)^(2:ℕ)) + ((8*b) + ((-4:ℝ)*b*c)))))*Real.exp (x*Real.log 36) := by
    have he := exp_floor_bound x hx 36 62 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((84337883:ℝ)/100000000)*z^(62:ℕ) ≤ ((84337883:ℝ)/100000000)*Real.exp (x*Real.log 36) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_36_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h60 : ((-1381:ℝ)/8000)*z^(71:ℕ) ≤ (((-4:ℝ) + (((-1:ℝ)*(b)^(2:ℕ)) + (4*b))))*Real.exp (x*Real.log 60) := by
    have he := exp_ceil_bound x hx 60 71 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((-1381:ℝ)/8000)*z^(71:ℕ) ≤ ((-1381:ℝ)/8000)*Real.exp (x*Real.log 60) := by
      exact mul_le_mul_of_nonpos_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_60_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h48 : ((40389383:ℝ)/100000000)*z^(67:ℕ) ≤ (((((-1:ℝ)*(b)^(2:ℕ)) + ((-8:ℝ)*c)) + ((3*(c)^(2:ℕ)) + ((8*b) + ((-2:ℝ)*b*c)))))*Real.exp (x*Real.log 48) := by
    have he := exp_floor_bound x hx 48 67 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((40389383:ℝ)/100000000)*z^(67:ℕ) ≤ ((40389383:ℝ)/100000000)*Real.exp (x*Real.log 48) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_48_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h64 : ((10321961:ℝ)/100000000)*z^(72:ℕ) ≤ ((4 + ((c)^(2:ℕ) + ((-4:ℝ)*c))))*Real.exp (x*Real.log 64) := by
    have he := exp_floor_bound x hx 64 72 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((10321961:ℝ)/100000000)*z^(72:ℕ) ≤ ((10321961:ℝ)/100000000)*Real.exp (x*Real.log 64) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_64_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  exact hp.trans (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) (add_le_add h3 (add_le_add h4 h10))) (add_le_add (add_le_add h6 (add_le_add h8 h15)) (add_le_add h9 (add_le_add h12 h20)))) (add_le_add (add_le_add (add_le_add h16 h30) (add_le_add h18 (add_le_add h24 h40))) (add_le_add (add_le_add h32 (add_le_add h27 h36)) (add_le_add h60 (add_le_add h48 h64)))))


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma exp_log_factor (x : ℝ) (i j k : ℕ) :
    Real.exp (x*Real.log ((2:ℝ)^i*3^j*5^k)) =
      Real.exp (x*Real.log 2)^i*Real.exp (x*Real.log 3)^j*Real.exp (x*Real.log 5)^k := by
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
  congr 1
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma raw_nonneg (b c x : ℝ) (hx : 0 ≤ x)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    let A := Real.exp (x*Real.log 2)
    let B := Real.exp (x*Real.log 3)
    let C := Real.exp (x*Real.log 5)
    0 ≤ (C+2*(1+A+B+A^2))*(c+A*(c-1)+B*(c-b)+A^2*(c-2))^2-(1+A+B+A^2)*(C+(1+A+B+A^2))*(c^2+A*(c-1)^2+B*(c-b)^2+A^2*(c-2)^2) := by
  dsimp only
  have h := exp_sum_nonneg b c x hx hb0 hb1 hc0 hc1
  have he4 := exp_log_factor x 2 0 0
  norm_num at he4
  have he10 := exp_log_factor x 1 0 1
  norm_num at he10
  have he6 := exp_log_factor x 1 1 0
  norm_num at he6
  have he8 := exp_log_factor x 3 0 0
  norm_num at he8
  have he15 := exp_log_factor x 0 1 1
  norm_num at he15
  have he9 := exp_log_factor x 0 2 0
  norm_num at he9
  have he12 := exp_log_factor x 2 1 0
  norm_num at he12
  have he20 := exp_log_factor x 2 0 1
  norm_num at he20
  have he16 := exp_log_factor x 4 0 0
  norm_num at he16
  have he30 := exp_log_factor x 1 1 1
  norm_num at he30
  have he18 := exp_log_factor x 1 2 0
  norm_num at he18
  have he24 := exp_log_factor x 3 1 0
  norm_num at he24
  have he40 := exp_log_factor x 3 0 1
  norm_num at he40
  have he32 := exp_log_factor x 5 0 0
  norm_num at he32
  have he27 := exp_log_factor x 0 3 0
  norm_num at he27
  have he36 := exp_log_factor x 2 2 0
  norm_num at he36
  have he60 := exp_log_factor x 2 1 1
  norm_num at he60
  have he48 := exp_log_factor x 4 1 0
  norm_num at he48
  have he64 := exp_log_factor x 6 0 0
  norm_num at he64
  norm_num only [Real.log_one,mul_zero,Real.exp_zero] at h
  rw [he4,he10,he6,he8,he15,he9,he12,he20,he16,he30,he18,he24,he40,he32,he27,he36,he60,he48,he64] at h
  convert h using 1 <;> first | rfl | ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
theorem exp_gap_moment_four_nonneg (x : ℝ) (hx : 0 ≤ x) :
    let w := fun k : ℕ => Real.exp (x*(Real.log k-Real.log (5:ℝ)))
    let g := fun k : ℕ => Real.log 5-Real.log k
    let S := ∑ k ∈ Finset.Icc 1 4, w k
    0 ≤ (1+2*S)*(∑ k ∈ Finset.Icc 1 4, w k*g k)^2-
      S*(1+S)*(∑ k ∈ Finset.Icc 1 4, w k*(g k)^2) := by
  dsimp only
  have hI : Finset.Icc 1 4 = ({1,2,3,4} : Finset ℕ) := by decide
  rw [hI]
  norm_num only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
    Nat.reduceEqDiff,or_self,not_false_eq_true,Finset.sum_singleton,
    Nat.cast_one,Nat.cast_ofNat,Real.log_one,zero_sub,mul_neg,sub_zero]
  have hlog4 : Real.log 4 = 2*Real.log 2 := by
    have h := Real.log_pow (2:ℝ) 2
    norm_num at h
    exact h
  have hE4 : Real.exp (x*Real.log 4) = Real.exp (x*Real.log 2)^2 := by
    rw [hlog4,←Real.exp_nat_mul]
    congr 1
    ring
  have h1 : Real.exp (-(x*Real.log 5)) = 1/Real.exp (x*Real.log 5) := by
    rw [Real.exp_neg,one_div]
  have h2 : Real.exp (x*(Real.log 2-Real.log 5)) =
      Real.exp (x*Real.log 2)/Real.exp (x*Real.log 5) := by
    rw [mul_sub,Real.exp_sub]
  have h3 : Real.exp (x*(Real.log 3-Real.log 5)) =
      Real.exp (x*Real.log 3)/Real.exp (x*Real.log 5) := by
    rw [mul_sub,Real.exp_sub]
  have h4 : Real.exp (x*(Real.log 4-Real.log 5)) =
      Real.exp (x*Real.log 2)^2/Real.exp (x*Real.log 5) := by
    rw [mul_sub,Real.exp_sub,hE4]
  rw [h1,h2,h3,h4,hlog4]
  obtain ⟨hb0,hb1,hc0,hc1⟩ := log_bounds
  have hp := raw_nonneg (Real.log 3/Real.log 2) (Real.log 5/Real.log 2) x hx hb0 hb1 hc0 hc1
  dsimp only at hp
  have hL : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have hC : Real.exp (x*Real.log 5) ≠ 0 := (Real.exp_pos _).ne'
  convert (div_nonneg (mul_nonneg (sq_nonneg (Real.log 2)) hp)
    (pow_nonneg (Real.exp_nonneg (x*Real.log 5)) 3)) using 1
  congr 1
  field_simp [hL,hC]
  ring

end PowerSumFour
open Finset
namespace SparseBinomial

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma padded_binomial (y : ℝ) (e M : ℕ) (he : e ≤ M) :
    (y+1)^e = ∑ k ∈ range (M+1), (e.choose k:ℝ)*y^k := by
  calc
    _ = ∑ k ∈ range (e+1), (e.choose k:ℝ)*y^k := by
      rw [add_pow]
      apply sum_congr rfl
      intro k hk
      simp [mul_comm]
    _ = ∑ k ∈ range (M+1), (e.choose k:ℝ)*y^k := by
      apply sum_subset (range_mono (Nat.add_le_add_right he 1))
      intro k hk hke
      have he' : e < k := by have := mem_range.not.mp hke; omega
      simp [Nat.choose_eq_zero_of_lt he']

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma nonneg_of_binomial_coefficients {ι : Type*} (s : Finset ι)
    (c : ι → ℤ) (e : ι → ℕ) (M : ℕ) (he : ∀ i ∈ s, e i ≤ M)
    (hc : ∀ k ∈ range (M+1), 0 ≤ ∑ i ∈ s, c i*(e i).choose k)
    (y : ℝ) (hy : 0 ≤ y) : 0 ≤ ∑ i ∈ s, (c i:ℝ)*(y+1)^(e i) := by
  have hid : (∑ i ∈ s, (c i:ℝ)*(y+1)^(e i)) =
      ∑ k ∈ range (M+1), (∑ i ∈ s, (c i:ℝ)*((e i).choose k:ℝ))*y^k := by
    calc
      _ = ∑ i ∈ s, (c i:ℝ)*(∑ k ∈ range (M+1), ((e i).choose k:ℝ)*y^k) := by
        apply sum_congr rfl
        intro i hi
        rw [padded_binomial y (e i) M (he i hi)]
      _ = ∑ i ∈ s, ∑ k ∈ range (M+1), ((c i:ℝ)*((e i).choose k:ℝ))*y^k := by
        simp only [mul_sum,mul_assoc]
      _ = _ := by rw [sum_comm]; simp only [sum_mul]
  rw [hid]
  apply sum_nonneg
  intro k hk
  apply mul_nonneg _ (pow_nonneg hy k)
  exact_mod_cast hc k hk

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma choose_fast (n k : ℕ) : n.choose k =
    if k ≤ n then n.factorial/(k.factorial*(n-k).factorial) else 0 := by
  split_ifs with h
  · exact Nat.choose_eq_factorial_div_factorial h
  · exact Nat.choose_eq_zero_of_lt (by omega)

end SparseBinomial

namespace N5BinomialPilot
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma all_coefficients (k : ℕ) (hk : k ≤ 668) : 0 ≤ (1267920000:ℤ)*((if k ≤ 248 then (248).factorial/((k).factorial*(248-k).factorial) else 0):ℕ)+(668170801:ℤ)*((if k ≤ 0 then (0).factorial/((k).factorial*(0-k).factorial) else 0):ℕ)+(1387532403:ℤ)*((if k ≤ 96 then (96).factorial/((k).factorial*(96-k).factorial) else 0):ℕ)+(933960000:ℤ)*((if k ≤ 152 then (152).factorial/((k).factorial*(152-k).factorial) else 0):ℕ)+(1541104806:ℤ)*((if k ≤ 192 then (192).factorial/((k).factorial*(192-k).factorial) else 0):ℕ)+(264870003:ℤ)*((if k ≤ 222 then (222).factorial/((k).factorial*(222-k).factorial) else 0):ℕ)+(701880000:ℤ)*((if k ≤ 344 then (344).factorial/((k).factorial*(344-k).factorial) else 0):ℕ)+(958335607:ℤ)*((if k ≤ 288 then (288).factorial/((k).factorial*(288-k).factorial) else 0):ℕ)+(224580006:ℤ)*((if k ≤ 318 then (318).factorial/((k).factorial*(318-k).factorial) else 0):ℕ)+(131515000:ℤ)*((if k ≤ 400 then (400).factorial/((k).factorial*(400-k).factorial) else 0):ℕ)+(365757500:ℤ)*((if k ≤ 304 then (304).factorial/((k).factorial*(304-k).factorial) else 0):ℕ)+(-139216800:ℤ)*((if k ≤ 376 then (376).factorial/((k).factorial*(376-k).factorial) else 0):ℕ)+(67920000:ℤ)*((if k ≤ 440 then (440).factorial/((k).factorial*(440-k).factorial) else 0):ℕ)+(273144806:ℤ)*((if k ≤ 384 then (384).factorial/((k).factorial*(384-k).factorial) else 0):ℕ)+(-320929991:ℤ)*((if k ≤ 415 then (415).factorial/((k).factorial*(415-k).factorial) else 0):ℕ)+(-349585200:ℤ)*((if k ≤ 472 then (472).factorial/((k).factorial*(472-k).factorial) else 0):ℕ)+(-396435597:ℤ)*((if k ≤ 446 then (446).factorial/((k).factorial*(446-k).factorial) else 0):ℕ)+(165475000:ℤ)*((if k ≤ 496 then (496).factorial/((k).factorial*(496-k).factorial) else 0):ℕ)+(33960000:ℤ)*((if k ≤ 536 then (536).factorial/((k).factorial*(536-k).factorial) else 0):ℕ)+(119572403:ℤ)*((if k ≤ 480 then (480).factorial/((k).factorial*(480-k).factorial) else 0):ℕ)+(14180006:ℤ)*((if k ≤ 510 then (510).factorial/((k).factorial*(510-k).factorial) else 0):ℕ)+(-56445200:ℤ)*((if k ≤ 568 then (568).factorial/((k).factorial*(568-k).factorial) else 0):ℕ)+(-84615597:ℤ)*((if k ≤ 542 then (542).factorial/((k).factorial*(542-k).factorial) else 0):ℕ)+(100000000:ℤ)*((if k ≤ 456 then (456).factorial/((k).factorial*(456-k).factorial) else 0):ℕ)+(98184962:ℤ)*((if k ≤ 527 then (527).factorial/((k).factorial*(527-k).factorial) else 0):ℕ)+(-17262500:ℤ)*((if k ≤ 593 then (593).factorial/((k).factorial*(593-k).factorial) else 0):ℕ)+(-54395038:ℤ)*((if k ≤ 624 then (624).factorial/((k).factorial*(624-k).factorial) else 0):ℕ)+(5160000:ℤ)*((if k ≤ 597 then (597).factorial/((k).factorial*(597-k).factorial) else 0):ℕ)+(34190801:ℤ)*((if k ≤ 576 then (576).factorial/((k).factorial*(576-k).factorial) else 0):ℕ)+(54470003:ℤ)*((if k ≤ 606 then (606).factorial/((k).factorial*(606-k).factorial) else 0):ℕ)+(-10408400:ℤ)*((if k ≤ 664 then (664).factorial/((k).factorial*(664-k).factorial) else 0):ℕ)+(27164403:ℤ)*((if k ≤ 637 then (637).factorial/((k).factorial*(637-k).factorial) else 0):ℕ)+(6818762:ℤ)*((if k ≤ 668 then (668).factorial/((k).factorial*(668-k).factorial) else 0):ℕ) := by
  interval_cases k <;> decide +kernel
end N5BinomialPilot

namespace N5BinomialPilot
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma integer_polynomial_nonneg (y : ℝ) (hy : 0 ≤ y) : 0 ≤ ((1267920000:ℝ)*(y+1)^248+((668170801:ℝ)*(y+1)^0+((1387532403:ℝ)*(y+1)^96+((933960000:ℝ)*(y+1)^152+((1541104806:ℝ)*(y+1)^192+((264870003:ℝ)*(y+1)^222+((701880000:ℝ)*(y+1)^344+((958335607:ℝ)*(y+1)^288+((224580006:ℝ)*(y+1)^318+((131515000:ℝ)*(y+1)^400+((365757500:ℝ)*(y+1)^304+((-139216800:ℝ)*(y+1)^376+((67920000:ℝ)*(y+1)^440+((273144806:ℝ)*(y+1)^384+((-320929991:ℝ)*(y+1)^415+((-349585200:ℝ)*(y+1)^472+((-396435597:ℝ)*(y+1)^446+((165475000:ℝ)*(y+1)^496+((33960000:ℝ)*(y+1)^536+((119572403:ℝ)*(y+1)^480+((14180006:ℝ)*(y+1)^510+((-56445200:ℝ)*(y+1)^568+((-84615597:ℝ)*(y+1)^542+((100000000:ℝ)*(y+1)^456+((98184962:ℝ)*(y+1)^527+((-17262500:ℝ)*(y+1)^593+((-54395038:ℝ)*(y+1)^624+((5160000:ℝ)*(y+1)^597+((34190801:ℝ)*(y+1)^576+((54470003:ℝ)*(y+1)^606+((-10408400:ℝ)*(y+1)^664+((27164403:ℝ)*(y+1)^637+((6818762:ℝ)*(y+1)^668+0))))))))))))))))))))))))))))))))) := by
  let c : Fin 33 → ℤ := ![(1267920000:ℤ),(668170801:ℤ),(1387532403:ℤ),(933960000:ℤ),(1541104806:ℤ),(264870003:ℤ),(701880000:ℤ),(958335607:ℤ),(224580006:ℤ),(131515000:ℤ),(365757500:ℤ),(-139216800:ℤ),(67920000:ℤ),(273144806:ℤ),(-320929991:ℤ),(-349585200:ℤ),(-396435597:ℤ),(165475000:ℤ),(33960000:ℤ),(119572403:ℤ),(14180006:ℤ),(-56445200:ℤ),(-84615597:ℤ),(100000000:ℤ),(98184962:ℤ),(-17262500:ℤ),(-54395038:ℤ),(5160000:ℤ),(34190801:ℤ),(54470003:ℤ),(-10408400:ℤ),(27164403:ℤ),(6818762:ℤ)]
  let e : Fin 33 → ℕ := ![248,0,96,152,192,222,344,288,318,400,304,376,440,384,415,472,446,496,536,480,510,568,542,456,527,593,624,597,576,606,664,637,668]
  have he : ∀ i ∈ (Finset.univ : Finset (Fin 33)), e i ≤ 668 := by
    intro i hi
    fin_cases i <;> norm_num [e]
  have hc : ∀ k ∈ Finset.range 669, 0 ≤ ∑ i : Fin 33, c i*(e i).choose k := by
    intro k hk
    have hh := all_coefficients k (by have := Finset.mem_range.mp hk; omega)
    simp only [SparseBinomial.choose_fast,Fin.sum_univ_succ,Fin.sum_univ_zero,
      c,e,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero,add_assoc]
    convert hh using 1 <;> ring
  have ht := SparseBinomial.nonneg_of_binomial_coefficients Finset.univ c e 668 he hc y hy
  simpa only [Fin.sum_univ_succ,Fin.sum_univ_zero,c,e,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Int.cast_neg,Int.cast_ofNat,Int.cast_one,Int.cast_zero,add_zero,add_assoc] using ht
end N5BinomialPilot

namespace PowerSumFive
open Finset

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma log_bounds :
    (15849:ℝ)/10000 ≤ Real.log 3/Real.log 2 ∧
    Real.log 3/Real.log 2 ≤ (317:ℝ)/200 ∧
    (23219:ℝ)/10000 ≤ Real.log 5/Real.log 2 ∧
    Real.log 5/Real.log 2 ≤ (1161:ℝ)/500 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3l : 84*Real.log 2 ≤ 53*Real.log 3 := by
    have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)^84)
      (by exact_mod_cast (show (2:ℕ)^84 ≤ 3^53 by decide +kernel) : (2:ℝ)^84 ≤ 3^53)
    simpa [Real.log_pow] using h
  have h3u : 200*Real.log 3 ≤ 317*Real.log 2 := by
    have h := Real.log_le_log (by norm_num : 0 < (3:ℝ)^200)
      (by exact_mod_cast (show (3:ℕ)^200 ≤ 2^317 by decide +kernel) : (3:ℝ)^200 ≤ 2^317)
    simpa [Real.log_pow] using h
  have h5l : 339*Real.log 2 ≤ 146*Real.log 5 := by
    have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)^339)
      (by exact_mod_cast (show (2:ℕ)^339 ≤ 5^146 by decide +kernel) : (2:ℝ)^339 ≤ 5^146)
    simpa [Real.log_pow] using h
  have h5u : 205*Real.log 5 ≤ 476*Real.log 2 := by
    have h := Real.log_le_log (by norm_num : 0 < (5:ℝ)^205)
      (by exact_mod_cast (show (5:ℕ)^205 ≤ 2^476 by decide +kernel) : (5:ℝ)^205 ≤ 2^476)
    simpa [Real.log_pow] using h
  constructor
  · apply (le_div_iff₀ hl).2
    nlinarith only [h3l,hl]
  constructor
  · apply (div_le_iff₀ hl).2
    linarith only [h3u]
  constructor
  · apply (le_div_iff₀ hl).2
    nlinarith only [h5l,hl]
  · apply (div_le_iff₀ hl).2
    nlinarith only [h5u,hl]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma box_moments (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((15849:ℝ)/10000)^2 ≤ b^2 ∧ b^2 ≤ ((317:ℝ)/200)^2 ∧
    ((23219:ℝ)/10000)^2 ≤ c^2 ∧ c^2 ≤ ((1161:ℝ)/500)^2 ∧
    ((15849:ℝ)/10000)*((23219:ℝ)/10000) ≤ b*c ∧
    b*c ≤ ((317:ℝ)/200)*((1161:ℝ)/500) := by
  have hb : 0 ≤ b := by linarith
  have hc : 0 ≤ c := by linarith
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 15849/10000) hb0]
  · nlinarith [mul_self_le_mul_self hb hb1]
  · nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 23219/10000) hc0]
  · nlinarith [mul_self_le_mul_self hc hc1]
  · exact mul_le_mul hb0 hc0 (by norm_num) hb
  · exact mul_le_mul hb1 hc1 hc (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_6_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((15849:ℝ)/1250:ℝ) ≤ ((8*b):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_1_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((668170801:ℝ)/100000000:ℝ) ≤ ((1 + ((b)^(2:ℕ) + (2*b))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_2_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((1387532403:ℝ)/100000000:ℝ) ≤ (((3*(b)^(2:ℕ)) + (4*b)):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_3_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((23349:ℝ)/2500:ℝ) ≤ ((3 + (4*b)):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_4_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((770552403:ℝ)/50000000:ℝ) ≤ (((-6:ℝ) + ((4*b) + (6*(b)^(2:ℕ)))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_5_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((264870003:ℝ)/100000000:ℝ) ≤ (((3 + (((-1:ℝ)*(c)^(2:ℕ)) + ((-2:ℝ)*c))) + ((3*(b)^(2:ℕ)) + ((6*b) + ((-2:ℝ)*b*c)))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_12_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((17547:ℝ)/2500:ℝ) ≤ (((-12:ℝ) + (12*b)):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_8_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((958335607:ℝ)/100000000:ℝ) ≤ (((-8:ℝ) + (7*(b)^(2:ℕ))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_10_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((112290003:ℝ)/50000000:ℝ) ≤ (((((-2:ℝ)*(c)^(2:ℕ)) + (6*(b)^(2:ℕ))) + ((8*b) + ((-4:ℝ)*b*c))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_18_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((26303:ℝ)/20000:ℝ) ≤ ((((-2:ℝ)*(b)^(2:ℕ)) + (4*b)):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_9_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((146303:ℝ)/40000:ℝ) ≤ ((3 + (((-1:ℝ)*(b)^(2:ℕ)) + (2*b))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_15_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((-174021:ℝ)/125000:ℝ) ≤ (((6 + ((-4:ℝ)*c)) + (((-2:ℝ)*(c)^(2:ℕ)) + (8*b))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_24_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((849:ℝ)/1250:ℝ) ≤ (((-12:ℝ) + (8*b)):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_16_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((136572403:ℝ)/50000000:ℝ) ≤ (((-6:ℝ) + (((-4:ℝ)*b) + (6*(b)^(2:ℕ)))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_20_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((-320929991:ℝ)/100000000:ℝ) ≤ ((((-11:ℝ) + (((-3:ℝ)*(c)^(2:ℕ)) + (6*b))) + ((6*c) + ((9*(b)^(2:ℕ)) + ((-6:ℝ)*b*c)))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_30_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((-873963:ℝ)/250000:ℝ) ≤ ((((-3:ℝ)*(c)^(2:ℕ)) + (8*b)):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_25_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((-396435597:ℝ)/100000000:ℝ) ≤ (((3 + ((-4:ℝ)*c)) + ((3*(b)^(2:ℕ)) + ((6*b) + ((-4:ℝ)*b*c)))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_36_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((6619:ℝ)/4000:ℝ) ≤ (((-6:ℝ) + (((-2:ℝ)*(b)^(2:ℕ)) + (8*b))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_48_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((849:ℝ)/2500:ℝ) ≤ (((-6:ℝ) + (4*b)):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_32_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((119572403:ℝ)/100000000:ℝ) ≤ ((((-4:ℝ)*b) + (3*(b)^(2:ℕ))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_40_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((7090003:ℝ)/50000000:ℝ) ≤ ((((-8:ℝ) + ((-2:ℝ)*(c)^(2:ℕ))) + ((6*(b)^(2:ℕ)) + ((8*c) + ((-4:ℝ)*b*c)))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_60_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((-141113:ℝ)/250000:ℝ) ≤ ((((-11:ℝ) + ((-3:ℝ)*(c)^(2:ℕ))) + ((6*c) + (8*b))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_50_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((-84615597:ℝ)/100000000:ℝ) ≤ (((3*(b)^(2:ℕ)) + ((4*b) + ((-4:ℝ)*b*c))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_27_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    (1:ℝ) ≤ (1:ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_45_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((49092481:ℝ)/50000000:ℝ) ≤ (((3 + (((-1:ℝ)*(b)^(2:ℕ)) + ((-1:ℝ)*(c)^(2:ℕ)))) + (((-2:ℝ)*c) + ((2*b) + (2*b*c)))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_72_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((-1381:ℝ)/8000:ℝ) ≤ (((-4:ℝ) + (((-1:ℝ)*(b)^(2:ℕ)) + (4*b))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_90_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((-27197519:ℝ)/50000000:ℝ) ≤ ((((-1:ℝ)*(b)^(2:ℕ)) + (((-1:ℝ)*(c)^(2:ℕ)) + (2*b*c))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_75_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((129:ℝ)/2500:ℝ) ≤ ((3 + (((-4:ℝ)*c) + (4*b))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_64_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((34190801:ℝ)/100000000:ℝ) ≤ ((1 + ((b)^(2:ℕ) + ((-2:ℝ)*b))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_80_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((54470003:ℝ)/100000000:ℝ) ≤ ((((-5:ℝ) + (((-1:ℝ)*(c)^(2:ℕ)) + ((-2:ℝ)*b))) + ((3*(b)^(2:ℕ)) + ((6*c) + ((-2:ℝ)*b*c)))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_120_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((-26021:ℝ)/250000:ℝ) ≤ (((-4:ℝ) + (((-1:ℝ)*(c)^(2:ℕ)) + (4*c))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_100_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((27164403:ℝ)/100000000:ℝ) ≤ ((((-5:ℝ) + (2*b)) + ((3*(b)^(2:ℕ)) + ((4*c) + ((-4:ℝ)*b*c)))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma coeff_125_lower (b c : ℝ)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    ((3409381:ℝ)/50000000:ℝ) ≤ (((1 + ((b)^(2:ℕ) + (c)^(2:ℕ))) + (((-2:ℝ)*c) + ((2*b) + ((-2:ℝ)*b*c)))):ℝ) := by
  obtain ⟨hb2l,hb2u,hc2l,hc2u,hbcl,hbcu⟩ := box_moments b c hb0 hb1 hc0 hc1
  nlinarith only [hb0,hb1,hc0,hc1,hb2l,hb2u,hc2l,hc2u,hbcl,hbcu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma polynomial_nonneg (z : ℝ) (hz : 1 ≤ z) : 0 ≤ (((((((15849:ℝ)/1250)*z^(248:ℕ) + ((668170801:ℝ)/100000000)*z^(0:ℕ)) + (((1387532403:ℝ)/100000000)*z^(96:ℕ) + ((23349:ℝ)/2500)*z^(152:ℕ))) + ((((770552403:ℝ)/50000000)*z^(192:ℕ) + ((264870003:ℝ)/100000000)*z^(222:ℕ)) + (((17547:ℝ)/2500)*z^(344:ℕ) + ((958335607:ℝ)/100000000)*z^(288:ℕ)))) + (((((112290003:ℝ)/50000000)*z^(318:ℕ) + ((26303:ℝ)/20000)*z^(400:ℕ)) + (((146303:ℝ)/40000)*z^(304:ℕ) + ((-174021:ℝ)/125000)*z^(376:ℕ))) + ((((849:ℝ)/1250)*z^(440:ℕ) + ((136572403:ℝ)/50000000)*z^(384:ℕ)) + (((-320929991:ℝ)/100000000)*z^(415:ℕ) + ((-873963:ℝ)/250000)*z^(472:ℕ))))) + ((((((-396435597:ℝ)/100000000)*z^(446:ℕ) + ((6619:ℝ)/4000)*z^(496:ℕ)) + (((849:ℝ)/2500)*z^(536:ℕ) + ((119572403:ℝ)/100000000)*z^(480:ℕ))) + ((((7090003:ℝ)/50000000)*z^(510:ℕ) + ((-141113:ℝ)/250000)*z^(568:ℕ)) + (((-84615597:ℝ)/100000000)*z^(542:ℕ) + (1)*z^(456:ℕ)))) + (((((49092481:ℝ)/50000000)*z^(527:ℕ) + ((-1381:ℝ)/8000)*z^(593:ℕ)) + (((-27197519:ℝ)/50000000)*z^(624:ℕ) + ((129:ℝ)/2500)*z^(597:ℕ))) + ((((34190801:ℝ)/100000000)*z^(576:ℕ) + ((54470003:ℝ)/100000000)*z^(606:ℕ)) + (((-26021:ℝ)/250000)*z^(664:ℕ) + (((27164403:ℝ)/100000000)*z^(637:ℕ) + ((3409381:ℝ)/50000000)*z^(668:ℕ))))))) := by
  have hp : 0 ≤ ((1267920000:ℝ)*z^248+((668170801:ℝ)*z^0+((1387532403:ℝ)*z^96+((933960000:ℝ)*z^152+((1541104806:ℝ)*z^192+((264870003:ℝ)*z^222+((701880000:ℝ)*z^344+((958335607:ℝ)*z^288+((224580006:ℝ)*z^318+((131515000:ℝ)*z^400+((365757500:ℝ)*z^304+((-139216800:ℝ)*z^376+((67920000:ℝ)*z^440+((273144806:ℝ)*z^384+((-320929991:ℝ)*z^415+((-349585200:ℝ)*z^472+((-396435597:ℝ)*z^446+((165475000:ℝ)*z^496+((33960000:ℝ)*z^536+((119572403:ℝ)*z^480+((14180006:ℝ)*z^510+((-56445200:ℝ)*z^568+((-84615597:ℝ)*z^542+((100000000:ℝ)*z^456+((98184962:ℝ)*z^527+((-17262500:ℝ)*z^593+((-54395038:ℝ)*z^624+((5160000:ℝ)*z^597+((34190801:ℝ)*z^576+((54470003:ℝ)*z^606+((-10408400:ℝ)*z^664+((27164403:ℝ)*z^637+((6818762:ℝ)*z^668+0))))))))))))))))))))))))))))))))) := by
    simpa only [sub_add_cancel] using N5BinomialPilot.integer_polynomial_nonneg (z-1) (by linarith : 0 ≤ z-1)
  convert div_nonneg hp (by norm_num : (0:ℝ) ≤ 100000000) using 1 <;> first | rfl | ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma exp_floor_bound (x : ℝ) (hx : 0 ≤ x) (m e : ℕ) (hm : 1 ≤ m)
    (hp : 2^e ≤ m^96) :
    Real.exp (x*Real.log 2/96)^e ≤ Real.exp (x*Real.log m) := by
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 2^e)
    (by exact_mod_cast hp : (2:ℝ)^e ≤ (m:ℝ)^96)
  simp only [Real.log_pow,Nat.cast_ofNat] at hl
  rw [←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hl hx
  nlinarith only [h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma exp_ceil_bound (x : ℝ) (hx : 0 ≤ x) (m e : ℕ) (hm : 1 ≤ m)
    (hp : m^96 ≤ 2^e) :
    Real.exp (x*Real.log m) ≤ Real.exp (x*Real.log 2/96)^e := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hl := Real.log_le_log (pow_pos hm0 96)
    (by exact_mod_cast hp : (m:ℝ)^96 ≤ (2:ℝ)^e)
  simp only [Real.log_pow,Nat.cast_ofNat] at hl
  rw [←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hl hx
  nlinarith only [h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma exp_sum_nonneg (b c x : ℝ) (hx : 0 ≤ x)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    0 ≤ (((((((8*b))*Real.exp (x*Real.log 6) + ((1 + ((b)^(2:ℕ) + (2*b))))*Real.exp (x*Real.log 1)) + ((((3*(b)^(2:ℕ)) + (4*b)))*Real.exp (x*Real.log 2) + ((3 + (4*b)))*Real.exp (x*Real.log 3))) + (((((-6:ℝ) + ((4*b) + (6*(b)^(2:ℕ)))))*Real.exp (x*Real.log 4) + (((3 + (((-1:ℝ)*(c)^(2:ℕ)) + ((-2:ℝ)*c))) + ((3*(b)^(2:ℕ)) + ((6*b) + ((-2:ℝ)*b*c)))))*Real.exp (x*Real.log 5)) + ((((-12:ℝ) + (12*b)))*Real.exp (x*Real.log 12) + (((-8:ℝ) + (7*(b)^(2:ℕ))))*Real.exp (x*Real.log 8)))) + ((((((((-2:ℝ)*(c)^(2:ℕ)) + (6*(b)^(2:ℕ))) + ((8*b) + ((-4:ℝ)*b*c))))*Real.exp (x*Real.log 10) + ((((-2:ℝ)*(b)^(2:ℕ)) + (4*b)))*Real.exp (x*Real.log 18)) + (((3 + (((-1:ℝ)*(b)^(2:ℕ)) + (2*b))))*Real.exp (x*Real.log 9) + (((6 + ((-4:ℝ)*c)) + (((-2:ℝ)*(c)^(2:ℕ)) + (8*b))))*Real.exp (x*Real.log 15))) + (((((-12:ℝ) + (8*b)))*Real.exp (x*Real.log 24) + (((-6:ℝ) + (((-4:ℝ)*b) + (6*(b)^(2:ℕ)))))*Real.exp (x*Real.log 16)) + (((((-11:ℝ) + (((-3:ℝ)*(c)^(2:ℕ)) + (6*b))) + ((6*c) + ((9*(b)^(2:ℕ)) + ((-6:ℝ)*b*c)))))*Real.exp (x*Real.log 20) + ((((-3:ℝ)*(c)^(2:ℕ)) + (8*b)))*Real.exp (x*Real.log 30))))) + (((((((3 + ((-4:ℝ)*c)) + ((3*(b)^(2:ℕ)) + ((6*b) + ((-4:ℝ)*b*c)))))*Real.exp (x*Real.log 25) + (((-6:ℝ) + (((-2:ℝ)*(b)^(2:ℕ)) + (8*b))))*Real.exp (x*Real.log 36)) + ((((-6:ℝ) + (4*b)))*Real.exp (x*Real.log 48) + ((((-4:ℝ)*b) + (3*(b)^(2:ℕ))))*Real.exp (x*Real.log 32))) + ((((((-8:ℝ) + ((-2:ℝ)*(c)^(2:ℕ))) + ((6*(b)^(2:ℕ)) + ((8*c) + ((-4:ℝ)*b*c)))))*Real.exp (x*Real.log 40) + ((((-11:ℝ) + ((-3:ℝ)*(c)^(2:ℕ))) + ((6*c) + (8*b))))*Real.exp (x*Real.log 60)) + ((((3*(b)^(2:ℕ)) + ((4*b) + ((-4:ℝ)*b*c))))*Real.exp (x*Real.log 50) + (1)*Real.exp (x*Real.log 27)))) + ((((((3 + (((-1:ℝ)*(b)^(2:ℕ)) + ((-1:ℝ)*(c)^(2:ℕ)))) + (((-2:ℝ)*c) + ((2*b) + (2*b*c)))))*Real.exp (x*Real.log 45) + (((-4:ℝ) + (((-1:ℝ)*(b)^(2:ℕ)) + (4*b))))*Real.exp (x*Real.log 72)) + (((((-1:ℝ)*(b)^(2:ℕ)) + (((-1:ℝ)*(c)^(2:ℕ)) + (2*b*c))))*Real.exp (x*Real.log 90) + ((3 + (((-4:ℝ)*c) + (4*b))))*Real.exp (x*Real.log 75))) + ((((1 + ((b)^(2:ℕ) + ((-2:ℝ)*b))))*Real.exp (x*Real.log 64) + ((((-5:ℝ) + (((-1:ℝ)*(c)^(2:ℕ)) + ((-2:ℝ)*b))) + ((3*(b)^(2:ℕ)) + ((6*c) + ((-2:ℝ)*b*c)))))*Real.exp (x*Real.log 80)) + ((((-4:ℝ) + (((-1:ℝ)*(c)^(2:ℕ)) + (4*c))))*Real.exp (x*Real.log 120) + (((((-5:ℝ) + (2*b)) + ((3*(b)^(2:ℕ)) + ((4*c) + ((-4:ℝ)*b*c)))))*Real.exp (x*Real.log 100) + (((1 + ((b)^(2:ℕ) + (c)^(2:ℕ))) + (((-2:ℝ)*c) + ((2*b) + ((-2:ℝ)*b*c)))))*Real.exp (x*Real.log 125))))))) := by
  let z := Real.exp (x*Real.log 2/96)
  have hz : 1 ≤ z := Real.one_le_exp_iff.mpr (by positivity)
  have hp := polynomial_nonneg z hz
  have h6 : ((15849:ℝ)/1250)*z^(248:ℕ) ≤ ((8*b))*Real.exp (x*Real.log 6) := by
    have he := exp_floor_bound x hx 6 248 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((15849:ℝ)/1250)*z^(248:ℕ) ≤ ((15849:ℝ)/1250)*Real.exp (x*Real.log 6) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_6_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h1 : ((668170801:ℝ)/100000000)*z^(0:ℕ) ≤ ((1 + ((b)^(2:ℕ) + (2*b))))*Real.exp (x*Real.log 1) := by
    have he := exp_floor_bound x hx 1 0 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((668170801:ℝ)/100000000)*z^(0:ℕ) ≤ ((668170801:ℝ)/100000000)*Real.exp (x*Real.log 1) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_1_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h2 : ((1387532403:ℝ)/100000000)*z^(96:ℕ) ≤ (((3*(b)^(2:ℕ)) + (4*b)))*Real.exp (x*Real.log 2) := by
    have he := exp_floor_bound x hx 2 96 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((1387532403:ℝ)/100000000)*z^(96:ℕ) ≤ ((1387532403:ℝ)/100000000)*Real.exp (x*Real.log 2) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_2_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h3 : ((23349:ℝ)/2500)*z^(152:ℕ) ≤ ((3 + (4*b)))*Real.exp (x*Real.log 3) := by
    have he := exp_floor_bound x hx 3 152 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((23349:ℝ)/2500)*z^(152:ℕ) ≤ ((23349:ℝ)/2500)*Real.exp (x*Real.log 3) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_3_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h4 : ((770552403:ℝ)/50000000)*z^(192:ℕ) ≤ (((-6:ℝ) + ((4*b) + (6*(b)^(2:ℕ)))))*Real.exp (x*Real.log 4) := by
    have he := exp_floor_bound x hx 4 192 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((770552403:ℝ)/50000000)*z^(192:ℕ) ≤ ((770552403:ℝ)/50000000)*Real.exp (x*Real.log 4) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_4_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h5 : ((264870003:ℝ)/100000000)*z^(222:ℕ) ≤ (((3 + (((-1:ℝ)*(c)^(2:ℕ)) + ((-2:ℝ)*c))) + ((3*(b)^(2:ℕ)) + ((6*b) + ((-2:ℝ)*b*c)))))*Real.exp (x*Real.log 5) := by
    have he := exp_floor_bound x hx 5 222 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((264870003:ℝ)/100000000)*z^(222:ℕ) ≤ ((264870003:ℝ)/100000000)*Real.exp (x*Real.log 5) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_5_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h12 : ((17547:ℝ)/2500)*z^(344:ℕ) ≤ (((-12:ℝ) + (12*b)))*Real.exp (x*Real.log 12) := by
    have he := exp_floor_bound x hx 12 344 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((17547:ℝ)/2500)*z^(344:ℕ) ≤ ((17547:ℝ)/2500)*Real.exp (x*Real.log 12) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_12_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h8 : ((958335607:ℝ)/100000000)*z^(288:ℕ) ≤ (((-8:ℝ) + (7*(b)^(2:ℕ))))*Real.exp (x*Real.log 8) := by
    have he := exp_floor_bound x hx 8 288 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((958335607:ℝ)/100000000)*z^(288:ℕ) ≤ ((958335607:ℝ)/100000000)*Real.exp (x*Real.log 8) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_8_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h10 : ((112290003:ℝ)/50000000)*z^(318:ℕ) ≤ (((((-2:ℝ)*(c)^(2:ℕ)) + (6*(b)^(2:ℕ))) + ((8*b) + ((-4:ℝ)*b*c))))*Real.exp (x*Real.log 10) := by
    have he := exp_floor_bound x hx 10 318 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((112290003:ℝ)/50000000)*z^(318:ℕ) ≤ ((112290003:ℝ)/50000000)*Real.exp (x*Real.log 10) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_10_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h18 : ((26303:ℝ)/20000)*z^(400:ℕ) ≤ ((((-2:ℝ)*(b)^(2:ℕ)) + (4*b)))*Real.exp (x*Real.log 18) := by
    have he := exp_floor_bound x hx 18 400 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((26303:ℝ)/20000)*z^(400:ℕ) ≤ ((26303:ℝ)/20000)*Real.exp (x*Real.log 18) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_18_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h9 : ((146303:ℝ)/40000)*z^(304:ℕ) ≤ ((3 + (((-1:ℝ)*(b)^(2:ℕ)) + (2*b))))*Real.exp (x*Real.log 9) := by
    have he := exp_floor_bound x hx 9 304 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((146303:ℝ)/40000)*z^(304:ℕ) ≤ ((146303:ℝ)/40000)*Real.exp (x*Real.log 9) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_9_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h15 : ((-174021:ℝ)/125000)*z^(376:ℕ) ≤ (((6 + ((-4:ℝ)*c)) + (((-2:ℝ)*(c)^(2:ℕ)) + (8*b))))*Real.exp (x*Real.log 15) := by
    have he := exp_ceil_bound x hx 15 376 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((-174021:ℝ)/125000)*z^(376:ℕ) ≤ ((-174021:ℝ)/125000)*Real.exp (x*Real.log 15) := by
      exact mul_le_mul_of_nonpos_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_15_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h24 : ((849:ℝ)/1250)*z^(440:ℕ) ≤ (((-12:ℝ) + (8*b)))*Real.exp (x*Real.log 24) := by
    have he := exp_floor_bound x hx 24 440 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((849:ℝ)/1250)*z^(440:ℕ) ≤ ((849:ℝ)/1250)*Real.exp (x*Real.log 24) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_24_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h16 : ((136572403:ℝ)/50000000)*z^(384:ℕ) ≤ (((-6:ℝ) + (((-4:ℝ)*b) + (6*(b)^(2:ℕ)))))*Real.exp (x*Real.log 16) := by
    have he := exp_floor_bound x hx 16 384 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((136572403:ℝ)/50000000)*z^(384:ℕ) ≤ ((136572403:ℝ)/50000000)*Real.exp (x*Real.log 16) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_16_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h20 : ((-320929991:ℝ)/100000000)*z^(415:ℕ) ≤ ((((-11:ℝ) + (((-3:ℝ)*(c)^(2:ℕ)) + (6*b))) + ((6*c) + ((9*(b)^(2:ℕ)) + ((-6:ℝ)*b*c)))))*Real.exp (x*Real.log 20) := by
    have he := exp_ceil_bound x hx 20 415 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((-320929991:ℝ)/100000000)*z^(415:ℕ) ≤ ((-320929991:ℝ)/100000000)*Real.exp (x*Real.log 20) := by
      exact mul_le_mul_of_nonpos_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_20_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h30 : ((-873963:ℝ)/250000)*z^(472:ℕ) ≤ ((((-3:ℝ)*(c)^(2:ℕ)) + (8*b)))*Real.exp (x*Real.log 30) := by
    have he := exp_ceil_bound x hx 30 472 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((-873963:ℝ)/250000)*z^(472:ℕ) ≤ ((-873963:ℝ)/250000)*Real.exp (x*Real.log 30) := by
      exact mul_le_mul_of_nonpos_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_30_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h25 : ((-396435597:ℝ)/100000000)*z^(446:ℕ) ≤ (((3 + ((-4:ℝ)*c)) + ((3*(b)^(2:ℕ)) + ((6*b) + ((-4:ℝ)*b*c)))))*Real.exp (x*Real.log 25) := by
    have he := exp_ceil_bound x hx 25 446 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((-396435597:ℝ)/100000000)*z^(446:ℕ) ≤ ((-396435597:ℝ)/100000000)*Real.exp (x*Real.log 25) := by
      exact mul_le_mul_of_nonpos_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_25_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h36 : ((6619:ℝ)/4000)*z^(496:ℕ) ≤ (((-6:ℝ) + (((-2:ℝ)*(b)^(2:ℕ)) + (8*b))))*Real.exp (x*Real.log 36) := by
    have he := exp_floor_bound x hx 36 496 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((6619:ℝ)/4000)*z^(496:ℕ) ≤ ((6619:ℝ)/4000)*Real.exp (x*Real.log 36) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_36_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h48 : ((849:ℝ)/2500)*z^(536:ℕ) ≤ (((-6:ℝ) + (4*b)))*Real.exp (x*Real.log 48) := by
    have he := exp_floor_bound x hx 48 536 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((849:ℝ)/2500)*z^(536:ℕ) ≤ ((849:ℝ)/2500)*Real.exp (x*Real.log 48) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_48_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h32 : ((119572403:ℝ)/100000000)*z^(480:ℕ) ≤ ((((-4:ℝ)*b) + (3*(b)^(2:ℕ))))*Real.exp (x*Real.log 32) := by
    have he := exp_floor_bound x hx 32 480 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((119572403:ℝ)/100000000)*z^(480:ℕ) ≤ ((119572403:ℝ)/100000000)*Real.exp (x*Real.log 32) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_32_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h40 : ((7090003:ℝ)/50000000)*z^(510:ℕ) ≤ ((((-8:ℝ) + ((-2:ℝ)*(c)^(2:ℕ))) + ((6*(b)^(2:ℕ)) + ((8*c) + ((-4:ℝ)*b*c)))))*Real.exp (x*Real.log 40) := by
    have he := exp_floor_bound x hx 40 510 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((7090003:ℝ)/50000000)*z^(510:ℕ) ≤ ((7090003:ℝ)/50000000)*Real.exp (x*Real.log 40) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_40_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h60 : ((-141113:ℝ)/250000)*z^(568:ℕ) ≤ ((((-11:ℝ) + ((-3:ℝ)*(c)^(2:ℕ))) + ((6*c) + (8*b))))*Real.exp (x*Real.log 60) := by
    have he := exp_ceil_bound x hx 60 568 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((-141113:ℝ)/250000)*z^(568:ℕ) ≤ ((-141113:ℝ)/250000)*Real.exp (x*Real.log 60) := by
      exact mul_le_mul_of_nonpos_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_60_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h50 : ((-84615597:ℝ)/100000000)*z^(542:ℕ) ≤ (((3*(b)^(2:ℕ)) + ((4*b) + ((-4:ℝ)*b*c))))*Real.exp (x*Real.log 50) := by
    have he := exp_ceil_bound x hx 50 542 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((-84615597:ℝ)/100000000)*z^(542:ℕ) ≤ ((-84615597:ℝ)/100000000)*Real.exp (x*Real.log 50) := by
      exact mul_le_mul_of_nonpos_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_50_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h27 : (1)*z^(456:ℕ) ≤ (1)*Real.exp (x*Real.log 27) := by
    have he := exp_floor_bound x hx 27 456 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : (1)*z^(456:ℕ) ≤ (1)*Real.exp (x*Real.log 27) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_27_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h45 : ((49092481:ℝ)/50000000)*z^(527:ℕ) ≤ (((3 + (((-1:ℝ)*(b)^(2:ℕ)) + ((-1:ℝ)*(c)^(2:ℕ)))) + (((-2:ℝ)*c) + ((2*b) + (2*b*c)))))*Real.exp (x*Real.log 45) := by
    have he := exp_floor_bound x hx 45 527 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((49092481:ℝ)/50000000)*z^(527:ℕ) ≤ ((49092481:ℝ)/50000000)*Real.exp (x*Real.log 45) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_45_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h72 : ((-1381:ℝ)/8000)*z^(593:ℕ) ≤ (((-4:ℝ) + (((-1:ℝ)*(b)^(2:ℕ)) + (4*b))))*Real.exp (x*Real.log 72) := by
    have he := exp_ceil_bound x hx 72 593 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((-1381:ℝ)/8000)*z^(593:ℕ) ≤ ((-1381:ℝ)/8000)*Real.exp (x*Real.log 72) := by
      exact mul_le_mul_of_nonpos_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_72_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h90 : ((-27197519:ℝ)/50000000)*z^(624:ℕ) ≤ ((((-1:ℝ)*(b)^(2:ℕ)) + (((-1:ℝ)*(c)^(2:ℕ)) + (2*b*c))))*Real.exp (x*Real.log 90) := by
    have he := exp_ceil_bound x hx 90 624 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((-27197519:ℝ)/50000000)*z^(624:ℕ) ≤ ((-27197519:ℝ)/50000000)*Real.exp (x*Real.log 90) := by
      exact mul_le_mul_of_nonpos_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_90_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h75 : ((129:ℝ)/2500)*z^(597:ℕ) ≤ ((3 + (((-4:ℝ)*c) + (4*b))))*Real.exp (x*Real.log 75) := by
    have he := exp_floor_bound x hx 75 597 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((129:ℝ)/2500)*z^(597:ℕ) ≤ ((129:ℝ)/2500)*Real.exp (x*Real.log 75) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_75_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h64 : ((34190801:ℝ)/100000000)*z^(576:ℕ) ≤ ((1 + ((b)^(2:ℕ) + ((-2:ℝ)*b))))*Real.exp (x*Real.log 64) := by
    have he := exp_floor_bound x hx 64 576 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((34190801:ℝ)/100000000)*z^(576:ℕ) ≤ ((34190801:ℝ)/100000000)*Real.exp (x*Real.log 64) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_64_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h80 : ((54470003:ℝ)/100000000)*z^(606:ℕ) ≤ ((((-5:ℝ) + (((-1:ℝ)*(c)^(2:ℕ)) + ((-2:ℝ)*b))) + ((3*(b)^(2:ℕ)) + ((6*c) + ((-2:ℝ)*b*c)))))*Real.exp (x*Real.log 80) := by
    have he := exp_floor_bound x hx 80 606 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((54470003:ℝ)/100000000)*z^(606:ℕ) ≤ ((54470003:ℝ)/100000000)*Real.exp (x*Real.log 80) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_80_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h120 : ((-26021:ℝ)/250000)*z^(664:ℕ) ≤ (((-4:ℝ) + (((-1:ℝ)*(c)^(2:ℕ)) + (4*c))))*Real.exp (x*Real.log 120) := by
    have he := exp_ceil_bound x hx 120 664 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((-26021:ℝ)/250000)*z^(664:ℕ) ≤ ((-26021:ℝ)/250000)*Real.exp (x*Real.log 120) := by
      exact mul_le_mul_of_nonpos_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_120_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h100 : ((27164403:ℝ)/100000000)*z^(637:ℕ) ≤ ((((-5:ℝ) + (2*b)) + ((3*(b)^(2:ℕ)) + ((4*c) + ((-4:ℝ)*b*c)))))*Real.exp (x*Real.log 100) := by
    have he := exp_floor_bound x hx 100 637 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((27164403:ℝ)/100000000)*z^(637:ℕ) ≤ ((27164403:ℝ)/100000000)*Real.exp (x*Real.log 100) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_100_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  have h125 : ((3409381:ℝ)/50000000)*z^(668:ℕ) ≤ (((1 + ((b)^(2:ℕ) + (c)^(2:ℕ))) + (((-2:ℝ)*c) + ((2*b) + ((-2:ℝ)*b*c)))))*Real.exp (x*Real.log 125) := by
    have he := exp_floor_bound x hx 125 668 (by norm_num) (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at he
    have h1 : ((3409381:ℝ)/50000000)*z^(668:ℕ) ≤ ((3409381:ℝ)/50000000)*Real.exp (x*Real.log 125) := by
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right (coeff_125_lower b c hb0 hb1 hc0 hc1) (Real.exp_pos _).le)
  exact hp.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h6 h1) (add_le_add h2 h3)) (add_le_add (add_le_add h4 h5) (add_le_add h12 h8))) (add_le_add (add_le_add (add_le_add h10 h18) (add_le_add h9 h15)) (add_le_add (add_le_add h24 h16) (add_le_add h20 h30)))) (add_le_add (add_le_add (add_le_add (add_le_add h25 h36) (add_le_add h48 h32)) (add_le_add (add_le_add h40 h60) (add_le_add h50 h27))) (add_le_add (add_le_add (add_le_add h45 h72) (add_le_add h90 h75)) (add_le_add (add_le_add h64 h80) (add_le_add h120 (add_le_add h100 h125))))))


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma exp_log_factor (x : ℝ) (i j k : ℕ) :
    Real.exp (x*Real.log ((2:ℝ)^i*3^j*5^k)) =
      Real.exp (x*Real.log 2)^i*Real.exp (x*Real.log 3)^j*Real.exp (x*Real.log 5)^k := by
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
  congr 1
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma raw_nonneg (b c x : ℝ) (hx : 0 ≤ x)
    (hb0 : (15849:ℝ)/10000 ≤ b) (hb1 : b ≤ (317:ℝ)/200)
    (hc0 : (23219:ℝ)/10000 ≤ c) (hc1 : c ≤ (1161:ℝ)/500) :
    let A := Real.exp (x*Real.log 2)
    let B := Real.exp (x*Real.log 3)
    let E := Real.exp (x*Real.log 5)
    0 ≤ (A*B+2*(1+A+B+A^2+E))*((1+b)+A*b+B+A^2*(b-1)+E*(1+b-c))^2-(1+A+B+A^2+E)*(A*B+(1+A+B+A^2+E))*((1+b)^2+A*b^2+B+A^2*(b-1)^2+E*(1+b-c)^2) := by
  dsimp only
  have h := exp_sum_nonneg b c x hx hb0 hb1 hc0 hc1
  have he6 := exp_log_factor x 1 1 0
  norm_num at he6
  have he4 := exp_log_factor x 2 0 0
  norm_num at he4
  have he12 := exp_log_factor x 2 1 0
  norm_num at he12
  have he8 := exp_log_factor x 3 0 0
  norm_num at he8
  have he10 := exp_log_factor x 1 0 1
  norm_num at he10
  have he18 := exp_log_factor x 1 2 0
  norm_num at he18
  have he9 := exp_log_factor x 0 2 0
  norm_num at he9
  have he15 := exp_log_factor x 0 1 1
  norm_num at he15
  have he24 := exp_log_factor x 3 1 0
  norm_num at he24
  have he16 := exp_log_factor x 4 0 0
  norm_num at he16
  have he20 := exp_log_factor x 2 0 1
  norm_num at he20
  have he30 := exp_log_factor x 1 1 1
  norm_num at he30
  have he25 := exp_log_factor x 0 0 2
  norm_num at he25
  have he36 := exp_log_factor x 2 2 0
  norm_num at he36
  have he48 := exp_log_factor x 4 1 0
  norm_num at he48
  have he32 := exp_log_factor x 5 0 0
  norm_num at he32
  have he40 := exp_log_factor x 3 0 1
  norm_num at he40
  have he60 := exp_log_factor x 2 1 1
  norm_num at he60
  have he50 := exp_log_factor x 1 0 2
  norm_num at he50
  have he27 := exp_log_factor x 0 3 0
  norm_num at he27
  have he45 := exp_log_factor x 0 2 1
  norm_num at he45
  have he72 := exp_log_factor x 3 2 0
  norm_num at he72
  have he90 := exp_log_factor x 1 2 1
  norm_num at he90
  have he75 := exp_log_factor x 0 1 2
  norm_num at he75
  have he64 := exp_log_factor x 6 0 0
  norm_num at he64
  have he80 := exp_log_factor x 4 0 1
  norm_num at he80
  have he120 := exp_log_factor x 3 1 1
  norm_num at he120
  have he100 := exp_log_factor x 2 0 2
  norm_num at he100
  have he125 := exp_log_factor x 0 0 3
  norm_num at he125
  norm_num only [Real.log_one,mul_zero,Real.exp_zero] at h
  rw [he6,he4,he12,he8,he10,he18,he9,he15,he24,he16,he20,he30,he25,he36,he48,he32,he40,he60,he50,he27,he45,he72,he90,he75,he64,he80,he120,he100,he125] at h
  convert h using 1 <;> first | rfl | ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
theorem exp_gap_moment_five_nonneg (x : ℝ) (hx : 0 ≤ x) :
    let w := fun k : ℕ => Real.exp (x*(Real.log k-Real.log (6:ℝ)))
    let g := fun k : ℕ => Real.log 6-Real.log k
    let S := ∑ k ∈ Finset.Icc 1 5, w k
    0 ≤ (1+2*S)*(∑ k ∈ Finset.Icc 1 5, w k*g k)^2-
      S*(1+S)*(∑ k ∈ Finset.Icc 1 5, w k*(g k)^2) := by
  dsimp only
  have hI : Finset.Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) := by decide
  rw [hI]
  norm_num only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
    Nat.reduceEqDiff,or_self,not_false_eq_true,Finset.sum_singleton,
    Nat.cast_one,Nat.cast_ofNat,Real.log_one,zero_sub,mul_neg,sub_zero]
  have hlog4 : Real.log 4 = 2*Real.log 2 := by
    have h := Real.log_pow (2:ℝ) 2
    norm_num at h
    exact h
  have hlog6 : Real.log 6 = Real.log 2+Real.log 3 := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)]
    norm_num
  have hE4 : Real.exp (x*Real.log 4) = Real.exp (x*Real.log 2)^2 := by
    rw [hlog4,←Real.exp_nat_mul]
    congr 1
    ring
  have hE6 : Real.exp (x*Real.log 6) = Real.exp (x*Real.log 2)*Real.exp (x*Real.log 3) := by
    rw [hlog6,mul_add,Real.exp_add]
  have h1 : Real.exp (-(x*Real.log 6)) = 1/Real.exp (x*Real.log 6) := by
    rw [Real.exp_neg,one_div]
  have h2 : Real.exp (x*(Real.log 2-Real.log 6)) =
      Real.exp (x*Real.log 2)/Real.exp (x*Real.log 6) := by
    rw [mul_sub,Real.exp_sub]
  have h3 : Real.exp (x*(Real.log 3-Real.log 6)) =
      Real.exp (x*Real.log 3)/Real.exp (x*Real.log 6) := by
    rw [mul_sub,Real.exp_sub]
  have h4 : Real.exp (x*(Real.log 4-Real.log 6)) =
      Real.exp (x*Real.log 2)^2/Real.exp (x*Real.log 6) := by
    rw [mul_sub,Real.exp_sub,hE4]
  have h5 : Real.exp (x*(Real.log 5-Real.log 6)) =
      Real.exp (x*Real.log 5)/Real.exp (x*Real.log 6) := by
    rw [mul_sub,Real.exp_sub]
  rw [h1,h2,h3,h4,h5,hE6,hlog4,hlog6]
  obtain ⟨hb0,hb1,hc0,hc1⟩ := log_bounds
  have hp := raw_nonneg (Real.log 3/Real.log 2) (Real.log 5/Real.log 2) x hx hb0 hb1 hc0 hc1
  dsimp only at hp
  have hL : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have hA : Real.exp (x*Real.log 2) ≠ 0 := (Real.exp_pos _).ne'
  have hB : Real.exp (x*Real.log 3) ≠ 0 := (Real.exp_pos _).ne'
  convert (div_nonneg (mul_nonneg (sq_nonneg (Real.log 2)) hp)
    (pow_nonneg (mul_nonneg (Real.exp_nonneg (x*Real.log 2)) (Real.exp_nonneg (x*Real.log 3))) 3)) using 1
  congr 1
  field_simp [hL,hA,hB]
  ring

end PowerSumFive



end PowerSumUpperRegions

namespace OMA.R_mo_107534_R2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_107534.main := by
  intro h1 h2 h3 h4 n hn
  change ConvexOn ℝ Set.univ (fun x : ℝ => Real.log
    ((∑ k ∈ Finset.Icc 1 (n + 1), (k : ℝ) ^ x) /
      (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ x)))
  apply PowerSumTail.convex_log_ratio_of_moments n (by omega)
  intro x
  by_cases hn2 : n = 2
  · subst n
    simpa only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using
      PowerSumTwo.exp_gap_moment_two x
  by_cases hn3 : n = 3
  · subst n
    simpa only [Nat.cast_ofNat, show (3 : ℝ) + 1 = 4 by norm_num] using
      PowerSumThreeSmall.exp_gap_moment_three x
  have hn4 : 4 ≤ n := by omega
  by_cases hxn : x ≤ 0
  · exact PowerSumOrder.exp_gap_moment_nonpositive n (by omega) x hxn
  by_cases hn4eq : n = 4
  · subst n
    simpa only [Nat.cast_ofNat, show (4:ℝ)+1=5 by norm_num] using
      PowerSumUpperRegions.PowerSumFour.exp_gap_moment_four_nonneg x (by linarith)
  by_cases hn5eq : n = 5
  · subst n
    simpa only [Nat.cast_ofNat, show (5:ℝ)+1=6 by norm_num] using
      PowerSumUpperRegions.PowerSumFive.exp_gap_moment_five_nonneg x (by linarith)
  have hn6 : 6 ≤ n := by omega
  by_cases hxt : 4*((n:ℝ)+2) ≤ x
  · exact PowerSumUpperRegions.PowerSumTailFour.exp_gap_moment_tail_four n hn4 x hxt
  by_cases hx0 : x ≤ 1
  · exact h1 n hn4 x (by linarith) hx0
  by_cases hx2 : x = 2
  · subst x
    exact PowerSumUpperRegions.PowerSumTwoExponentBridge.exp_gap_moment_two n (by omega)
  by_cases hlo : x < 2
  · exact h2 n hn6 x (by linarith) hlo
  by_cases hmid : x < 99/25
  · exact h3 n hn6 x (lt_of_le_of_ne (le_of_not_gt hlo) (Ne.symm hx2)) hmid
  by_cases hfour : x ≤ 4
  · exact PowerSumUpperRegions.PowerSumPutAssembly.exp_gap_moment_near_four x (le_of_not_gt hmid) hfour n (by omega)
  · exact h4 n hn6 x (lt_of_not_ge hfour) (lt_of_not_ge hxt)
end OMA.R_mo_107534_R2
