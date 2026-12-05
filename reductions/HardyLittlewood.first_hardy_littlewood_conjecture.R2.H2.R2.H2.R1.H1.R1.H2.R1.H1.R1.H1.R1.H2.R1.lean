import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Reduction of the Vaughan Type Ia divisor-interchanged correlation (Leaf 3) to four
standard analytic number theory inputs:
1. `H1`: Bombieri-Vinogradov character orthogonality and conductor reduction
2. `H2`: Siegel-Walfisz maximal bound for nonprincipal primitive Dirichlet characters
3. `H3`: Vaughan cumulative mean-value estimate for primitive Dirichlet characters
4. `H4`: Quantitative PNT for Chebyshev's `ψ` and logarithmic saving for `∑ μ(n)/n`

Scalar cutoff, reciprocal Abel summation, and Bombieri-Vinogradov reduction lemmas are
adapted from `open-math-agents` (`ElliottHalberstamConjecture`, Apache-2.0) and
Jonas Whidden (`@kimihiro64`), Bombieri-Vinogradov in Lean, commit
`7a1748306e026825ed6a5555516cc2f28989b2ac` (Apache-2.0).
-/

/- Scalar cutoff, reciprocal Abel summation and logarithmic estimates adapted from
Jonas Whidden (@kimihiro64), Bombieri–Vinogradov in Lean, commit
7a1748306e026825ed6a5555516cc2f28989b2ac, used under Apache-2.0. -/
section
namespace BombieriVinogradov.RealAnalysis


theorem floor_half_bounds {T : Real} (hT : 2 <= T) :
    And (1 <= Nat.floor T)
      (And ((Nat.floor T : Real) <= T) (T / 2 <= (Nat.floor T : Real))) := by
  have hOne : (1 : Real) <= T := by linarith
  have hRaw : (((1 : Nat) : Real) <= T) := by simpa only [Nat.cast_one] using hOne
  have hUpper : (Nat.floor T : Real) <= T := Nat.floor_le (show 0 <= T by linarith)
  refine And.intro (Nat.le_floor hRaw) (And.intro hUpper ?_)
  have hFloor := Nat.lt_floor_add_one T
  linarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem polylog_floor_cutoff_bounds {X B : Real}
    (hX : Real.exp (4 : Real) <= X) (hB : 1 <= B) :
    And (1 <= Nat.floor ((Real.log X) ^ B))
      (And ((Nat.floor ((Real.log X) ^ B) : Real) <= (Real.log X) ^ B)
        ((Real.log X) ^ B / 2 <= (Nat.floor ((Real.log X) ^ B) : Real))) := by
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hLogFour : 4 <= Real.log X := (Real.le_log_iff_exp_le hXPos).mpr hX
  have hLogOne : 1 <= Real.log X := by linarith
  have hPower : Real.log X <= (Real.log X) ^ B := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hLogOne hB
  have hTwo : 2 <= (Real.log X) ^ B := by linarith
  exact floor_half_bounds hTwo

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem exists_bounded_half_power_gap {theta : Real} (hTheta : theta < 1 / 2) :
    exists delta : Real, And (0 < delta) (And (delta <= 1 / 6) (theta + delta <= 1 / 2)) := by
  have hPos : 0 < min (1 / 6 : Real) (1 / 2 - theta) :=
    lt_min (by linarith) (by linarith)
  have hCap := min_le_left (1 / 6 : Real) (1 / 2 - theta)
  have hGap := min_le_right (1 / 6 : Real) (1 / 2 - theta)
  exact Exists.intro (min (1 / 6 : Real) (1 / 2 - theta))
    (And.intro hPos (And.intro hCap (by linarith)))

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem eventually_log_rpow_le_rpow (b : Real) {delta : Real} (hDelta : 0 < delta) :
    Filter.Eventually (fun X : Real => (Real.log X) ^ b <= X ^ delta) Filter.atTop := by
  have hBound := (_root_.isLittleO_log_rpow_rpow_atTop b hDelta).def
    (show (0 : Real) < 1 from zero_lt_one)
  refine (hBound.and (Filter.eventually_ge_atTop (1 : Real))).mono ?_
  intro X h
  have hX : 0 <= X := zero_le_one.trans h.2
  have hLog : 0 <= (Real.log X) ^ b := Real.rpow_nonneg (Real.log_nonneg h.2) b
  have hPower : 0 <= X ^ delta := Real.rpow_nonneg hX delta
  simpa only [Real.norm_of_nonneg hLog, Real.norm_of_nonneg hPower, one_mul] using h.1

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_Icc_le_sum_Icc_add_sum_Ioc (F : Nat -> Real) (hF : forall n, 0 <= F n)
    (R Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) F <=
      Finset.sum (Finset.Icc 1 R) F + Finset.sum (Finset.Ioc R Q) F := by
  have hCover : forall n, (Finset.Icc 1 Q : Set Nat) n ->
      ((Union.union (Finset.Icc 1 R) (Finset.Ioc R Q) : Finset Nat) : Set Nat) n := by
    intro n hn
    have hAlternatives : Or ((Finset.Icc 1 R : Set Nat) n)
        ((Finset.Ioc R Q : Set Nat) n) := by
      by_cases hnR : n <= R
      case pos =>
        exact Or.inl (Finset.mem_Icc.mpr (And.intro (Finset.mem_Icc.mp hn).1 hnR))
      case neg =>
        exact Or.inr (Finset.mem_Ioc.mpr (And.intro (Nat.lt_of_not_ge hnR)
          (Finset.mem_Icc.mp hn).2))
    exact (Finset.mem_union (a := n) (s := Finset.Icc 1 R)
      (t := Finset.Ioc R Q)).mpr hAlternatives
  have hDisjoint : Disjoint (Finset.Icc 1 R) (Finset.Ioc R Q) :=
    Finset.disjoint_left.mpr (fun _ hn hnTail =>
      (Nat.not_lt_of_ge (Finset.mem_Icc.mp hn).2) (Finset.mem_Ioc.mp hnTail).1)
  calc
    Finset.sum (Finset.Icc 1 Q) F <=
        Finset.sum (Union.union (Finset.Icc 1 R) (Finset.Ioc R Q)) F :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover (fun n _ _ => hF n)
    _ = Finset.sum (Finset.Icc 1 R) F + Finset.sum (Finset.Ioc R Q) F :=
      Finset.sum_union hDisjoint

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem quadratic_div_boundary_le (a b c q r : Real)
    (ha : 0 <= a) (hr : 0 < r) (hrq : r <= q) :
    (a + b * q + c * q ^ 2) / q <= a / r + b + c * q := by
  have hq : 0 < q := hr.trans_le hrq
  have hqZero : Ne q 0 := by positivity
  have hIdentity : (a + b * q + c * q ^ 2) / q = a / q + b + c * q := by
    field_simp
  have hConstant : a / q <= a / r := div_le_div_of_nonneg_left ha hr hrq
  rw [hIdentity]
  linarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem quadratic_div_reciprocal_kernel_le (a b c k : Real) (hc : 0 <= c) (hk : 0 < k) :
    (a + b * k + c * k ^ 2) / (k * (k + 1)) <=
      a / (k * (k + 1)) + b / (k + 1) + c := by
  have hkZero : Ne k 0 := by positivity
  have hkOne : Ne (k + 1) 0 := by positivity
  have hIdentity : (a + b * k + c * k ^ 2) / (k * (k + 1)) =
      a / (k * (k + 1)) + b / (k + 1) + c - c / (k + 1) := by
    field_simp
    ring
  have hRemainder : 0 <= c / (k + 1) := by positivity
  rw [hIdentity]
  linarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem mul_sub_reciprocal_eq_div_mul (a x : Real)
    (hx : Ne x 0) (hxOne : Ne (x + 1) 0) :
    a * (1 / x - 1 / (x + 1)) = a / (x * (x + 1)) := by
  field_simp
  ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_reciprocal_product_Ico {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) * ((k : Real) + 1))) =
      1 / (R : Real) - 1 / (Q : Real) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    have hQ : 0 < Q := Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans hRQ)
    have hQReal : (0 : Real) < (Q : Real) := Nat.cast_pos.mpr hQ
    have hDiff : 1 / (Q : Real) - 1 / ((Q : Real) + 1) =
        1 / ((Q : Real) * ((Q : Real) + 1)) := by
      simpa only [one_mul] using mul_sub_reciprocal_eq_div_mul 1 (Q : Real)
        (by positivity) (by positivity)
    rw [Finset.sum_Ico_succ_top hRQ, ih, <- hDiff]
    simp only [Nat.cast_add, Nat.cast_one]
    ring


theorem sum_reciprocal_product_Ico_le {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) * ((k : Real) + 1))) <=
      1 / (R : Real) := by
  rw [sum_reciprocal_product_Ico hR hRQ]
  have hInv : (0 : Real) <= 1 / (Q : Real) := by positivity
  linarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis

theorem sum_one_div_Icc_le_one_add_log (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      1 + Real.log (Q : Real) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) = (harmonic Q : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ <= 1 + Real.log (Q : Real) := harmonic_le_one_add_log Q

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_one_div_add_one_Ico_le {R Q : Nat} (hR : 1 <= R) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) + 1)) <=
      1 + Real.log (Q : Real) := by
  have hSubset : forall k, (Finset.Ico R Q : Set Nat) k ->
      (Finset.Icc 1 Q : Set Nat) k := by
    intro k hk
    exact Finset.mem_Icc.mpr (And.intro (hR.trans (Finset.mem_Ico.mp hk).1)
      (Finset.mem_Ico.mp hk).2.le)
  calc
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) + 1)) <=
        Finset.sum (Finset.Ico R Q) (fun k => 1 / (k : Real)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkPos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one
        (hR.trans (Finset.mem_Ico.mp hk).1)
      have hkReal : (0 : Real) < (k : Real) := Nat.cast_pos.mpr hkPos
      exact one_div_le_one_div_of_le hkReal (by linarith)
    _ <= Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k : Real)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun k _ _ => by positivity)
    _ <= 1 + Real.log (Q : Real) := sum_one_div_Icc_le_one_add_log Q

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_quadratic_div_reciprocal_kernel_le (a b c : Real)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) {R Q : Nat}
    (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k : Real) + c * (k : Real) ^ 2) /
          ((k : Real) * ((k : Real) + 1))) <=
      a / (R : Real) + b * (1 + Real.log (Q : Real)) + c * (Q : Real) := by
  have hCard : ((Finset.Ico R Q).card : Real) <= (Q : Real) := by
    rw [Nat.card_Ico]
    exact Nat.cast_le.mpr (Nat.sub_le Q R)
  have hConstant := mul_le_mul_of_nonneg_left
    (sum_reciprocal_product_Ico_le hR hRQ) ha
  have hLinear := mul_le_mul_of_nonneg_left
    (sum_one_div_add_one_Ico_le (Q := Q) hR) hb
  have hQuadratic := mul_le_mul_of_nonneg_right hCard hc
  calc
    Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k : Real) + c * (k : Real) ^ 2) /
          ((k : Real) * ((k : Real) + 1))) <=
        Finset.sum (Finset.Ico R Q)
          (fun k => a / ((k : Real) * ((k : Real) + 1)) +
            b / ((k : Real) + 1) + c) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkPos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one
        (hR.trans (Finset.mem_Ico.mp hk).1)
      exact quadratic_div_reciprocal_kernel_le a b c (k : Real) hc
        (Nat.cast_pos.mpr hkPos)
    _ = a * Finset.sum (Finset.Ico R Q)
          (fun k => 1 / ((k : Real) * ((k : Real) + 1))) +
        b * Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) + 1)) +
        ((Finset.Ico R Q).card : Real) * c := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.mul_sum, mul_one_div]
    _ <= a * (1 / (R : Real)) + b * (1 + Real.log (Q : Real)) + (Q : Real) * c :=
      add_le_add (add_le_add hConstant hLinear) hQuadratic
    _ = a / (R : Real) + b * (1 + Real.log (Q : Real)) + c * (Q : Real) := by
      rw [mul_one_div]
      ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_Ioc_mul_eq_abel (F g : Nat -> Real) {R Q : Nat} (hRQ : R <= Q) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n * g n) =
      Finset.sum (Finset.Icc 1 Q) F * g Q -
        Finset.sum (Finset.Icc 1 R) F * g R +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F * (g k - g (k + 1))) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    rw [Finset.sum_Ioc_succ_top hRQ, Finset.sum_Ico_succ_top hRQ,
      Finset.sum_Icc_succ_top (Nat.succ_pos Q), ih]
    ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_Ioc_div_eq_abel (F : Nat -> Real) {R Q : Nat}
    (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) =
      Finset.sum (Finset.Icc 1 Q) F / (Q : Real) -
        Finset.sum (Finset.Icc 1 R) F / (R : Real) +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F / ((k : Real) * ((k : Real) + 1))) := by
  have hAbel := sum_Ioc_mul_eq_abel F (fun n => 1 / (n : Real)) hRQ
  simp only [mul_one_div] at hAbel
  rw [hAbel]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkPos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one
    (hR.trans (Finset.mem_Ico.mp hk).1)
  have hkReal : (0 : Real) < (k : Real) := Nat.cast_pos.mpr hkPos
  simp only [Nat.cast_add, Nat.cast_one]
  exact mul_sub_reciprocal_eq_div_mul (Finset.sum (Finset.Icc 1 k) F) (k : Real)
    (by positivity) (by positivity)

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_Ioc_div_le_of_quadratic_partial_sums (F : Nat -> Real) (a b c : Real)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) (hF : forall n, 0 <= F n)
    {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q)
    (hBound : forall k : Nat, 1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <= a + b * (k : Real) + c * (k : Real) ^ 2) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) <=
      2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) + 2 * c * (Q : Real) := by
  have hRReal : (0 : Real) < (R : Real) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hR)
  have hRQReal : (R : Real) <= (Q : Real) := Nat.cast_le.mpr hRQ
  have hBoundary : Finset.sum (Finset.Icc 1 Q) F / (Q : Real) <=
      a / (R : Real) + b + c * (Q : Real) :=
    (div_le_div_of_nonneg_right (hBound Q (hR.trans hRQ) (Nat.le_refl Q))
      (Nat.cast_nonneg Q)).trans
      (quadratic_div_boundary_le a b c (Q : Real) (R : Real) ha hRReal hRQReal)
  have hKernel :
      Finset.sum (Finset.Ico R Q)
        (fun k => Finset.sum (Finset.Icc 1 k) F / ((k : Real) * ((k : Real) + 1))) <=
      Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k : Real) + c * (k : Real) ^ 2) /
          ((k : Real) * ((k : Real) + 1))) := by
    apply Finset.sum_le_sum
    intro k hk
    exact div_le_div_of_nonneg_right
      (hBound k (hR.trans (Finset.mem_Ico.mp hk).1) (Finset.mem_Ico.mp hk).2.le)
      (by positivity)
  have hKernelBound := hKernel.trans
    (sum_quadratic_div_reciprocal_kernel_le a b c ha hb hc hR hRQ)
  have hDiscard : 0 <= Finset.sum (Finset.Icc 1 R) F / (R : Real) :=
    div_nonneg (Finset.sum_nonneg (fun n _ => hF n)) (Nat.cast_nonneg R)
  rw [sum_Ioc_div_eq_abel F hR hRQ]
  calc
    Finset.sum (Finset.Icc 1 Q) F / (Q : Real) -
        Finset.sum (Finset.Icc 1 R) F / (R : Real) +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F / ((k : Real) * ((k : Real) + 1))) <=
        (a / (R : Real) + b + c * (Q : Real)) +
          (a / (R : Real) + b * (1 + Real.log (Q : Real)) + c * (Q : Real)) := by
      linarith
    _ = 2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) +
        2 * c * (Q : Real) := by ring


theorem sum_Ioc_div_le_of_scaled_quadratic_partial_sums
    (F : Nat -> Real) (L a b c : Real) (hL : 0 <= L)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) (hF : forall n, 0 <= F n)
    {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q)
    (hBound : forall k : Nat, 1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <= L * (a + b * (k : Real) + c * (k : Real) ^ 2)) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) <=
      L * (2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) +
        2 * c * (Q : Real)) := by
  have hScaled : forall k : Nat, 1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <=
        L * a + (L * b) * (k : Real) + (L * c) * (k : Real) ^ 2 := by
    intro k hk hkQ
    calc
      Finset.sum (Finset.Icc 1 k) F <=
          L * (a + b * (k : Real) + c * (k : Real) ^ 2) := hBound k hk hkQ
      _ = L * a + (L * b) * (k : Real) + (L * c) * (k : Real) ^ 2 := by ring
  calc
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) <=
        2 * (L * a) / (R : Real) + (L * b) * (2 + Real.log (Q : Real)) +
          2 * (L * c) * (Q : Real) :=
      sum_Ioc_div_le_of_quadratic_partial_sums F (L * a) (L * b) (L * c)
        (by positivity) (by positivity) (by positivity) hF hR hRQ hScaled
    _ = L * (2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) +
        2 * c * (Q : Real)) := by ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem log_mul_nat_nonneg {X : Real} {m : Nat} (hX : 1 <= X) (hm : 1 <= m) :
    0 <= Real.log (X * (m : Real)) := by
  apply Real.log_nonneg
  have hRaw : (((1 : Nat) : Real) <= (m : Real)) := Nat.cast_le.mpr hm
  have hM : (1 : Real) <= (m : Real) := by simpa only [Nat.cast_one] using hRaw
  calc
    (1 : Real) = 1 * 1 := by ring
    _ <= X * (m : Real) := by gcongr


theorem log_mul_nat_pow_le {X : Real} {m n : Nat}
    (hX : 1 <= X) (hm : 1 <= m) (hmn : m <= n) (p : Nat) :
    Real.log (X * (m : Real)) ^ p <= Real.log (X * (n : Real)) ^ p := by
  have hXPos : 0 < X := by linarith
  have hMPos : (0 : Real) < (m : Real) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hProductPos : 0 < X * (m : Real) := by positivity
  have hProduct : X * (m : Real) <= X * (n : Real) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hXPos.le
  have hLog := Real.log_le_log hProductPos hProduct
  have hNonneg := log_mul_nat_nonneg hX hm
  gcongr

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem conductor_log_range {X : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hQ : 1 <= Q) (hQX : (Q : Real) <= X) :
    And (4 <= Real.log X)
      (And (0 <= Real.log (Q : Real))
        (And (Real.log (Q : Real) <= Real.log X)
          (And (0 <= Real.log (X * (Q : Real)))
            (Real.log (X * (Q : Real)) <= 2 * Real.log X)))) := by
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hLogFour : 4 <= Real.log X := (Real.le_log_iff_exp_le hXPos).mpr hX
  have hQPos : (0 : Real) < (Q : Real) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hQ)
  have hQNonneg : 0 <= Real.log (Q : Real) := Real.log_natCast_nonneg Q
  have hQLe : Real.log (Q : Real) <= Real.log X := Real.log_le_log hQPos hQX
  have hProduct : Real.log (X * (Q : Real)) = Real.log X + Real.log (Q : Real) :=
    Real.log_mul (ne_of_gt hXPos) (ne_of_gt hQPos)
  have hProductNonneg : 0 <= Real.log (X * (Q : Real)) := by rw [hProduct]; linarith
  have hProductLe : Real.log (X * (Q : Real)) <= 2 * Real.log X := by rw [hProduct]; linarith
  exact And.intro hLogFour (And.intro hQNonneg
    (And.intro hQLe (And.intro hProductNonneg hProductLe)))

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem conductor_log_envelopes {X : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hQ : 1 <= Q) (hQX : (Q : Real) <= X) :
    And (Real.log (X * (Q : Real)) ^ 3 <= 8 * (Real.log X) ^ 3)
      (And ((1 + Real.log (Q : Real)) ^ 2 <= 4 * (Real.log X) ^ 2)
        (2 + Real.log (Q : Real) <= 3 * Real.log X)) := by
  have hRange := conductor_log_range hX hQ hQX
  have hLogFour := hRange.1
  have hQNonneg := hRange.2.1
  have hQLe := hRange.2.2.1
  have hProductNonneg := hRange.2.2.2.1
  have hProductLe := hRange.2.2.2.2
  have hCube : Real.log (X * (Q : Real)) ^ 3 <= 8 * (Real.log X) ^ 3 := by
    calc
      Real.log (X * (Q : Real)) ^ 3 <= (2 * Real.log X) ^ 3 := by gcongr
      _ = 8 * (Real.log X) ^ 3 := by ring
  have hSquareRange : 1 + Real.log (Q : Real) <= 2 * Real.log X := by linarith
  have hSquareNonneg : 0 <= 1 + Real.log (Q : Real) := by linarith
  have hSquare : (1 + Real.log (Q : Real)) ^ 2 <= 4 * (Real.log X) ^ 2 := by
    calc
      (1 + Real.log (Q : Real)) ^ 2 <= (2 * Real.log X) ^ 2 := by gcongr
      _ = 4 * (Real.log X) ^ 2 := by ring
  exact And.intro hCube (And.intro hSquare (by linarith))

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem two_mul_div_le_of_half_le {T r X : Real}
    (hT : 0 < T) (hCut : T / 2 <= r) (hX : 0 <= X) :
    2 * X / r <= 4 * X / T := by
  calc
    2 * X / r <= 2 * X / (T / 2) :=
      div_le_div_of_nonneg_left (a := 2 * X) (b := r) (c := T / 2)
        (by positivity) (by positivity) hCut
    _ = 4 * X / T := by ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem rpow_mul_div_le_div {L X u v w : Real}
    (hL : 1 <= L) (hX : 0 <= X) (hDegree : u + w <= v) :
    L ^ u * (X / L ^ v) <= X / L ^ w := by
  have hLPos : 0 < L := zero_lt_one.trans_le hL
  have hVPos : 0 < L ^ v := Real.rpow_pos_of_pos hLPos v
  have hWPos : 0 < L ^ w := Real.rpow_pos_of_pos hLPos w
  have hVNe : Ne (L ^ v) 0 := ne_of_gt hVPos
  have hWNe : Ne (L ^ w) 0 := ne_of_gt hWPos
  have hProduct : (L ^ u * (X / L ^ v)) * L ^ w <= X := by
    calc
      (L ^ u * (X / L ^ v)) * L ^ w = X * L ^ (u + w) / L ^ v := by
        rw [Real.rpow_add hLPos u w]
        ring
      _ <= X * L ^ v / L ^ v :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hDegree) hX)
          hVPos.le
      _ = X := by field_simp
  calc
    L ^ u * (X / L ^ v) = (L ^ u * (X / L ^ v)) * L ^ w / L ^ w := by field_simp
    _ <= X / L ^ w := div_le_div_of_nonneg_right hProduct hWPos.le


theorem pow_mul_div_le_div {L X v w : Real} (n : Nat)
    (hL : 1 <= L) (hX : 0 <= X) (hDegree : (n : Real) + w <= v) :
    L ^ n * (X / L ^ v) <= X / L ^ w := by
  simpa only [Real.rpow_natCast] using
    (rpow_mul_div_le_div (L := L) (X := X) (u := (n : Real)) (v := v) (w := w)
      hL hX hDegree)

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem normalized_inverse_term {X A C : Real} {R Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hC : 0 <= C)
    (hQ : 1 <= Q) (hQX : (Q : Real) <= X)
    (hR : (Real.log X) ^ (A + 8) / 2 <= (R : Real)) :
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X / (R : Real)) <=
      32 * C * (X / (Real.log X) ^ (A + 2)) := by
  have hRange := RealAnalysis.conductor_log_range hX hQ hQX
  have hLogOne : 1 <= Real.log X := by linarith [hRange.1]
  have hLogPos : 0 < Real.log X := by linarith
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hEnvelope := RealAnalysis.conductor_log_envelopes hX hQ hQX
  have hInverse := RealAnalysis.two_mul_div_le_of_half_le
    (T := (Real.log X) ^ (A + 8)) (r := (R : Real)) (X := X)
    (Real.rpow_pos_of_pos hLogPos (A + 8)) hR hXPos.le
  have hDenominator := RealAnalysis.pow_mul_div_le_div
    (L := Real.log X) (X := X) (v := A + 8) (w := A + 2) 3
    hLogOne hXPos.le (show (3 : Real) + (A + 2) <= A + 8 by linarith)
  calc
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X / (R : Real)) <=
        (C * (8 * (Real.log X) ^ 3)) * (4 * X / (Real.log X) ^ (A + 8)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hEnvelope.1 hC) hInverse
        (by positivity) (by positivity)
    _ = 32 * C * ((Real.log X) ^ 3 * (X / (Real.log X) ^ (A + 8))) := by ring
    _ <= 32 * C * (X / (Real.log X) ^ (A + 2)) :=
      mul_le_mul_of_nonneg_left hDenominator (by positivity)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis


theorem rpow_mul_rpow_le_div_of_saving {X L b t delta w p : Real}
    (hX : 1 <= X) (hL : 1 <= L) (hLog : L ^ b <= X ^ delta)
    (hDegree : w + p <= b) (hGap : t + delta <= 1) :
    X ^ t * L ^ p <= X / L ^ w := by
  have hXPos : 0 < X := zero_lt_one.trans_le hX
  have hLPos : 0 < L := zero_lt_one.trans_le hL
  have hWPos : 0 < L ^ w := Real.rpow_pos_of_pos hLPos w
  have hWNe : Ne (L ^ w) 0 := ne_of_gt hWPos
  have hLogDegree : L ^ (w + p) <= X ^ delta :=
    (Real.rpow_le_rpow_of_exponent_le hL hDegree).trans hLog
  have hProduct : (X ^ t * L ^ p) * L ^ w <= X := by
    calc
      (X ^ t * L ^ p) * L ^ w = X ^ t * L ^ (w + p) := by
        rw [Real.rpow_add hLPos w p]
        ring
      _ <= X ^ t * X ^ delta :=
        mul_le_mul_of_nonneg_left hLogDegree (Real.rpow_nonneg hXPos.le t)
      _ = X ^ (t + delta) := (Real.rpow_add hXPos t delta).symm
      _ <= X ^ (1 : Real) := Real.rpow_le_rpow_of_exponent_le hX hGap
      _ = X := Real.rpow_one X
  calc
    X ^ t * L ^ p = (X ^ t * L ^ p) * L ^ w / L ^ w := by field_simp
    _ <= X / L ^ w := div_le_div_of_nonneg_right hProduct hWPos.le


theorem rpow_mul_pow_le_div_of_saving {X L b t delta w : Real} (p : Nat)
    (hX : 1 <= X) (hL : 1 <= L) (hLog : L ^ b <= X ^ delta)
    (hDegree : w + (p : Real) <= b) (hGap : t + delta <= 1) :
    X ^ t * L ^ p <= X / L ^ w := by
  simpa only [Real.rpow_natCast] using
    (rpow_mul_rpow_le_div_of_saving (X := X) (L := L) (b := b) (t := t)
      (delta := delta) (w := w) (p := (p : Real)) hX hL hLog hDegree hGap)

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem normalized_mixed_term {X A C delta : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hC : 0 <= C)
    (hQ : 1 <= Q) (hQX : (Q : Real) <= X)
    (hSaving : (Real.log X) ^ (A + 8) <= X ^ delta) (hDelta : delta <= 1 / 6) :
    (C * Real.log (X * (Q : Real)) ^ 3) *
        (X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real))) <=
      24 * C * (X / (Real.log X) ^ (A + 2)) := by
  have hRange := RealAnalysis.conductor_log_range hX hQ hQX
  have hLogOne : 1 <= Real.log X := by linarith [hRange.1]
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hQLogNonneg : 0 <= Real.log (Q : Real) := hRange.2.1
  have hEnvelope := RealAnalysis.conductor_log_envelopes hX hQ hQX
  have hXOne : 1 <= X := (Real.one_le_exp (show (0 : Real) <= 4 by linarith)).trans hX
  have hPower := RealAnalysis.rpow_mul_pow_le_div_of_saving
    (X := X) (L := Real.log X) (b := A + 8) (t := (5 / 6 : Real))
    (delta := delta) (w := A + 2) 4 hXOne hLogOne hSaving
    (show (A + 2) + (4 : Real) <= A + 8 by linarith) (by linarith)
  have hLinear : X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real)) <=
      X ^ (5 / 6 : Real) * (3 * Real.log X) :=
    mul_le_mul_of_nonneg_left hEnvelope.2.2 (Real.rpow_nonneg hXPos.le (5 / 6))
  calc
    (C * Real.log (X * (Q : Real)) ^ 3) *
        (X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real))) <=
      (C * (8 * (Real.log X) ^ 3)) * (X ^ (5 / 6 : Real) * (3 * Real.log X)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hEnvelope.1 hC) hLinear
        (by positivity) (by positivity)
    _ = 24 * C * (X ^ (5 / 6 : Real) * (Real.log X) ^ 4) := by ring
    _ <= 24 * C * (X / (Real.log X) ^ (A + 2)) :=
      mul_le_mul_of_nonneg_left hPower (by positivity)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem normalized_root_term {X A C theta delta : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hC : 0 <= C)
    (hQ : 1 <= Q) (hQX : (Q : Real) <= X) (hPowerQ : (Q : Real) <= X ^ theta)
    (hSaving : (Real.log X) ^ (A + 8) <= X ^ delta)
    (hGap : theta + delta <= 1 / 2) :
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X ^ (1 / 2 : Real) * (Q : Real)) <=
      16 * C * (X / (Real.log X) ^ (A + 2)) := by
  have hRange := RealAnalysis.conductor_log_range hX hQ hQX
  have hLogOne : 1 <= Real.log X := by linarith [hRange.1]
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hEnvelope := RealAnalysis.conductor_log_envelopes hX hQ hQX
  have hXOne : 1 <= X := (Real.one_le_exp (show (0 : Real) <= 4 by linarith)).trans hX
  have hPower := RealAnalysis.rpow_mul_pow_le_div_of_saving
    (X := X) (L := Real.log X) (b := A + 8) (t := (1 / 2 : Real) + theta)
    (delta := delta) (w := A + 2) 3 hXOne hLogOne hSaving
    (show (A + 2) + (3 : Real) <= A + 8 by linarith) (by linarith)
  have hRoot : 2 * X ^ (1 / 2 : Real) * (Q : Real) <=
      2 * X ^ (1 / 2 : Real) * X ^ theta :=
    mul_le_mul_of_nonneg_left hPowerQ (by positivity)
  calc
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X ^ (1 / 2 : Real) * (Q : Real)) <=
        (C * (8 * (Real.log X) ^ 3)) * (2 * X ^ (1 / 2 : Real) * X ^ theta) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hEnvelope.1 hC) hRoot
        (by positivity) (by positivity)
    _ = 16 * C * (X ^ ((1 / 2 : Real) + theta) * (Real.log X) ^ 3) := by
      rw [Real.rpow_add hXPos (1 / 2) theta]
      ring
    _ <= 16 * C * (X / (Real.log X) ^ (A + 2)) :=
      mul_le_mul_of_nonneg_left hPower (by positivity)

end BombieriVinogradov.WeightedBombieriVinogradov
end


section HLLeaf3Section
namespace HLLeaf3

open HardyLittlewood Filter Finset ArithmeticFunction Real
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical

/- Section 1: Elementary Arithmetic & Summation Helpers -/

lemma abs_moebius_le_one (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  have h : |μ n| ≤ 1 := by
    by_cases hsf : Squarefree n
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf, abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
  exact_mod_cast h

lemma sum_divisors_moebius (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (μ d : ℝ) = if n = 1 then 1 else 0 := by
  suffices hz : ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 by
    have hr : (∑ d ∈ n.divisors, (μ d : ℝ)) = ((if n = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      exact_mod_cast hz
    split_ifs at hr ⊢ <;> simpa using hr
  have hmul : (μ * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)) n = (1 : ArithmeticFunction ℤ) n := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hmul
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b => μ a * (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) b))] at hmul
  have hsimp : ∑ d ∈ n.divisors, μ d * (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) (n / d)) = ∑ d ∈ n.divisors, μ d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hnd_ne : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (Nat.pos_of_dvd_of_pos hdn (by omega))).ne'
    simp [ArithmeticFunction.zeta_apply, hnd_ne]
  rw [hsimp] at hmul
  exact hmul

lemma sum_Ico_telescope (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f n - f (n + 1)) = f a - f b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih]; ring

lemma sum_one_div_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      have hid : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
      linarith
    linarith

lemma sum_log_Icc_approx (N : ℕ) (hN : 1 ≤ N) :
    |∑ j ∈ Finset.Icc 1 N, Real.log (j : ℝ) - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ))| ≤
      Real.log (N : ℝ) + 1 := by
  have hlo : ∀ M : ℕ, 1 ≤ M → (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + 1 ≤ ∑ j ∈ Finset.Icc 1 M, Real.log (j : ℝ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h1 : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
        have hid : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
          push_cast; field_simp [hk_pos.ne']; ring
        rw [hid] at hle
        calc (k : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ))
            ≤ (k : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hle hk_pos.le
          _ = 1 := by field_simp [hk_pos.ne']
      push_cast at h1 ⊢; linarith
  have hhi : ∀ M : ℕ, 1 ≤ M → ∑ j ∈ Finset.Icc 1 M, Real.log (j : ℝ) ≤ (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + 1 + Real.log (M : ℝ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h1 : 1 ≤ ((k + 1 : ℕ) : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
        have hge := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
        have hid : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
        rw [hid] at hge
        calc (1 : ℝ) = ((k + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) := by field_simp [hk1_pos.ne']
          _ ≤ ((k + 1 : ℕ) : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hge hk1_pos.le
      push_cast at h1 ⊢; linarith
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hloN := hlo N hN
  have hhiN := hhi N hN
  rw [abs_le]; constructor <;> linarith

lemma sum_inv_mul_sqrt_tail (P₀ M : ℕ) (hP : 2 ≤ P₀) :
    ∑ b ∈ Finset.Icc P₀ M, (1 : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ)) ≤
      2 / Real.sqrt ((P₀ - 1 : ℕ) : ℝ) := by
  by_cases hPM : M < P₀
  · have hemp : Finset.Icc P₀ M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
  · push Not at hPM
    have hstep : ∀ b : ℕ, 2 ≤ b →
        (1 : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ)) ≤
          2 / Real.sqrt ((b - 1 : ℕ) : ℝ) - 2 / Real.sqrt (b : ℝ) := by
      intro b hb
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - 1 by omega)
      have hsb_pos : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hb_pos
      have hsb1_pos : 0 < Real.sqrt ((b - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hb1_pos
      have hsb_le : Real.sqrt ((b - 1 : ℕ) : ℝ) ≤ Real.sqrt (b : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le b 1)
      have hdiff_sq : (Real.sqrt (b : ℝ) - Real.sqrt ((b - 1 : ℕ) : ℝ)) *
          (Real.sqrt (b : ℝ) + Real.sqrt ((b - 1 : ℕ) : ℝ)) = 1 := by
        have h1 : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt hb_pos.le
        have h2 : (Real.sqrt ((b - 1 : ℕ) : ℝ)) ^ 2 = ((b - 1 : ℕ) : ℝ) := Real.sq_sqrt hb1_pos.le
        have h3 : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ b)
        nlinarith
      have hsum_pos : 0 < Real.sqrt (b : ℝ) + Real.sqrt ((b - 1 : ℕ) : ℝ) := by linarith
      have hrhs : 2 / Real.sqrt ((b - 1 : ℕ) : ℝ) - 2 / Real.sqrt (b : ℝ) =
          2 / (Real.sqrt ((b - 1 : ℕ) : ℝ) * Real.sqrt (b : ℝ) *
            (Real.sqrt (b : ℝ) + Real.sqrt ((b - 1 : ℕ) : ℝ))) := by
        field_simp [hsb_pos.ne', hsb1_pos.ne', hsum_pos.ne']
        nlinarith [hdiff_sq]
      rw [hrhs]
      have hden : Real.sqrt ((b - 1 : ℕ) : ℝ) * Real.sqrt (b : ℝ) *
          (Real.sqrt (b : ℝ) + Real.sqrt ((b - 1 : ℕ) : ℝ)) ≤ 2 * ((b : ℝ) * Real.sqrt (b : ℝ)) := by
        have hsq : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) := Real.mul_self_sqrt hb_pos.le
        nlinarith
      calc (1 : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ))
          = 2 / (2 * ((b : ℝ) * Real.sqrt (b : ℝ))) := by ring
        _ ≤ 2 / (Real.sqrt ((b - 1 : ℕ) : ℝ) * Real.sqrt (b : ℝ) *
            (Real.sqrt (b : ℝ) + Real.sqrt ((b - 1 : ℕ) : ℝ))) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    have htele : ∑ b ∈ Finset.Icc P₀ M, (2 / Real.sqrt ((b - 1 : ℕ) : ℝ) - 2 / Real.sqrt (b : ℝ)) =
        2 / Real.sqrt ((P₀ - 1 : ℕ) : ℝ) - 2 / Real.sqrt (M : ℝ) := by
      have hbij : ∑ b ∈ Finset.Icc P₀ M, (2 / Real.sqrt ((b - 1 : ℕ) : ℝ) - 2 / Real.sqrt (b : ℝ)) =
          ∑ k ∈ Finset.Ico (P₀ - 1) M, (2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun b _ => b - 1) ?_ ?_ ?_ ?_
        · intro b hb; simp only [Finset.mem_Icc, Finset.mem_Ico] at hb ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro b hb; simp only [Finset.mem_Icc] at hb
          have : b - 1 + 1 = b := by omega
          rw [this]
      rw [hbij, sum_Ico_telescope (fun k => 2 / Real.sqrt (k : ℝ)) (by omega)]
    calc ∑ b ∈ Finset.Icc P₀ M, (1 : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ))
        ≤ ∑ b ∈ Finset.Icc P₀ M, (2 / Real.sqrt ((b - 1 : ℕ) : ℝ) - 2 / Real.sqrt (b : ℝ)) :=
          Finset.sum_le_sum fun b hb => hstep b (le_trans hP (Finset.mem_Icc.mp hb).1)
      _ = 2 / Real.sqrt ((P₀ - 1 : ℕ) : ℝ) - 2 / Real.sqrt (M : ℝ) := htele
      _ ≤ 2 / Real.sqrt ((P₀ - 1 : ℕ) : ℝ) := by
          have : 0 ≤ 2 / Real.sqrt (M : ℝ) := by positivity
          linarith

lemma totient_pow_four_ge_cube {b : ℕ} (hb : 1 ≤ b) (hsq : Squarefree b)
    (hp : ∀ p, p.Prime → p ∣ b → 5 ≤ p) :
    (b : ℝ) ^ 3 ≤ (b.totient : ℝ) ^ 4 := by
  suffices hnat : b ^ 3 ≤ b.totient ^ 4 by exact_mod_cast hnat
  induction b using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hn2 : 2 ≤ n := by omega
      set p := n.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      set m := n / p
      have hnm : n = p * m := (Nat.mul_div_cancel' hp_dvd).symm
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0, mul_zero] at hnm; omega
        · exact hpos
      have hm_lt : m < n := Nat.div_lt_self (by omega) hp_prime.one_lt
      have hpm_not_dvd : ¬ p ∣ m := by
        intro h
        have hpp : p * p ∣ n := by rw [hnm]; exact mul_dvd_mul_left p h
        have hu : IsUnit p := hsq p hpp
        rw [Nat.isUnit_iff] at hu; have := hp_prime.two_le; omega
      have hcop : Nat.Coprime p m := hp_prime.coprime_iff_not_dvd.mpr hpm_not_dvd
      have hm_sq : Squarefree m := hsq.squarefree_of_dvd (by rw [hnm]; exact dvd_mul_left m p)
      have hm_p : ∀ q, q.Prime → q ∣ m → 5 ≤ q := fun q hq hqm =>
        hp q hq (by rw [hnm]; exact dvd_mul_of_dvd_right hqm p)
      have ihm := ih m hm_lt hm_pos hm_sq hm_p
      have hp5 : 5 ≤ p := hp p hp_prime hp_dvd
      have hp_ineq : p ^ 3 ≤ (p - 1) ^ 4 := by
        set k := p - 1
        have hk4 : 4 ≤ k := by omega
        have h1 : k + 1 = p := Nat.sub_add_cancel (by omega)
        rw [← h1]
        have he1 : (k + 1) ^ 3 = k * k * k + 3 * (k * k) + 3 * k + 1 := by ring
        have he2 : k ^ 4 = k * (k * k * k) := by ring
        rw [he1, he2]
        have hk2 : 16 ≤ k * k := by nlinarith
        have hk3 : 4 * (k * k) ≤ k * k * k := by nlinarith
        nlinarith
      rw [hnm, Nat.totient_mul hcop, Nat.totient_prime hp_prime, mul_pow, mul_pow]
      exact Nat.mul_le_mul hp_ineq ihm

lemma odd_squarefree_totient_sq_ge {b : ℕ} (hb : 1 ≤ b) (hsq : Squarefree b)
    (hodd : ∀ p, p.Prime → p ∣ b → 3 ≤ p) :
    (b : ℝ) ≤ (b.totient : ℝ) ^ 2 := by
  suffices hnat : b ≤ b.totient ^ 2 by exact_mod_cast hnat
  induction b using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hn2 : 2 ≤ n := by omega
      set p := n.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      set m := n / p
      have hnm : n = p * m := (Nat.mul_div_cancel' hp_dvd).symm
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0, mul_zero] at hnm; omega
        · exact hpos
      have hm_lt : m < n := Nat.div_lt_self (by omega) hp_prime.one_lt
      have hpm_not_dvd : ¬ p ∣ m := by
        intro h
        have hpp : p * p ∣ n := by rw [hnm]; exact mul_dvd_mul_left p h
        have hu : IsUnit p := hsq p hpp
        rw [Nat.isUnit_iff] at hu; have := hp_prime.two_le; omega
      have hcop : Nat.Coprime p m := hp_prime.coprime_iff_not_dvd.mpr hpm_not_dvd
      have hm_sq : Squarefree m := hsq.squarefree_of_dvd (by rw [hnm]; exact dvd_mul_left m p)
      have hm_p : ∀ q, q.Prime → q ∣ m → 3 ≤ q := fun q hq hqm =>
        hodd q hq (by rw [hnm]; exact dvd_mul_of_dvd_right hqm p)
      have ihm := ih m hm_lt hm_pos hm_sq hm_p
      have hp3 : 3 ≤ p := hodd p hp_prime hp_dvd
      have hp_ineq : p ≤ (p - 1) ^ 2 := by
        set k := p - 1
        have hk2 : 2 ≤ k := by omega
        have h1 : k + 1 = p := Nat.sub_add_cancel (by omega)
        rw [← h1]; nlinarith
      rw [hnm, Nat.totient_mul hcop, Nat.totient_prime hp_prime, mul_pow]
      exact Nat.mul_le_mul hp_ineq ihm

lemma squarefree_div_totient_eq_sum_divisors {d : ℕ} (hd : 1 ≤ d) (hsq : Squarefree d) :
    (d : ℝ) / (d.totient : ℝ) = ∑ b ∈ d.divisors, (1 : ℝ) / (b.totient : ℝ) := by
  induction d using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hn2 : 2 ≤ n := by omega
      set p := n.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      set m := n / p
      have hnm : n = p * m := (Nat.mul_div_cancel' hp_dvd).symm
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0, mul_zero] at hnm; omega
        · exact hpos
      have hm_lt : m < n := Nat.div_lt_self (by omega) hp_prime.one_lt
      have hpm_not_dvd : ¬ p ∣ m := by
        intro h
        have hpp : p * p ∣ n := by rw [hnm]; exact mul_dvd_mul_left p h
        have hu : IsUnit p := hsq p hpp
        rw [Nat.isUnit_iff] at hu; have := hp_prime.two_le; omega
      have hcop : Nat.Coprime p m := hp_prime.coprime_iff_not_dvd.mpr hpm_not_dvd
      have hm_sq : Squarefree m := hsq.squarefree_of_dvd (by rw [hnm]; exact dvd_mul_left m p)
      have ihm := ih m hm_lt hm_pos hm_sq
      have hdiv_union : n.divisors = m.divisors ∪ m.divisors.image (p * ·) := by
        ext b
        simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hbn, _⟩
          rw [hnm] at hbn
          by_cases hpb : p ∣ b
          · right
            refine ⟨b / p, ⟨?_, by omega⟩, Nat.mul_div_cancel' hpb⟩
            have h1 : p * (b / p) ∣ p * m := by rwa [Nat.mul_div_cancel' hpb]
            exact (mul_dvd_mul_iff_left hp_prime.ne_zero).mp h1
          · left
            have hcop_pb : Nat.Coprime p b := hp_prime.coprime_iff_not_dvd.mpr hpb
            exact ⟨hcop_pb.symm.dvd_of_dvd_mul_left hbn, by omega⟩
        · rintro (⟨hbm, _⟩ | ⟨a, ⟨ham, _⟩, rfl⟩)
          · exact ⟨by rw [hnm]; exact dvd_mul_of_dvd_right hbm p, by omega⟩
          · exact ⟨by rw [hnm]; exact mul_dvd_mul_left p ham, by omega⟩
      have hdisj : Disjoint m.divisors (m.divisors.image (p * ·)) := by
        rw [Finset.disjoint_left]
        intro b hbm hbimg
        rcases Finset.mem_image.mp hbimg with ⟨a, _, rfl⟩
        exact hpm_not_dvd (dvd_trans (dvd_mul_right p a) (Nat.mem_divisors.mp hbm).1)
      rw [hdiv_union, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp_prime.pos h)]
      have himg_sum : ∑ a ∈ m.divisors, (1 : ℝ) / ((p * a).totient : ℝ) =
          (1 / ((p - 1 : ℕ) : ℝ)) * ∑ a ∈ m.divisors, (1 : ℝ) / (a.totient : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hpa : Nat.Coprime p a := hcop.coprime_dvd_right (Nat.mem_divisors.mp ha).1
        rw [Nat.totient_mul hpa, Nat.totient_prime hp_prime, Nat.cast_mul]; ring
      rw [himg_sum, ← ihm, hnm, Nat.totient_mul hcop, Nat.totient_prime hp_prime, Nat.cast_mul, Nat.cast_mul]
      have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show p - 1 ≠ 0 by have := hp_prime.two_le; omega)
      have hmt_ne : (m.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
      have hp_eq : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast Nat.sub_add_cancel hp_prime.one_lt.le
      field_simp [hp1_ne, hmt_ne]
      linarith [hp_eq]

lemma sum_inv_totient_squarefree_le (U : ℕ) (hU : 1 ≤ U) (W : ℕ) (hW2 : 2 ∣ W) :
    ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W ∧ Squarefree d), (1 : ℝ) / (d.totient : ℝ) ≤
      3 * (Real.log (U : ℝ) + 1) := by
  set Dsq := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W ∧ Squarefree d)
  have hrew : ∑ d ∈ Dsq, (1 : ℝ) / (d.totient : ℝ) =
      ∑ d ∈ Dsq, ∑ b ∈ d.divisors, (1 / ((d / b : ℕ) : ℝ)) * (1 / ((b : ℝ) * (b.totient : ℝ))) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hdsq : Squarefree d := (Finset.mem_filter.mp hd).2.2
    have hid := squarefree_div_totient_eq_sum_divisors hd1 hdsq
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have hdiv : (1 : ℝ) / (d.totient : ℝ) = (1 / (d : ℝ)) * ((d : ℝ) / (d.totient : ℝ)) := by
      field_simp [hd_ne]
    rw [hdiv, hid, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbd : b ∣ d := (Nat.mem_divisors.mp hb).1
    have hprod : ((d / b : ℕ) : ℝ) * (b : ℝ) = (d : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hbd
    have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hbd (by omega)
    have hbt_ne : (b.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hb_pos).ne'
    have hb_ne : (b : ℝ) ≠ 0 := by positivity
    have hdb_ne : ((d / b : ℕ) : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod; exact hd_ne hprod.symm
    field_simp [hd_ne, hb_ne, hdb_ne, hbt_ne]
    linarith [hprod]
  set S_pairs := Dsq.sigma (fun d => d.divisors)
  let φ_emb : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.1 / p.2, p.2)
  have hinj : Set.InjOn φ_emb (S_pairs : Set (Σ _ : ℕ, ℕ)) := by
    intro p1 hp1 p2 hp2 heq
    have h1 := Finset.mem_sigma.mp hp1
    have h2 := Finset.mem_sigma.mp hp2
    have hb : p1.2 = p2.2 := congr_arg Prod.snd heq
    have hq : p1.1 / p1.2 = p2.1 / p2.2 := congr_arg Prod.fst heq
    have hd1 : p1.1 = (p1.1 / p1.2) * p1.2 := (Nat.div_mul_cancel (Nat.mem_divisors.mp h1.2).1).symm
    have hd2 : p2.1 = (p2.1 / p2.2) * p2.2 := (Nat.div_mul_cancel (Nat.mem_divisors.mp h2.2).1).symm
    have ha : p1.1 = p2.1 := by rw [hd1, hd2, hq, hb]
    cases p1; cases p2; simp only at ha hb; subst ha; subst hb; rfl
  have hsub : S_pairs.image φ_emb ⊆ (Finset.Icc 1 U) ×ˢ Dsq := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hmem, rfl⟩
    rcases p with ⟨d, b⟩
    rcases Finset.mem_sigma.mp hmem with ⟨hd, hb⟩
    rcases Finset.mem_filter.mp hd with ⟨hdIcc, hdW, hdsq⟩
    rcases Finset.mem_Icc.mp hdIcc with ⟨hd1, hdU⟩
    have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd1
    have hbd : b ∣ d := (Nat.mem_divisors.mp hb).1
    have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hbd hd_pos
    have hb_le : b ≤ d := Nat.le_of_dvd hd_pos hbd
    have hdb_pos : 1 ≤ d / b := Nat.div_pos hb_le hb_pos
    have hdb_le : d / b ≤ U := le_trans (Nat.div_le_self d b) hdU
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hdb_pos, hdb_le⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb_pos, le_trans hb_le hdU⟩,
      hdW.coprime_dvd_left hbd, hdsq.squarefree_of_dvd hbd⟩
  have hle : ∑ d ∈ Dsq, ∑ b ∈ d.divisors, (1 / ((d / b : ℕ) : ℝ)) * (1 / ((b : ℝ) * (b.totient : ℝ))) ≤
      (∑ a ∈ Finset.Icc 1 U, (1 : ℝ) / (a : ℝ)) *
      (∑ b ∈ Dsq, (1 : ℝ) / ((b : ℝ) * (b.totient : ℝ))) := by
    have hsig : ∑ d ∈ Dsq, ∑ b ∈ d.divisors, (1 / ((d / b : ℕ) : ℝ)) * (1 / ((b : ℝ) * (b.totient : ℝ))) =
        ∑ p ∈ S_pairs, (1 / ((p.1 / p.2 : ℕ) : ℝ)) * (1 / ((p.2 : ℝ) * (p.2.totient : ℝ))) :=
      Finset.sum_sigma' Dsq (fun d => d.divisors)
        (fun d b => (1 / ((d / b : ℕ) : ℝ)) * (1 / ((b : ℝ) * (b.totient : ℝ))))
    rw [hsig, Finset.sum_mul_sum, ← Finset.sum_product']
    have hsum_img : ∑ p ∈ S_pairs, (1 / ((p.1 / p.2 : ℕ) : ℝ)) * (1 / ((p.2 : ℝ) * (p.2.totient : ℝ))) =
        ∑ q ∈ S_pairs.image φ_emb, (1 / (q.1 : ℝ)) * (1 / ((q.2 : ℝ) * (q.2.totient : ℝ))) :=
      (Finset.sum_image (f := fun q : ℕ × ℕ => (1 / (q.1 : ℝ)) * (1 / ((q.2 : ℝ) * (q.2.totient : ℝ))))
        (fun p1 hp1 p2 hp2 h => hinj hp1 hp2 h)).symm
    rw [hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hsum_b : ∑ b ∈ Dsq, (1 : ℝ) / ((b : ℝ) * (b.totient : ℝ)) ≤ 3 := by
    have hsub_b : Dsq ⊆ Finset.Icc 1 U := Finset.filter_subset _ _
    have hterm : ∀ b ∈ Dsq, (1 : ℝ) / ((b : ℝ) * (b.totient : ℝ)) ≤ (1 : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ)) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbIcc, hbW, hbsq⟩
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hbIcc).1
      have hodd : ∀ p, p.Prime → p ∣ b → 3 ≤ p := by
        intro p hp hpb
        have hp2 : p ≠ 2 := by
          intro h2; subst h2
          have : 2 ∣ Nat.gcd b W := Nat.dvd_gcd hpb hW2
          rw [hbW.gcd_eq_one] at this; omega
        have := hp.two_le; omega
      have hsq_ge := odd_squarefree_totient_sq_ge hb1 hbsq hodd
      have hsqrt_le : Real.sqrt (b : ℝ) ≤ (b.totient : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        exact hsq_ge
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hsb_pos : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hb_pos
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hsqrt_le hb_pos.le)
    calc ∑ b ∈ Dsq, (1 : ℝ) / ((b : ℝ) * (b.totient : ℝ))
        ≤ ∑ b ∈ Dsq, (1 : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ)) := Finset.sum_le_sum hterm
      _ ≤ ∑ b ∈ Finset.Icc 1 U, (1 : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_b fun _ _ _ => by positivity
      _ = 1 + ∑ b ∈ Finset.Icc 2 U, (1 : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ)) := by
          have h1 : Finset.Icc 1 U = insert 1 (Finset.Icc 2 U) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp)]; norm_num
      _ ≤ 1 + 2 / Real.sqrt ((2 - 1 : ℕ) : ℝ) := by gcongr; exact sum_inv_mul_sqrt_tail 2 U le_rfl
      _ = 3 := by norm_num
  have hsum_a := sum_one_div_le_log_add_one U hU
  have hlog_nn : 0 ≤ Real.log (U : ℝ) + 1 := by linarith [Real.log_nonneg (by exact_mod_cast hU : (1 : ℝ) ≤ (U : ℝ))]
  rw [hrew]
  calc ∑ d ∈ Dsq, ∑ b ∈ d.divisors, (1 / ((d / b : ℕ) : ℝ)) * (1 / ((b : ℝ) * (b.totient : ℝ)))
      ≤ (∑ a ∈ Finset.Icc 1 U, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ Dsq, (1 : ℝ) / ((b : ℝ) * (b.totient : ℝ))) := hle
    _ ≤ (Real.log (U : ℝ) + 1) * 3 := mul_le_mul hsum_a hsum_b (Finset.sum_nonneg fun _ _ => by positivity) hlog_nn
    _ = 3 * (Real.log (U : ℝ) + 1) := by ring

/- Section 2: Finite Abel Summation & AP Indicator Bound -/

lemma abel_sum_Ioc_monotone_le {L R : ℕ} (hLR : L ≤ R) {w f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hwR_nn : 0 ≤ w R)
    (hw_nn : ∀ k ∈ Finset.Ioc L R, 0 ≤ w k)
    (hw_mono : ∀ a b, L < a → a ≤ b → b ≤ R → w a ≤ w b)
    (hF : ∀ t, t ≤ R → |∑ k ∈ Finset.Icc 1 t, f k| ≤ B) :
    |∑ k ∈ Finset.Ioc L R, w k * f k| ≤ 4 * w R * B := by
  let F : ℕ → ℝ := fun t => ∑ k ∈ Finset.Ioc L t, f k
  have hF_bd : ∀ t, L ≤ t → t ≤ R → |F t| ≤ 2 * B := by
    intro t hLt htR
    have hsplit : ∑ k ∈ Finset.Icc 1 t, f k = (∑ k ∈ Finset.Icc 1 L, f k) + F t := by
      have hu : Finset.Icc 1 t = Finset.Icc 1 L ∪ Finset.Ioc L t := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hd : Disjoint (Finset.Icc 1 L) (Finset.Ioc L t) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [hu, Finset.sum_union hd]
    have hFt : F t = (∑ k ∈ Finset.Icc 1 t, f k) - (∑ k ∈ Finset.Icc 1 L, f k) := by linarith
    rw [hFt]
    calc |(∑ k ∈ Finset.Icc 1 t, f k) - (∑ k ∈ Finset.Icc 1 L, f k)|
        ≤ |∑ k ∈ Finset.Icc 1 t, f k| + |∑ k ∈ Finset.Icc 1 L, f k| := abs_sub _ _
      _ ≤ B + B := add_le_add (hF t htR) (hF L hLR)
      _ = 2 * B := by ring
  by_cases hEq : L = R
  · subst hEq; simp; positivity
  · have hlt : L < R := by omega
    have hparts : ∀ m, L < m →
        ∑ k ∈ Finset.Ioc L m, w k * f k =
          w m * F m - ∑ k ∈ Finset.Ioo L m, (w (k + 1) - w k) * F k := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        have h1 : Finset.Ioc L (L + 1) = {L + 1} := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        have h2 : Finset.Ioo L (L + 1) = ∅ := by
          ext k; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
        simp [F, h1, h2]
      | succ j hj ih =>
        have hIoc : Finset.Ioc L (j + 1) = insert (j + 1) (Finset.Ioc L j) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hIoo : Finset.Ioo L (j + 1) = insert j (Finset.Ioo L j) := by
          ext k; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
        have hnot1 : j + 1 ∉ Finset.Ioc L j := by simp only [Finset.mem_Ioc]; omega
        have hnot2 : j ∉ Finset.Ioo L j := by simp only [Finset.mem_Ioo]; omega
        have hF_step : F (j + 1) = F j + f (j + 1) := by
          dsimp only [F]; rw [hIoc, Finset.sum_insert hnot1]; ring
        rw [hIoc, Finset.sum_insert hnot1, hIoo, Finset.sum_insert hnot2, ih, hF_step]; ring
    rw [hparts R hlt]
    have htele : ∑ k ∈ Finset.Ioo L R, (w (k + 1) - w k) = w R - w (L + 1) := by
      have hIoo : Finset.Ioo L R = Finset.Ico (L + 1) R := by
        ext k; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
      rw [hIoo]
      have := sum_Ico_telescope (fun k => -w k) (show L + 1 ≤ R by omega)
      have heq : ∑ k ∈ Finset.Ico (L + 1) R, (w (k + 1) - w k) =
          ∑ k ∈ Finset.Ico (L + 1) R, (-w k - -w (k + 1)) := by
        apply Finset.sum_congr rfl; intro k _; ring
      rw [heq, this]; ring
    have hsum_bd : |∑ k ∈ Finset.Ioo L R, (w (k + 1) - w k) * F k| ≤ (w R - w (L + 1)) * (2 * B) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.Ioo L R, |(w (k + 1) - w k) * F k|
          ≤ ∑ k ∈ Finset.Ioo L R, (w (k + 1) - w k) * (2 * B) := by
            apply Finset.sum_le_sum; intro k hk
            rcases Finset.mem_Ioo.mp hk with ⟨hLk, hkR⟩
            have hdiff_nn : 0 ≤ w (k + 1) - w k := sub_nonneg.mpr (hw_mono k (k + 1) hLk (Nat.le_succ k) (by omega))
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_left (hF_bd k (by omega) (by omega)) hdiff_nn
        _ = (∑ k ∈ Finset.Ioo L R, (w (k + 1) - w k)) * (2 * B) := (Finset.sum_mul _ _ _).symm
        _ = (w R - w (L + 1)) * (2 * B) := by rw [htele]
    have hwL1_nn : 0 ≤ w (L + 1) := hw_nn (L + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
    calc |w R * F R - ∑ k ∈ Finset.Ioo L R, (w (k + 1) - w k) * F k|
        ≤ |w R * F R| + |∑ k ∈ Finset.Ioo L R, (w (k + 1) - w k) * F k| := abs_sub _ _
      _ = w R * |F R| + |∑ k ∈ Finset.Ioo L R, (w (k + 1) - w k) * F k| := by rw [abs_mul, abs_of_nonneg hwR_nn]
      _ ≤ w R * (2 * B) + (w R - w (L + 1)) * (2 * B) :=
          add_le_add (mul_le_mul_of_nonneg_left (hF_bd R hLR le_rfl) hwR_nn) hsum_bd
      _ ≤ 4 * w R * B := by nlinarith

lemma abel_sum_Ioc_antitone_le {L R : ℕ} (hLR : L ≤ R) {w f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw_nn : ∀ k ∈ Finset.Ioc L R, 0 ≤ w k)
    (hw_anti : ∀ a b, L < a → a ≤ b → b ≤ R → w b ≤ w a)
    (hF : ∀ t, L ≤ t → t ≤ R → |∑ k ∈ Finset.Ioc L t, f k| ≤ B) :
    |∑ k ∈ Finset.Ioc L R, w k * f k| ≤ 2 * (if L < R then w (L + 1) else 0) * B := by
  by_cases hlt : L < R
  · simp only [hlt, ↓reduceIte]
    let F : ℕ → ℝ := fun t => ∑ k ∈ Finset.Ioc L t, f k
    have hparts : ∀ m, L < m →
        ∑ k ∈ Finset.Ioc L m, w k * f k =
          w m * F m + ∑ k ∈ Finset.Ioo L m, (w k - w (k + 1)) * F k := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        have h1 : Finset.Ioc L (L + 1) = {L + 1} := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        have h2 : Finset.Ioo L (L + 1) = ∅ := by
          ext k; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
        simp [F, h1, h2]
      | succ j hj ih =>
        have hIoc : Finset.Ioc L (j + 1) = insert (j + 1) (Finset.Ioc L j) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hIoo : Finset.Ioo L (j + 1) = insert j (Finset.Ioo L j) := by
          ext k; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
        have hnot1 : j + 1 ∉ Finset.Ioc L j := by simp only [Finset.mem_Ioc]; omega
        have hnot2 : j ∉ Finset.Ioo L j := by simp only [Finset.mem_Ioo]; omega
        have hF_step : F (j + 1) = F j + f (j + 1) := by
          dsimp only [F]; rw [hIoc, Finset.sum_insert hnot1]; ring
        rw [hIoc, Finset.sum_insert hnot1, hIoo, Finset.sum_insert hnot2, ih, hF_step]; ring
    rw [hparts R hlt]
    have htele : ∑ k ∈ Finset.Ioo L R, (w k - w (k + 1)) = w (L + 1) - w R := by
      have hIoo : Finset.Ioo L R = Finset.Ico (L + 1) R := by
        ext k; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
      rw [hIoo]; exact sum_Ico_telescope w (by omega)
    have hwR_nn : 0 ≤ w R := hw_nn R (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩)
    have hsum_bd : |∑ k ∈ Finset.Ioo L R, (w k - w (k + 1)) * F k| ≤ (w (L + 1) - w R) * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.Ioo L R, |(w k - w (k + 1)) * F k|
          ≤ ∑ k ∈ Finset.Ioo L R, (w k - w (k + 1)) * B := by
            apply Finset.sum_le_sum; intro k hk
            rcases Finset.mem_Ioo.mp hk with ⟨hLk, hkR⟩
            have hdiff_nn : 0 ≤ w k - w (k + 1) := sub_nonneg.mpr (hw_anti k (k + 1) hLk (Nat.le_succ k) (by omega))
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_left (hF k (by omega) (by omega)) hdiff_nn
        _ = (∑ k ∈ Finset.Ioo L R, (w k - w (k + 1))) * B := (Finset.sum_mul _ _ _).symm
        _ = (w (L + 1) - w R) * B := by rw [htele]
    calc |w R * F R + ∑ k ∈ Finset.Ioo L R, (w k - w (k + 1)) * F k|
        ≤ |w R * F R| + |∑ k ∈ Finset.Ioo L R, (w k - w (k + 1)) * F k| := abs_add_le _ _
      _ = w R * |F R| + |∑ k ∈ Finset.Ioo L R, (w k - w (k + 1)) * F k| := by rw [abs_mul, abs_of_nonneg hwR_nn]
      _ ≤ w R * B + (w (L + 1) - w R) * B :=
          add_le_add (mul_le_mul_of_nonneg_left (hF R hLR le_rfl) hwR_nn) hsum_bd
      _ = w (L + 1) * B := by ring
      _ ≤ 2 * w (L + 1) * B := by
          have hwL1_nn : 0 ≤ w (L + 1) := hw_nn (L + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
          nlinarith
  · have hEq : L = R := by omega
    subst hEq; simp

lemma ap_indicator_sum_sub_div_le (q : ℕ) (hq : 1 ≤ q) (a : ZMod q) (t : ℕ) :
    |∑ n ∈ Finset.Icc 1 t, ((if (n : ZMod q) = a then (1 : ℝ) else 0) - 1 / (q : ℝ))| ≤ 1 := by
  have : NeZero q := ⟨by omega⟩
  have hblock : ∀ k : ℕ, ∑ n ∈ Finset.Ioc (k * q) ((k + 1) * q),
      (if (n : ZMod q) = a then (1 : ℝ) else 0) = 1 := by
    intro k
    have hcard : ((Finset.Ioc (k * q) ((k + 1) * q)).filter (fun n : ℕ => (n : ZMod q) = a)).card = 1 := by
      let r0 : ℕ := if a.val = 0 then q else a.val
      have hr0_mem : k * q + r0 ∈ (Finset.Ioc (k * q) ((k + 1) * q)).filter (fun n : ℕ => (n : ZMod q) = a) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
        · dsimp only [r0]; split_ifs with h0 <;> omega
        · have hv := ZMod.val_lt a
          dsimp only [r0]; split_ifs with h0 <;> nlinarith
        · push_cast
          rw [ZMod.natCast_self, mul_zero, zero_add]
          dsimp only [r0]
          split_ifs with h0
          · rw [ZMod.natCast_self]
            exact ((ZMod.val_eq_zero a).mp h0).symm
          · exact ZMod.natCast_zmod_val a
      rw [Finset.card_eq_one]
      refine ⟨k * q + r0, Finset.eq_singleton_iff_unique_mem.mpr ⟨hr0_mem, ?_⟩⟩
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIoc, hna⟩
      rcases Finset.mem_Ioc.mp hnIoc with ⟨hnlo, hnhi⟩
      have hn_eq : ((n - k * q : ℕ) : ZMod q) = a := by
        have h1 : (n - k * q) + k * q = n := Nat.sub_add_cancel (by omega)
        have h2 : ((n - k * q : ℕ) : ZMod q) + ((k * q : ℕ) : ZMod q) = (n : ZMod q) := by
          rw [← Nat.cast_add, h1]
        rw [Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at h2
        rw [h2, hna]
      have hd_lo : 1 ≤ n - k * q := by omega
      have hd_hi : n - k * q ≤ q := by
        have : (k + 1) * q = k * q + q := by ring
        omega
      by_cases hdq : n - k * q = q
      · have ha0 : a = 0 := by rw [← hn_eq, hdq, ZMod.natCast_self]
        have hr0 : r0 = q := by simp [r0, ha0]
        omega
      · have hd_lt : n - k * q < q := by omega
        have hv : a.val = n - k * q := by
          rw [← hn_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt]
        have hr0 : r0 = n - k * q := by
          dsimp only [r0]; rw [if_neg (by omega)]; exact hv
        omega
    rw [Finset.sum_boole, hcard]; norm_num
  have hrem_le : ∀ m r : ℕ, r < q →
      (∑ n ∈ Finset.Ioc (m * q) (m * q + r), (if (n : ZMod q) = a then (1 : ℝ) else 0)) ≤ 1 := by
    intro m r hr
    have hsub : Finset.Ioc (m * q) (m * q + r) ⊆ Finset.Ioc (m * q) ((m + 1) * q) := by
      intro x hx; simp only [Finset.mem_Ioc] at hx ⊢; constructor <;> nlinarith
    calc ∑ n ∈ Finset.Ioc (m * q) (m * q + r), (if (n : ZMod q) = a then (1 : ℝ) else 0)
        ≤ ∑ n ∈ Finset.Ioc (m * q) ((m + 1) * q), (if (n : ZMod q) = a then (1 : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> norm_num
      _ = 1 := hblock m
  have hfull : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 (m * q),
      (if (n : ZMod q) = a then (1 : ℝ) else 0) = (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hu : Finset.Icc 1 ((k + 1) * q) = Finset.Icc 1 (k * q) ∪ Finset.Ioc (k * q) ((k + 1) * q) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        have : k * q ≤ (k + 1) * q := by nlinarith
        omega
      have hd : Disjoint (Finset.Icc 1 (k * q)) (Finset.Ioc (k * q) ((k + 1) * q)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [hu, Finset.sum_union hd, ih, hblock k]; push_cast; ring
  set m := t / q
  set r := t % q
  have htm : t = m * q + r := by
    have := Nat.div_add_mod t q
    rw [mul_comm] at this; exact this.symm
  have hrq : r < q := Nat.mod_lt t (by omega)
  have hu : Finset.Icc 1 t = Finset.Icc 1 (m * q) ∪ Finset.Ioc (m * q) (m * q + r) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hd : Disjoint (Finset.Icc 1 (m * q)) (Finset.Ioc (m * q) (m * q + r)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hu, Finset.sum_union hd, hfull m]
  have hrem_nn : 0 ≤ ∑ n ∈ Finset.Ioc (m * q) (m * q + r), (if (n : ZMod q) = a then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hrem_hi := hrem_le m r hrq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have ht_div : (t : ℝ) * (1 / (q : ℝ)) = (m : ℝ) + (r : ℝ) / (q : ℝ) := by
    have : (t : ℝ) = (m : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast htm
    rw [this]; field_simp [hq_pos.ne']
  have hr_nn : 0 ≤ (r : ℝ) / (q : ℝ) := by positivity
  have hr_le : (r : ℝ) / (q : ℝ) ≤ 1 := by
    rw [div_le_one hq_pos]; exact_mod_cast hrq.le
  rw [ht_div, abs_le]; constructor <;> linarith

/- Section 3: Smooth Numbers & Coprime Möbius Sums -/

lemma smooth_sum_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {α : ℝ} (hα : 0 < α) (X : ℕ) :
    ∑ r ∈ (Finset.Icc 1 X).filter (fun r => ∀ p, p.Prime → p ∣ r → p ∈ P), ((r : ℝ) ^ α)⁻¹ ≤
      ∏ p ∈ P, (1 - ((p : ℝ) ^ α)⁻¹)⁻¹ := by
  induction P using Finset.induction_on with
  | empty =>
    have hsub : (Finset.Icc 1 X).filter (fun r => ∀ p, p.Prime → p ∣ r → p ∈ (∅ : Finset ℕ)) ⊆ {1} := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrIcc, hrf⟩
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrIcc).1
      rw [Finset.mem_singleton]
      by_contra hne
      have hp := Nat.minFac_prime (by omega : r ≠ 1)
      exact Finset.notMem_empty _ (hrf r.minFac hp (Nat.minFac_dvd r))
    calc ∑ r ∈ (Finset.Icc 1 X).filter (fun r => ∀ p, p.Prime → p ∣ r → p ∈ (∅ : Finset ℕ)), ((r : ℝ) ^ α)⁻¹
        ≤ ∑ r ∈ ({1} : Finset ℕ), ((r : ℝ) ^ α)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (1 - ((p : ℝ) ^ α)⁻¹)⁻¹ := by simp
  | @insert p Q hpQ ih =>
    have hp_prime : p.Prime := hP p (Finset.mem_insert_self p Q)
    have hQ : ∀ q ∈ Q, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have ihQ := ih hQ
    set S_PQ := (Finset.Icc 1 X).filter (fun r => ∀ q, q.Prime → q ∣ r → q ∈ insert p Q)
    set S_Q := (Finset.Icc 1 X).filter (fun r => ∀ q, q.Prime → q ∣ r → q ∈ Q)
    let ψ : ℕ × ℕ → ℕ := fun x => p ^ x.1 * x.2
    have hsurj : S_PQ ⊆ ((Finset.range (X + 1)) ×ˢ S_Q).image ψ := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrIcc, hrf⟩
      rcases Finset.mem_Icc.mp hrIcc with ⟨hr1, hrX⟩
      set k := r.factorization p
      set r' := r / p ^ k
      have hpk_dvd : p ^ k ∣ r := Nat.ordProj_dvd r p
      have hr_eq : p ^ k * r' = r := Nat.mul_div_cancel' hpk_dvd
      have hr'_pos : 1 ≤ r' := by
        rcases Nat.eq_zero_or_pos r' with h0 | hpos
        · rw [h0, mul_zero] at hr_eq; omega
        · exact hpos
      have hr'_le : r' ≤ X := le_trans (Nat.div_le_self r (p ^ k)) hrX
      have hk_le : k ≤ X := by
        have h2k : k < 2 ^ k := Nat.lt_two_pow_self
        have hpk : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_prime.two_le k
        have hpk_le : p ^ k ≤ r := Nat.le_of_dvd (by omega) hpk_dvd
        omega
      have hr'_not_p : ¬ p ∣ r' := by
        intro hpr'
        have hpk1 : p ^ (k + 1) ∣ r := by
          rw [pow_succ, ← hr_eq]; exact mul_dvd_mul_left (p ^ k) hpr'
        have hle := (hp_prime.pow_dvd_iff_le_factorization (by omega)).mp hpk1
        omega
      have hr'_mem : r' ∈ S_Q := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr'_pos, hr'_le⟩, fun q hq hqr' => ?_⟩
        have hq_mem := hrf q hq (dvd_trans hqr' (by rw [← hr_eq]; exact dvd_mul_left r' (p ^ k)))
        rcases Finset.mem_insert.mp hq_mem with rfl | hqQ
        · exact absurd hqr' hr'_not_p
        · exact hqQ
      exact Finset.mem_image.mpr ⟨(k, r'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hr'_mem⟩, hr_eq⟩
    have hmul_sum : ∑ x ∈ (Finset.range (X + 1)) ×ˢ S_Q, ((ψ x : ℝ) ^ α)⁻¹ =
        (∑ k ∈ Finset.range (X + 1), (((p : ℝ) ^ α)⁻¹) ^ k) * (∑ r' ∈ S_Q, ((r' : ℝ) ^ α)⁻¹) := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r' _ => ?_
      simp only [ψ, Nat.cast_mul, Nat.cast_pow]
      rw [Real.mul_rpow (by positivity) (by positivity), mul_inv,
        ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) α,
        Real.rpow_mul (by positivity), Real.rpow_natCast, inv_pow]
    set q : ℝ := ((p : ℝ) ^ α)⁻¹
    have hq_lt1 : q < 1 := by
      rw [inv_lt_one_iff₀]; right
      exact Real.one_lt_rpow (by exact_mod_cast hp_prime.one_lt) hα
    have hq_nn : 0 ≤ q := by positivity
    have h1q_pos : 0 < 1 - q := by linarith
    have hgeom : ∑ k ∈ Finset.range (X + 1), q ^ k ≤ (1 - q)⁻¹ := by
      rw [geom_sum_eq (ne_of_lt hq_lt1)]
      have hflip : (q ^ (X + 1) - 1) / (q - 1) = (1 - q ^ (X + 1)) / (1 - q) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hflip, div_eq_mul_inv]
      have h2 : 0 ≤ q ^ (X + 1) := pow_nonneg hq_nn _
      exact mul_le_of_le_one_left (inv_nonneg.mpr h1q_pos.le) (by linarith)
    rw [Finset.prod_insert hpQ]
    calc ∑ r ∈ S_PQ, ((r : ℝ) ^ α)⁻¹
        ≤ ∑ r ∈ ((Finset.range (X + 1)) ×ˢ S_Q).image ψ, ((r : ℝ) ^ α)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsurj fun _ _ _ => by positivity
      _ ≤ ∑ x ∈ (Finset.range (X + 1)) ×ˢ S_Q, ((ψ x : ℝ) ^ α)⁻¹ :=
          Finset.sum_image_le_of_nonneg fun _ _ => by positivity
      _ = (∑ k ∈ Finset.range (X + 1), q ^ k) * (∑ r' ∈ S_Q, ((r' : ℝ) ^ α)⁻¹) := hmul_sum
      _ ≤ (1 - q)⁻¹ * ∏ r ∈ Q, (1 - ((r : ℝ) ^ α)⁻¹)⁻¹ :=
          mul_le_mul hgeom ihQ (Finset.sum_nonneg fun _ _ => by positivity) (inv_nonneg.mpr h1q_pos.le)

lemma prod_inv_one_sub_inv_eq_div_totient (M : ℕ) (hM : 1 ≤ M) :
    ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ = (M : ℝ) / (M.totient : ℝ) := by
  have htot := Nat.totient_eq_mul_prod_factors M
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  have hMt_ne : (M.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  have hreal : (M.totient : ℝ) = (M : ℝ) * ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq : ((M.totient : ℚ) : ℝ) = (((M : ℚ) * ∏ p ∈ M.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
      exact_mod_cast htot
    simpa [Rat.cast_prod] using hq
  rw [Finset.prod_inv_distrib]
  have hprod_eq : ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) = (M.totient : ℝ) / (M : ℝ) :=
    eq_div_of_mul_eq hM_ne (by linarith [hreal])
  rw [hprod_eq, inv_div]

lemma sum_moebius_div_coprime_eq (M X : ℕ) (hM : 1 ≤ M) :
    ∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a M), (μ a : ℝ) / (a : ℝ) =
      ∑ r ∈ (Finset.Icc 1 X).filter (fun r => ∀ p, p.Prime → p ∣ r → p ∣ M),
        (1 / (r : ℝ)) * (∑ n ∈ Finset.Icc 1 (X / r), (μ n : ℝ) / (n : ℝ)) := by
  set R_M := (Finset.Icc 1 X).filter (fun r => ∀ p, p.Prime → p ∣ r → p ∣ M)
  have hrhs : ∑ r ∈ R_M, (1 / (r : ℝ)) * (∑ n ∈ Finset.Icc 1 (X / r), (μ n : ℝ) / (n : ℝ)) =
      ∑ k ∈ Finset.Icc 1 X, (1 / (k : ℝ)) *
        ∑ r ∈ k.divisors.filter (fun r => ∀ p, p.Prime → p ∣ r → p ∣ M), (μ (k / r) : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma' R_M (fun r => Finset.Icc 1 (X / r)) (fun r n => (1 / (r : ℝ)) * ((μ n : ℝ) / (n : ℝ)))]
    rw [Finset.sum_sigma' (Finset.Icc 1 X) (fun k => k.divisors.filter (fun r => ∀ p, p.Prime → p ∣ r → p ∣ M))
        (fun k r => (1 / (k : ℝ)) * (μ (k / r) : ℝ))]
    refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨r, n⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hr, hn⟩
      rcases Finset.mem_filter.mp hr with ⟨hrIcc, hrM⟩
      rcases Finset.mem_Icc.mp hrIcc with ⟨hr1, hrX⟩
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnX⟩
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
      have hrn_pos : 1 ≤ r * n := by nlinarith
      have hrn_le : r * n ≤ X := (mul_comm r n).trans_le ((Nat.le_div_iff_mul_le hr_pos).mp hnX)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hrn_pos, hrn_le⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right r n, by linarith⟩, hrM⟩
    · intro ⟨r1, n1⟩ hp1 ⟨r2, n2⟩ hp2 heq
      have hr1 : 1 ≤ r1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp1).1).1).1
      have h1 : r1 = r2 := by simpa using congr_arg Sigma.snd heq
      subst h1
      have h2 : r1 * n1 = r1 * n2 := by simpa using congr_arg Sigma.fst heq
      have h3 : n1 = n2 := Nat.eq_of_mul_eq_mul_left (by omega) h2
      subst h3; rfl
    · intro ⟨k, r⟩ hkr
      rcases Finset.mem_sigma.mp hkr with ⟨hkIcc, hrdiv⟩
      rcases Finset.mem_Icc.mp hkIcc with ⟨hk1, hkX⟩
      rcases Finset.mem_filter.mp hrdiv with ⟨hrd, hrM⟩
      have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
      have hrk : r ∣ k := (Nat.mem_divisors.mp hrd).1
      have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hrk hk_pos
      have hrX : r ≤ X := le_trans (Nat.le_of_dvd hk_pos hrk) hkX
      have hkr_pos : 1 ≤ k / r := Nat.div_pos (Nat.le_of_dvd hk_pos hrk) hr1
      have hkr_le : k / r ≤ X / r := Nat.div_le_div_right hkX
      refine ⟨⟨r, k / r⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrX⟩, hrM⟩,
        Finset.mem_Icc.mpr ⟨hkr_pos, hkr_le⟩⟩, ?_⟩
      ext
      · exact Nat.mul_div_cancel' hrk
      · rfl
    · intro ⟨r, n⟩ hp
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).1).1
      simp only [Nat.mul_div_cancel_left n (by omega : 0 < r), Nat.cast_mul]; ring
  rw [hrhs, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  set P_M := k.primeFactors.filter (· ∣ M)
  set r₀ := ∏ p ∈ P_M, p ^ (k.factorization p)
  have hr₀_dvd : r₀ ∣ k := by
    have hfact := Nat.prod_factorization_pow_eq_self (by omega : k ≠ 0)
    rw [← hfact]
    have hsub : P_M ⊆ k.factorization.support := by
      intro p hp; rw [Nat.support_factorization]; exact (Finset.mem_filter.mp hp).1
    exact Finset.prod_dvd_prod_of_subset P_M k.factorization.support (fun p => p ^ k.factorization p) hsub
  have hr₀_pos : 1 ≤ r₀ := Nat.pos_of_dvd_of_pos hr₀_dvd (by omega)
  set a := k / r₀
  have hka : k = r₀ * a := (Nat.mul_div_cancel' hr₀_dvd).symm
  have ha_pos : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd (by omega) hr₀_dvd) (by omega)
  have hr₀_smooth : ∀ p, p.Prime → p ∣ r₀ → p ∣ M := by
    intro p hp hpr₀
    rcases (hp.prime.dvd_finsetProd_iff _).mp hpr₀ with ⟨q, hq, hpq⟩
    have hq_mem := Finset.mem_filter.mp hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow hpq)
    subst hpeq; exact hq_mem.2
  have ha_cop_M : Nat.Coprime a M := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd a M).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpa : p ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left a M)
    have hpM : p ∣ M := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right a M)
    have hpk : p ∣ k := by rw [hka]; exact dvd_mul_of_dvd_right hpa r₀
    have hpPM : p ∈ P_M := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpk, by omega⟩, hpM⟩
    have hppow : p ^ (k.factorization p) ∣ r₀ := Finset.dvd_prod_of_mem _ hpPM
    have hppow1 : p ^ (k.factorization p + 1) ∣ k := by
      rw [pow_succ]; nth_rw 2 [hka]; exact mul_dvd_mul hppow hpa
    have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hppow1
    omega
  have hr₀_cop_a : Nat.Coprime r₀ a := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd r₀ a).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpM : p ∣ M := hr₀_smooth p hp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left r₀ a))
    have hpa : p ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right r₀ a)
    have h1 : p ∣ Nat.gcd a M := Nat.dvd_gcd hpa hpM
    rw [ha_cop_M.gcd_eq_one] at h1; exact hp.not_dvd_one h1
  have hdiv_eq : k.divisors.filter (fun r => ∀ p, p.Prime → p ∣ r → p ∣ M) = r₀.divisors := by
    ext r
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hrk, _⟩, hrM⟩
      refine ⟨?_, by omega⟩
      have hrcop_a : Nat.Coprime r a := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        set p := (Nat.gcd r a).minFac
        have hp : p.Prime := Nat.minFac_prime hne
        have hpM : p ∣ M := hrM p hp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left r a))
        have hpa : p ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right r a)
        have h1 : p ∣ Nat.gcd a M := Nat.dvd_gcd hpa hpM
        rw [ha_cop_M.gcd_eq_one] at h1; exact hp.not_dvd_one h1
      rw [hka] at hrk
      exact hrcop_a.dvd_of_dvd_mul_right hrk
    · rintro ⟨hrr₀, _⟩
      exact ⟨⟨dvd_trans hrr₀ hr₀_dvd, by omega⟩, fun p hp hpr => hr₀_smooth p hp (dvd_trans hpr hrr₀)⟩
  rw [hdiv_eq]
  have hsum_mu : ∑ r ∈ r₀.divisors, (μ (k / r) : ℝ) = (μ a : ℝ) * ∑ d ∈ r₀.divisors, (μ d : ℝ) := by
    rw [Finset.mul_sum]
    have hbij : ∑ r ∈ r₀.divisors, (μ (k / r) : ℝ) = ∑ d ∈ r₀.divisors, (μ (d * a) : ℝ) := by
      refine Finset.sum_bij (fun r _ => r₀ / r) ?_ ?_ ?_ ?_
      · intro r hr
        have hrr₀ : r ∣ r₀ := (Nat.mem_divisors.mp hr).1
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hrr₀, by omega⟩
      · intro r1 hr1 r2 hr2 h
        have h1 := Nat.div_mul_cancel (Nat.mem_divisors.mp hr1).1
        have h2 := Nat.div_mul_cancel (Nat.mem_divisors.mp hr2).1
        have hd_pos : 0 < r₀ / r1 := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hr1).1)
          (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hr1).1 (by omega))
        have hmul : (r₀ / r1) * r1 = (r₀ / r1) * r2 := by
          calc (r₀ / r1) * r1 = r₀ := h1
            _ = (r₀ / r2) * r2 := h2.symm
            _ = (r₀ / r1) * r2 := by rw [h]
        exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
      · intro d hd
        have hdr₀ : d ∣ r₀ := (Nat.mem_divisors.mp hd).1
        refine ⟨r₀ / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdr₀, by omega⟩, ?_⟩
        exact Nat.div_div_self hdr₀ (by omega)
      · intro r hr
        have hrr₀ : r ∣ r₀ := (Nat.mem_divisors.mp hr).1
        rw [hka, Nat.mul_div_right_comm hrr₀]
    rw [hbij]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hda : Nat.Coprime d a := hr₀_cop_a.coprime_dvd_left (Nat.mem_divisors.mp hd).1
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hda, Int.cast_mul, mul_comm]
  rw [hsum_mu, sum_divisors_moebius r₀ hr₀_pos]
  by_cases hr₀1 : r₀ = 1
  · have hka1 : a = k := by rw [hr₀1, one_mul] at hka; exact hka.symm
    have hk_cop : Nat.Coprime k M := by rwa [← hka1]
    rw [if_pos hk_cop, if_pos hr₀1, hka1]; ring
  · have hk_not_cop : ¬ Nat.Coprime k M := by
      intro hcop
      set p := r₀.minFac
      have hp : p.Prime := Nat.minFac_prime hr₀1
      have hpk : p ∣ k := dvd_trans (Nat.minFac_dvd r₀) hr₀_dvd
      have hpM : p ∣ M := hr₀_smooth p hp (Nat.minFac_dvd r₀)
      have h1 : p ∣ Nat.gcd k M := Nat.dvd_gcd hpk hpM
      rw [hcop.gcd_eq_one] at h1; exact hp.not_dvd_one h1
    simp [hr₀1, hk_not_cop]

lemma sum_moebius_div_coprime_bound {C_μ : ℝ} (hCμ : 0 < C_μ)
    (hMu : ∀ N : ℕ, 8 ≤ N → |∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ)| ≤ C_μ / (Real.log (N : ℝ)) ^ 9)
    {W b X : ℕ} (hW : 1 ≤ W) (hb : 1 ≤ b) (hX : 64 ≤ X)
    (hb_p : ∀ p, p.Prime → p ∣ b → 5 ≤ p) :
    let M := b * W
    let C_W := ∏ p ∈ W.primeFactors, (1 - ((p : ℝ) ^ ((1 / 2 : ℝ)))⁻¹)⁻¹
    |∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a M), (μ a : ℝ) / (a : ℝ)| ≤
      ((M : ℝ) / (M.totient : ℝ)) * (C_μ * 3 ^ 9 / (Real.log (X : ℝ)) ^ 9) +
      C_W * (b : ℝ) * (Real.log (X : ℝ) + 1) / Real.sqrt (Nat.sqrt X : ℝ) := by
  intro M C_W
  have hM : 1 ≤ M := by dsimp only [M]; nlinarith
  rw [sum_moebius_div_coprime_eq M X hM]
  set R_M := (Finset.Icc 1 X).filter (fun r => ∀ p, p.Prime → p ∣ r → p ∣ M)
  set Y := Nat.sqrt X
  have hY8 : 8 ≤ Y := Nat.le_sqrt.mpr (by omega : 8 * 8 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  rw [← Finset.sum_filter_add_sum_filter_not R_M (· ≤ Y)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hlogY : (1 / 3 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
      have hX_le : (X : ℝ) ≤ (Y : ℝ) ^ 3 := by
        have h1 : X < (Y + 1) * (Y + 1) := Nat.lt_succ_sqrt X
        have h2 : (Y + 1) * (Y + 1) ≤ Y * Y * Y := by nlinarith
        have h3 : X ≤ Y ^ 3 := by
          have : Y * Y * Y = Y ^ 3 := by ring
          omega
        exact_mod_cast h3
      have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
      have := Real.log_le_log hX_pos hX_le
      rw [Real.log_pow] at this; push_cast at this
      linarith
    have hterm : ∀ r ∈ R_M.filter (· ≤ Y),
        |(1 / (r : ℝ)) * ∑ n ∈ Finset.Icc 1 (X / r), (μ n : ℝ) / (n : ℝ)| ≤
          ((r : ℝ) ^ (1 : ℝ))⁻¹ * (C_μ * 3 ^ 9 / (Real.log (X : ℝ)) ^ 9) := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrR, hrY⟩
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrR).1).1
      have hXr_ge_Y : Y ≤ X / r := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        calc Y * r ≤ Y * Y := Nat.mul_le_mul_left Y hrY
          _ ≤ X := Nat.sqrt_le X
      have hXr8 : 8 ≤ X / r := le_trans hY8 hXr_ge_Y
      have hlog_ge : (1 / 3 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((X / r : ℕ) : ℝ) :=
        hlogY.trans (Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) (by exact_mod_cast hXr_ge_Y))
      have hpow : ((1 / 3 : ℝ) * Real.log (X : ℝ)) ^ 9 ≤ (Real.log ((X / r : ℕ) : ℝ)) ^ 9 :=
        pow_le_pow_left₀ (by positivity) hlog_ge 9
      have hbd : |∑ n ∈ Finset.Icc 1 (X / r), (μ n : ℝ) / (n : ℝ)| ≤ C_μ * 3 ^ 9 / (Real.log (X : ℝ)) ^ 9 := by
        calc |∑ n ∈ Finset.Icc 1 (X / r), (μ n : ℝ) / (n : ℝ)|
            ≤ C_μ / (Real.log ((X / r : ℕ) : ℝ)) ^ 9 := hMu (X / r) hXr8
          _ ≤ C_μ / (((1 / 3 : ℝ) * Real.log (X : ℝ)) ^ 9) :=
              div_le_div_of_nonneg_left hCμ.le (by positivity) hpow
          _ = C_μ * 3 ^ 9 / (Real.log (X : ℝ)) ^ 9 := by ring
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (r : ℝ)), Real.rpow_one, ← one_div]
      exact mul_le_mul_of_nonneg_left hbd (by positivity)
    have hR_sub : R_M.filter (· ≤ Y) ⊆ (Finset.Icc 1 X).filter (fun r => ∀ p, p.Prime → p ∣ r → p ∈ M.primeFactors) := by
      intro r hr
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hr).1 with ⟨hrIcc, hrM⟩
      exact Finset.mem_filter.mpr ⟨hrIcc, fun p hp hpr => Nat.mem_primeFactors.mpr ⟨hp, hrM p hp hpr, by omega⟩⟩
    have hsm := smooth_sum_le M.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) zero_lt_one X
    have hsm_eq : ∏ p ∈ M.primeFactors, (1 - ((p : ℝ) ^ (1 : ℝ))⁻¹)⁻¹ = (M : ℝ) / (M.totient : ℝ) := by
      simp_rw [Real.rpow_one]; exact prod_inv_one_sub_inv_eq_div_totient M hM
    calc ∑ r ∈ R_M.filter (· ≤ Y), |(1 / (r : ℝ)) * ∑ n ∈ Finset.Icc 1 (X / r), (μ n : ℝ) / (n : ℝ)|
        ≤ ∑ r ∈ R_M.filter (· ≤ Y), ((r : ℝ) ^ (1 : ℝ))⁻¹ * (C_μ * 3 ^ 9 / (Real.log (X : ℝ)) ^ 9) :=
          Finset.sum_le_sum hterm
      _ = (∑ r ∈ R_M.filter (· ≤ Y), ((r : ℝ) ^ (1 : ℝ))⁻¹) * (C_μ * 3 ^ 9 / (Real.log (X : ℝ)) ^ 9) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ r ∈ (Finset.Icc 1 X).filter (fun r => ∀ p, p.Prime → p ∣ r → p ∈ M.primeFactors), ((r : ℝ) ^ (1 : ℝ))⁻¹) *
            (C_μ * 3 ^ 9 / (Real.log (X : ℝ)) ^ 9) := by
          gcongr
      _ ≤ ((M : ℝ) / (M.totient : ℝ)) * (C_μ * 3 ^ 9 / (Real.log (X : ℝ)) ^ 9) := by
          rw [← hsm_eq]; gcongr
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
    have hsY_pos : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr hY_pos
    have hterm : ∀ r ∈ R_M.filter (fun r => ¬ r ≤ Y),
        |(1 / (r : ℝ)) * ∑ n ∈ Finset.Icc 1 (X / r), (μ n : ℝ) / (n : ℝ)| ≤
          ((r : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((Real.log (X : ℝ) + 1) / Real.sqrt (Y : ℝ)) := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrR, hrY⟩
      push Not at hrY
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hrR).1 with ⟨hr1, hrX⟩
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have hXr_pos : 1 ≤ X / r := Nat.div_pos hrX (by omega)
      have htriv : |∑ n ∈ Finset.Icc 1 (X / r), (μ n : ℝ) / (n : ℝ)| ≤ Real.log (X : ℝ) + 1 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ n ∈ Finset.Icc 1 (X / r), |(μ n : ℝ) / (n : ℝ)|
            ≤ ∑ n ∈ Finset.Icc 1 (X / r), (1 : ℝ) / (n : ℝ) := by
              apply Finset.sum_le_sum; intro n hn
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by have := (Finset.mem_Icc.mp hn).1; omega)
              rw [abs_div, abs_of_pos hn_pos]
              exact div_le_div_of_nonneg_right (abs_moebius_le_one n) hn_pos.le
          _ ≤ Real.log ((X / r : ℕ) : ℝ) + 1 := sum_one_div_le_log_add_one (X / r) hXr_pos
          _ ≤ Real.log (X : ℝ) + 1 := by
              gcongr; exact_mod_cast Nat.div_le_self X r
      have hr_split : (1 : ℝ) / (r : ℝ) ≤ ((r : ℝ) ^ (1 / 2 : ℝ))⁻¹ / Real.sqrt (Y : ℝ) := by
        rw [← Real.sqrt_eq_rpow, one_div, div_eq_mul_inv, ← mul_inv]
        apply inv_anti₀ (by positivity)
        have h1 : Real.sqrt (Y : ℝ) ≤ Real.sqrt (r : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hrY.le)
        calc Real.sqrt (r : ℝ) * Real.sqrt (Y : ℝ) ≤ Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) :=
              mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
          _ = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (r : ℝ))]
      calc (1 / (r : ℝ)) * |∑ n ∈ Finset.Icc 1 (X / r), (μ n : ℝ) / (n : ℝ)|
          ≤ (((r : ℝ) ^ (1 / 2 : ℝ))⁻¹ / Real.sqrt (Y : ℝ)) * (Real.log (X : ℝ) + 1) :=
            mul_le_mul hr_split htriv (abs_nonneg _) (by positivity)
        _ = ((r : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((Real.log (X : ℝ) + 1) / Real.sqrt (Y : ℝ)) := by ring
    have hR_sub : R_M.filter (fun r => ¬ r ≤ Y) ⊆
        (Finset.Icc 1 X).filter (fun r => ∀ p, p.Prime → p ∣ r → p ∈ M.primeFactors) := by
      intro r hr
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hr).1 with ⟨hrIcc, hrM⟩
      exact Finset.mem_filter.mpr ⟨hrIcc, fun p hp hpr => Nat.mem_primeFactors.mpr ⟨hp, hrM p hp hpr, by omega⟩⟩
    have hsm := smooth_sum_le M.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) (by norm_num : (0 : ℝ) < 1 / 2) X
    have hprod_le : ∏ p ∈ M.primeFactors, (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹ ≤ C_W * (b : ℝ) := by
      have hMp : M.primeFactors = b.primeFactors ∪ W.primeFactors :=
        Nat.primeFactors_mul (by omega) (by omega)
      have hterm_ge1 : ∀ p ∈ W.primeFactors ∪ b.primeFactors, 1 ≤ (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹ := by
        intro p hp
        have hpp : p.Prime := by
          rcases Finset.mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
        have hlt1 : ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ < 1 := by
          rw [inv_lt_one_iff₀]; right; exact Real.one_lt_rpow (by exact_mod_cast hpp.one_lt) (by norm_num)
        have hpos : 0 < 1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by linarith
        exact one_le_inv₀ hpos |>.mpr (by linarith [show (0 : ℝ) ≤ ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ by positivity])
      have hb_prod_le : ∏ p ∈ b.primeFactors, (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹ ≤ (b : ℝ) := by
        have h1 : ∏ p ∈ b.primeFactors, (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹ ≤ ∏ p ∈ b.primeFactors, (p : ℝ) := by
          apply Finset.prod_le_prod
          · intro p hp
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hlt1 : ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ < 1 := by
              rw [inv_lt_one_iff₀]; right; exact Real.one_lt_rpow (by exact_mod_cast hpp.one_lt) (by norm_num)
            have : 0 < 1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by linarith
            positivity
          · intro p hp
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hp5 : 5 ≤ p := hb_p p hpp (Nat.dvd_of_mem_primeFactors hp)
            have hsq : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by positivity)]
              exact_mod_cast (show 4 ≤ p by omega)
            have hinv : ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ 1 / 2 := by
              rw [one_div]; exact inv_anti₀ (by norm_num) (by simpa [one_div] using hsq)
            have hge : 1 / 2 ≤ 1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by linarith
            calc (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hge
              _ = 2 := by norm_num
              _ ≤ (p : ℝ) := by exact_mod_cast (show 2 ≤ p by omega)
        have h2 : (∏ p ∈ b.primeFactors, p) ∣ b := Nat.prod_primeFactors_dvd b
        have h3 : (∏ p ∈ b.primeFactors, (p : ℝ)) ≤ (b : ℝ) := by
          rw [← Nat.cast_prod]
          exact_mod_cast (Nat.le_of_dvd (by omega) h2)
        exact h1.trans h3
      have hsplit_union : ∏ p ∈ b.primeFactors ∪ W.primeFactors, (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹ ≤
          (∏ p ∈ b.primeFactors, (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹) *
          (∏ p ∈ W.primeFactors, (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹) := by
        rw [← Finset.prod_union_inter]
        have hge : 1 ≤ ∏ p ∈ b.primeFactors ∩ W.primeFactors, (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹ :=
          Finset.one_le_prod fun p hp => hterm_ge1 p (Finset.mem_union_left _ (Finset.mem_inter.mp hp).2)
        have hnn : 0 ≤ ∏ p ∈ b.primeFactors ∪ W.primeFactors, (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹ :=
          Finset.prod_nonneg fun p hp => by
            have := hterm_ge1 p (by rw [Finset.union_comm]; exact hp); linarith
        nlinarith
      rw [hMp]
      have hCW_nn : 0 ≤ C_W := Finset.prod_nonneg fun p hp => by
        have := hterm_ge1 p (Finset.mem_union_left _ hp); linarith
      calc ∏ p ∈ b.primeFactors ∪ W.primeFactors, (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹
          ≤ (∏ p ∈ b.primeFactors, (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹) * C_W := hsplit_union
        _ ≤ (b : ℝ) * C_W := mul_le_mul_of_nonneg_right hb_prod_le hCW_nn
        _ = C_W * (b : ℝ) := by ring
    calc ∑ r ∈ R_M.filter (fun r => ¬ r ≤ Y), |(1 / (r : ℝ)) * ∑ n ∈ Finset.Icc 1 (X / r), (μ n : ℝ) / (n : ℝ)|
        ≤ ∑ r ∈ R_M.filter (fun r => ¬ r ≤ Y), ((r : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((Real.log (X : ℝ) + 1) / Real.sqrt (Y : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (∑ r ∈ R_M.filter (fun r => ¬ r ≤ Y), ((r : ℝ) ^ (1 / 2 : ℝ))⁻¹) * ((Real.log (X : ℝ) + 1) / Real.sqrt (Y : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ r ∈ (Finset.Icc 1 X).filter (fun r => ∀ p, p.Prime → p ∣ r → p ∈ M.primeFactors), ((r : ℝ) ^ (1 / 2 : ℝ))⁻¹) *
            ((Real.log (X : ℝ) + 1) / Real.sqrt (Y : ℝ)) := by
          gcongr
      _ ≤ (C_W * (b : ℝ)) * ((Real.log (X : ℝ) + 1) / Real.sqrt (Y : ℝ)) := by
          gcongr; exact hsm.trans hprod_le
      _ = C_W * (b : ℝ) * (Real.log (X : ℝ) + 1) / Real.sqrt (Y : ℝ) := by ring

lemma harmonic_euler_mascheroni :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ ∀ t : ℕ, 1 ≤ t →
      |∑ m ∈ Finset.Icc 1 t, (1 : ℝ) / (m : ℝ) - Real.log (t : ℝ) - γ| ≤ 1 / (t : ℝ) := by
  let d : ℕ → ℝ := fun t => (∑ m ∈ Finset.Icc 1 t, (1 : ℝ) / (m : ℝ)) - Real.log (t : ℝ)
  have hstep : ∀ k : ℕ, 1 ≤ k →
      0 ≤ d k - d (k + 1) ∧ d k - d (k + 1) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hd_diff : d k - d (k + 1) = (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) - 1 / ((k + 1 : ℕ) : ℝ) := by
      simp only [d]
      have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp)]; ring
    rw [hd_diff, ← Real.log_div hk1_pos.ne' hk_pos.ne']
    constructor
    · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      have hid : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
      linarith
    · have h2 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      have hid : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      linarith
  have hd_diff_le : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      0 ≤ d a - d b ∧ d a - d b ≤ 1 / (a : ℝ) - 1 / (b : ℝ) := by
    intro a b ha hab
    have htele_d : d a - d b = ∑ k ∈ Finset.Ico a b, (d k - d (k + 1)) :=
      (sum_Ico_telescope d hab).symm
    have htele_inv : 1 / (a : ℝ) - 1 / (b : ℝ) = ∑ k ∈ Finset.Ico a b, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) :=
      (sum_Ico_telescope (fun k => 1 / (k : ℝ)) hab).symm
    rw [htele_d, htele_inv]
    constructor
    · exact Finset.sum_nonneg fun k hk => (hstep k (le_trans ha (Finset.mem_Ico.mp hk).1)).1
    · exact Finset.sum_le_sum fun k hk => (hstep k (le_trans ha (Finset.mem_Ico.mp hk).1)).2
  have hd_cauchy : CauchySeq d := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N0 1, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    wlog hmn : n ≤ m generalizing m n
    · rw [abs_sub_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hdiff := hd_diff_le n m hn1 hmn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    rw [abs_sub_comm, abs_of_nonneg hdiff.1]
    have h1 : 1 / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hn_pos]
      have hlt : 1 / ε < (n : ℝ) := hN0.trans_le (by exact_mod_cast (le_trans (le_max_left _ _) hn))
      have := (div_lt_iff₀ hε).mp hlt
      linarith
    linarith [show 0 ≤ 1 / (m : ℝ) by positivity]
  obtain ⟨γ, hγ⟩ := cauchySeq_tendsto_of_complete hd_cauchy
  have hbound : ∀ t : ℕ, 1 ≤ t → 0 ≤ d t - γ ∧ d t - γ ≤ 1 / (t : ℝ) := by
    intro t ht
    constructor
    · exact ge_of_tendsto (tendsto_const_nhds.sub hγ)
        (Filter.eventually_atTop.mpr ⟨t, fun m hm => (hd_diff_le t m ht hm).1⟩)
    · exact le_of_tendsto (tendsto_const_nhds.sub hγ)
        (Filter.eventually_atTop.mpr ⟨t, fun m hm => by
          have := (hd_diff_le t m ht hm).2
          have : 0 ≤ 1 / (m : ℝ) := by positivity
          linarith⟩)
  have hd1 : d 1 = 1 := by simp [d]
  have hb1 := hbound 1 le_rfl
  simp [hd1] at hb1
  refine ⟨γ, by linarith, by linarith, fun t ht => ?_⟩
  have hbt := hbound t ht
  have : d t - γ = ∑ m ∈ Finset.Icc 1 t, (1 : ℝ) / (m : ℝ) - Real.log (t : ℝ) - γ := rfl
  rw [← this, abs_of_nonneg hbt.1]
  exact hbt.2

lemma harmonic_coprime_eq_sum_divisors (M y : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m M), (1 : ℝ) / (m : ℝ) =
      ∑ e ∈ M.divisors, ((μ e : ℝ) / (e : ℝ)) * ∑ j ∈ Finset.Icc 1 (y / e), (1 : ℝ) / (j : ℝ) := by
  have hrhs : ∑ e ∈ M.divisors, ((μ e : ℝ) / (e : ℝ)) * ∑ j ∈ Finset.Icc 1 (y / e), (1 : ℝ) / (j : ℝ) =
      ∑ m ∈ Finset.Icc 1 y, (1 / (m : ℝ)) * ∑ e ∈ (Nat.gcd m M).divisors, (μ e : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma' M.divisors (fun e => Finset.Icc 1 (y / e)) (fun e j => ((μ e : ℝ) / (e : ℝ)) * (1 / (j : ℝ)))]
    rw [Finset.sum_sigma' (Finset.Icc 1 y) (fun m => (Nat.gcd m M).divisors) (fun m e => (1 / (m : ℝ)) * (μ e : ℝ))]
    refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨e, j⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨he, hj⟩
      have heM : e ∣ M := (Nat.mem_divisors.mp he).1
      have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos heM (lt_of_lt_of_le zero_lt_one hM)
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjy⟩
      have hej_pos : 1 ≤ e * j := by nlinarith
      have hej_le : e * j ≤ y := (mul_comm e j).trans_le ((Nat.le_div_iff_mul_le he1).mp hjy)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hej_pos, hej_le⟩, ?_⟩
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (dvd_mul_right e j) heM, (Nat.gcd_pos_of_pos_right _ (by omega)).ne'⟩
    · intro ⟨e1, j1⟩ hp1 ⟨e2, j2⟩ hp2 heq
      have he1 : 1 ≤ e1 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp1).1).1 (by omega)
      have h1 : e1 = e2 := by simpa using congr_arg Sigma.snd heq
      subst h1
      have h2 : e1 * j1 = e1 * j2 := by simpa using congr_arg Sigma.fst heq
      have h3 : j1 = j2 := Nat.eq_of_mul_eq_mul_left (by omega) h2
      subst h3; rfl
    · intro ⟨m, e⟩ hme
      rcases Finset.mem_sigma.mp hme with ⟨hm, he⟩
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmy⟩
      have hegcd : e ∣ Nat.gcd m M := (Nat.mem_divisors.mp he).1
      have hem : e ∣ m := dvd_trans hegcd (Nat.gcd_dvd_left m M)
      have heM : e ∣ M := dvd_trans hegcd (Nat.gcd_dvd_right m M)
      have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm1
      have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos heM (lt_of_lt_of_le zero_lt_one hM)
      have hme_pos : 1 ≤ m / e := Nat.div_pos (Nat.le_of_dvd hm_pos hem) he1
      have hme_le : m / e ≤ y / e := Nat.div_le_div_right hmy
      refine ⟨⟨e, m / e⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨heM, by omega⟩,
        Finset.mem_Icc.mpr ⟨hme_pos, hme_le⟩⟩, ?_⟩
      ext
      · exact Nat.mul_div_cancel' hem
      · rfl
    · intro ⟨e, j⟩ _
      simp only [Nat.cast_mul]; ring
  rw [hrhs, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hgcd_pos : 1 ≤ Nat.gcd m M := Nat.gcd_pos_of_pos_right m (by omega)
  rw [sum_divisors_moebius (Nat.gcd m M) hgcd_pos]
  change (if Nat.gcd m M = 1 then (1 : ℝ) / (m : ℝ) else 0) = _
  split_ifs <;> ring

lemma sum_moebius_div_divisors_eq_totient_div (M : ℕ) (hM : 1 ≤ M) :
    ∑ e ∈ M.divisors, (μ e : ℝ) / (e : ℝ) = (M.totient : ℝ) / (M : ℝ) := by
  have hcard_Icc : ∑ k ∈ Finset.Icc 1 M, (if Nat.Coprime k M then (1 : ℝ) else 0) = (M.totient : ℝ) := by
    rw [Finset.sum_boole]
    have hcard : ((Finset.Icc 1 M).filter (fun k => Nat.Coprime k M)).card = M.totient := by
      rw [Nat.totient_eq_card_coprime]
      by_cases hM1 : M = 1
      · subst hM1; decide
      · congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        constructor
        · rintro ⟨⟨hk1, hkM⟩, hcop⟩
          refine ⟨?_, hcop.symm⟩
          by_contra hge
          have hkeq : k = M := by omega
          subst hkeq
          rw [Nat.coprime_self] at hcop; omega
        · rintro ⟨hklt, hcop⟩
          refine ⟨⟨?_, hklt.le⟩, hcop.symm⟩
          by_contra hk0
          have hkeq : k = 0 := by omega
          subst hkeq
          rw [Nat.coprime_zero_right] at hcop; omega
    exact_mod_cast hcard
  have hmoeb_id : ∑ k ∈ Finset.Icc 1 M, (if Nat.Coprime k M then (1 : ℝ) else 0) =
      ∑ e ∈ M.divisors, (μ e : ℝ) * ((M / e : ℕ) : ℝ) := by
    have h1 : ∀ k ∈ Finset.Icc 1 M,
        (if Nat.Coprime k M then (1 : ℝ) else 0) = ∑ e ∈ (Nat.gcd k M).divisors, (μ e : ℝ) := by
      intro k _
      have hpos : 1 ≤ Nat.gcd k M := Nat.gcd_pos_of_pos_right k (by omega)
      exact (sum_divisors_moebius (Nat.gcd k M) hpos).symm
    rw [Finset.sum_congr rfl h1]
    have hswap : ∑ k ∈ Finset.Icc 1 M, ∑ e ∈ (Nat.gcd k M).divisors, (μ e : ℝ) =
        ∑ e ∈ M.divisors, ∑ _j ∈ Finset.Icc 1 (M / e), (μ e : ℝ) := by
      rw [Finset.sum_sigma' (Finset.Icc 1 M) (fun k => (Nat.gcd k M).divisors) (fun _ e => (μ e : ℝ))]
      rw [Finset.sum_sigma' M.divisors (fun e => Finset.Icc 1 (M / e)) (fun e _ => (μ e : ℝ))]
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨k, e⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hk, he⟩
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkM⟩
        have hegcd : e ∣ Nat.gcd k M := (Nat.mem_divisors.mp he).1
        have hek : e ∣ k := dvd_trans hegcd (Nat.gcd_dvd_left k M)
        have heM : e ∣ M := dvd_trans hegcd (Nat.gcd_dvd_right k M)
        have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
        have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos heM (lt_of_lt_of_le zero_lt_one hM)
        refine Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨heM, by linarith⟩,
          Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hk_pos hek) he1, Nat.div_le_div_right hkM⟩⟩
      · intro ⟨k1, e1⟩ hp1 ⟨k2, e2⟩ hp2 heq
        have h1 : e1 = e2 := by simpa using congr_arg Sigma.fst heq
        subst h1
        have hq : k1 / e1 = k2 / e1 := by simpa using congr_arg Sigma.snd heq
        have hek1 : e1 ∣ k1 := dvd_trans (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp1).2).1 (Nat.gcd_dvd_left k1 M)
        have hek2 : e1 ∣ k2 := dvd_trans (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp2).2).1 (Nat.gcd_dvd_left k2 M)
        have hk : k1 = k2 := by rw [← Nat.mul_div_cancel' hek1, ← Nat.mul_div_cancel' hek2, hq]
        subst hk; rfl
      · intro ⟨e, j⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨he, hj⟩
        have heM : e ∣ M := (Nat.mem_divisors.mp he).1
        have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos heM (lt_of_lt_of_le zero_lt_one hM)
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hjM⟩
        have hej_pos : 1 ≤ e * j := by nlinarith
        have hej_le : e * j ≤ M := (mul_comm e j).trans_le ((Nat.le_div_iff_mul_le he1).mp hjM)
        refine ⟨⟨e * j, e⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hej_pos, hej_le⟩,
          Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (dvd_mul_right e j) heM, (Nat.gcd_pos_of_pos_right _ (by omega)).ne'⟩⟩, ?_⟩
        exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left j he1))
      · intro _ _; rfl
    rw [hswap]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]; ring
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hM_ne, Finset.sum_mul, ← hcard_Icc, hmoeb_id]
  refine Finset.sum_congr rfl fun e he => ?_
  have heM : e ∣ M := (Nat.mem_divisors.mp he).1
  have he_ne : (e : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos heM (by omega)).ne'
  have hprod : ((M / e : ℕ) : ℝ) * (e : ℝ) = (M : ℝ) := by exact_mod_cast Nat.div_mul_cancel heM
  field_simp [he_ne]; rw [← hprod]; ring

lemma harmonic_coprime_approx {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hH1 : ∀ t : ℕ, 1 ≤ t → |∑ m ∈ Finset.Icc 1 t, (1 : ℝ) / (m : ℝ) - Real.log (t : ℝ) - γ| ≤ 1 / (t : ℝ))
    (M y : ℕ) (hM : 1 ≤ M) (hy : 1 ≤ y) :
    let c_M : ℝ := ∑ e ∈ M.divisors, ((μ e : ℝ) / (e : ℝ)) * (γ - Real.log (e : ℝ))
    |c_M| ≤ (1 + Real.log (M : ℝ)) * ((M : ℝ) / (M.totient : ℝ)) ∧
    |(∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m M), (1 : ℝ) / (m : ℝ)) -
      (((M.totient : ℝ) / (M : ℝ)) * Real.log (y : ℝ) + c_M)| ≤ 4 * (M.divisors.card : ℝ) / (y : ℝ) := by
  intro c_M
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hinv_sum : ∑ e ∈ M.divisors, (1 : ℝ) / (e : ℝ) ≤ (M : ℝ) / (M.totient : ℝ) := by
      have hsub : M.divisors ⊆ (Finset.Icc 1 M).filter (fun r => ∀ p, p.Prime → p ∣ r → p ∈ M.primeFactors) := by
        intro e he
        have heM : e ∣ M := (Nat.mem_divisors.mp he).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos heM (by omega), Nat.le_of_dvd (by omega) heM⟩,
          fun p hp hpe => Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpe heM, by omega⟩⟩
      have hsm := smooth_sum_le M.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) zero_lt_one M
      simp_rw [Real.rpow_one] at hsm
      rw [prod_inv_one_sub_inv_eq_div_totient M hM] at hsm
      calc ∑ e ∈ M.divisors, (1 : ℝ) / (e : ℝ)
          = ∑ e ∈ M.divisors, ((e : ℝ))⁻¹ := by simp [one_div]
        _ ≤ ∑ r ∈ (Finset.Icc 1 M).filter (fun r => ∀ p, p.Prime → p ∣ r → p ∈ M.primeFactors), ((r : ℝ))⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ (M : ℝ) / (M.totient : ℝ) := hsm
    calc ∑ e ∈ M.divisors, |((μ e : ℝ) / (e : ℝ)) * (γ - Real.log (e : ℝ))|
        ≤ ∑ e ∈ M.divisors, (1 + Real.log (M : ℝ)) * ((1 : ℝ) / (e : ℝ)) := by
          apply Finset.sum_le_sum; intro e he
          have heM : e ∣ M := (Nat.mem_divisors.mp he).1
          have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos heM (by omega)
          have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
          have hloge_nn : 0 ≤ Real.log (e : ℝ) := Real.log_nonneg (by exact_mod_cast he1)
          have hloge_le : Real.log (e : ℝ) ≤ Real.log (M : ℝ) :=
            Real.log_le_log he_pos (by exact_mod_cast Nat.le_of_dvd (by omega) heM)
          have hsub : |γ - Real.log (e : ℝ)| ≤ 1 + Real.log (M : ℝ) := by
            rw [abs_le]; constructor <;> linarith
          rw [abs_mul, abs_div, abs_of_pos he_pos]
          calc |(μ e : ℝ)| / (e : ℝ) * |γ - Real.log (e : ℝ)|
              ≤ (1 / (e : ℝ)) * (1 + Real.log (M : ℝ)) :=
                mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one e) he_pos.le) hsub (abs_nonneg _) (by positivity)
            _ = (1 + Real.log (M : ℝ)) * (1 / (e : ℝ)) := by ring
      _ = (1 + Real.log (M : ℝ)) * ∑ e ∈ M.divisors, (1 : ℝ) / (e : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + Real.log (M : ℝ)) * ((M : ℝ) / (M.totient : ℝ)) := by
          have : 0 ≤ 1 + Real.log (M : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ (M : ℝ))]
          gcongr
  · rw [harmonic_coprime_eq_sum_divisors M y hM, ← sum_moebius_div_divisors_eq_totient_div M hM]
    have hcomb : (∑ e ∈ M.divisors, (μ e : ℝ) / (e : ℝ)) * Real.log (y : ℝ) + c_M =
        ∑ e ∈ M.divisors, ((μ e : ℝ) / (e : ℝ)) * (Real.log (y : ℝ) - Real.log (e : ℝ) + γ) := by
      simp only [c_M, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hcomb, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
    calc ∑ e ∈ M.divisors, |((μ e : ℝ) / (e : ℝ)) * (∑ j ∈ Finset.Icc 1 (y / e), (1 : ℝ) / (j : ℝ)) -
          ((μ e : ℝ) / (e : ℝ)) * (Real.log (y : ℝ) - Real.log (e : ℝ) + γ)|
        ≤ ∑ _e ∈ M.divisors, (4 : ℝ) / (y : ℝ) := by
          apply Finset.sum_le_sum; intro e he
          have heM : e ∣ M := (Nat.mem_divisors.mp he).1
          have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos heM (by omega)
          have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
          rw [← mul_sub, abs_mul, abs_div, abs_of_pos he_pos]
          have hmu_le : |(μ e : ℝ)| / (e : ℝ) ≤ 1 / (e : ℝ) :=
            div_le_div_of_nonneg_right (abs_moebius_le_one e) he_pos.le
          by_cases hey : e ≤ y
          · have hq1 : 1 ≤ y / e := Nat.div_pos hey (by omega)
            have hq_pos : (0 : ℝ) < ((y / e : ℕ) : ℝ) := by positivity
            have hq_ge : (y : ℝ) / (2 * (e : ℝ)) ≤ ((y / e : ℕ) : ℝ) := by
              have h1 : y < e * (y / e + 1) := by
                have := Nat.lt_div_mul_add (a := y) (show 0 < e by omega); nlinarith
              have h2 : e * (y / e + 1) ≤ 2 * e * (y / e) := by nlinarith
              have h3 : (y : ℝ) ≤ 2 * (e : ℝ) * ((y / e : ℕ) : ℝ) := by exact_mod_cast le_trans h1.le h2
              rw [div_le_iff₀ (by positivity)]; linarith
            have hinv_q : 1 / ((y / e : ℕ) : ℝ) ≤ 2 * (e : ℝ) / (y : ℝ) := by
              calc 1 / ((y / e : ℕ) : ℝ) ≤ 1 / ((y : ℝ) / (2 * (e : ℝ))) :=
                    div_le_div_of_nonneg_left zero_le_one (by positivity) hq_ge
                _ = 2 * (e : ℝ) / (y : ℝ) := by field_simp [hy_pos.ne', he_pos.ne']
            have hlog_err : |Real.log ((y / e : ℕ) : ℝ) - (Real.log (y : ℝ) - Real.log (e : ℝ))| ≤ 2 * (e : ℝ) / (y : ℝ) := by
              rw [← Real.log_div hy_pos.ne' he_pos.ne']
              have hle_div : ((y / e : ℕ) : ℝ) ≤ (y : ℝ) / (e : ℝ) := by
                rw [le_div_iff₀ he_pos]
                exact_mod_cast Nat.div_mul_le_self y e
              have hdiff_nn : 0 ≤ Real.log ((y : ℝ) / (e : ℝ)) - Real.log ((y / e : ℕ) : ℝ) :=
                sub_nonneg.mpr (Real.log_le_log hq_pos hle_div)
              rw [abs_sub_comm, abs_of_nonneg hdiff_nn, ← Real.log_div (div_pos hy_pos he_pos).ne' hq_pos.ne']
              have hlog1 := Real.log_le_sub_one_of_pos (div_pos (div_pos hy_pos he_pos) hq_pos)
              have hrem : (y : ℝ) / (e : ℝ) - ((y / e : ℕ) : ℝ) ≤ 1 := by
                have h1 : y < e * (y / e + 1) := by
                  have := Nat.lt_div_mul_add (a := y) (show 0 < e by omega); nlinarith
                have h2 : (y : ℝ) ≤ (e : ℝ) * (((y / e : ℕ) : ℝ) + 1) := by exact_mod_cast h1.le
                rw [sub_le_iff_le_add, div_le_iff₀ he_pos]; linarith
              calc Real.log (((y : ℝ) / (e : ℝ)) / ((y / e : ℕ) : ℝ))
                  ≤ ((y : ℝ) / (e : ℝ)) / ((y / e : ℕ) : ℝ) - 1 := hlog1
                _ = ((y : ℝ) / (e : ℝ) - ((y / e : ℕ) : ℝ)) / ((y / e : ℕ) : ℝ) := by field_simp [hq_pos.ne']
                _ ≤ 1 / ((y / e : ℕ) : ℝ) := div_le_div_of_nonneg_right hrem hq_pos.le
                _ ≤ 2 * (e : ℝ) / (y : ℝ) := hinv_q
            have hE1 := hH1 (y / e) hq1
            have htri : |∑ j ∈ Finset.Icc 1 (y / e), (1 : ℝ) / (j : ℝ) - (Real.log (y : ℝ) - Real.log (e : ℝ) + γ)| ≤
                4 * (e : ℝ) / (y : ℝ) := by
              have hrew : (∑ j ∈ Finset.Icc 1 (y / e), (1 : ℝ) / (j : ℝ)) - (Real.log (y : ℝ) - Real.log (e : ℝ) + γ) =
                  ((∑ j ∈ Finset.Icc 1 (y / e), (1 : ℝ) / (j : ℝ)) - Real.log ((y / e : ℕ) : ℝ) - γ) +
                  (Real.log ((y / e : ℕ) : ℝ) - (Real.log (y : ℝ) - Real.log (e : ℝ))) := by ring
              rw [hrew]
              calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
                _ ≤ 1 / ((y / e : ℕ) : ℝ) + 2 * (e : ℝ) / (y : ℝ) := add_le_add hE1 hlog_err
                _ ≤ 2 * (e : ℝ) / (y : ℝ) + 2 * (e : ℝ) / (y : ℝ) := by linarith
                _ = 4 * (e : ℝ) / (y : ℝ) := by ring
            calc |(μ e : ℝ)| / (e : ℝ) * |∑ j ∈ Finset.Icc 1 (y / e), (1 : ℝ) / (j : ℝ) - (Real.log (y : ℝ) - Real.log (e : ℝ) + γ)|
                ≤ (1 / (e : ℝ)) * (4 * (e : ℝ) / (y : ℝ)) := mul_le_mul hmu_le htri (abs_nonneg _) (by positivity)
              _ = 4 / (y : ℝ) := by field_simp [he_pos.ne']
          · push Not at hey
            have hdiv0 : y / e = 0 := Nat.div_eq_of_lt hey
            rw [hdiv0, Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_sub, abs_neg]
            have hye : (1 : ℝ) ≤ (e : ℝ) / (y : ℝ) := by rw [one_le_div hy_pos]; exact_mod_cast hey.le
            have hlog_ge : 0 ≤ Real.log (e : ℝ) - Real.log (y : ℝ) :=
              sub_nonneg.mpr (Real.log_le_log hy_pos (by exact_mod_cast hey.le))
            have hlog_le : Real.log (e : ℝ) - Real.log (y : ℝ) ≤ (e : ℝ) / (y : ℝ) := by
              rw [← Real.log_div he_pos.ne' hy_pos.ne']
              linarith [Real.log_le_sub_one_of_pos (div_pos he_pos hy_pos)]
            have h2eq : 2 * (e : ℝ) / (y : ℝ) = 2 * ((e : ℝ) / (y : ℝ)) := by ring
            have hbd : |Real.log (y : ℝ) - Real.log (e : ℝ) + γ| ≤ 2 * (e : ℝ) / (y : ℝ) := by
              rw [h2eq, abs_le]; constructor <;> linarith
            calc |(μ e : ℝ)| / (e : ℝ) * |Real.log (y : ℝ) - Real.log (e : ℝ) + γ|
                ≤ (1 / (e : ℝ)) * (2 * (e : ℝ) / (y : ℝ)) := mul_le_mul hmu_le hbd (abs_nonneg _) (by positivity)
              _ = 2 / (y : ℝ) := by field_simp [he_pos.ne']
              _ ≤ 4 / (y : ℝ) := by gcongr; norm_num
      _ = 4 * (M.divisors.card : ℝ) / (y : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma sum_moebius_div_mul_harmonic_coprime_eq_one (M X : ℕ) (hM : 1 ≤ M) (hX : 1 ≤ X) :
    ∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a M),
      ((μ a : ℝ) / (a : ℝ)) *
        (∑ m ∈ (Finset.Icc 1 (X / a)).filter (fun m => Nat.Coprime m M), (1 : ℝ) / (m : ℝ)) = 1 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma' ((Finset.Icc 1 X).filter (fun a => Nat.Coprime a M))
      (fun a => (Finset.Icc 1 (X / a)).filter (fun m => Nat.Coprime m M))
      (fun a m => ((μ a : ℝ) / (a : ℝ)) * (1 / (m : ℝ)))]
  have hrew : ∑ p ∈ ((Finset.Icc 1 X).filter (fun a => Nat.Coprime a M)).sigma
      (fun a => (Finset.Icc 1 (X / a)).filter (fun m => Nat.Coprime m M)),
      ((μ p.1 : ℝ) / (p.1 : ℝ)) * (1 / (p.2 : ℝ)) =
      ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k M),
        (1 / (k : ℝ)) * ∑ a ∈ k.divisors, (μ a : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma' ((Finset.Icc 1 X).filter (fun k => Nat.Coprime k M)) (fun k => k.divisors)
        (fun k a => (1 / (k : ℝ)) * (μ a : ℝ))]
    refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨a, m⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨ha, hm⟩
      rcases Finset.mem_filter.mp ha with ⟨haIcc, haM⟩
      rcases Finset.mem_filter.mp hm with ⟨hmIcc, hmM⟩
      rcases Finset.mem_Icc.mp haIcc with ⟨ha1, haX⟩
      rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hmX⟩
      have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
      have ham_pos : 1 ≤ a * m := by nlinarith
      have ham_le : a * m ≤ X := (mul_comm a m).trans_le ((Nat.le_div_iff_mul_le ha_pos).mp hmX)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ham_pos, ham_le⟩, haM.mul_left hmM⟩, ?_⟩
      exact Nat.mem_divisors.mpr ⟨dvd_mul_right a m, by linarith⟩
    · intro ⟨a1, m1⟩ hp1 ⟨a2, m2⟩ hp2 heq
      have ha1 : 1 ≤ a1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp1).1).1).1
      have h1 : a1 = a2 := by simpa using congr_arg Sigma.snd heq
      subst h1
      have h2 : a1 * m1 = a1 * m2 := by simpa using congr_arg Sigma.fst heq
      have h3 : m1 = m2 := Nat.eq_of_mul_eq_mul_left (by omega) h2
      subst h3; rfl
    · intro ⟨k, a⟩ hka
      rcases Finset.mem_sigma.mp hka with ⟨hk, ha⟩
      rcases Finset.mem_filter.mp hk with ⟨hkIcc, hkM⟩
      rcases Finset.mem_Icc.mp hkIcc with ⟨hk1, hkX⟩
      have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
      have hak : a ∣ k := (Nat.mem_divisors.mp ha).1
      have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos hak hk_pos
      have haX : a ≤ X := le_trans (Nat.le_of_dvd hk_pos hak) hkX
      have hka_pos : 1 ≤ k / a := Nat.div_pos (Nat.le_of_dvd hk_pos hak) ha1
      have hka_le : k / a ≤ X / a := Nat.div_le_div_right hkX
      refine ⟨⟨a, k / a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haX⟩, hkM.coprime_dvd_left hak⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hka_pos, hka_le⟩, hkM.coprime_dvd_left (Nat.div_dvd_of_dvd hak)⟩⟩, ?_⟩
      ext
      · exact Nat.mul_div_cancel' hak
      · rfl
    · intro ⟨a, m⟩ _
      simp only [Nat.cast_mul]; ring
  rw [hrew]
  have h1mem : 1 ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k M) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hX⟩, Nat.coprime_one_left M⟩
  rw [Finset.sum_eq_single 1]
  · simp
  · intro k hk hk1
    have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    rw [sum_divisors_moebius k hk_pos, if_neg hk1, mul_zero]
  · intro h; exact absurd h1mem h

set_option maxHeartbeats 600000 in
lemma sum_moebius_div_log_coprime_bound {C_μ : ℝ} (hCμ : 0 < C_μ)
    (hMu : ∀ N : ℕ, 8 ≤ N → |∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ)| ≤ C_μ / (Real.log (N : ℝ)) ^ 9)
    {W b X : ℕ} (hW : 1 ≤ W) (hb : 1 ≤ b) (hX : 4096 ≤ X)
    (hb_p : ∀ p, p.Prime → p ∣ b → 5 ≤ p) :
    let M := b * W
    let Y := Nat.sqrt X
    let C_W := ∏ p ∈ W.primeFactors, (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹
    let E_S := ((M : ℝ) / (M.totient : ℝ)) * (C_μ * 3 ^ 9 / (Real.log (Y : ℝ)) ^ 9) +
      C_W * (b : ℝ) * (Real.log (X : ℝ) + 1) / Real.sqrt (Nat.sqrt Y : ℝ)
    |((M.totient : ℝ) / (M : ℝ)) *
      (∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a M),
        ((μ a : ℝ) / (a : ℝ)) * Real.log ((X : ℝ) / (a : ℝ))) - 1| ≤
      (6 * Real.log (X : ℝ) + 2 + (1 + Real.log (M : ℝ)) * ((M : ℝ) / (M.totient : ℝ))) * E_S +
      (2 + 8 * (M : ℝ)) / Real.sqrt (X : ℝ) := by
  intro M Y C_W E_S
  have hM : 1 ≤ M := by dsimp only [M]; nlinarith
  have hY64 : 64 ≤ Y := Nat.le_sqrt.mpr (by omega : 64 * 64 ≤ X)
  have hYX : Y ≤ X := Nat.sqrt_le_self X
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  let S_M : ℕ → ℝ := fun t => ∑ a ∈ (Finset.Icc 1 t).filter (fun a => Nat.Coprime a M), (μ a : ℝ) / (a : ℝ)
  let H_M : ℕ → ℝ := fun y => ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m M), (1 : ℝ) / (m : ℝ)
  have hSM_bd : ∀ t : ℕ, Y ≤ t → t ≤ X → |S_M t| ≤ E_S := by
    intro t htY htX
    have ht64 : 64 ≤ t := le_trans hY64 htY
    have hbd := sum_moebius_div_coprime_bound hCμ hMu hW hb ht64 hb_p
    dsimp only at hbd
    have hlog_le : Real.log (Y : ℝ) ≤ Real.log (t : ℝ) := Real.log_le_log hY_pos (by exact_mod_cast htY)
    have hlog_leX : Real.log (t : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast htX)
    have hsq_le : Real.sqrt (Nat.sqrt Y : ℝ) ≤ Real.sqrt (Nat.sqrt t : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le_sqrt htY)
    have hCW_nn : 0 ≤ C_W := Finset.prod_nonneg fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hlt1 : ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right; exact Real.one_lt_rpow (by exact_mod_cast hpp.one_lt) (by norm_num)
      have : 0 < 1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by linarith
      positivity
    have hsqY_pos : 0 < Real.sqrt (Nat.sqrt Y : ℝ) := by
      have : 1 ≤ Nat.sqrt Y := Nat.le_sqrt.mpr (by omega)
      exact Real.sqrt_pos.mpr (by positivity)
    refine hbd.trans (add_le_add ?_ ?_)
    · gcongr
    · exact div_le_div₀ (by positivity) (by gcongr) hsqY_pos hsq_le
  have hES_nn : 0 ≤ E_S := le_trans (abs_nonneg _) (hSM_bd Y le_rfl hYX)
  obtain ⟨γ, hγ0, hγ1, hH1⟩ := harmonic_euler_mascheroni
  let c_M : ℝ := ∑ e ∈ M.divisors, ((μ e : ℝ) / (e : ℝ)) * (γ - Real.log (e : ℝ))
  have hcM_bd : |c_M| ≤ (1 + Real.log (M : ℝ)) * ((M : ℝ) / (M.totient : ℝ)) :=
    (harmonic_coprime_approx hγ0 hγ1 hH1 M 1 hM le_rfl).1
  have hHM_approx : ∀ y : ℕ, 1 ≤ y →
      |H_M y - (((M.totient : ℝ) / (M : ℝ)) * Real.log (y : ℝ) + c_M)| ≤ 4 * (M.divisors.card : ℝ) / (y : ℝ) :=
    fun y hy => (harmonic_coprime_approx hγ0 hγ1 hH1 M y hM hy).2
  have hone := sum_moebius_div_mul_harmonic_coprime_eq_one M X hM (by omega)
  have hsplit_Icc : Finset.Icc 1 X = Finset.Icc 1 Y ∪ Finset.Ioc Y X := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj_Icc : Disjoint (Finset.Icc 1 Y) (Finset.Ioc Y X) := by
    rw [Finset.disjoint_left]; intro a h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hsplit_one : (1 : ℝ) =
      (∑ a ∈ (Finset.Icc 1 Y).filter (fun a => Nat.Coprime a M), ((μ a : ℝ) / (a : ℝ)) * H_M (X / a)) +
      (∑ a ∈ (Finset.Ioc Y X).filter (fun a => Nat.Coprime a M), ((μ a : ℝ) / (a : ℝ)) * H_M (X / a)) := by
    rw [← hone, hsplit_Icc, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj_Icc)]
  set L_head := ∑ a ∈ (Finset.Icc 1 Y).filter (fun a => Nat.Coprime a M), ((μ a : ℝ) / (a : ℝ)) * Real.log ((X : ℝ) / (a : ℝ))
  set L_tail := ∑ a ∈ (Finset.Ioc Y X).filter (fun a => Nat.Coprime a M), ((μ a : ℝ) / (a : ℝ)) * Real.log ((X : ℝ) / (a : ℝ))
  have hsplit_L : ∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a M),
      ((μ a : ℝ) / (a : ℝ)) * Real.log ((X : ℝ) / (a : ℝ)) = L_head + L_tail := by
    rw [hsplit_Icc, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj_Icc)]
  have htail1_bd : |∑ a ∈ (Finset.Ioc Y X).filter (fun a => Nat.Coprime a M), ((μ a : ℝ) / (a : ℝ)) * H_M (X / a)| ≤
      2 * (Real.log (X : ℝ) + 1) * E_S := by
    have hswap : ∑ a ∈ (Finset.Ioc Y X).filter (fun a => Nat.Coprime a M), ((μ a : ℝ) / (a : ℝ)) * H_M (X / a) =
        ∑ m ∈ (Finset.Icc 1 (X / (Y + 1))).filter (fun m => Nat.Coprime m M),
          (1 / (m : ℝ)) * (S_M (X / m) - S_M Y) := by
      have h1 : ∀ m ∈ (Finset.Icc 1 (X / (Y + 1))).filter (fun m => Nat.Coprime m M),
          S_M (X / m) - S_M Y = ∑ a ∈ (Finset.Ioc Y (X / m)).filter (fun a => Nat.Coprime a M), (μ a : ℝ) / (a : ℝ) := by
        intro m hm
        have hm_le : m ≤ X / (Y + 1) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        have hXm_ge : Y + 1 ≤ X / m := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          have hmul : m * (Y + 1) ≤ X := (Nat.le_div_iff_mul_le (by omega)).mp hm_le
          linarith
        have hu : Finset.Icc 1 (X / m) = Finset.Icc 1 Y ∪ Finset.Ioc Y (X / m) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hd : Disjoint (Finset.Icc 1 Y) (Finset.Ioc Y (X / m)) := by
          rw [Finset.disjoint_left]; intro a ha1 ha2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at ha1 ha2; omega
        simp only [S_M, hu, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hd)]
        ring
      have hrhs_eq : ∑ m ∈ (Finset.Icc 1 (X / (Y + 1))).filter (fun m => Nat.Coprime m M),
            (1 / (m : ℝ)) * (S_M (X / m) - S_M Y) =
          ∑ m ∈ (Finset.Icc 1 (X / (Y + 1))).filter (fun m => Nat.Coprime m M),
            (1 / (m : ℝ)) * ∑ a ∈ (Finset.Ioc Y (X / m)).filter (fun a => Nat.Coprime a M), (μ a : ℝ) / (a : ℝ) :=
        Finset.sum_congr rfl fun m hm => by rw [h1 m hm]
      rw [hrhs_eq]
      simp only [H_M, Finset.mul_sum]
      rw [Finset.sum_sigma' ((Finset.Ioc Y X).filter (fun a => Nat.Coprime a M))
          (fun a => (Finset.Icc 1 (X / a)).filter (fun m => Nat.Coprime m M))
          (fun a m => ((μ a : ℝ) / (a : ℝ)) * (1 / (m : ℝ)))]
      rw [Finset.sum_sigma' ((Finset.Icc 1 (X / (Y + 1))).filter (fun m => Nat.Coprime m M))
          (fun m => (Finset.Ioc Y (X / m)).filter (fun a => Nat.Coprime a M))
          (fun m a => (1 / (m : ℝ)) * ((μ a : ℝ) / (a : ℝ)))]
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨a, m⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨ha, hm⟩
        rcases Finset.mem_filter.mp ha with ⟨haIoc, haM⟩
        rcases Finset.mem_filter.mp hm with ⟨hmIcc, hmM⟩
        rcases Finset.mem_Ioc.mp haIoc with ⟨haY, haX⟩
        rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hmXa⟩
        have ha_pos : 0 < a := lt_trans (lt_of_lt_of_le (by norm_num) hY64) haY
        have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm1
        have ham_le : a * m ≤ X := (mul_comm a m).trans_le ((Nat.le_div_iff_mul_le ha_pos).mp hmXa)
        have hm_le : m ≤ X / (Y + 1) := by
          rw [Nat.le_div_iff_mul_le (Nat.succ_pos Y)]
          calc m * (Y + 1) ≤ m * a := Nat.mul_le_mul_left m haY
            _ = a * m := mul_comm m a
            _ ≤ X := ham_le
        have ha_le : a ≤ X / m := by
          rw [Nat.le_div_iff_mul_le hm_pos]; exact ham_le
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, hmM⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨haY, ha_le⟩, haM⟩⟩
      · intro ⟨a1, m1⟩ _ ⟨a2, m2⟩ _ heq
        have h1 : m1 = m2 := by simpa using congr_arg Sigma.fst heq
        have h2 : a1 = a2 := by simpa using congr_arg Sigma.snd heq
        subst h1; subst h2; rfl
      · intro ⟨m, a⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hm, ha⟩
        rcases Finset.mem_filter.mp hm with ⟨hmIcc, hmM⟩
        rcases Finset.mem_filter.mp ha with ⟨haIoc, haM⟩
        rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, _⟩
        rcases Finset.mem_Ioc.mp haIoc with ⟨haY, haXm⟩
        have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm1
        have ha_pos : 0 < a := lt_trans (lt_of_lt_of_le (by norm_num) hY64) haY
        have ham_le : a * m ≤ X := (Nat.le_div_iff_mul_le hm_pos).mp haXm
        have haX : a ≤ X := le_trans (Nat.le_mul_of_pos_right a hm_pos) ham_le
        have hmXa : m ≤ X / a := by
          rw [Nat.le_div_iff_mul_le ha_pos]; rwa [mul_comm]
        exact ⟨⟨a, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨haY, haX⟩, haM⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmXa⟩, hmM⟩⟩, rfl⟩
      · intro _ _; ring
    rw [hswap]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsub : (Finset.Icc 1 (X / (Y + 1))).filter (fun m => Nat.Coprime m M) ⊆ Finset.Icc 1 X := by
      intro m hm
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1 with ⟨hm1, hmle⟩
      exact Finset.mem_Icc.mpr ⟨hm1, le_trans hmle (Nat.div_le_self X (Y + 1))⟩
    calc ∑ m ∈ (Finset.Icc 1 (X / (Y + 1))).filter (fun m => Nat.Coprime m M),
          |(1 / (m : ℝ)) * (S_M (X / m) - S_M Y)|
        ≤ ∑ m ∈ (Finset.Icc 1 (X / (Y + 1))).filter (fun m => Nat.Coprime m M),
          (1 / (m : ℝ)) * (2 * E_S) := by
          apply Finset.sum_le_sum; intro m hm
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1 with ⟨hm1, hmle⟩
          have hXm_ge : Y ≤ X / m := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            have hmul : m * (Y + 1) ≤ X := (Nat.le_div_iff_mul_le (by omega)).mp hmle
            nlinarith
          have hXm_le : X / m ≤ X := Nat.div_le_self X m
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ))]
          have hdiff : |S_M (X / m) - S_M Y| ≤ 2 * E_S :=
            (abs_sub _ _).trans (by linarith [hSM_bd (X / m) hXm_ge hXm_le, hSM_bd Y le_rfl hYX])
          exact mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = (∑ m ∈ (Finset.Icc 1 (X / (Y + 1))).filter (fun m => Nat.Coprime m M), (1 : ℝ) / (m : ℝ)) * (2 * E_S) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ)) * (2 * E_S) := by
          gcongr
      _ ≤ (Real.log (X : ℝ) + 1) * (2 * E_S) := by gcongr; exact sum_one_div_le_log_add_one X (by omega)
      _ = 2 * (Real.log (X : ℝ) + 1) * E_S := by ring
  have hhead_bd : |(∑ a ∈ (Finset.Icc 1 Y).filter (fun a => Nat.Coprime a M), ((μ a : ℝ) / (a : ℝ)) * H_M (X / a)) -
      (((M.totient : ℝ) / (M : ℝ)) * L_head + c_M * S_M Y)| ≤ (2 + 8 * (M : ℝ)) / Real.sqrt (X : ℝ) := by
    have hcomb : ((M.totient : ℝ) / (M : ℝ)) * L_head + c_M * S_M Y =
        ∑ a ∈ (Finset.Icc 1 Y).filter (fun a => Nat.Coprime a M),
          ((μ a : ℝ) / (a : ℝ)) * (((M.totient : ℝ) / (M : ℝ)) * Real.log ((X : ℝ) / (a : ℝ)) + c_M) := by
      simp only [L_head, S_M, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hcomb, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have htot_le : (M.totient : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.totient_le M
    have hcard_le : (M.divisors.card : ℝ) ≤ (M : ℝ) := by
      have hsub : M.divisors ⊆ Finset.Icc 1 M := fun e he =>
        Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 (by omega),
          Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp he).1⟩
      have h1 : M.divisors.card ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact_mod_cast h1
    have hterm : ∀ a ∈ (Finset.Icc 1 Y).filter (fun a => Nat.Coprime a M),
        |((μ a : ℝ) / (a : ℝ)) * H_M (X / a) -
          ((μ a : ℝ) / (a : ℝ)) * (((M.totient : ℝ) / (M : ℝ)) * Real.log ((X : ℝ) / (a : ℝ)) + c_M)| ≤
          (2 + 8 * (M : ℝ)) / (X : ℝ) := by
      intro a ha
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1 with ⟨ha1, haY⟩
      have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
      have haX : a ≤ X := le_trans haY hYX
      have hXa1 : 1 ≤ X / a := Nat.div_pos haX (by omega)
      have hXa_pos : (0 : ℝ) < ((X / a : ℕ) : ℝ) := by positivity
      have hXa_ge : (X : ℝ) / (2 * (a : ℝ)) ≤ ((X / a : ℕ) : ℝ) := by
        have h1 : X < a * (X / a + 1) := by
          have := Nat.lt_div_mul_add (a := X) (show 0 < a by omega); nlinarith
        have h2 : a * (X / a + 1) ≤ 2 * a * (X / a) := by nlinarith
        have h3 : (X : ℝ) ≤ 2 * (a : ℝ) * ((X / a : ℕ) : ℝ) := by exact_mod_cast le_trans h1.le h2
        rw [div_le_iff₀ (by positivity)]; linarith
      have hinv_Xa : 1 / ((X / a : ℕ) : ℝ) ≤ 2 * (a : ℝ) / (X : ℝ) := by
        calc 1 / ((X / a : ℕ) : ℝ) ≤ 1 / ((X : ℝ) / (2 * (a : ℝ))) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) hXa_ge
          _ = 2 * (a : ℝ) / (X : ℝ) := by field_simp [hX_pos.ne', ha_pos.ne']
      have hlog_err : |Real.log ((X / a : ℕ) : ℝ) - Real.log ((X : ℝ) / (a : ℝ))| ≤ 2 * (a : ℝ) / (X : ℝ) := by
        have hle_div : ((X / a : ℕ) : ℝ) ≤ (X : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ ha_pos]; exact_mod_cast Nat.div_mul_le_self X a
        have hdiff_nn : 0 ≤ Real.log ((X : ℝ) / (a : ℝ)) - Real.log ((X / a : ℕ) : ℝ) :=
          sub_nonneg.mpr (Real.log_le_log hXa_pos hle_div)
        rw [abs_sub_comm, abs_of_nonneg hdiff_nn, ← Real.log_div (div_pos hX_pos ha_pos).ne' hXa_pos.ne']
        have hlog1 := Real.log_le_sub_one_of_pos (div_pos (div_pos hX_pos ha_pos) hXa_pos)
        have hrem : (X : ℝ) / (a : ℝ) - ((X / a : ℕ) : ℝ) ≤ 1 := by
          have h1 : X < a * (X / a + 1) := by
            have := Nat.lt_div_mul_add (a := X) (show 0 < a by omega); nlinarith
          have h2 : (X : ℝ) ≤ (a : ℝ) * (((X / a : ℕ) : ℝ) + 1) := by exact_mod_cast h1.le
          rw [sub_le_iff_le_add, div_le_iff₀ ha_pos]; linarith
        calc Real.log (((X : ℝ) / (a : ℝ)) / ((X / a : ℕ) : ℝ))
            ≤ ((X : ℝ) / (a : ℝ)) / ((X / a : ℕ) : ℝ) - 1 := hlog1
          _ = ((X : ℝ) / (a : ℝ) - ((X / a : ℕ) : ℝ)) / ((X / a : ℕ) : ℝ) := by field_simp [hXa_pos.ne']
          _ ≤ 1 / ((X / a : ℕ) : ℝ) := div_le_div_of_nonneg_right hrem hXa_pos.le
          _ ≤ 2 * (a : ℝ) / (X : ℝ) := hinv_Xa
      have hHM_err : |H_M (X / a) - (((M.totient : ℝ) / (M : ℝ)) * Real.log ((X : ℝ) / (a : ℝ)) + c_M)| ≤
          (2 + 8 * (M : ℝ)) * (a : ℝ) / (X : ℝ) := by
        have hrew : H_M (X / a) - (((M.totient : ℝ) / (M : ℝ)) * Real.log ((X : ℝ) / (a : ℝ)) + c_M) =
            (H_M (X / a) - (((M.totient : ℝ) / (M : ℝ)) * Real.log ((X / a : ℕ) : ℝ) + c_M)) +
            ((M.totient : ℝ) / (M : ℝ)) * (Real.log ((X / a : ℕ) : ℝ) - Real.log ((X : ℝ) / (a : ℝ))) := by ring
        rw [hrew]
        have h1 := hHM_approx (X / a) hXa1
        have h2 : |((M.totient : ℝ) / (M : ℝ)) * (Real.log ((X / a : ℕ) : ℝ) - Real.log ((X : ℝ) / (a : ℝ)))| ≤
            2 * (a : ℝ) / (X : ℝ) := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M.totient : ℝ) / (M : ℝ))]
          calc ((M.totient : ℝ) / (M : ℝ)) * |Real.log ((X / a : ℕ) : ℝ) - Real.log ((X : ℝ) / (a : ℝ))|
              ≤ 1 * (2 * (a : ℝ) / (X : ℝ)) := mul_le_mul htot_le hlog_err (abs_nonneg _) zero_le_one
            _ = 2 * (a : ℝ) / (X : ℝ) := one_mul _
        have h3 : 4 * (M.divisors.card : ℝ) / ((X / a : ℕ) : ℝ) ≤ 8 * (M : ℝ) * (a : ℝ) / (X : ℝ) := by
          calc 4 * (M.divisors.card : ℝ) / ((X / a : ℕ) : ℝ)
              = 4 * (M.divisors.card : ℝ) * (1 / ((X / a : ℕ) : ℝ)) := by ring
            _ ≤ 4 * (M : ℝ) * (2 * (a : ℝ) / (X : ℝ)) := mul_le_mul (by linarith) hinv_Xa (by positivity) (by positivity)
            _ = 8 * (M : ℝ) * (a : ℝ) / (X : ℝ) := by ring
        calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
          _ ≤ 8 * (M : ℝ) * (a : ℝ) / (X : ℝ) + 2 * (a : ℝ) / (X : ℝ) := by linarith
          _ = (2 + 8 * (M : ℝ)) * (a : ℝ) / (X : ℝ) := by ring
      rw [← mul_sub, abs_mul, abs_div, abs_of_pos ha_pos]
      calc |(μ a : ℝ)| / (a : ℝ) * |H_M (X / a) - (((M.totient : ℝ) / (M : ℝ)) * Real.log ((X : ℝ) / (a : ℝ)) + c_M)|
          ≤ (1 / (a : ℝ)) * ((2 + 8 * (M : ℝ)) * (a : ℝ) / (X : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one a) ha_pos.le) hHM_err (abs_nonneg _) (by positivity)
        _ = (2 + 8 * (M : ℝ)) / (X : ℝ) := by field_simp [ha_pos.ne']
    have hcardY : ((Finset.Icc 1 Y).filter (fun a => Nat.Coprime a M)).card ≤ Y := by
      calc ((Finset.Icc 1 Y).filter (fun a => Nat.Coprime a M)).card
          ≤ (Finset.Icc 1 Y).card := Finset.card_filter_le _ _
        _ = Y := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hY_le_sqrt : (Y : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hsq : Y ^ 2 ≤ X := by rw [sq]; exact Nat.sqrt_le X
      exact_mod_cast hsq
    calc ∑ a ∈ (Finset.Icc 1 Y).filter (fun a => Nat.Coprime a M),
          |((μ a : ℝ) / (a : ℝ)) * H_M (X / a) -
            ((μ a : ℝ) / (a : ℝ)) * (((M.totient : ℝ) / (M : ℝ)) * Real.log ((X : ℝ) / (a : ℝ)) + c_M)|
        ≤ ∑ _a ∈ (Finset.Icc 1 Y).filter (fun a => Nat.Coprime a M), (2 + 8 * (M : ℝ)) / (X : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (((Finset.Icc 1 Y).filter (fun a => Nat.Coprime a M)).card : ℝ) * ((2 + 8 * (M : ℝ)) / (X : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Y : ℝ) * ((2 + 8 * (M : ℝ)) / (X : ℝ)) := by gcongr
      _ ≤ Real.sqrt (X : ℝ) * ((2 + 8 * (M : ℝ)) / (X : ℝ)) := by gcongr
      _ = (2 + 8 * (M : ℝ)) / Real.sqrt (X : ℝ) := by
          have hsX : Real.sqrt (X : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hX_pos).ne'
          have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
          field_simp [hsX, hX_pos.ne']; linarith [hsq]
  have hLtail_bd : |((M.totient : ℝ) / (M : ℝ)) * L_tail| ≤ 4 * Real.log (X : ℝ) * E_S := by
    have htot_le : (M.totient : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.totient_le M
    have hLtail_eq : L_tail = ∑ a ∈ Finset.Ioc Y X,
        Real.log ((X : ℝ) / (a : ℝ)) * (if Nat.Coprime a M then (μ a : ℝ) / (a : ℝ) else 0) := by
      simp only [L_tail, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    have habel := abel_sum_Ioc_antitone_le hYX (w := fun a => Real.log ((X : ℝ) / (a : ℝ)))
      (f := fun a => if Nat.Coprime a M then (μ a : ℝ) / (a : ℝ) else 0)
      (B := 2 * E_S) (by linarith)
      (fun a ha => by
        rcases Finset.mem_Ioc.mp ha with ⟨haY, haX⟩
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
        exact Real.log_nonneg (by rw [one_le_div ha_pos]; exact_mod_cast haX))
      (fun a b haY hab hbX => by
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
        have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
        exact Real.log_le_log (div_pos hX_pos hb_pos)
          (div_le_div_of_nonneg_left hX_pos.le ha_pos (by exact_mod_cast hab)))
      (fun t htY htX => by
        have hIoc : ∑ a ∈ Finset.Ioc Y t, (if Nat.Coprime a M then (μ a : ℝ) / (a : ℝ) else 0) = S_M t - S_M Y := by
          have hu : Finset.Icc 1 t = Finset.Icc 1 Y ∪ Finset.Ioc Y t := by
            ext a; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
          have hd : Disjoint (Finset.Icc 1 Y) (Finset.Ioc Y t) := by
            rw [Finset.disjoint_left]; intro a h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
          dsimp only [S_M]
          rw [hu, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hd), add_sub_cancel_left]
          exact (Finset.sum_filter _ _).symm
        rw [hIoc]
        exact (abs_sub _ _).trans (by linarith [hSM_bd t htY htX, hSM_bd Y le_rfl hYX]))
    have hYltX : Y < X := by
      have : Y * Y ≤ X := Nat.sqrt_le X
      nlinarith
    simp only [hYltX, ↓reduceIte] at habel
    have hw_le : Real.log ((X : ℝ) / ((Y + 1 : ℕ) : ℝ)) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (div_pos hX_pos (by positivity))
        (div_le_self hX_pos.le (by exact_mod_cast (show 1 ≤ Y + 1 by omega)))
    rw [← hLtail_eq] at habel
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M.totient : ℝ) / (M : ℝ))]
    calc ((M.totient : ℝ) / (M : ℝ)) * |L_tail|
        ≤ 1 * (2 * Real.log ((X : ℝ) / ((Y + 1 : ℕ) : ℝ)) * (2 * E_S)) :=
          mul_le_mul htot_le habel (abs_nonneg _) zero_le_one
      _ ≤ 4 * Real.log (X : ℝ) * E_S := by nlinarith
  rw [hsplit_L, mul_add]
  have hrew : ((M.totient : ℝ) / (M : ℝ)) * L_head + ((M.totient : ℝ) / (M : ℝ)) * L_tail - 1 =
      -(((∑ a ∈ (Finset.Icc 1 Y).filter (fun a => Nat.Coprime a M), ((μ a : ℝ) / (a : ℝ)) * H_M (X / a)) -
          (((M.totient : ℝ) / (M : ℝ)) * L_head + c_M * S_M Y)) +
        c_M * S_M Y +
        (∑ a ∈ (Finset.Ioc Y X).filter (fun a => Nat.Coprime a M), ((μ a : ℝ) / (a : ℝ)) * H_M (X / a))) +
      ((M.totient : ℝ) / (M : ℝ)) * L_tail := by linarith [hsplit_one]
  rw [hrew]
  have hcS : |c_M * S_M Y| ≤ (1 + Real.log (M : ℝ)) * ((M : ℝ) / (M.totient : ℝ)) * E_S := by
    rw [abs_mul]
    exact mul_le_mul hcM_bd (hSM_bd Y le_rfl hYX) (abs_nonneg _)
      (by have : 0 ≤ 1 + Real.log (M : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ (M : ℝ))]
          positivity)
  have h1 := abs_add_le
    (-(((∑ a ∈ (Finset.Icc 1 Y).filter (fun a => Nat.Coprime a M), ((μ a : ℝ) / (a : ℝ)) * H_M (X / a)) -
          (((M.totient : ℝ) / (M : ℝ)) * L_head + c_M * S_M Y)) +
        c_M * S_M Y +
        (∑ a ∈ (Finset.Ioc Y X).filter (fun a => Nat.Coprime a M), ((μ a : ℝ) / (a : ℝ)) * H_M (X / a))))
    (((M.totient : ℝ) / (M : ℝ)) * L_tail)
  rw [abs_neg] at h1
  have h2 := abs_add_le
    (((∑ a ∈ (Finset.Icc 1 Y).filter (fun a => Nat.Coprime a M), ((μ a : ℝ) / (a : ℝ)) * H_M (X / a)) -
        (((M.totient : ℝ) / (M : ℝ)) * L_head + c_M * S_M Y)) + c_M * S_M Y)
    (∑ a ∈ (Finset.Ioc Y X).filter (fun a => Nat.Coprime a M), ((μ a : ℝ) / (a : ℝ)) * H_M (X / a))
  have h3 := abs_add_le
    ((∑ a ∈ (Finset.Icc 1 Y).filter (fun a => Nat.Coprime a M), ((μ a : ℝ) / (a : ℝ)) * H_M (X / a)) -
        (((M.totient : ℝ) / (M : ℝ)) * L_head + c_M * S_M Y))
    (c_M * S_M Y)
  have hsum_eq : (2 + 8 * (M : ℝ)) / Real.sqrt (X : ℝ) +
      (1 + Real.log (M : ℝ)) * ((M : ℝ) / (M.totient : ℝ)) * E_S +
      2 * (Real.log (X : ℝ) + 1) * E_S + 4 * Real.log (X : ℝ) * E_S =
      (6 * Real.log (X : ℝ) + 2 + (1 + Real.log (M : ℝ)) * ((M : ℝ) / (M.totient : ℝ))) * E_S +
      (2 + 8 * (M : ℝ)) / Real.sqrt (X : ℝ) := by ring
  linarith

/- Section 4: CRT Unit Construction -/

lemma crt_unit_exists {W d c₁ c₂ : ℕ} (hcop_dW : Nat.Coprime d W)
    (hcop_dΔ : Nat.Coprime d (Nat.dist c₁ c₂)) {r : ZMod W}
    (hr2 : IsUnit (r + (c₂ : ZMod W))) :
    ∃ a : (ZMod (W * d))ˣ, ∀ n : ℕ,
      ((n + c₂ : ℕ) : ZMod (W * d)) = (a : ZMod (W * d)) ↔ (n : ZMod W) = r ∧ d ∣ n + c₁ := by
  have hcop_Wd : Nat.Coprime W d := hcop_dW.symm
  let e := ZMod.chineseRemainder hcop_Wd
  let b_d : ZMod d := (c₂ : ZMod d) - (c₁ : ZMod d)
  have hb_unit : IsUnit b_d := by
    rcases le_total c₁ c₂ with h | h
    · have hΔ : Nat.dist c₁ c₂ = c₂ - c₁ := Nat.dist_eq_sub_of_le h
      have hbd : b_d = ((Nat.dist c₁ c₂ : ℕ) : ZMod d) := by
        rw [hΔ, Nat.cast_sub h]
      rw [hbd]
      exact (ZMod.isUnit_iff_coprime _ _).mpr hcop_dΔ.symm
    · have hΔ : Nat.dist c₁ c₂ = c₁ - c₂ := by rw [Nat.dist_comm]; exact Nat.dist_eq_sub_of_le h
      have hbd : b_d = -((Nat.dist c₁ c₂ : ℕ) : ZMod d) := by
        rw [hΔ, Nat.cast_sub h]; ring
      rw [hbd]
      exact ((ZMod.isUnit_iff_coprime _ _).mpr hcop_dΔ.symm).neg
  let uW : (ZMod W)ˣ := hr2.unit
  let ud : (ZMod d)ˣ := hb_unit.unit
  let a : (ZMod (W * d))ˣ :=
    { val := e.symm (r + (c₂ : ZMod W), b_d)
      inv := e.symm ((uW⁻¹ : (ZMod W)ˣ), (ud⁻¹ : (ZMod d)ˣ))
      val_inv := by
        rw [← map_mul]; apply e.injective; rw [e.apply_symm_apply, map_one]
        apply Prod.ext
        · change (uW : ZMod W) * (uW⁻¹ : (ZMod W)ˣ) = 1; exact Units.mul_inv uW
        · change (ud : ZMod d) * (ud⁻¹ : (ZMod d)ˣ) = 1; exact Units.mul_inv ud
      inv_val := by
        rw [← map_mul]; apply e.injective; rw [e.apply_symm_apply, map_one]
        apply Prod.ext
        · change ((uW⁻¹ : (ZMod W)ˣ) : ZMod W) * (uW : ZMod W) = 1; exact Units.inv_mul uW
        · change ((ud⁻¹ : (ZMod d)ˣ) : ZMod d) * (ud : ZMod d) = 1; exact Units.inv_mul ud }
  refine ⟨a, fun n => ?_⟩
  have ha_eq : e (a : ZMod (W * d)) = (r + (c₂ : ZMod W), b_d) := e.apply_symm_apply _
  have he_cast : e ((n + c₂ : ℕ) : ZMod (W * d)) = (((n + c₂ : ℕ) : ZMod W), ((n + c₂ : ℕ) : ZMod d)) := by
    rw [map_natCast]; rfl
  constructor
  · intro h
    have hpair : (((n + c₂ : ℕ) : ZMod W), ((n + c₂ : ℕ) : ZMod d)) = (r + (c₂ : ZMod W), b_d) := by
      rw [← he_cast, h, ha_eq]
    have hW_eq : (n : ZMod W) + (c₂ : ZMod W) = r + (c₂ : ZMod W) := by
      simpa using congr_arg Prod.fst hpair
    have hd_eq : (n : ZMod d) + (c₂ : ZMod d) = (c₂ : ZMod d) - (c₁ : ZMod d) := by
      simpa [b_d] using congr_arg Prod.snd hpair
    refine ⟨add_right_cancel hW_eq, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination hd_eq
  · rintro ⟨hW_eq, hd_dvd⟩
    apply e.injective
    rw [he_cast, ha_eq]
    apply Prod.ext
    · simp [hW_eq]
    · have h0 : ((n + c₁ : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (n + c₁) d).mpr hd_dvd
      push_cast at h0 ⊢
      dsimp only [b_d]
      linear_combination h0

/- Section 5: Term Decomposition, 4 Term Bounds, and Main Leaf 3 Theorem -/

lemma leaf3_weight_props {N c₁ c₂ d : ℕ}
    (hc1U : c₁ ≤ Nat.sqrt (Nat.sqrt N) + 1)
    (hUN : Nat.sqrt (Nat.sqrt N) + 1 ≤ N)
    (hd1 : 1 ≤ d) (hdU : d ≤ Nat.sqrt (Nat.sqrt N) + 1) :
    let U := Nat.sqrt (Nat.sqrt N) + 1
    let L₀ := U + c₂ - c₁
    let w : ℕ → ℝ := fun M => Real.log ((M : ℝ) + (c₁ : ℝ) - (c₂ : ℝ)) - Real.log (d : ℝ)
    L₀ ≤ N + c₂ ∧
    0 ≤ w (N + c₂) ∧
    w (N + c₂) ≤ Real.log ((N + c₁ : ℕ) : ℝ) ∧
    (∀ M ∈ Finset.Ioc L₀ (N + c₂), 0 ≤ w M) ∧
    (∀ a b, L₀ < a → a ≤ b → b ≤ N + c₂ → w a ≤ w b) := by
  intro U L₀ w
  have hL0_le : L₀ ≤ N + c₂ := by dsimp only [L₀, U] at *; omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
  have hw_top : w (N + c₂) = Real.log ((N + c₁ : ℕ) : ℝ) - Real.log (d : ℝ) := by
    simp only [w, Nat.cast_add]; congr 2; ring
  have hw_top_nn : 0 ≤ w (N + c₂) := by
    rw [hw_top]
    have hle : (d : ℝ) ≤ ((N + c₁ : ℕ) : ℝ) := by exact_mod_cast (show d ≤ N + c₁ by omega)
    linarith [Real.log_le_log hd_pos hle]
  have hw_top_le : w (N + c₂) ≤ Real.log ((N + c₁ : ℕ) : ℝ) := by rw [hw_top]; linarith
  refine ⟨hL0_le, hw_top_nn, hw_top_le, ?_, ?_⟩
  · intro M hM
    rcases Finset.mem_Ioc.mp hM with ⟨hL0M, _⟩
    have harg_ge : (d : ℝ) ≤ (M : ℝ) + (c₁ : ℝ) - (c₂ : ℝ) := by
      have h1 : U + c₂ < M + c₁ := by dsimp only [L₀, U] at *; omega
      have h2 : (d : ℝ) ≤ (U : ℝ) := by exact_mod_cast hdU
      have h3 : (U : ℝ) + (c₂ : ℝ) ≤ (M : ℝ) + (c₁ : ℝ) := by exact_mod_cast h1.le
      linarith
    dsimp only [w]
    linarith [Real.log_le_log hd_pos harg_ge]
  · intro a b hLa hab _
    have ha_pos : (0 : ℝ) < (a : ℝ) + (c₁ : ℝ) - (c₂ : ℝ) := by
      have h1 : U + c₂ < a + c₁ := by dsimp only [L₀, U] at *; omega
      have h2 : (U : ℝ) + (c₂ : ℝ) < (a : ℝ) + (c₁ : ℝ) := by exact_mod_cast h1
      have h3 : (0 : ℝ) < (U : ℝ) := by positivity
      linarith
    have hab_r : (a : ℝ) + (c₁ : ℝ) - (c₂ : ℝ) ≤ (b : ℝ) + (c₁ : ℝ) - (c₂ : ℝ) := by
      have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      linarith
    dsimp only [w]
    linarith [Real.log_le_log ha_pos hab_r]

lemma leaf3_decomp {W N c₁ c₂ : ℕ} {r : ZMod W}
    (hW : 1 ≤ W) (hN : 1 ≤ N)
    (hc1U : c₁ ≤ Nat.sqrt (Nat.sqrt N) + 1)
    (a_d : (d : ℕ) → (ZMod (W * d))ˣ)
    (ha_d : ∀ d, Nat.Coprime d W → ∀ n : ℕ,
      ((n + c₂ : ℕ) : ZMod (W * d)) = (a_d d : ZMod (W * d)) ↔ (n : ZMod W) = r ∧ d ∣ n + c₁) :
    let U := Nat.sqrt (Nat.sqrt N) + 1
    let L₀ := U + c₂ - c₁
    let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
    let D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
    let w : ℕ → ℕ → ℝ := fun d M => Real.log ((M : ℝ) + (c₁ : ℝ) - (c₂ : ℝ)) - Real.log (d : ℝ)
    let ind : ℕ → ℕ → ℝ := fun d M => if (M : ZMod (W * d)) = (a_d d : ZMod (W * d)) then 1 else 0
    ((W.totient : ℝ) / (N : ℝ)) *
      ∑ d ∈ D, (μ d : ℝ) *
        ∑ n ∈ S.filter (fun n => U < n + c₁ ∧ d ∣ n + c₁),
          Real.log ((n + c₁) / d : ℕ) * ((W.totient : ℝ) / (W : ℝ) * (Λ (n + c₂) : ℝ) - 1) =
    (((W.totient : ℝ) / (N : ℝ)) *
      ∑ d ∈ D, (μ d : ℝ) * ((W.totient : ℝ) / (W : ℝ)) *
        ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M * ((ind d M - 1 / ((W * d).totient : ℝ)) * (Λ M : ℝ))) +
    (((W.totient : ℝ) / (N : ℝ)) *
      ∑ d ∈ D, (μ d : ℝ) * (1 / ((W : ℝ) * (d.totient : ℝ))) *
        ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M * ((Λ M : ℝ) - 1)) -
    (((W.totient : ℝ) / (N : ℝ)) *
      ∑ d ∈ D, (μ d : ℝ) *
        ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M * (ind d M - 1 / ((W * d : ℕ) : ℝ))) +
    (((W.totient : ℝ) / (W : ℝ)) *
      ∑ d ∈ D, (μ d : ℝ) * (1 / (d.totient : ℝ) - 1 / (d : ℝ)) *
        ((1 / (N : ℝ)) * ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M)) := by
  intro U L₀ S D w ind
  have hW_ne : (W : ℝ) ≠ 0 := by positivity
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  have hWt_ne : (W.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  -- Step 1: Rewrite LHS inner sum over M ∈ Ioc L₀ (N + c₂)
  have hinner : ∀ d ∈ D,
      ∑ n ∈ S.filter (fun n => U < n + c₁ ∧ d ∣ n + c₁),
        Real.log ((n + c₁) / d : ℕ) * ((W.totient : ℝ) / (W : ℝ) * (Λ (n + c₂) : ℝ) - 1) =
      ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M * (ind d M * ((W.totient : ℝ) / (W : ℝ) * (Λ M : ℝ) - 1)) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdIcc, hdW⟩
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdIcc).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hfilt : ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M * (ind d M * ((W.totient : ℝ) / (W : ℝ) * (Λ M : ℝ) - 1)) =
        ∑ M ∈ (Finset.Ioc L₀ (N + c₂)).filter (fun M : ℕ => (M : ZMod (W * d)) = (a_d d : ZMod (W * d))),
          w d M * ((W.totient : ℝ) / (W : ℝ) * (Λ M : ℝ) - 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun M _ => by dsimp only [ind]; split_ifs <;> ring
    rw [hfilt]
    refine Finset.sum_bij (fun n _ => n + c₂) ?_ ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnS, hU_lt, hd_dvd⟩
      rcases Finset.mem_filter.mp hnS with ⟨hnIoc, hnr⟩
      rcases Finset.mem_Ioc.mp hnIoc with ⟨_, hnN⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, by omega⟩, (ha_d d hdW n).mpr ⟨hnr, hd_dvd⟩⟩
      dsimp only [L₀, U] at *; omega
    · intro a _ b _ h; omega
    · intro M hM
      rcases Finset.mem_filter.mp hM with ⟨hMIoc, hMa⟩
      rcases Finset.mem_Ioc.mp hMIoc with ⟨hL0M, hMN⟩
      have hc2_lt : c₂ < M := by dsimp only [L₀, U] at *; omega
      refine ⟨M - c₂, ?_, Nat.sub_add_cancel hc2_lt.le⟩
      have hEq : (M - c₂) + c₂ = M := Nat.sub_add_cancel hc2_lt.le
      have hcrt := (ha_d d hdW (M - c₂)).mp (by rwa [hEq])
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hcrt.1⟩, ?_, hcrt.2⟩
      dsimp only [L₀, U] at *; omega
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨_, hU_lt, hd_dvd⟩
      have hdiv_r : (((n + c₁) / d : ℕ) : ℝ) = ((n + c₁ : ℕ) : ℝ) / (d : ℝ) := by
        rw [Nat.cast_div hd_dvd hd_pos.ne']
      have hnc1_pos : (0 : ℝ) < ((n + c₁ : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + c₁ by omega)
      have hlog_eq : Real.log ((n + c₁) / d : ℕ) = w d (n + c₂) := by
        rw [hdiv_r, Real.log_div hnc1_pos.ne' hd_pos.ne']
        simp only [w, Nat.cast_add]; congr 2; ring
      rw [hlog_eq]
  -- Step 2: Combine RHS into a single sum over d ∈ D and M ∈ Ioc L₀ (N + c₂)
  have hterm4_rew : ((W.totient : ℝ) / (W : ℝ)) *
      ∑ d ∈ D, (μ d : ℝ) * (1 / (d.totient : ℝ) - 1 / (d : ℝ)) *
        ((1 / (N : ℝ)) * ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M) =
      ((W.totient : ℝ) / (N : ℝ)) *
        ∑ d ∈ D, (μ d : ℝ) *
          ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M * (1 / ((W : ℝ) * (d.totient : ℝ)) - 1 / ((W * d : ℕ) : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [Nat.cast_mul]
    field_simp [hW_ne, hN_ne]
  rw [hterm4_rew]
  have hcombine_rhs : ∀ A1 A3 A2 A4 : ℕ → ℝ,
      ((W.totient : ℝ) / (N : ℝ)) * (∑ d ∈ D, A1 d) +
      ((W.totient : ℝ) / (N : ℝ)) * (∑ d ∈ D, A3 d) -
      ((W.totient : ℝ) / (N : ℝ)) * (∑ d ∈ D, A2 d) +
      ((W.totient : ℝ) / (N : ℝ)) * (∑ d ∈ D, A4 d) =
      ((W.totient : ℝ) / (N : ℝ)) * ∑ d ∈ D, (A1 d + A3 d - A2 d + A4 d) := by
    intro A1 A3 A2 A4
    rw [← mul_add, ← mul_sub, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hcombine_rhs]
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hinner d hd]
  rcases Finset.mem_filter.mp hd with ⟨hdIcc, hdW⟩
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdIcc).1
  have hdt_ne : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have htot_mul : ((W * d).totient : ℝ) = (W.totient : ℝ) * (d.totient : ℝ) := by
    exact_mod_cast Nat.totient_mul hdW.symm
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [htot_mul, Nat.cast_mul]
  field_simp [hW_ne, hWt_ne, hd_ne, hdt_ne]
  ring

lemma leaf3_term1_bv (hBV : (∀ θ : ℝ, θ < 1 / 2 → ∀ A : ℝ, 0 < A →
    ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      ∃ M : ℕ → ℝ,
        (∀ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, ∀ a : (ZMod q)ˣ, ∀ t ≤ x,
          |∑ n ∈ Finset.Icc 1 t,
            ((if (n : ZMod q) = (a : ZMod q) then (1 : ℝ) else 0) - 1 / (q.totient : ℝ)) *
              (Λ n : ℝ)| ≤ M q) ∧
        ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, M q ≤ C * (x : ℝ) / (Real.log (x : ℝ)) ^ A)) {W c₁ c₂ : ℕ} (hW : 1 ≤ W)
    (a_d : (d : ℕ) → (ZMod (W * d))ˣ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let L₀ := U + c₂ - c₁
      let D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
      let w : ℕ → ℕ → ℝ := fun d M => Real.log ((M : ℝ) + (c₁ : ℝ) - (c₂ : ℝ)) - Real.log (d : ℝ)
      let ind : ℕ → ℕ → ℝ := fun d M => if (M : ZMod (W * d)) = (a_d d : ZMod (W * d)) then 1 else 0
      |((W.totient : ℝ) / (N : ℝ)) *
        ∑ d ∈ D, (μ d : ℝ) * ((W.totient : ℝ) / (W : ℝ)) *
          ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M * ((ind d M - 1 / ((W * d).totient : ℝ)) * (Λ M : ℝ))| < ε / 6 := by
  obtain ⟨C_BV, hCBV_pos, hbv⟩ := hBV (1 / 3) (by norm_num) 3 (by norm_num)
  have hlim_log : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_log_big := hlim_log.eventually_gt_atTop (max 2 (96 * (W : ℝ) * C_BV / ε))
  have h_N_big : ∀ᶠ N : ℕ in atTop, max (max (c₁ + c₂ + 16) ((2 * W) ^ 12)) ((c₁ + 1) ^ 4) ≤ N :=
    eventually_ge_atTop _
  filter_upwards [h_log_big, h_N_big] with N hlogN hNbig
  intro U L₀ D w ind
  have hN16 : 16 ≤ N := le_trans (le_trans (le_trans (by omega : 16 ≤ c₁ + c₂ + 16) (le_max_left _ _)) (le_max_left _ _)) hNbig
  have hNc : c₁ + c₂ + 16 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNbig
  have hNW : (2 * W) ^ 12 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNbig
  have hNc1 : (c₁ + 1) ^ 4 ≤ N := le_trans (le_max_right _ _) hNbig
  set u0 := Nat.sqrt (Nat.sqrt N)
  have hu0_ge2 : 2 ≤ u0 := by
    have h4 : 4 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hc1U : c₁ ≤ U := by
    have h1 : (c₁ + 1) ^ 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by
      calc (c₁ + 1) ^ 2 * (c₁ + 1) ^ 2 = (c₁ + 1) ^ 4 := by ring
        _ ≤ N := hNc1)
    have h2 : c₁ + 1 ≤ u0 := Nat.le_sqrt.mpr (by simpa [sq] using h1)
    dsimp only [U]; omega
  have hu04 : u0 ^ 4 ≤ N := by
    have h1 : u0 * u0 ≤ Nat.sqrt N := Nat.sqrt_le _
    have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le _
    calc u0 ^ 4 = (u0 * u0) * (u0 * u0) := by ring
      _ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul h1 h1
      _ ≤ N := h2
  have hUN : U ≤ N := by
    have h1 : u0 ≤ Nat.sqrt N := Nat.sqrt_le_self _
    have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have h3 : 4 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    dsimp only [U]; nlinarith
  have hWU_le : W * U ≤ ⌊((N + c₂ : ℕ) : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by
    have hU2 : U ≤ 2 * u0 := by dsimp only [U]; omega
    have hWU3_le : (W * U) ^ 3 ≤ N := by
      have hpow4 : ((W * U) ^ 3) ^ 4 ≤ N ^ 4 := by
        calc ((W * U) ^ 3) ^ 4 ≤ ((W * (2 * u0)) ^ 3) ^ 4 := by gcongr
          _ = (2 * W) ^ 12 * (u0 ^ 4) ^ 3 := by ring
          _ ≤ N * N ^ 3 := Nat.mul_le_mul hNW (Nat.pow_le_pow_left hu04 3)
          _ = N ^ 4 := by ring
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Nat.zero_le _) hpow4
    have hreal : ((W * U : ℕ) : ℝ) ≤ ((N + c₂ : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
      have h3 : ((W * U : ℕ) : ℝ) ^ (3 : ℝ) ≤ ((N + c₂ : ℕ) : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact_mod_cast (le_trans hWU3_le (Nat.le_add_right N c₂))
      calc ((W * U : ℕ) : ℝ) = (((W * U : ℕ) : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ ((N + c₂ : ℕ) : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h3 (by positivity)
    exact Nat.le_floor hreal
  obtain ⟨M_BV, hM_err, hM_sum⟩ := hbv (N + c₂) (by omega)
  have hM_nn : ∀ q ∈ Finset.Icc 1 ⌊((N + c₂ : ℕ) : ℝ) ^ (1 / 3 : ℝ)⌋₊, 0 ≤ M_BV q := by
    intro q hq
    have := hM_err q hq 1 0 (Nat.zero_le _)
    simpa using (abs_nonneg _).trans this
  have hterm : ∀ d ∈ D,
      |(μ d : ℝ) * ((W.totient : ℝ) / (W : ℝ)) *
        ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M * ((ind d M - 1 / ((W * d).totient : ℝ)) * (Λ M : ℝ))| ≤
      4 * Real.log ((N + c₁ : ℕ) : ℝ) * M_BV (W * d) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdIcc, hdW⟩
    rcases Finset.mem_Icc.mp hdIcc with ⟨hd1, hdU⟩
    have hWd_mem : W * d ∈ Finset.Icc 1 ⌊((N + c₂ : ℕ) : ℝ) ^ (1 / 3 : ℝ)⌋₊ :=
      Finset.mem_Icc.mpr ⟨by nlinarith, le_trans (Nat.mul_le_mul_left W hdU) hWU_le⟩
    have hw_props := leaf3_weight_props (c₂ := c₂) hc1U hUN hd1 hdU
    dsimp only at hw_props
    have habel := abel_sum_Ioc_monotone_le hw_props.1 (hM_nn (W * d) hWd_mem)
      hw_props.2.1 hw_props.2.2.2.1 hw_props.2.2.2.2
      (fun t ht => hM_err (W * d) hWd_mem (a_d d) t ht)
    have htot_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.totient_le W
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (W.totient : ℝ) / (W : ℝ))]
    calc |(μ d : ℝ)| * ((W.totient : ℝ) / (W : ℝ)) * |∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M * ((ind d M - 1 / ((W * d).totient : ℝ)) * (Λ M : ℝ))|
        ≤ 1 * 1 * (4 * w d (N + c₂) * M_BV (W * d)) :=
          mul_le_mul (mul_le_mul (abs_moebius_le_one d) htot_le (by positivity) zero_le_one) habel (abs_nonneg _) (by norm_num)
      _ = 4 * w d (N + c₂) * M_BV (W * d) := by ring
      _ ≤ 4 * Real.log ((N + c₁ : ℕ) : ℝ) * M_BV (W * d) := by
          have := hM_nn (W * d) hWd_mem
          gcongr; exact hw_props.2.2.1
  have hsum_img : ∑ d ∈ D, M_BV (W * d) ≤ ∑ q ∈ Finset.Icc 1 ⌊((N + c₂ : ℕ) : ℝ) ^ (1 / 3 : ℝ)⌋₊, M_BV q := by
    have hinj : Set.InjOn (fun d => W * d) (D : Set ℕ) :=
      fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h
    have hsub : D.image (fun d => W * d) ⊆ Finset.Icc 1 ⌊((N + c₂ : ℕ) : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1 with ⟨hd1, hdU⟩
      exact Finset.mem_Icc.mpr ⟨by nlinarith, le_trans (Nat.mul_le_mul_left W hdU) hWU_le⟩
    rw [← Finset.sum_image (f := M_BV) (fun a ha b hb h => hinj ha hb h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => hM_nn q hq
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN2 : 2 < Real.log (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlogN
  have hlogN_eps : 96 * (W : ℝ) * C_BV / ε < Real.log (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlogN
  have hlogNc2_ge : Real.log (N : ℝ) ≤ Real.log ((N + c₂ : ℕ) : ℝ) :=
    Real.log_le_log hN_pos (by exact_mod_cast Nat.le_add_right N c₂)
  have hlogNc1_le : Real.log ((N + c₁ : ℕ) : ℝ) ≤ 2 * Real.log ((N + c₂ : ℕ) : ℝ) := by
    have hsq : ((N + c₁ : ℕ) : ℝ) ≤ ((N + c₂ : ℕ) : ℝ) ^ 2 := by
      have h1 : N + c₁ ≤ (N + c₂) * (N + c₂) := by nlinarith
      exact_mod_cast h1.trans_eq (sq _).symm
    calc Real.log ((N + c₁ : ℕ) : ℝ) ≤ Real.log (((N + c₂ : ℕ) : ℝ) ^ 2) := Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log ((N + c₂ : ℕ) : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hNc2_le : ((N + c₂ : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show N + c₂ ≤ 2 * N by omega)
  have hWt_le : (W.totient : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
  have hlog_pow3 : ((Real.log ((N + c₂ : ℕ) : ℝ)) ^ (3 : ℝ)) = (Real.log ((N + c₂ : ℕ) : ℝ)) ^ (3 : ℕ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hlog_pow3] at hM_sum
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (W.totient : ℝ) / (N : ℝ))]
  calc ((W.totient : ℝ) / (N : ℝ)) * |∑ d ∈ D, (μ d : ℝ) * ((W.totient : ℝ) / (W : ℝ)) *
          ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M * ((ind d M - 1 / ((W * d).totient : ℝ)) * (Λ M : ℝ))|
      ≤ ((W : ℝ) / (N : ℝ)) * ∑ d ∈ D, (4 * Real.log ((N + c₁ : ℕ) : ℝ) * M_BV (W * d)) := by
        refine mul_le_mul (div_le_div_of_nonneg_right hWt_le hN_pos.le)
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) (abs_nonneg _) (by positivity)
    _ = ((W : ℝ) / (N : ℝ)) * (4 * Real.log ((N + c₁ : ℕ) : ℝ)) * ∑ d ∈ D, M_BV (W * d) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ ((W : ℝ) / (N : ℝ)) * (4 * (2 * Real.log ((N + c₂ : ℕ) : ℝ))) *
          (C_BV * ((N + c₂ : ℕ) : ℝ) / (Real.log ((N + c₂ : ℕ) : ℝ)) ^ 3) := by
        have hM_sum_nn : 0 ≤ ∑ d ∈ D, M_BV (W * d) := Finset.sum_nonneg fun d hd => by
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1 with ⟨hd1, hdU⟩
          exact hM_nn (W * d) (Finset.mem_Icc.mpr ⟨by nlinarith, le_trans (Nat.mul_le_mul_left W hdU) hWU_le⟩)
        have h1 : 4 * Real.log ((N + c₁ : ℕ) : ℝ) ≤ 4 * (2 * Real.log ((N + c₂ : ℕ) : ℝ)) := by linarith
        have h2 : ∑ d ∈ D, M_BV (W * d) ≤ C_BV * ((N + c₂ : ℕ) : ℝ) / (Real.log ((N + c₂ : ℕ) : ℝ)) ^ 3 :=
          hsum_img.trans hM_sum
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 hM_sum_nn (by positivity)
    _ ≤ ((W : ℝ) / (N : ℝ)) * (4 * (2 * Real.log ((N + c₂ : ℕ) : ℝ))) *
          (C_BV * (2 * (N : ℝ)) / (Real.log ((N + c₂ : ℕ) : ℝ)) ^ 3) := by gcongr
    _ = 16 * (W : ℝ) * C_BV / (Real.log ((N + c₂ : ℕ) : ℝ)) ^ 2 := by
        have hlog_ne : Real.log ((N + c₂ : ℕ) : ℝ) ≠ 0 := by linarith
        field_simp [hN_pos.ne', hlog_ne]; ring
    _ ≤ 16 * (W : ℝ) * C_BV / Real.log (N : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) (by linarith)
        have h1 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
        have h2 : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log ((N + c₂ : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hlogNc2_ge 2
        linarith
    _ < ε / 6 := by
        rw [div_lt_iff₀ (by linarith)]
        have h1 := (div_lt_iff₀ hε).mp hlogN_eps
        linarith

lemma leaf3_term2_ap {W c₁ c₂ : ℕ} (hW : 1 ≤ W)
    (a_d : (d : ℕ) → (ZMod (W * d))ˣ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let L₀ := U + c₂ - c₁
      let D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
      let w : ℕ → ℕ → ℝ := fun d M => Real.log ((M : ℝ) + (c₁ : ℝ) - (c₂ : ℝ)) - Real.log (d : ℝ)
      let ind : ℕ → ℕ → ℝ := fun d M => if (M : ZMod (W * d)) = (a_d d : ZMod (W * d)) then 1 else 0
      |((W.totient : ℝ) / (N : ℝ)) *
        ∑ d ∈ D, (μ d : ℝ) *
          ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M * (ind d M - 1 / ((W * d : ℕ) : ℝ))| < ε / 6 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (768 * (W : ℝ) / ε)
  have hN0 : ∀ᶠ N : ℕ in atTop, max (max (c₁ + 16) ((c₁ + 1) ^ 4)) ((K + 2) ^ 4) ≤ N :=
    eventually_ge_atTop _
  filter_upwards [hN0] with N hNbig
  intro U L₀ D w ind
  have hN16 : 16 ≤ N := le_trans (le_trans (by omega : 16 ≤ c₁ + 16) (le_max_left _ _)) (le_max_left _ _) |>.trans hNbig
  have hNc1 : c₁ + 16 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNbig
  have hNc14 : (c₁ + 1) ^ 4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNbig
  have hNK4 : (K + 2) ^ 4 ≤ N := le_trans (le_max_right _ _) hNbig
  set u0 := Nat.sqrt (Nat.sqrt N)
  have hu0_geK : K + 2 ≤ u0 := by
    have h1 : (K + 2) ^ 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by
      calc (K + 2) ^ 2 * (K + 2) ^ 2 = (K + 2) ^ 4 := by ring
        _ ≤ N := hNK4)
    exact Nat.le_sqrt.mpr (by simpa [sq] using h1)
  have hc1U : c₁ ≤ U := by
    have h1 : (c₁ + 1) ^ 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by
      calc (c₁ + 1) ^ 2 * (c₁ + 1) ^ 2 = (c₁ + 1) ^ 4 := by ring
        _ ≤ N := hNc14)
    have h2 : c₁ + 1 ≤ u0 := Nat.le_sqrt.mpr (by simpa [sq] using h1)
    dsimp only [U]; omega
  have hu04 : u0 ^ 4 ≤ N := by
    have h1 : u0 * u0 ≤ Nat.sqrt N := Nat.sqrt_le _
    have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le _
    calc u0 ^ 4 = (u0 * u0) * (u0 * u0) := by ring
      _ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul h1 h1
      _ ≤ N := h2
  have hUN : U ≤ N := by
    have h1 : u0 ≤ Nat.sqrt N := Nat.sqrt_le_self _
    have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have h3 : 4 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    dsimp only [U]; nlinarith
  have hterm : ∀ d ∈ D,
      |(μ d : ℝ) * ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M * (ind d M - 1 / ((W * d : ℕ) : ℝ))| ≤
        4 * Real.log ((N + c₁ : ℕ) : ℝ) := by
    intro d hd
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1 with ⟨hd1, hdU⟩
    have hw_props := leaf3_weight_props (c₂ := c₂) hc1U hUN hd1 hdU
    dsimp only at hw_props
    have habel := abel_sum_Ioc_monotone_le hw_props.1 zero_le_one
      hw_props.2.1 hw_props.2.2.2.1 hw_props.2.2.2.2
      (fun t _ => ap_indicator_sum_sub_div_le (W * d) (by nlinarith) (a_d d : ZMod (W * d)) t)
    rw [abs_mul]
    calc |(μ d : ℝ)| * |∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M * (ind d M - 1 / ((W * d : ℕ) : ℝ))|
        ≤ 1 * (4 * w d (N + c₂) * 1) := mul_le_mul (abs_moebius_le_one d) habel (abs_nonneg _) zero_le_one
      _ = 4 * w d (N + c₂) := by ring
      _ ≤ 4 * Real.log ((N + c₁ : ℕ) : ℝ) := by linarith [hw_props.2.2.1]
  have hcardD : (D.card : ℝ) ≤ (U : ℝ) := by
    have h1 : D.card ≤ (Finset.Icc 1 U).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact_mod_cast h1
  have hlog_le : Real.log ((N + c₁ : ℕ) : ℝ) ≤ 8 * (U : ℝ) := by
    have hN_lt_U4 : N < U ^ 4 := by
      have h1 : Nat.sqrt N < U * U := Nat.lt_succ_sqrt _
      have h2 : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
      have h3 : Nat.sqrt N + 1 ≤ U * U := h1
      calc N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := h2
        _ ≤ (U * U) * (U * U) := Nat.mul_le_mul h3 h3
        _ = U ^ 4 := by ring
    have hNc1_le : ((N + c₁ : ℕ) : ℝ) ≤ (2 * (U : ℝ)) ^ 4 := by
      have h1 : N + c₁ ≤ 2 * N := by omega
      have h2 : 2 * N ≤ 16 * U ^ 4 := by nlinarith
      have h3 : ((N + c₁ : ℕ) : ℝ) ≤ 16 * (U : ℝ) ^ 4 := by exact_mod_cast le_trans h1 h2
      linarith [show (2 * (U : ℝ)) ^ 4 = 16 * (U : ℝ) ^ 4 by ring]
    calc Real.log ((N + c₁ : ℕ) : ℝ) ≤ Real.log ((2 * (U : ℝ)) ^ 4) := Real.log_le_log (by exact_mod_cast (show 0 < N + c₁ by omega)) hNc1_le
      _ = 4 * Real.log (2 * (U : ℝ)) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 4 * (2 * (U : ℝ)) := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * (U : ℝ) by positivity)]
      _ = 8 * (U : ℝ) := by ring
  have hU_le : (U : ℝ) ≤ 2 * (u0 : ℝ) := by exact_mod_cast (show U ≤ 2 * u0 by dsimp only [U]; omega)
  have hu04_r : (u0 : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hu04
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hWt_le : (W.totient : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (W.totient : ℝ) / (N : ℝ))]
  calc ((W.totient : ℝ) / (N : ℝ)) * |∑ d ∈ D, (μ d : ℝ) *
          ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M * (ind d M - 1 / ((W * d : ℕ) : ℝ))|
      ≤ ((W : ℝ) / (N : ℝ)) * ∑ _d ∈ D, (4 * Real.log ((N + c₁ : ℕ) : ℝ)) := by
        refine mul_le_mul (div_le_div_of_nonneg_right hWt_le hN_pos.le)
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) (abs_nonneg _) (by positivity)
    _ = ((W : ℝ) / (N : ℝ)) * ((D.card : ℝ) * (4 * Real.log ((N + c₁ : ℕ) : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((W : ℝ) / (N : ℝ)) * ((U : ℝ) * (4 * (8 * (U : ℝ)))) := by gcongr
    _ = 32 * (W : ℝ) * (U : ℝ) ^ 2 / (N : ℝ) := by ring
    _ ≤ 32 * (W : ℝ) * (2 * (u0 : ℝ)) ^ 2 / (u0 : ℝ) ^ 4 := by
        apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hu04_r
    _ = 128 * (W : ℝ) / (u0 : ℝ) ^ 2 := by
        have hu0_ne : (u0 : ℝ) ≠ 0 := by exact_mod_cast (show u0 ≠ 0 by omega)
        field_simp [hu0_ne]; ring
    _ ≤ 128 * (W : ℝ) / (u0 : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < u0 by omega))
        have hu0_ge1 : (1 : ℝ) ≤ (u0 : ℝ) := by exact_mod_cast (show 1 ≤ u0 by omega)
        nlinarith
    _ < ε / 6 := by
        rw [div_lt_iff₀ (by exact_mod_cast (show 0 < u0 by omega))]
        have h1 : 768 * (W : ℝ) / ε < (u0 : ℝ) := hK.trans_le (by exact_mod_cast (show K ≤ u0 by omega))
        have h2 := (div_lt_iff₀ hε).mp h1
        linarith

lemma leaf3_term3_pnt (hPsi : (∃ C_ψ : ℝ, 0 < C_ψ ∧ ∀ N : ℕ, 8 ≤ N →
    |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) - (N : ℝ)| ≤ C_ψ * (N : ℝ) / (Real.log (N : ℝ)) ^ 9)) {W c₁ c₂ : ℕ} (hW : 1 ≤ W) (hW2 : 2 ∣ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let L₀ := U + c₂ - c₁
      let D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
      let w : ℕ → ℕ → ℝ := fun d M => Real.log ((M : ℝ) + (c₁ : ℝ) - (c₂ : ℝ)) - Real.log (d : ℝ)
      |((W.totient : ℝ) / (N : ℝ)) *
        ∑ d ∈ D, (μ d : ℝ) * (1 / ((W : ℝ) * (d.totient : ℝ))) *
          ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M * ((Λ M : ℝ) - 1)| < ε / 6 := by
  obtain ⟨C_ψ, hCψ_pos, hpsi⟩ := hPsi
  let B_PNT : ℝ := max (C_ψ * 3 ^ 9) (2 * (20 : ℝ) ^ 10)
  have hBPNT_pos : 0 < B_PNT := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hlim_log : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_log_big := hlim_log.eventually_gt_atTop (max 2 (864 * B_PNT / ε))
  have h_N_big : ∀ᶠ N : ℕ in atTop, max (c₁ + c₂ + 64) ((c₁ + 1) ^ 4) ≤ N := eventually_ge_atTop _
  filter_upwards [h_log_big, h_N_big] with N hlogN hNbig
  intro U L₀ D w
  have hNc : c₁ + c₂ + 64 ≤ N := le_trans (le_max_left _ _) hNbig
  have hNc14 : (c₁ + 1) ^ 4 ≤ N := le_trans (le_max_right _ _) hNbig
  set X_N := N + c₂
  have hXN64 : 64 ≤ X_N := by omega
  have hXN_pos : (0 : ℝ) < (X_N : ℝ) := by positivity
  have hN_pos0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogXN_ge2 : 2 < Real.log (X_N : ℝ) :=
    (lt_of_le_of_lt (le_max_left _ _) hlogN).trans_le (Real.log_le_log hN_pos0 (by exact_mod_cast Nat.le_add_right N c₂))
  -- Uniform PNT bound for all t ≤ X_N
  have hPNT_unif : ∀ t ≤ X_N, |∑ M ∈ Finset.Icc 1 t, ((Λ M : ℝ) - 1)| ≤ B_PNT * (X_N : ℝ) / (Real.log (X_N : ℝ)) ^ 9 := by
    intro t ht
    have hsum_rew : ∑ M ∈ Finset.Icc 1 t, ((Λ M : ℝ) - 1) = (∑ M ∈ Finset.Icc 1 t, (Λ M : ℝ)) - (t : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
    rw [hsum_rew]
    by_cases htY : t ≤ Nat.sqrt X_N
    · have htriv : |(∑ M ∈ Finset.Icc 1 t, (Λ M : ℝ)) - (t : ℝ)| ≤ (t : ℝ) * (Real.log (X_N : ℝ) + 1) := by
        rw [← hsum_rew]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ M ∈ Finset.Icc 1 t, |(Λ M : ℝ) - 1|
            ≤ ∑ _M ∈ Finset.Icc 1 t, (Real.log (X_N : ℝ) + 1) := by
              apply Finset.sum_le_sum; intro M hM
              rcases Finset.mem_Icc.mp hM with ⟨hM1, hMt⟩
              have hΛ_nn : 0 ≤ (Λ M : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
              have hΛ_le : (Λ M : ℝ) ≤ Real.log (X_N : ℝ) :=
                ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast le_trans hMt ht))
              rw [abs_le]; constructor <;> linarith
          _ = (t : ℝ) * (Real.log (X_N : ℝ) + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      have hlog_pow10 : (Real.log (X_N : ℝ)) ^ 10 ≤ (20 : ℝ) ^ 10 * Real.sqrt (X_N : ℝ) := by
        have h1 : Real.log (X_N : ℝ) ≤ 20 * (X_N : ℝ) ^ (1 / 20 : ℝ) := by
          have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hXN_pos (1 / 20 : ℝ))
          rw [Real.log_rpow hXN_pos] at h2
          linarith
        have h3 := pow_le_pow_left₀ (by linarith) h1 10
        rw [mul_pow, ← Real.rpow_natCast ((X_N : ℝ) ^ (1 / 20 : ℝ)) 10, ← Real.rpow_mul hXN_pos.le,
          show (1 / 20 : ℝ) * ((10 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h3
        exact h3
      have ht_sqrt : (t : ℝ) ≤ Real.sqrt (X_N : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have : t ^ 2 ≤ X_N := by
          calc t ^ 2 = t * t := sq t
            _ ≤ Nat.sqrt X_N * Nat.sqrt X_N := Nat.mul_le_mul htY htY
            _ ≤ X_N := Nat.sqrt_le X_N
        exact_mod_cast this
      have hsq_eq : Real.sqrt (X_N : ℝ) * Real.sqrt (X_N : ℝ) = (X_N : ℝ) := Real.mul_self_sqrt hXN_pos.le
      calc |(∑ M ∈ Finset.Icc 1 t, (Λ M : ℝ)) - (t : ℝ)|
          ≤ Real.sqrt (X_N : ℝ) * (2 * Real.log (X_N : ℝ)) := by nlinarith
        _ = 2 * Real.sqrt (X_N : ℝ) * (Real.log (X_N : ℝ)) ^ 10 / (Real.log (X_N : ℝ)) ^ 9 := by
            have hne : Real.log (X_N : ℝ) ≠ 0 := by linarith
            field_simp [hne]
        _ ≤ 2 * Real.sqrt (X_N : ℝ) * ((20 : ℝ) ^ 10 * Real.sqrt (X_N : ℝ)) / (Real.log (X_N : ℝ)) ^ 9 := by gcongr
        _ = (2 * (20 : ℝ) ^ 10) * (X_N : ℝ) / (Real.log (X_N : ℝ)) ^ 9 := by
            have : 2 * Real.sqrt (X_N : ℝ) * ((20 : ℝ) ^ 10 * Real.sqrt (X_N : ℝ)) =
                (2 * (20 : ℝ) ^ 10) * (Real.sqrt (X_N : ℝ) * Real.sqrt (X_N : ℝ)) := by ring
            rw [this, hsq_eq]
        _ ≤ B_PNT * (X_N : ℝ) / (Real.log (X_N : ℝ)) ^ 9 := by gcongr; exact le_max_right _ _
    · push Not at htY
      have hY8 : 8 ≤ Nat.sqrt X_N := Nat.le_sqrt.mpr (by omega)
      have ht8 : 8 ≤ t := by omega
      have hlogt : (1 / 3 : ℝ) * Real.log (X_N : ℝ) ≤ Real.log (t : ℝ) := by
        have h1 : X_N < (Nat.sqrt X_N + 1) * (Nat.sqrt X_N + 1) := Nat.lt_succ_sqrt X_N
        have h2 : X_N ≤ t ^ 3 := by
          have : t * t * t = t ^ 3 := by ring
          nlinarith
        have h3 := Real.log_le_log hXN_pos (by exact_mod_cast h2 : (X_N : ℝ) ≤ (t : ℝ) ^ 3)
        rw [Real.log_pow] at h3; push_cast at h3; linarith
      calc |(∑ M ∈ Finset.Icc 1 t, (Λ M : ℝ)) - (t : ℝ)|
          ≤ C_ψ * (t : ℝ) / (Real.log (t : ℝ)) ^ 9 := hpsi t ht8
        _ ≤ C_ψ * (X_N : ℝ) / (((1 / 3 : ℝ) * Real.log (X_N : ℝ)) ^ 9) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) (pow_le_pow_left₀ (by positivity) hlogt 9)
        _ = (C_ψ * 3 ^ 9) * (X_N : ℝ) / (Real.log (X_N : ℝ)) ^ 9 := by ring
        _ ≤ B_PNT * (X_N : ℝ) / (Real.log (X_N : ℝ)) ^ 9 := by gcongr; exact le_max_left _ _
  -- Filter D to Squarefree d (μ d = 0 otherwise)
  set Dsq := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W ∧ Squarefree d)
  have hD_sq : ∑ d ∈ D, (μ d : ℝ) * (1 / ((W : ℝ) * (d.totient : ℝ))) *
        ∑ M ∈ Finset.Ioc L₀ X_N, w d M * ((Λ M : ℝ) - 1) =
      ∑ d ∈ Dsq, (μ d : ℝ) * (1 / ((W : ℝ) * (d.totient : ℝ))) *
        ∑ M ∈ Finset.Ioc L₀ X_N, w d M * ((Λ M : ℝ) - 1) := by
    symm
    refine Finset.sum_subset (fun d hd => by
      rcases Finset.mem_filter.mp hd with ⟨hdI, hdW, _⟩
      exact Finset.mem_filter.mpr ⟨hdI, hdW⟩) ?_
    intro d hd hnot
    have hnsq : ¬ Squarefree d := by
      intro hsq
      rcases Finset.mem_filter.mp hd with ⟨hdI, hdW⟩
      exact hnot (Finset.mem_filter.mpr ⟨hdI, hdW, hsq⟩)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
  set u0 := Nat.sqrt (Nat.sqrt N)
  have hc1U : c₁ ≤ U := by
    have h1 : (c₁ + 1) ^ 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by
      calc (c₁ + 1) ^ 2 * (c₁ + 1) ^ 2 = (c₁ + 1) ^ 4 := by ring
        _ ≤ N := hNc14)
    have h2 : c₁ + 1 ≤ u0 := Nat.le_sqrt.mpr (by simpa [sq] using h1)
    dsimp only [U]; omega
  have hu04 : u0 ^ 4 ≤ N := by
    have h1 : u0 * u0 ≤ Nat.sqrt N := Nat.sqrt_le _
    have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le _
    calc u0 ^ 4 = (u0 * u0) * (u0 * u0) := by ring
      _ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul h1 h1
      _ ≤ N := h2
  have hUN : U ≤ N := by
    have h1 : u0 ≤ Nat.sqrt N := Nat.sqrt_le_self _
    have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have h3 : 4 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    dsimp only [U]; nlinarith
  have hterm : ∀ d ∈ Dsq,
      |(μ d : ℝ) * (1 / ((W : ℝ) * (d.totient : ℝ))) *
        ∑ M ∈ Finset.Ioc L₀ X_N, w d M * ((Λ M : ℝ) - 1)| ≤
      (1 / (W : ℝ)) * (4 * Real.log ((N + c₁ : ℕ) : ℝ) * (B_PNT * (X_N : ℝ) / (Real.log (X_N : ℝ)) ^ 9)) *
        (1 / (d.totient : ℝ)) := by
    intro d hd
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1 with ⟨hd1, hdU⟩
    have hw_props := leaf3_weight_props (c₂ := c₂) hc1U hUN hd1 hdU
    dsimp only at hw_props
    have habel := abel_sum_Ioc_monotone_le hw_props.1 (by positivity)
      hw_props.2.1 hw_props.2.2.2.1 hw_props.2.2.2.2 hPNT_unif
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((W : ℝ) * (d.totient : ℝ)))]
    calc |(μ d : ℝ)| * (1 / ((W : ℝ) * (d.totient : ℝ))) * |∑ M ∈ Finset.Ioc L₀ X_N, w d M * ((Λ M : ℝ) - 1)|
        ≤ 1 * (1 / ((W : ℝ) * (d.totient : ℝ))) * (4 * w d X_N * (B_PNT * (X_N : ℝ) / (Real.log (X_N : ℝ)) ^ 9)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (abs_moebius_le_one d) (by positivity)) habel (abs_nonneg _) (by positivity)
      _ ≤ (1 / ((W : ℝ) * (d.totient : ℝ))) * (4 * Real.log ((N + c₁ : ℕ) : ℝ) * (B_PNT * (X_N : ℝ) / (Real.log (X_N : ℝ)) ^ 9)) := by
          rw [one_mul]; gcongr; exact hw_props.2.2.1
      _ = (1 / (W : ℝ)) * (4 * Real.log ((N + c₁ : ℕ) : ℝ) * (B_PNT * (X_N : ℝ) / (Real.log (X_N : ℝ)) ^ 9)) * (1 / (d.totient : ℝ)) := by ring
  have htot_sum := sum_inv_totient_squarefree_le U (by dsimp only [U]; omega) W hW2
  have hlogU_le : Real.log (U : ℝ) + 1 ≤ 2 * Real.log (X_N : ℝ) := by
    have h1 : Real.log (U : ℝ) ≤ Real.log (X_N : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast le_trans hUN (Nat.le_add_right N c₂))
    linarith
  have hlogNc1_le : Real.log ((N + c₁ : ℕ) : ℝ) ≤ 2 * Real.log (X_N : ℝ) := by
    have hsq : ((N + c₁ : ℕ) : ℝ) ≤ (X_N : ℝ) ^ 2 := by
      have h1 : N + c₁ ≤ X_N * X_N := by dsimp only [X_N]; nlinarith
      exact_mod_cast h1.trans_eq (sq _).symm
    calc Real.log ((N + c₁ : ℕ) : ℝ) ≤ Real.log ((X_N : ℝ) ^ 2) := Real.log_le_log (by exact_mod_cast (show 0 < N + c₁ by omega)) hsq
      _ = 2 * Real.log (X_N : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hXN_le : (X_N : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show N + c₂ ≤ 2 * N by omega)
  have hWt_le : (W.totient : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_eps : 864 * B_PNT / ε < Real.log (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlogN
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log (X_N : ℝ) := Real.log_le_log hN_pos (by exact_mod_cast Nat.le_add_right N c₂)
  rw [hD_sq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (W.totient : ℝ) / (N : ℝ))]
  calc ((W.totient : ℝ) / (N : ℝ)) * |∑ d ∈ Dsq, (μ d : ℝ) * (1 / ((W : ℝ) * (d.totient : ℝ))) *
          ∑ M ∈ Finset.Ioc L₀ X_N, w d M * ((Λ M : ℝ) - 1)|
      ≤ ((W : ℝ) / (N : ℝ)) *
          ((1 / (W : ℝ)) * (4 * Real.log ((N + c₁ : ℕ) : ℝ) * (B_PNT * (X_N : ℝ) / (Real.log (X_N : ℝ)) ^ 9)) *
            ∑ d ∈ Dsq, (1 / (d.totient : ℝ))) := by
        rw [Finset.mul_sum]
        refine mul_le_mul (div_le_div_of_nonneg_right hWt_le hN_pos.le)
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) (abs_nonneg _) (by positivity)
    _ ≤ ((W : ℝ) / (N : ℝ)) *
          ((1 / (W : ℝ)) * (4 * (2 * Real.log (X_N : ℝ)) * (B_PNT * (2 * (N : ℝ)) / (Real.log (X_N : ℝ)) ^ 9)) *
            (3 * (2 * Real.log (X_N : ℝ)))) := by
        have hsum_le : ∑ d ∈ Dsq, (1 / (d.totient : ℝ)) ≤ 3 * (2 * Real.log (X_N : ℝ)) :=
          htot_sum.trans (by linarith)
        gcongr
    _ = 96 * B_PNT / (Real.log (X_N : ℝ)) ^ 7 := by
        have hW_ne : (W : ℝ) ≠ 0 := by positivity
        have hlog_ne : Real.log (X_N : ℝ) ≠ 0 := by linarith
        field_simp [hW_ne, hN_pos.ne', hlog_ne]; ring
    _ ≤ 96 * B_PNT / Real.log (N : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) (by linarith [lt_of_le_of_lt (le_max_left _ _) hlogN])
        have h1 : Real.log (X_N : ℝ) ^ 1 ≤ Real.log (X_N : ℝ) ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
        simp only [pow_one] at h1; linarith
    _ < ε / 6 := by
        have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith [lt_of_le_of_lt (le_max_left _ _) hlogN]
        rw [div_lt_iff₀ hlogN_pos]
        have h1 := (div_lt_iff₀ hε).mp hlogN_eps
        linarith

lemma leaf3_term4_approx {W c₁ c₂ : ℕ} (hW : 1 ≤ W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let L₀ := U + c₂ - c₁
      let D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
      let w : ℕ → ℕ → ℝ := fun d M => Real.log ((M : ℝ) + (c₁ : ℝ) - (c₂ : ℝ)) - Real.log (d : ℝ)
      |((W.totient : ℝ) / (W : ℝ)) *
        ∑ d ∈ D, (μ d : ℝ) * (1 / (d.totient : ℝ) - 1 / (d : ℝ)) *
          ((1 / (N : ℝ)) * (∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M) -
            (Real.log (N : ℝ) - 1 - Real.log (d : ℝ)))| < ε / 8 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1024 * ((c₁ : ℝ) + 4) / ε)
  have hN0 : ∀ᶠ N : ℕ in atTop, max (max (c₁ + 16) ((c₁ + 1) ^ 4)) ((K + 2) ^ 4) ≤ N :=
    eventually_ge_atTop _
  filter_upwards [hN0] with N hNbig
  intro U L₀ D w
  have hNc1 : c₁ + 16 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNbig
  have hNc14 : (c₁ + 1) ^ 4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNbig
  have hNK4 : (K + 2) ^ 4 ≤ N := le_trans (le_max_right _ _) hNbig
  set u0 := Nat.sqrt (Nat.sqrt N)
  have hu0_geK : K + 2 ≤ u0 := by
    have h1 : (K + 2) ^ 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by
      calc (K + 2) ^ 2 * (K + 2) ^ 2 = (K + 2) ^ 4 := by ring
        _ ≤ N := hNK4)
    exact Nat.le_sqrt.mpr (by simpa [sq] using h1)
  have hc1U : c₁ ≤ U := by
    have h1 : (c₁ + 1) ^ 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by
      calc (c₁ + 1) ^ 2 * (c₁ + 1) ^ 2 = (c₁ + 1) ^ 4 := by ring
        _ ≤ N := hNc14)
    have h2 : c₁ + 1 ≤ u0 := Nat.le_sqrt.mpr (by simpa [sq] using h1)
    dsimp only [U]; omega
  have hu04 : u0 ^ 4 ≤ N := by
    have h1 : u0 * u0 ≤ Nat.sqrt N := Nat.sqrt_le _
    have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le _
    calc u0 ^ 4 = (u0 * u0) * (u0 * u0) := by ring
      _ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul h1 h1
      _ ≤ N := h2
  have hUN : U ≤ N := by
    have h1 : u0 ≤ Nat.sqrt N := Nat.sqrt_le_self _
    have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have h3 : 4 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    dsimp only [U]; nlinarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_ge1 : 1 ≤ Real.log ((N + c₁ : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < N + c₁ by omega))]
    have : (16 : ℝ) ≤ ((N + c₁ : ℕ) : ℝ) := by exact_mod_cast (show 16 ≤ N + c₁ by omega)
    linarith [Real.exp_one_lt_d9]
  -- Bound the inner error for each d ∈ D
  have hinner_err : ∀ d ∈ D,
      |(1 / (N : ℝ)) * (∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M) - (Real.log (N : ℝ) - 1 - Real.log (d : ℝ))| ≤
        (2 * (U : ℝ) + (c₁ : ℝ) + 2) * Real.log ((N + c₁ : ℕ) : ℝ) / (N : ℝ) := by
    intro d hd
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1 with ⟨hd1, hdU⟩
    -- Reindex M ∈ Ioc L₀ (N + c₂) to j = M + c₁ - c₂ ∈ Ioc U (N + c₁)
    have hsum_w : ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M =
        (∑ j ∈ Finset.Ioc U (N + c₁), Real.log (j : ℝ)) - ((N + c₁ - U : ℕ) : ℝ) * Real.log (d : ℝ) := by
      rw [show (∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M) =
            (∑ M ∈ Finset.Ioc L₀ (N + c₂), Real.log ((M : ℝ) + (c₁ : ℝ) - (c₂ : ℝ))) -
            (∑ _M ∈ Finset.Ioc L₀ (N + c₂), Real.log (d : ℝ)) from Finset.sum_sub_distrib _ _]
      congr 1
      · refine Finset.sum_bij (fun M _ => M + c₁ - c₂) ?_ ?_ ?_ ?_
        · intro M hM; rcases Finset.mem_Ioc.mp hM with ⟨h1, h2⟩
          refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩ <;> (dsimp only [L₀, U] at *; omega)
        · intro a ha b hb h; rcases Finset.mem_Ioc.mp ha with ⟨ha1, _⟩; rcases Finset.mem_Ioc.mp hb with ⟨hb1, _⟩
          dsimp only [L₀, U] at *; omega
        · intro j hj; rcases Finset.mem_Ioc.mp hj with ⟨h1, h2⟩
          refine ⟨j + c₂ - c₁, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩ <;> (dsimp only [L₀, U] at *; omega)
        · intro M hM; rcases Finset.mem_Ioc.mp hM with ⟨h1, _⟩
          have hc2_le : c₂ ≤ M + c₁ := by dsimp only [L₀, U] at *; omega
          congr 1
          have hcast : ((M + c₁ - c₂ : ℕ) : ℝ) = (M : ℝ) + (c₁ : ℝ) - (c₂ : ℝ) := by
            rw [Nat.cast_sub hc2_le, Nat.cast_add]
          exact hcast.symm
      · rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
        congr 1; exact_mod_cast (show N + c₂ - L₀ = N + c₁ - U by dsimp only [L₀, U]; omega)
    -- Rewrite ∑ j ∈ Ioc U (N + c₁), log j = ∑_{1..N} log j - ∑_{1..U} log j + ∑_{N < j ≤ N + c₁} log j
    have hlog_split : ∑ j ∈ Finset.Ioc U (N + c₁), Real.log (j : ℝ) =
        (∑ j ∈ Finset.Icc 1 N, Real.log (j : ℝ)) -
        (∑ j ∈ Finset.Icc 1 U, Real.log (j : ℝ)) +
        (∑ j ∈ Finset.Ioc N (N + c₁), Real.log (j : ℝ)) := by
      have hu1 : Finset.Icc 1 (N + c₁) = Finset.Icc 1 U ∪ Finset.Ioc U (N + c₁) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hd1' : Disjoint (Finset.Icc 1 U) (Finset.Ioc U (N + c₁)) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      have hu2 : Finset.Icc 1 (N + c₁) = Finset.Icc 1 N ∪ Finset.Ioc N (N + c₁) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hd2' : Disjoint (Finset.Icc 1 N) (Finset.Ioc N (N + c₁)) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      have hsum1 : ∑ j ∈ Finset.Icc 1 (N + c₁), Real.log (j : ℝ) =
          (∑ j ∈ Finset.Icc 1 U, Real.log (j : ℝ)) + ∑ j ∈ Finset.Ioc U (N + c₁), Real.log (j : ℝ) := by
        rw [hu1, Finset.sum_union hd1']
      have hsum2 : ∑ j ∈ Finset.Icc 1 (N + c₁), Real.log (j : ℝ) =
          (∑ j ∈ Finset.Icc 1 N, Real.log (j : ℝ)) + ∑ j ∈ Finset.Ioc N (N + c₁), Real.log (j : ℝ) := by
        rw [hu2, Finset.sum_union hd2']
      linarith
    have h1 := sum_log_Icc_approx N (by omega)
    have h2 : |∑ j ∈ Finset.Icc 1 U, Real.log (j : ℝ)| ≤ (U : ℝ) * Real.log ((N + c₁ : ℕ) : ℝ) := by
      have hnn : 0 ≤ ∑ j ∈ Finset.Icc 1 U, Real.log (j : ℝ) :=
        Finset.sum_nonneg fun j hj => Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hj).1)
      rw [abs_of_nonneg hnn]
      calc ∑ j ∈ Finset.Icc 1 U, Real.log (j : ℝ)
          ≤ ∑ _j ∈ Finset.Icc 1 U, Real.log ((N + c₁ : ℕ) : ℝ) := by
            apply Finset.sum_le_sum; intro j hj
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hjU⟩
            exact Real.log_le_log (by positivity) (by exact_mod_cast (show j ≤ N + c₁ by omega))
        _ = (U : ℝ) * Real.log ((N + c₁ : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    have h3 : |∑ j ∈ Finset.Ioc N (N + c₁), Real.log (j : ℝ)| ≤ (c₁ : ℝ) * Real.log ((N + c₁ : ℕ) : ℝ) := by
      have hnn : 0 ≤ ∑ j ∈ Finset.Ioc N (N + c₁), Real.log (j : ℝ) :=
        Finset.sum_nonneg fun j hj => Real.log_nonneg (by exact_mod_cast (show 1 ≤ j by have := (Finset.mem_Ioc.mp hj).1; omega))
      rw [abs_of_nonneg hnn]
      calc ∑ j ∈ Finset.Ioc N (N + c₁), Real.log (j : ℝ)
          ≤ ∑ _j ∈ Finset.Ioc N (N + c₁), Real.log ((N + c₁ : ℕ) : ℝ) := by
            apply Finset.sum_le_sum; intro j hj
            rcases Finset.mem_Ioc.mp hj with ⟨hj1, hj2⟩
            exact Real.log_le_log (by exact_mod_cast (show 0 < j by omega)) (by exact_mod_cast hj2)
        _ = (c₁ : ℝ) * Real.log ((N + c₁ : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.add_sub_cancel_left]
    have h4 : |((U : ℝ) - (c₁ : ℝ)) * Real.log (d : ℝ)| ≤ (U : ℝ) * Real.log ((N + c₁ : ℕ) : ℝ) := by
      have hUc1 : 0 ≤ (U : ℝ) - (c₁ : ℝ) := by
        have : (c₁ : ℝ) ≤ (U : ℝ) := by exact_mod_cast hc1U
        linarith
      have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
      have hlogd_le : Real.log (d : ℝ) ≤ Real.log ((N + c₁ : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show d ≤ N + c₁ by omega))
      rw [abs_mul, abs_of_nonneg hUc1, abs_of_nonneg hlogd_nn]
      have : (U : ℝ) - (c₁ : ℝ) ≤ (U : ℝ) := by linarith [show (0 : ℝ) ≤ (c₁ : ℝ) by positivity]
      exact mul_le_mul this hlogd_le hlogd_nn (by positivity)
    have hcast_sub : ((N + c₁ - U : ℕ) : ℝ) = (N : ℝ) + (c₁ : ℝ) - (U : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
    have hrew_all : (1 / (N : ℝ)) * (∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M) - (Real.log (N : ℝ) - 1 - Real.log (d : ℝ)) =
        (((∑ j ∈ Finset.Icc 1 N, Real.log (j : ℝ)) - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ))) -
         (∑ j ∈ Finset.Icc 1 U, Real.log (j : ℝ)) +
         (∑ j ∈ Finset.Ioc N (N + c₁), Real.log (j : ℝ)) +
         ((U : ℝ) - (c₁ : ℝ)) * Real.log (d : ℝ)) / (N : ℝ) := by
      rw [hsum_w, hlog_split, hcast_sub]
      field_simp [hN_pos.ne']; ring
    rw [hrew_all, abs_div, abs_of_pos hN_pos]
    apply div_le_div_of_nonneg_right _ hN_pos.le
    have hlogN_le : Real.log (N : ℝ) ≤ Real.log ((N + c₁ : ℕ) : ℝ) :=
      Real.log_le_log hN_pos (by exact_mod_cast Nat.le_add_right N c₁)
    set A := (∑ j ∈ Finset.Icc 1 N, Real.log (j : ℝ)) - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ))
    set B := ∑ j ∈ Finset.Icc 1 U, Real.log (j : ℝ)
    set C := ∑ j ∈ Finset.Ioc N (N + c₁), Real.log (j : ℝ)
    set E := ((U : ℝ) - (c₁ : ℝ)) * Real.log (d : ℝ)
    have ht1 := abs_add_le (A - B + C) E
    have ht2 := abs_add_le (A - B) C
    have ht3 := abs_sub A B
    have hsum_eq : 2 * Real.log ((N + c₁ : ℕ) : ℝ) + (U : ℝ) * Real.log ((N + c₁ : ℕ) : ℝ) +
        (c₁ : ℝ) * Real.log ((N + c₁ : ℕ) : ℝ) + (U : ℝ) * Real.log ((N + c₁ : ℕ) : ℝ) =
        (2 * (U : ℝ) + (c₁ : ℝ) + 2) * Real.log ((N + c₁ : ℕ) : ℝ) := by ring
    linarith
  have hlog_le : Real.log ((N + c₁ : ℕ) : ℝ) ≤ 8 * (U : ℝ) := by
    have hN_lt_U4 : N < U ^ 4 := by
      have h1 : Nat.sqrt N < U * U := Nat.lt_succ_sqrt _
      have h2 : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
      calc N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := h2
        _ ≤ (U * U) * (U * U) := Nat.mul_le_mul h1 h1
        _ = U ^ 4 := by ring
    have hNc1_le : ((N + c₁ : ℕ) : ℝ) ≤ (2 * (U : ℝ)) ^ 4 := by
      have h1 : N + c₁ ≤ 2 * N := by omega
      have h2 : 2 * N ≤ 16 * U ^ 4 := by nlinarith
      have h3 : ((N + c₁ : ℕ) : ℝ) ≤ 16 * (U : ℝ) ^ 4 := by exact_mod_cast le_trans h1 h2
      linarith [show (2 * (U : ℝ)) ^ 4 = 16 * (U : ℝ) ^ 4 by ring]
    calc Real.log ((N + c₁ : ℕ) : ℝ) ≤ Real.log ((2 * (U : ℝ)) ^ 4) := Real.log_le_log (by exact_mod_cast (show 0 < N + c₁ by omega)) hNc1_le
      _ = 4 * Real.log (2 * (U : ℝ)) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 4 * (2 * (U : ℝ)) := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * (U : ℝ) by positivity)]
      _ = 8 * (U : ℝ) := by ring
  have hterm : ∀ d ∈ D,
      |(μ d : ℝ) * (1 / (d.totient : ℝ) - 1 / (d : ℝ)) *
        ((1 / (N : ℝ)) * (∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M) - (Real.log (N : ℝ) - 1 - Real.log (d : ℝ)))| ≤
      (2 * (U : ℝ) + (c₁ : ℝ) + 2) * Real.log ((N + c₁ : ℕ) : ℝ) / (N : ℝ) := by
    intro d hd
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1 with ⟨hd1, _⟩
    have hdt_ge1 : (1 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hdiff_le1 : |1 / (d.totient : ℝ) - 1 / (d : ℝ)| ≤ 1 := by
      have h1 : 0 ≤ 1 / (d.totient : ℝ) := by positivity
      have h2 : 1 / (d.totient : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hdt_ge1
      have h3 : 0 ≤ 1 / (d : ℝ) := by positivity
      have h4 : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hd_ge1
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_mul]
    calc |(μ d : ℝ)| * |1 / (d.totient : ℝ) - 1 / (d : ℝ)| *
          |(1 / (N : ℝ)) * (∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M) - (Real.log (N : ℝ) - 1 - Real.log (d : ℝ))|
        ≤ 1 * 1 * ((2 * (U : ℝ) + (c₁ : ℝ) + 2) * Real.log ((N + c₁ : ℕ) : ℝ) / (N : ℝ)) :=
          mul_le_mul (mul_le_mul (abs_moebius_le_one d) hdiff_le1 (abs_nonneg _) zero_le_one) (hinner_err d hd) (abs_nonneg _) (by norm_num)
      _ = (2 * (U : ℝ) + (c₁ : ℝ) + 2) * Real.log ((N + c₁ : ℕ) : ℝ) / (N : ℝ) := by ring
  have htot_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.totient_le W
  have hcardD : (D.card : ℝ) ≤ (U : ℝ) := by
    have h1 : D.card ≤ (Finset.Icc 1 U).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1; exact_mod_cast h1
  have hU_le : (U : ℝ) ≤ 2 * (u0 : ℝ) := by exact_mod_cast (show U ≤ 2 * u0 by dsimp only [U]; omega)
  have hu04_r : (u0 : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hu04
  have h2U_le : 2 * (U : ℝ) + (c₁ : ℝ) + 2 ≤ ((c₁ : ℝ) + 4) * (U : ℝ) := by
    have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 1 ≤ U by dsimp only [U]; omega)
    nlinarith
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (W.totient : ℝ) / (W : ℝ))]
  calc ((W.totient : ℝ) / (W : ℝ)) * |∑ d ∈ D, (μ d : ℝ) * (1 / (d.totient : ℝ) - 1 / (d : ℝ)) *
          ((1 / (N : ℝ)) * (∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M) - (Real.log (N : ℝ) - 1 - Real.log (d : ℝ)))|
      ≤ 1 * ((D.card : ℝ) * ((2 * (U : ℝ) + (c₁ : ℝ) + 2) * Real.log ((N + c₁ : ℕ) : ℝ) / (N : ℝ))) := by
        refine mul_le_mul htot_le ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _) zero_le_one
        calc _ ≤ ∑ _d ∈ D, ((2 * (U : ℝ) + (c₁ : ℝ) + 2) * Real.log ((N + c₁ : ℕ) : ℝ) / (N : ℝ)) :=
                Finset.sum_le_sum hterm
          _ = (D.card : ℝ) * ((2 * (U : ℝ) + (c₁ : ℝ) + 2) * Real.log ((N + c₁ : ℕ) : ℝ) / (N : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (U : ℝ) * ((((c₁ : ℝ) + 4) * (U : ℝ)) * (8 * (U : ℝ)) / (N : ℝ)) := by rw [one_mul]; gcongr
    _ = 8 * ((c₁ : ℝ) + 4) * (U : ℝ) ^ 3 / (N : ℝ) := by ring
    _ ≤ 8 * ((c₁ : ℝ) + 4) * (2 * (u0 : ℝ)) ^ 3 / (u0 : ℝ) ^ 4 := by
        have hu0_pos : (0 : ℝ) < (u0 : ℝ) := by exact_mod_cast (show 0 < u0 by omega)
        apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hu04_r
    _ = 64 * ((c₁ : ℝ) + 4) / (u0 : ℝ) := by
        have hu0_ne : (u0 : ℝ) ≠ 0 := by exact_mod_cast (show u0 ≠ 0 by omega)
        field_simp [hu0_ne]; ring
    _ < ε / 8 := by
        rw [div_lt_iff₀ (by exact_mod_cast (show 0 < u0 by omega))]
        have h1 : 1024 * ((c₁ : ℝ) + 4) / ε < (u0 : ℝ) := hK.trans_le (by exact_mod_cast (show K ≤ u0 by omega))
        have h2 := (div_lt_iff₀ hε).mp h1
        linarith

lemma leaf3_term4_divisor_swap (W U : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
      (μ d : ℝ) * (1 / (d.totient : ℝ) - 1 / (d : ℝ)) * f d =
    ∑ b ∈ (Finset.Icc 2 U).filter (fun b => Nat.Coprime b W ∧ Squarefree b),
      ((μ b : ℝ) / ((b : ℝ) * (b.totient : ℝ))) *
        ∑ a ∈ (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W)),
          ((μ a : ℝ) / (a : ℝ)) * f (a * b) := by
  set D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
  set Dsq := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W ∧ Squarefree d)
  set Bset := (Finset.Icc 2 U).filter (fun b => Nat.Coprime b W ∧ Squarefree b)
  -- Drop non-squarefree d on LHS
  have h1 : ∑ d ∈ D, (μ d : ℝ) * (1 / (d.totient : ℝ) - 1 / (d : ℝ)) * f d =
      ∑ d ∈ Dsq, (μ d : ℝ) * (1 / (d.totient : ℝ) - 1 / (d : ℝ)) * f d := by
    symm
    refine Finset.sum_subset (fun d hd => by
      rcases Finset.mem_filter.mp hd with ⟨hdI, hdW, _⟩; exact Finset.mem_filter.mpr ⟨hdI, hdW⟩) ?_
    intro d hd hnot
    have hnsq : ¬ Squarefree d := by
      intro hsq; rcases Finset.mem_filter.mp hd with ⟨hdI, hdW⟩
      exact hnot (Finset.mem_filter.mpr ⟨hdI, hdW, hsq⟩)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
  rw [h1]
  -- Expand (1 / φ d - 1 / d) via squarefree_div_totient_eq_sum_divisors
  have h2 : ∑ d ∈ Dsq, (μ d : ℝ) * (1 / (d.totient : ℝ) - 1 / (d : ℝ)) * f d =
      ∑ d ∈ Dsq, ∑ b ∈ d.divisors.filter (1 < ·),
        ((μ b : ℝ) / ((b : ℝ) * (b.totient : ℝ))) * (((μ (d / b) : ℝ) / ((d / b : ℕ) : ℝ)) * f d) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rcases Finset.mem_filter.mp hd with ⟨hdI, _, hdsq⟩
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have hdiv := squarefree_div_totient_eq_sum_divisors hd1 hdsq
    have hsplit1 : d.divisors = insert 1 (d.divisors.filter (1 < ·)) := by
      ext b; simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨hbd, hne⟩
        have hb1 : 1 ≤ b := Nat.pos_of_dvd_of_pos hbd (by omega)
        by_cases hb : b = 1
        · left; exact hb
        · right; exact ⟨⟨hbd, hne⟩, by omega⟩
      · rintro (rfl | ⟨h, _⟩)
        · exact ⟨one_dvd d, by omega⟩
        · exact h
    rw [hsplit1, Finset.sum_insert (by simp)] at hdiv
    simp only [Nat.totient_one, Nat.cast_one, div_one] at hdiv
    have hsub : 1 / (d.totient : ℝ) - 1 / (d : ℝ) = (1 / (d : ℝ)) * ∑ b ∈ d.divisors.filter (1 < ·), (1 : ℝ) / (b.totient : ℝ) := by
      have hsub1 : (d : ℝ) / (d.totient : ℝ) - 1 = ∑ b ∈ d.divisors.filter (1 < ·), (1 : ℝ) / (b.totient : ℝ) := by linarith
      rw [← hsub1]; field_simp [hd_ne]
    rw [hsub, show (μ d : ℝ) * ((1 / (d : ℝ)) * ∑ b ∈ d.divisors.filter (1 < ·), (1 : ℝ) / (b.totient : ℝ)) * f d =
        ((μ d : ℝ) * (1 / (d : ℝ)) * f d) * ∑ b ∈ d.divisors.filter (1 < ·), (1 : ℝ) / (b.totient : ℝ) by ring,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbd : b ∣ d := (Nat.mem_divisors.mp (Finset.mem_filter.mp hb).1).1
    have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hbd (by omega)
    have hcop_db : Nat.Coprime (d / b) b := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set p := (Nat.gcd (d / b) b).minFac
      have hp : p.Prime := Nat.minFac_prime hne
      have hp1 : p ∣ d / b := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hp2 : p ∣ b := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hpp : p * p ∣ d := by rw [← Nat.div_mul_cancel hbd]; exact mul_dvd_mul hp1 hp2
      have hu := hdsq p hpp; rw [Nat.isUnit_iff] at hu; have := hp.two_le; omega
    have hmu : (μ d : ℝ) = (μ (d / b) : ℝ) * (μ b : ℝ) := by
      have hmul : (d / b) * b = d := Nat.div_mul_cancel hbd
      nth_rw 1 [← hmul]; rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_db, Int.cast_mul]
    have hprod : ((d / b : ℕ) : ℝ) * (b : ℝ) = (d : ℝ) := by exact_mod_cast Nat.div_mul_cancel hbd
    have hbt_ne : (b.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hb_pos).ne'
    have hb_ne : (b : ℝ) ≠ 0 := by positivity
    have hdb_ne : ((d / b : ℕ) : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod; exact hd_ne hprod.symm
    rw [hmu]
    field_simp [hd_ne, hb_ne, hdb_ne, hbt_ne]
    linear_combination (μ (d / b) : ℝ) * (μ b : ℝ) * f d * hprod
  rw [h2]
  -- Drop non-squarefree a on RHS
  have hrhs_sq : ∑ b ∈ Bset, ((μ b : ℝ) / ((b : ℝ) * (b.totient : ℝ))) *
        ∑ a ∈ (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W)), ((μ a : ℝ) / (a : ℝ)) * f (a * b) =
      ∑ b ∈ Bset, ∑ a ∈ (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W) ∧ Squarefree a),
        ((μ b : ℝ) / ((b : ℝ) * (b.totient : ℝ))) * (((μ a : ℝ) / (a : ℝ)) * f (a * b)) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_subset (fun a ha => by
      rcases Finset.mem_filter.mp ha with ⟨haI, haC, _⟩; exact Finset.mem_filter.mpr ⟨haI, haC⟩) ?_
    intro a ha hnot
    have hnsq : ¬ Squarefree a := by
      intro hsq; rcases Finset.mem_filter.mp ha with ⟨haI, haC⟩
      exact hnot (Finset.mem_filter.mpr ⟨haI, haC, hsq⟩)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
  rw [hrhs_sq]
  rw [Finset.sum_sigma' Dsq (fun d => d.divisors.filter (1 < ·))
      (fun d b => ((μ b : ℝ) / ((b : ℝ) * (b.totient : ℝ))) * (((μ (d / b) : ℝ) / ((d / b : ℕ) : ℝ)) * f d))]
  rw [Finset.sum_sigma' Bset (fun b => (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W) ∧ Squarefree a))
      (fun b a => ((μ b : ℝ) / ((b : ℝ) * (b.totient : ℝ))) * (((μ a : ℝ) / (a : ℝ)) * f (a * b)))]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨d, b⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hd, hb⟩
    rcases Finset.mem_filter.mp hd with ⟨hdI, hdW, hdsq⟩
    rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdU⟩
    rcases Finset.mem_filter.mp hb with ⟨hbdiv, hbgt1⟩
    have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd1
    have hbd : b ∣ d := (Nat.mem_divisors.mp hbdiv).1
    have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hbd hd_pos
    have hb_le : b ≤ d := Nat.le_of_dvd hd_pos hbd
    have hdb_pos : 1 ≤ d / b := Nat.div_pos hb_le hb_pos
    have hdb_le : d / b ≤ U / b := Nat.div_le_div_right hdU
    have hcop_db : Nat.Coprime (d / b) b := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set p := (Nat.gcd (d / b) b).minFac
      have hp : p.Prime := Nat.minFac_prime hne
      have hp1 : p ∣ d / b := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hp2 : p ∣ b := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hpp : p * p ∣ d := by rw [← Nat.div_mul_cancel hbd]; exact mul_dvd_mul hp1 hp2
      have hu := hdsq p hpp; rw [Nat.isUnit_iff] at hu; have := hp.two_le; omega
    have hdb_dvd : d / b ∣ d := Nat.div_dvd_of_dvd hbd
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbgt1, le_trans hb_le hdU⟩,
      hdW.coprime_dvd_left hbd, hdsq.squarefree_of_dvd hbd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdb_pos, hdb_le⟩,
        hcop_db.mul_right (hdW.coprime_dvd_left hdb_dvd), hdsq.squarefree_of_dvd hdb_dvd⟩⟩
  · intro ⟨d1, b1⟩ hp1 ⟨d2, b2⟩ hp2 heq
    have h1 : b1 = b2 := by simpa using congr_arg Sigma.fst heq
    subst h1
    have hq : d1 / b1 = d2 / b1 := by simpa using congr_arg Sigma.snd heq
    have hbd1 : b1 ∣ d1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp1).2).1).1
    have hbd2 : b1 ∣ d2 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp2).2).1).1
    have hd : d1 = d2 := by rw [← Nat.div_mul_cancel hbd1, ← Nat.div_mul_cancel hbd2, hq]
    subst hd; rfl
  · intro ⟨b, a⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hb, ha⟩
    rcases Finset.mem_filter.mp hb with ⟨hbI, hbW, hbsq⟩
    rcases Finset.mem_Icc.mp hbI with ⟨hb2, hbU⟩
    rcases Finset.mem_filter.mp ha with ⟨haI, ha_bW, hasq⟩
    rcases Finset.mem_Icc.mp haI with ⟨ha1, haUb⟩
    have hb_pos : 0 < b := lt_trans zero_lt_one hb2
    have hab_pos : 1 ≤ a * b := by nlinarith
    have hab_le : a * b ≤ U := (Nat.le_div_iff_mul_le hb_pos).mp haUb
    have ha_cop_b : Nat.Coprime a b := ha_bW.coprime_dvd_right (dvd_mul_right b W)
    have ha_cop_W : Nat.Coprime a W := ha_bW.coprime_dvd_right (dvd_mul_left W b)
    have hab_sq : Squarefree (a * b) := (Nat.squarefree_mul ha_cop_b).mpr ⟨hasq, hbsq⟩
    refine ⟨⟨a * b, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hab_pos, hab_le⟩,
      ha_cop_W.mul_left hbW, hab_sq⟩,
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left b a, by linarith⟩, hb2⟩⟩, ?_⟩
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel a hb_pos))
  · intro ⟨d, b⟩ hp
    have hbd : b ∣ d := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1).1
    simp only [Nat.div_mul_cancel hbd]

set_option maxHeartbeats 1600000 in
lemma leaf3_term4_main (hMu : (∃ C_μ : ℝ, 0 < C_μ ∧ ∀ N : ℕ, 8 ≤ N →
    |∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ)| ≤ C_μ / (Real.log (N : ℝ)) ^ 9)) {W P₀ c₁ c₂ : ℕ} (hW : 1 ≤ W) (hW2 : 2 ∣ W)
    (hP0 : 5 ≤ P₀) (hWp : ∀ b, Nat.Coprime b W → ∀ p, p.Prime → p ∣ b → P₀ ≤ p)
    {ε : ℝ} (hε : 0 < ε) (hP0_eps : 4 / Real.sqrt ((P₀ - 1 : ℕ) : ℝ) < ε / 4) :
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let L₀ := U + c₂ - c₁
      let D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
      let w : ℕ → ℕ → ℝ := fun d M => Real.log ((M : ℝ) + (c₁ : ℝ) - (c₂ : ℝ)) - Real.log (d : ℝ)
      |((W.totient : ℝ) / (W : ℝ)) *
        ∑ d ∈ D, (μ d : ℝ) * (1 / (d.totient : ℝ) - 1 / (d : ℝ)) *
          ((1 / (N : ℝ)) * ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M)| < ε / 2 := by
  obtain ⟨C_μ, hCμ_pos, hmu⟩ := hMu
  let C_W : ℝ := ∏ p ∈ W.primeFactors, (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)⁻¹
  have hCW_pos : 0 < C_W := Finset.prod_pos fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hlt1 : ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; exact Real.one_lt_rpow (by exact_mod_cast hpp.one_lt) (by norm_num)
    have : 0 < 1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by linarith
    positivity
  have happrox := leaf3_term4_approx (W := W) (c₁ := c₁) (c₂ := c₂) hW hε
  -- Growth thresholds: log N large, N^(1/100) beats (log N)^20 and W constants
  have hlim_log : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let K_log : ℝ := max (max 16 ((1000 / ε) ^ 2))
    (max (100000 * (W : ℝ) * C_μ * 3 ^ 9 * 16 ^ 9 / ε)
      (100000 * (W : ℝ) ^ 2 * (1 + Real.log (W : ℝ)) * C_μ * 3 ^ 9 * 32 ^ 9))
  have h_log_big := hlim_log.eventually_gt_atTop K_log
  -- Also N large enough that (Real.log N)^5 ≤ (N : ℝ)^(1/16) and (N : ℝ)^(1/64) beats C_W * W * (log N)^20 / ε
  have h_rpow_big : ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ 15 * (1 + C_W) * ((W : ℝ) + 1) ^ 3 * (1 + 1 / ε) ≤ (N : ℝ) ^ (1 / 128 : ℝ) := by
    -- Real.log N = 2000 * Real.log (N^(1/2000)) ≤ 2000 * N^(1/2000), so (log N)^15 ≤ 2000^15 * N^(15/2000)
    -- and 1/128 - 15/2000 = (250 - 240) / 32000 = 1/3200 > 0!
    let C_aux : ℝ := (2000 : ℝ) ^ 15 * (1 + C_W) * ((W : ℝ) + 1) ^ 3 * (1 + 1 / ε)
    have hlim_pow : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 3200 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3200)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlim_pow.eventually_ge_atTop C_aux, eventually_ge_atTop 16] with N hNpow hN16
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlog_le : Real.log (N : ℝ) ≤ 2000 * (N : ℝ) ^ (1 / 2000 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos (1 / 2000 : ℝ))
      rw [Real.log_rpow hN_pos] at h1; linarith
    have hlog15 : (Real.log (N : ℝ)) ^ 15 ≤ (2000 : ℝ) ^ 15 * (N : ℝ) ^ (15 / 2000 : ℝ) := by
      have hnn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
      have h1 := pow_le_pow_left₀ hnn hlog_le 15
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 2000 : ℝ)) 15, ← Real.rpow_mul hN_pos.le,
        show (1 / 2000 : ℝ) * ((15 : ℕ) : ℝ) = 15 / 2000 by norm_num] at h1
      exact h1
    calc (Real.log (N : ℝ)) ^ 15 * (1 + C_W) * ((W : ℝ) + 1) ^ 3 * (1 + 1 / ε)
        ≤ ((2000 : ℝ) ^ 15 * (N : ℝ) ^ (15 / 2000 : ℝ)) * (1 + C_W) * ((W : ℝ) + 1) ^ 3 * (1 + 1 / ε) := by gcongr
      _ = C_aux * (N : ℝ) ^ (15 / 2000 : ℝ) := by simp only [C_aux]; ring
      _ ≤ (N : ℝ) ^ (1 / 3200 : ℝ) * (N : ℝ) ^ (15 / 2000 : ℝ) := by gcongr
      _ = (N : ℝ) ^ (1 / 128 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  filter_upwards [happrox, h_log_big, h_rpow_big, eventually_ge_atTop (16 ^ 24)] with N happ hlogN hpowN hNbig
  intro U L₀ D w
  dsimp only at happ
  -- Separate the approximation error from the clean main sum
  set S_main := ((W.totient : ℝ) / (W : ℝ)) *
      ∑ d ∈ D, (μ d : ℝ) * (1 / (d.totient : ℝ) - 1 / (d : ℝ)) * (Real.log (N : ℝ) - 1 - Real.log (d : ℝ))
  have hsplit_app : ((W.totient : ℝ) / (W : ℝ)) *
        ∑ d ∈ D, (μ d : ℝ) * (1 / (d.totient : ℝ) - 1 / (d : ℝ)) *
          ((1 / (N : ℝ)) * ∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M) =
      (((W.totient : ℝ) / (W : ℝ)) *
        ∑ d ∈ D, (μ d : ℝ) * (1 / (d.totient : ℝ) - 1 / (d : ℝ)) *
          ((1 / (N : ℝ)) * (∑ M ∈ Finset.Ioc L₀ (N + c₂), w d M) - (Real.log (N : ℝ) - 1 - Real.log (d : ℝ)))) +
      S_main := by
    simp only [S_main, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun d _ => by ring
  rw [hsplit_app]
  suffices hS_main : |S_main| < 3 * ε / 8 by
    calc |_ + S_main| ≤ |_| + |S_main| := abs_add_le _ _
      _ < ε / 8 + 3 * ε / 8 := add_lt_add happ hS_main
      _ = ε / 2 := by ring
  -- Apply divisor swap to S_main
  dsimp only [S_main]
  rw [leaf3_term4_divisor_swap W U (fun d => Real.log (N : ℝ) - 1 - Real.log (d : ℝ))]
  set Bset := (Finset.Icc 2 U).filter (fun b => Nat.Coprime b W ∧ Squarefree b)
  set B₀ := Nat.floor ((Real.log (N : ℝ)) ^ 5)
  dsimp only [K_log] at hlogN
  have hlogN_L : max 16 ((1000 / ε) ^ 2) < Real.log (N : ℝ) := (max_lt_iff.mp hlogN).1
  have hlogN_R := (max_lt_iff.mp hlogN).2
  have hlogN16 : 16 < Real.log (N : ℝ) := (max_lt_iff.mp hlogN_L).1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have htot_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.totient_le W
  have hN_ge_pow128 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 128 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
  have hlog5_le : (Real.log (N : ℝ)) ^ 5 ≤ (N : ℝ) ^ (1 / 128 : ℝ) := by
    have h1 : (Real.log (N : ℝ)) ^ 5 ≤ (Real.log (N : ℝ)) ^ 15 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : (1 : ℝ) ≤ (1 + C_W) * ((W : ℝ) + 1) ^ 3 * (1 + 1 / ε) := by
      have h2a : (1 : ℝ) ≤ 1 + C_W := by linarith
      have h2b : (1 : ℝ) ≤ ((W : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ (W : ℝ) by positivity])
      have h2c : (1 : ℝ) ≤ 1 + 1 / ε := by linarith [show (0 : ℝ) < 1 / ε by positivity]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2a h2b) h2c
    have h3 : (Real.log (N : ℝ)) ^ 15 ≤ (Real.log (N : ℝ)) ^ 15 * (1 + C_W) * ((W : ℝ) + 1) ^ 3 * (1 + 1 / ε) := by
      have hnn : 0 ≤ (Real.log (N : ℝ)) ^ 15 := by positivity
      calc (Real.log (N : ℝ)) ^ 15 = (Real.log (N : ℝ)) ^ 15 * 1 := (mul_one _).symm
        _ ≤ (Real.log (N : ℝ)) ^ 15 * ((1 + C_W) * ((W : ℝ) + 1) ^ 3 * (1 + 1 / ε)) :=
            mul_le_mul_of_nonneg_left h2 hnn
        _ = _ := by ring
    linarith
  have hB0_ge : (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 5 ≤ (B₀ : ℝ) := by
    have h1 := Nat.sub_one_lt_floor ((Real.log (N : ℝ)) ^ 5)
    have h2 : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ 5 := by
      have : (16 : ℝ) ^ 5 ≤ (Real.log (N : ℝ)) ^ 5 := pow_le_pow_left₀ (by norm_num) hlogN16.le 5
      linarith
    linarith
  have hB0_le : (B₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ 5 := Nat.floor_le (by positivity)
  have hB0_pos : 2 ≤ B₀ := by
    have h1 : (2 : ℝ) ≤ (B₀ : ℝ) := by
      have : (16 : ℝ) ^ 5 ≤ (Real.log (N : ℝ)) ^ 5 := pow_le_pow_left₀ (by norm_num) hlogN16.le 5
      linarith
    exact_mod_cast h1
  -- Split Bset into b ≤ B₀ and b > B₀
  rw [← Finset.sum_filter_add_sum_filter_not Bset (· ≤ B₀), mul_add]
  refine (abs_add_le _ _).trans_lt ?_
  -- Bound the tail b > B₀ by ε / 16
  have htail_b : |((W.totient : ℝ) / (W : ℝ)) *
      ∑ b ∈ Bset.filter (fun b => ¬ b ≤ B₀), ((μ b : ℝ) / ((b : ℝ) * (b.totient : ℝ))) *
        ∑ a ∈ (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W)),
          ((μ a : ℝ) / (a : ℝ)) * (Real.log (N : ℝ) - 1 - Real.log ((a * b : ℕ) : ℝ))| < ε / 16 := by
    have hinner_triv : ∀ b ∈ Bset.filter (fun b => ¬ b ≤ B₀),
        |((μ b : ℝ) / ((b : ℝ) * (b.totient : ℝ))) *
          ∑ a ∈ (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W)),
            ((μ a : ℝ) / (a : ℝ)) * (Real.log (N : ℝ) - 1 - Real.log ((a * b : ℕ) : ℝ))| ≤
          ((Real.log (N : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ))) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbB, _⟩
      rcases Finset.mem_filter.mp hbB with ⟨hbI, hbW, hbsq⟩
      rcases Finset.mem_Icc.mp hbI with ⟨hb2, hbU⟩
      have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
      have hbt_pos : (0 : ℝ) < (b.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hodd : ∀ p, p.Prime → p ∣ b → 3 ≤ p := fun p hp hpb => le_trans (by omega : 3 ≤ P₀) (hWp b hbW p hp hpb)
      have hsq_ge := odd_squarefree_totient_sq_ge (by omega : 1 ≤ b) hbsq hodd
      have hsqrt_le : Real.sqrt (b : ℝ) ≤ (b.totient : ℝ) := (Real.sqrt_le_left hbt_pos.le).mpr hsq_ge
      have hcoef : |(μ b : ℝ) / ((b : ℝ) * (b.totient : ℝ))| ≤ 1 / ((b : ℝ) * Real.sqrt (b : ℝ)) := by
        rw [abs_div, abs_of_pos (mul_pos hb_pos hbt_pos)]
        calc |(μ b : ℝ)| / ((b : ℝ) * (b.totient : ℝ))
            ≤ 1 / ((b : ℝ) * (b.totient : ℝ)) := div_le_div_of_nonneg_right (abs_moebius_le_one b) (by positivity)
          _ ≤ 1 / ((b : ℝ) * Real.sqrt (b : ℝ)) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hsqrt_le hb_pos.le)
      have hU_leN : U ≤ N := by
        have h1 : Nat.sqrt (Nat.sqrt N) ≤ Nat.sqrt N := Nat.sqrt_le_self _
        have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
        have h3 : 4 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (le_trans (by norm_num : 4 * 4 ≤ 16 ^ 24) hNbig)
        dsimp only [U]; nlinarith only [h1, h2, h3]
      have hsum_a : |∑ a ∈ (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W)),
            ((μ a : ℝ) / (a : ℝ)) * (Real.log (N : ℝ) - 1 - Real.log ((a * b : ℕ) : ℝ))| ≤
          (Real.log (N : ℝ) + 1) ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hsub : (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W)) ⊆ Finset.Icc 1 N := by
          intro a ha
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1 with ⟨ha1, haUb⟩
          exact Finset.mem_Icc.mpr ⟨ha1, le_trans (le_trans haUb (Nat.div_le_self U b)) hU_leN⟩
        calc ∑ a ∈ (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W)),
              |((μ a : ℝ) / (a : ℝ)) * (Real.log (N : ℝ) - 1 - Real.log ((a * b : ℕ) : ℝ))|
            ≤ ∑ a ∈ (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W)),
              ((1 : ℝ) / (a : ℝ)) * (Real.log (N : ℝ) + 1) := by
              apply Finset.sum_le_sum; intro a ha
              rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1 with ⟨ha1, haUb⟩
              have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
              have hab_leN : a * b ≤ N := le_trans ((Nat.le_div_iff_mul_le (by omega)).mp haUb) hU_leN
              have hlogab_nn : 0 ≤ Real.log ((a * b : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ a * b by nlinarith))
              have hlogab_le : Real.log ((a * b : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
                Real.log_le_log (by positivity) (by exact_mod_cast hab_leN)
              have hdiff_le : |Real.log (N : ℝ) - 1 - Real.log ((a * b : ℕ) : ℝ)| ≤ Real.log (N : ℝ) + 1 := by
                rw [abs_le]; constructor <;> linarith
              rw [abs_mul, abs_div, abs_of_pos ha_pos]
              exact mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one a) ha_pos.le) hdiff_le (abs_nonneg _) (by positivity)
          _ = (∑ a ∈ (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W)), (1 : ℝ) / (a : ℝ)) * (Real.log (N : ℝ) + 1) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ)) * (Real.log (N : ℝ) + 1) := by gcongr
          _ ≤ (Real.log (N : ℝ) + 1) * (Real.log (N : ℝ) + 1) := by gcongr; exact sum_one_div_le_log_add_one N (by omega)
          _ = (Real.log (N : ℝ) + 1) ^ 2 := by ring
      rw [abs_mul]
      calc |(μ b : ℝ) / ((b : ℝ) * (b.totient : ℝ))| * |_|
          ≤ (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) * (Real.log (N : ℝ) + 1) ^ 2 :=
            mul_le_mul hcoef hsum_a (abs_nonneg _) (by positivity)
        _ = (Real.log (N : ℝ) + 1) ^ 2 * (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) := by ring
    have hsub_b : Bset.filter (fun b => ¬ b ≤ B₀) ⊆ Finset.Icc (B₀ + 1) U := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbB, hbgt⟩
      push Not at hbgt
      have hbU : b ≤ U := (Finset.mem_Icc.mp (Finset.mem_filter.mp hbB).1).2
      exact Finset.mem_Icc.mpr ⟨by omega, hbU⟩
    have htail_sum := sum_inv_mul_sqrt_tail (B₀ + 1) U (by omega)
    have hB0_sqrt : (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 * Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt (B₀ : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hsq : ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 * Real.sqrt (Real.log (N : ℝ))) ^ 2 =
          (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ 5 := by
        have h1 : (Real.sqrt (Real.log (N : ℝ))) ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt (by linarith)
        calc ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 * Real.sqrt (Real.log (N : ℝ))) ^ 2
            = (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ 4 * (Real.sqrt (Real.log (N : ℝ))) ^ 2 := by ring
          _ = (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ 4 * Real.log (N : ℝ) := by rw [h1]
          _ = (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ 5 := by ring
      rw [hsq]; linarith
    have hlog_eps_sq : (1000 / ε) ^ 2 < Real.log (N : ℝ) :=
      (max_lt_iff.mp hlogN_L).2
    have hsqrt_eps : 1000 / ε < Real.sqrt (Real.log (N : ℝ)) := by
      rw [Real.lt_sqrt (by positivity)]; exact hlog_eps_sq
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (W.totient : ℝ) / (W : ℝ))]
    calc ((W.totient : ℝ) / (W : ℝ)) * |_|
        ≤ 1 * ((Real.log (N : ℝ) + 1) ^ 2 * (2 / Real.sqrt (B₀ : ℝ))) := by
          refine mul_le_mul htot_le ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _) zero_le_one
          calc _ ≤ ∑ b ∈ Bset.filter (fun b => ¬ b ≤ B₀), (Real.log (N : ℝ) + 1) ^ 2 * (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) :=
                  Finset.sum_le_sum hinner_triv
            _ = (Real.log (N : ℝ) + 1) ^ 2 * ∑ b ∈ Bset.filter (fun b => ¬ b ≤ B₀), (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) :=
                  (Finset.mul_sum _ _ _).symm
            _ ≤ (Real.log (N : ℝ) + 1) ^ 2 * ∑ b ∈ Finset.Icc (B₀ + 1) U, (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) := by gcongr
            _ ≤ (Real.log (N : ℝ) + 1) ^ 2 * (2 / Real.sqrt ((B₀ + 1 - 1 : ℕ) : ℝ)) := by gcongr
            _ = (Real.log (N : ℝ) + 1) ^ 2 * (2 / Real.sqrt (B₀ : ℝ)) := by simp
      _ ≤ (2 * Real.log (N : ℝ)) ^ 2 * (2 / ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 * Real.sqrt (Real.log (N : ℝ)))) := by
          rw [one_mul]
          have h1 : (Real.log (N : ℝ) + 1) ^ 2 ≤ (2 * Real.log (N : ℝ)) ^ 2 := by nlinarith
          have h2 : 2 / Real.sqrt (B₀ : ℝ) ≤ 2 / ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 * Real.sqrt (Real.log (N : ℝ))) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hB0_sqrt
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 16 / Real.sqrt (Real.log (N : ℝ)) := by
          have h1 : Real.log (N : ℝ) ≠ 0 := by linarith
          have h2 : Real.sqrt (Real.log (N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
          field_simp [h1, h2]; ring
      _ < ε / 16 := by
          rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by linarith))]
          have h1 := (div_lt_iff₀ hε).mp hsqrt_eps
          linarith
  -- Bound the small-b part (2 ≤ b ≤ B₀) by ε / 16 + ε / 4 = 5 * ε / 16
  have hhead_b : |((W.totient : ℝ) / (W : ℝ)) *
      ∑ b ∈ Bset.filter (· ≤ B₀), ((μ b : ℝ) / ((b : ℝ) * (b.totient : ℝ))) *
        ∑ a ∈ (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W)),
          ((μ a : ℝ) / (a : ℝ)) * (Real.log (N : ℝ) - 1 - Real.log ((a * b : ℕ) : ℝ))| < 5 * ε / 16 := by
    -- Lower bound on X = U / b for b ≤ B₀: U ≥ N^(1/4) / 2, b ≤ N^(1/128), so X ≥ N^(1/8) ≥ 4096
    have hU_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (U : ℝ) := by
      have hN_lt : N < U ^ 4 := by
        have h1 : Nat.sqrt N < U * U := Nat.lt_succ_sqrt _
        have h2 : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
        calc N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := h2
          _ ≤ (U * U) * (U * U) := Nat.mul_le_mul h1 h1
          _ = U ^ 4 := by ring
      have h1 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (U : ℝ) := by
        have h2 : (N : ℝ) ≤ (U : ℝ) ^ (4 : ℝ) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact_mod_cast hN_lt.le
        calc (N : ℝ) ^ (1 / 4 : ℝ) ≤ ((U : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hN_pos.le h2 (by norm_num)
          _ = (U : ℝ) := by rw [← Real.rpow_mul (by positivity)]; norm_num
      linarith
    have hX_ge : ∀ b ∈ Bset.filter (· ≤ B₀), (N : ℝ) ^ (1 / 8 : ℝ) ≤ ((U / b : ℕ) : ℝ) ∧ 4096 ≤ U / b := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbB, hbB0⟩
      have hb2 : 2 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hbB).1).1
      have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
      have hb_le : (b : ℝ) ≤ (N : ℝ) ^ (1 / 128 : ℝ) := (by exact_mod_cast hbB0 : (b : ℝ) ≤ (B₀ : ℝ)).trans (hB0_le.trans hlog5_le)
      have hN18 : (4096 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
        have h1 : (4096 : ℝ) ^ (8 : ℝ) ≤ (N : ℝ) := by
          rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have h4096 : (4096 : ℕ) ^ 8 = 16 ^ 24 := by norm_num
          exact_mod_cast h4096.le.trans hNbig
        calc (4096 : ℝ) = ((4096 : ℝ) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (N : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have hdiv_ge : (N : ℝ) ^ (1 / 8 : ℝ) ≤ ((U / b : ℕ) : ℝ) := by
        have h1 : (U : ℝ) / (b : ℝ) - 1 ≤ ((U / b : ℕ) : ℝ) := by
          have hlt : U < b * (U / b + 1) := by
            have := Nat.lt_div_mul_add (a := U) (show 0 < b by omega); nlinarith
          have hr : (U : ℝ) ≤ (b : ℝ) * (((U / b : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
          rw [sub_le_iff_le_add, div_le_iff₀ hb_pos]; linarith
        have h2 : (1 / 2 : ℝ) * (N : ℝ) ^ (31 / 128 : ℝ) ≤ (U : ℝ) / (b : ℝ) := by
          calc (1 / 2 : ℝ) * (N : ℝ) ^ (31 / 128 : ℝ)
              = ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / (N : ℝ) ^ (1 / 128 : ℝ) := by
                rw [mul_div_assoc, ← Real.rpow_sub hN_pos]; congr 2; norm_num
            _ ≤ (U : ℝ) / (b : ℝ) := div_le_div₀ (by positivity) hU_ge hb_pos hb_le
        have h3 : 4 * (N : ℝ) ^ (1 / 8 : ℝ) ≤ (N : ℝ) ^ (31 / 128 : ℝ) := by
          have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (15 / 128 : ℝ) := by
            have h16 : (4 : ℝ) ^ (128 / 15 : ℝ) ≤ (N : ℝ) := by
              -- 4^9 = 262144 ≤ 16^16
              have h9 : (4 : ℝ) ^ (9 : ℝ) ≤ (N : ℝ) := by
                rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                have : (4 : ℕ) ^ 9 ≤ 16 ^ 24 := by norm_num
                exact_mod_cast le_trans this hNbig
              exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (128 / 15 : ℝ) ≤ 9)).trans h9
            calc (4 : ℝ) = ((4 : ℝ) ^ (128 / 15 : ℝ)) ^ (15 / 128 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ (N : ℝ) ^ (15 / 128 : ℝ) := Real.rpow_le_rpow (by positivity) h16 (by norm_num)
          calc 4 * (N : ℝ) ^ (1 / 8 : ℝ) ≤ (N : ℝ) ^ (15 / 128 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by gcongr
            _ = (N : ℝ) ^ (31 / 128 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
        linarith
      refine ⟨hdiv_ge, by exact_mod_cast hN18.trans hdiv_ge⟩
    -- Split inner sum for each b ≤ B₀ into Part (i) (constant * S_M X) and Part (ii) (L_M X)
    have hsplit_inner : ∀ b ∈ Bset.filter (· ≤ B₀),
        ∑ a ∈ (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W)),
          ((μ a : ℝ) / (a : ℝ)) * (Real.log (N : ℝ) - 1 - Real.log ((a * b : ℕ) : ℝ)) =
        (Real.log (N : ℝ) - Real.log (b : ℝ) - Real.log ((U / b : ℕ) : ℝ) - 1) *
          (∑ a ∈ (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W)), (μ a : ℝ) / (a : ℝ)) +
        ∑ a ∈ (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W)),
          ((μ a : ℝ) / (a : ℝ)) * Real.log (((U / b : ℕ) : ℝ) / (a : ℝ)) := by
      intro b hb
      have hX4096 := (hX_ge b hb).2
      have hb2 : 2 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).1
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
      have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
      have hX_pos : (0 : ℝ) < ((U / b : ℕ) : ℝ) := by exact_mod_cast (show 0 < U / b by omega)
      rw [Nat.cast_mul, Real.log_mul ha_pos.ne' hb_pos.ne', Real.log_div hX_pos.ne' ha_pos.ne']
      ring
    -- Helper bound on E_S(b) and L_M(b) for every b ≤ B₀!
    have hper_b : ∀ b ∈ Bset.filter (· ≤ B₀),
        |((W.totient : ℝ) / (W : ℝ)) * ((μ b : ℝ) / ((b : ℝ) * (b.totient : ℝ))) *
          ((Real.log (N : ℝ) - Real.log (b : ℝ) - Real.log ((U / b : ℕ) : ℝ) - 1) *
            ∑ a ∈ (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W)), (μ a : ℝ) / (a : ℝ))| ≤
          (ε / 64) * (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) ∧
        |((W.totient : ℝ) / (W : ℝ)) * ((μ b : ℝ) / ((b : ℝ) * (b.totient : ℝ))) *
          ∑ a ∈ (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W)),
            ((μ a : ℝ) / (a : ℝ)) * Real.log (((U / b : ℕ) : ℝ) / (a : ℝ))| ≤
          2 / ((b : ℝ) * Real.sqrt (b : ℝ)) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbB, hbB0⟩
      rcases Finset.mem_filter.mp hbB with ⟨hbI, hbW, hbsq⟩
      rcases Finset.mem_Icc.mp hbI with ⟨hb2, hbU⟩
      have hbp5 : ∀ p, p.Prime → p ∣ b → 5 ≤ p := fun p hp hpb => le_trans hP0 (hWp b hbW p hp hpb)
      set X := U / b
      set M := b * W
      set Y := Nat.sqrt X
      have hX_ge_N18 : (N : ℝ) ^ (1 / 8 : ℝ) ≤ (X : ℝ) := (hX_ge b hb).1
      have hX4096 : 4096 ≤ X := (hX_ge b hb).2
      have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
      have hY64 : 64 ≤ Y := Nat.le_sqrt.mpr (by omega : 64 * 64 ≤ X)
      have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
      have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
      have hbt_pos : (0 : ℝ) < (b.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hWt_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hM_tot : (M.totient : ℝ) = (b.totient : ℝ) * (W.totient : ℝ) := by exact_mod_cast Nat.totient_mul hbW
      -- Bounds on b / φ b, M / φ M, log X, log Y, √(√Y)
      have hb_tot4 := totient_pow_four_ge_cube (by omega : 1 ≤ b) hbsq hbp5
      have hb_sq_ge : (b : ℝ) * Real.sqrt (b : ℝ) ≤ (b.totient : ℝ) ^ 2 := by
        have h1 : ((b : ℝ) * Real.sqrt (b : ℝ)) ^ 2 ≤ ((b.totient : ℝ) ^ 2) ^ 2 := by
          have hsq : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt hb_pos.le
          calc ((b : ℝ) * Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) ^ 2 * (Real.sqrt (b : ℝ)) ^ 2 := by ring
            _ = (b : ℝ) ^ 3 := by rw [hsq]; ring
            _ ≤ (b.totient : ℝ) ^ 4 := hb_tot4
            _ = ((b.totient : ℝ) ^ 2) ^ 2 := by ring
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) h1
      have hb_div_tot : ((b : ℝ) / (b.totient : ℝ)) ^ 2 ≤ Real.sqrt (b : ℝ) := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        have hsq : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) := Real.mul_self_sqrt hb_pos.le
        have h1 : (b : ℝ) ^ 2 = Real.sqrt (b : ℝ) * ((b : ℝ) * Real.sqrt (b : ℝ)) := by nlinarith
        rw [h1]; exact mul_le_mul_of_nonneg_left hb_sq_ge (Real.sqrt_nonneg _)
      have hb_div_tot_le : (b : ℝ) / (b.totient : ℝ) ≤ Real.sqrt (b : ℝ) := by
        have h1 : 1 ≤ (b : ℝ) / (b.totient : ℝ) := by rw [one_le_div hbt_pos]; exact_mod_cast Nat.totient_le b
        nlinarith
      have hM_div_tot : (M : ℝ) / (M.totient : ℝ) ≤ (W : ℝ) * Real.sqrt (b : ℝ) := by
        rw [show (M : ℝ) = (b : ℝ) * (W : ℝ) by exact_mod_cast rfl, hM_tot]
        have hW_tot : (W : ℝ) / (W.totient : ℝ) ≤ (W : ℝ) := div_le_self (by positivity) (by exact_mod_cast Nat.totient_pos.mpr (by omega))
        calc ((b : ℝ) * (W : ℝ)) / ((b.totient : ℝ) * (W.totient : ℝ))
            = ((W : ℝ) / (W.totient : ℝ)) * ((b : ℝ) / (b.totient : ℝ)) := by ring
          _ ≤ (W : ℝ) * Real.sqrt (b : ℝ) := mul_le_mul hW_tot hb_div_tot_le (by positivity) (by positivity)
      have hb_le_log5 : (b : ℝ) ≤ (Real.log (N : ℝ)) ^ 5 := (by exact_mod_cast hbB0 : (b : ℝ) ≤ (B₀ : ℝ)).trans hB0_le
      have hsqrt_b_le : Real.sqrt (b : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 := by
        rw [Real.sqrt_le_left (by positivity)]
        have h1 : (Real.log (N : ℝ)) ^ 5 ≤ (Real.log (N : ℝ)) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith [show ((Real.log (N : ℝ)) ^ 3) ^ 2 = (Real.log (N : ℝ)) ^ 6 by ring]
      have hlogX_ge : (1 / 8 : ℝ) * Real.log (N : ℝ) ≤ Real.log (X : ℝ) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hX_ge_N18
        rw [Real.log_rpow hN_pos] at h1; linarith
      have hlogY_ge : (1 / 32 : ℝ) * Real.log (N : ℝ) ≤ Real.log (Y : ℝ) := by
        have h1 : X < (Y + 1) * (Y + 1) := Nat.lt_succ_sqrt X
        have h2 : (Y + 1) * (Y + 1) ≤ Y ^ 4 := by
          calc (Y + 1) * (Y + 1) ≤ (2 * Y) * (2 * Y) := Nat.mul_le_mul (by omega) (by omega)
            _ = 4 * (Y * Y) := by ring
            _ ≤ (Y * Y) * (Y * Y) := Nat.mul_le_mul_right _ (by nlinarith only [hY64])
            _ = Y ^ 4 := by ring
        have h3 := Real.log_le_log hX_pos (by exact_mod_cast le_trans h1.le h2 : (X : ℝ) ≤ (Y : ℝ) ^ 4)
        rw [Real.log_pow] at h3; push_cast at h3; linarith
      have hU_leN : U ≤ N := by
        have h1 : Nat.sqrt (Nat.sqrt N) ≤ Nat.sqrt N := Nat.sqrt_le_self _
        have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
        have h3 : 4 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (le_trans (by norm_num : 4 * 4 ≤ 16 ^ 24) hNbig)
        dsimp only [U]; nlinarith only [h1, h2, h3]
      have hX_leN : X ≤ N := le_trans (Nat.div_le_self U b) hU_leN
      have hlogX_leN : Real.log (X : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hX_pos (by exact_mod_cast hX_leN)
      -- Lower bound √(√Y) ≥ N^(1/128)
      have hsqrt_sqrtY_ge : (N : ℝ) ^ (1 / 128 : ℝ) ≤ Real.sqrt (Nat.sqrt Y : ℝ) := by
        have h1 : (X : ℝ) < ((Nat.sqrt Y + 1 : ℕ) : ℝ) ^ 4 := by
          have ha : Y < (Nat.sqrt Y + 1) * (Nat.sqrt Y + 1) := Nat.lt_succ_sqrt Y
          have hb' : X < (Y + 1) * (Y + 1) := Nat.lt_succ_sqrt X
          have hc : X < (Nat.sqrt Y + 1) ^ 4 := by
            calc X < (Y + 1) * (Y + 1) := hb'
              _ ≤ ((Nat.sqrt Y + 1) * (Nat.sqrt Y + 1)) * ((Nat.sqrt Y + 1) * (Nat.sqrt Y + 1)) := Nat.mul_le_mul ha ha
              _ = (Nat.sqrt Y + 1) ^ 4 := by ring
          exact_mod_cast hc
        have h2 : ((Nat.sqrt Y + 1 : ℕ) : ℝ) ≤ 2 * (Nat.sqrt Y : ℝ) := by
          have : 8 ≤ Nat.sqrt Y := Nat.le_sqrt.mpr (by omega)
          exact_mod_cast (show Nat.sqrt Y + 1 ≤ 2 * Nat.sqrt Y by omega)
        have h3 : (N : ℝ) ^ (1 / 8 : ℝ) ≤ 16 * (Nat.sqrt Y : ℝ) ^ 4 := by
          have : ((Nat.sqrt Y + 1 : ℕ) : ℝ) ^ 4 ≤ (2 * (Nat.sqrt Y : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
          linarith [show (2 * (Nat.sqrt Y : ℝ)) ^ 4 = 16 * (Nat.sqrt Y : ℝ) ^ 4 by ring]
        have h4 : (N : ℝ) ^ (1 / 64 : ℝ) ≤ (Nat.sqrt Y : ℝ) := by
          have h16_le : (16 : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := by
            have : (16 : ℝ) ^ (16 : ℝ) ≤ (N : ℝ) := by
              rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              exact_mod_cast le_trans (by norm_num : (16 : ℕ) ^ 16 ≤ 16 ^ 24) hNbig
            calc (16 : ℝ) = ((16 : ℝ) ^ (16 : ℝ)) ^ (1 / 16 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ (N : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
          have h5 : (N : ℝ) ^ (1 / 16 : ℝ) ≤ (Nat.sqrt Y : ℝ) ^ 4 := by
            have heq : (N : ℝ) ^ (1 / 8 : ℝ) = (N : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) := by
              rw [← Real.rpow_add hN_pos]; congr 1; norm_num
            have hpos : (0 : ℝ) < (N : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hN_pos _
            nlinarith only [h16_le, h3, heq, hpos]
          have h6 : ((N : ℝ) ^ (1 / 64 : ℝ)) ^ 4 ≤ (Nat.sqrt Y : ℝ) ^ 4 := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 64 : ℝ)) 4, ← Real.rpow_mul hN_pos.le]
            rw [show (1 / 64 : ℝ) * ((4 : ℕ) : ℝ) = 1 / 16 by norm_num]; exact h5
          exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h6
        rw [Real.le_sqrt (by positivity) (by positivity)]
        rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 128 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
        rw [show (1 / 128 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 64 by norm_num]; exact h4
      have hsqrtX_ge : (N : ℝ) ^ (1 / 128 : ℝ) ≤ Real.sqrt (X : ℝ) := by
        have h1 : (Nat.sqrt Y : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast le_trans (Nat.sqrt_le_self Y) (Nat.sqrt_le_self X)
        exact hsqrt_sqrtY_ge.trans (Real.sqrt_le_sqrt h1)
      have hodd : ∀ p, p.Prime → p ∣ b → 3 ≤ p := fun p hp hpb => le_trans (by omega : 3 ≤ P₀) (hWp b hbW p hp hpb)
      have hsqrt_le_tot : Real.sqrt (b : ℝ) ≤ (b.totient : ℝ) :=
        (Real.sqrt_le_left hbt_pos.le).mpr (odd_squarefree_totient_sq_ge (by omega : 1 ≤ b) hbsq hodd)
      constructor
      · -- Part (i): constant * S_M X
        have hSM := sum_moebius_div_coprime_bound hCμ_pos hmu hW (by omega : 1 ≤ b) (by omega : 64 ≤ X) hbp5
        dsimp only at hSM
        have hconst_le : |Real.log (N : ℝ) - Real.log (b : ℝ) - Real.log (X : ℝ) - 1| ≤ 4 * Real.log (N : ℝ) := by
          have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
          have hlogb_le : Real.log (b : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hb_pos (by exact_mod_cast le_trans hbU hU_leN)
          have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
          rw [abs_le]; constructor <;> linarith
        have hSM_small : 4 * Real.log (N : ℝ) * |∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a M), (μ a : ℝ) / (a : ℝ)| ≤ ε / 64 := by
          have hterm1 : 4 * Real.log (N : ℝ) * (((M : ℝ) / (M.totient : ℝ)) * (C_μ * 3 ^ 9 / (Real.log (X : ℝ)) ^ 9)) ≤ ε / 128 := by
            have h1 : (M : ℝ) / (M.totient : ℝ) ≤ (W : ℝ) * (Real.log (N : ℝ)) ^ 3 := hM_div_tot.trans (by gcongr)
            have h2 : ((1 / 8 : ℝ) * Real.log (N : ℝ)) ^ 9 ≤ (Real.log (X : ℝ)) ^ 9 := pow_le_pow_left₀ (by positivity) hlogX_ge 9
            have h3 : 100000 * (W : ℝ) * C_μ * 3 ^ 9 * 16 ^ 9 / ε < Real.log (N : ℝ) :=
              (max_lt_iff.mp hlogN_R).1
            calc 4 * Real.log (N : ℝ) * (((M : ℝ) / (M.totient : ℝ)) * (C_μ * 3 ^ 9 / (Real.log (X : ℝ)) ^ 9))
                ≤ 4 * Real.log (N : ℝ) * (((W : ℝ) * (Real.log (N : ℝ)) ^ 3) * (C_μ * 3 ^ 9 / (((1 / 8 : ℝ) * Real.log (N : ℝ)) ^ 9))) := by
                  gcongr
              _ = 4 * (W : ℝ) * C_μ * 3 ^ 9 * 8 ^ 9 / (Real.log (N : ℝ)) ^ 5 := by
                  have hne : Real.log (N : ℝ) ≠ 0 := by linarith
                  field_simp [hne]
              _ ≤ 4 * (W : ℝ) * C_μ * 3 ^ 9 * 8 ^ 9 / Real.log (N : ℝ) := by
                  apply div_le_div_of_nonneg_left (by positivity) (by linarith)
                  have : (Real.log (N : ℝ)) ^ 1 ≤ (Real.log (N : ℝ)) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
                  simpa using this
              _ ≤ ε / 128 := by
                  rw [div_le_iff₀ (by linarith)]
                  have h4 := (div_lt_iff₀ hε).mp h3
                  have h8 : (8 : ℝ) ^ 9 ≤ (16 : ℝ) ^ 9 := by norm_num
                  have hwpos : 0 < (W : ℝ) * C_μ * 3 ^ 9 := by positivity
                  nlinarith only [h4, h8, hwpos]
          have hterm2 : 4 * Real.log (N : ℝ) * (C_W * (b : ℝ) * (Real.log (X : ℝ) + 1) / Real.sqrt (Nat.sqrt X : ℝ)) ≤ ε / 128 := by
            have hsqX_ge : (N : ℝ) ^ (1 / 128 : ℝ) ≤ Real.sqrt (Nat.sqrt X : ℝ) :=
              hsqrt_sqrtY_ge.trans (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le_sqrt (Nat.sqrt_le_self X)))
            have hnum_le : 4 * Real.log (N : ℝ) * (C_W * (b : ℝ) * (Real.log (X : ℝ) + 1)) ≤
                (ε / 128) * (N : ℝ) ^ (1 / 128 : ℝ) := by
              have hlog7 : 8 * (Real.log (N : ℝ)) ^ 7 ≤ (1 / 128 : ℝ) * (Real.log (N : ℝ)) ^ 15 := by
                have h1 : (16 : ℝ) ^ 8 ≤ (Real.log (N : ℝ)) ^ 8 := pow_le_pow_left₀ (by norm_num) hlogN16.le 8
                have h2 : (Real.log (N : ℝ)) ^ 15 = (Real.log (N : ℝ)) ^ 7 * (Real.log (N : ℝ)) ^ 8 := by ring
                have hl7 : (0 : ℝ) < (Real.log (N : ℝ)) ^ 7 := by positivity
                have h16_8 : (1024 : ℝ) ≤ (16 : ℝ) ^ 8 := by norm_num
                rw [h2]; nlinarith only [h1, hl7, h16_8]
              calc 4 * Real.log (N : ℝ) * (C_W * (b : ℝ) * (Real.log (X : ℝ) + 1))
                  ≤ 4 * Real.log (N : ℝ) * (C_W * (Real.log (N : ℝ)) ^ 5 * (2 * Real.log (N : ℝ))) := by gcongr; linarith
                _ = 8 * (Real.log (N : ℝ)) ^ 7 * C_W := by ring
                _ ≤ ((1 / 128 : ℝ) * (Real.log (N : ℝ)) ^ 15) * (1 + C_W) * ((W : ℝ) + 1) ^ 3 * (ε * (1 + 1 / ε)) := by
                    have h1 : C_W ≤ (1 + C_W) * ((W : ℝ) + 1) ^ 3 := by
                      have hW3 : (1 : ℝ) ≤ ((W : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ (W : ℝ) by positivity])
                      nlinarith only [hW3, hCW_pos]
                    have h2 : (1 : ℝ) ≤ ε * (1 + 1 / ε) := by
                      have : ε * (1 + 1 / ε) = ε + 1 := by field_simp [hε.ne']
                      linarith only [this, hε]
                    have h3 : 8 * (Real.log (N : ℝ)) ^ 7 * C_W ≤ ((1 / 128 : ℝ) * (Real.log (N : ℝ)) ^ 15) * ((1 + C_W) * ((W : ℝ) + 1) ^ 3) :=
                      mul_le_mul hlog7 h1 hCW_pos.le (by positivity)
                    have hnn3 : 0 ≤ ((1 / 128 : ℝ) * (Real.log (N : ℝ)) ^ 15) * ((1 + C_W) * ((W : ℝ) + 1) ^ 3) := by positivity
                    have h4 : ((1 / 128 : ℝ) * (Real.log (N : ℝ)) ^ 15) * ((1 + C_W) * ((W : ℝ) + 1) ^ 3) ≤
                        (((1 / 128 : ℝ) * (Real.log (N : ℝ)) ^ 15) * ((1 + C_W) * ((W : ℝ) + 1) ^ 3)) * (ε * (1 + 1 / ε)) :=
                      le_mul_of_one_le_right hnn3 h2
                    linarith only [h3, h4]
                _ = (ε / 128) * ((Real.log (N : ℝ)) ^ 15 * (1 + C_W) * ((W : ℝ) + 1) ^ 3 * (1 + 1 / ε)) := by ring
                _ ≤ (ε / 128) * (N : ℝ) ^ (1 / 128 : ℝ) := by gcongr
            calc 4 * Real.log (N : ℝ) * (C_W * (b : ℝ) * (Real.log (X : ℝ) + 1) / Real.sqrt (Nat.sqrt X : ℝ))
                = (4 * Real.log (N : ℝ) * (C_W * (b : ℝ) * (Real.log (X : ℝ) + 1))) / Real.sqrt (Nat.sqrt X : ℝ) := by ring
              _ ≤ ((ε / 128) * (N : ℝ) ^ (1 / 128 : ℝ)) / (N : ℝ) ^ (1 / 128 : ℝ) :=
                  div_le_div₀ (by positivity) hnum_le (by positivity) hsqX_ge
              _ = ε / 128 := by field_simp [(Real.rpow_pos_of_pos hN_pos _).ne']
          have hmul := mul_le_mul_of_nonneg_left hSM (show 0 ≤ 4 * Real.log (N : ℝ) by linarith)
          linarith
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (W.totient : ℝ) / (W : ℝ)),
          abs_div, abs_of_pos (mul_pos hb_pos hbt_pos)]
        have hcoef : (W.totient : ℝ) / (W : ℝ) * (|(μ b : ℝ)| / ((b : ℝ) * (b.totient : ℝ))) ≤
            1 / ((b : ℝ) * Real.sqrt (b : ℝ)) := by
          calc _ ≤ 1 * (1 / ((b : ℝ) * (b.totient : ℝ))) :=
                mul_le_mul htot_le (div_le_div_of_nonneg_right (abs_moebius_le_one b) (by positivity)) (by positivity) zero_le_one
            _ = 1 / ((b : ℝ) * (b.totient : ℝ)) := one_mul _
            _ ≤ 1 / ((b : ℝ) * Real.sqrt (b : ℝ)) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hsqrt_le_tot hb_pos.le)
        calc ((W.totient : ℝ) / (W : ℝ)) * (|(μ b : ℝ)| / ((b : ℝ) * (b.totient : ℝ))) *
              (|Real.log (N : ℝ) - Real.log (b : ℝ) - Real.log (X : ℝ) - 1| * |∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a M), (μ a : ℝ) / (a : ℝ)|)
            ≤ (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) * (4 * Real.log (N : ℝ) * |∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a M), (μ a : ℝ) / (a : ℝ)|) :=
              mul_le_mul hcoef (mul_le_mul_of_nonneg_right hconst_le (abs_nonneg _)) (by positivity) (by positivity)
          _ ≤ (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) * (ε / 64) := mul_le_mul_of_nonneg_left hSM_small (by positivity)
          _ = (ε / 64) * (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) := by ring
      · -- Part (ii): L_M X bound via sum_moebius_div_log_coprime_bound
        have hLM := sum_moebius_div_log_coprime_bound hCμ_pos hmu hW (by omega : 1 ≤ b) hX4096 hbp5
        dsimp only at hLM
        set E_S := ((M : ℝ) / (M.totient : ℝ)) * (C_μ * 3 ^ 9 / (Real.log (Y : ℝ)) ^ 9) +
          C_W * (b : ℝ) * (Real.log (X : ℝ) + 1) / Real.sqrt (Nat.sqrt Y : ℝ)
        -- Show RHS of hLM ≤ 1!
        have hM_log_le : 1 + Real.log (M : ℝ) ≤ (1 + Real.log (W : ℝ)) * Real.log (N : ℝ) := by
          have h1 : Real.log (M : ℝ) = Real.log (b : ℝ) + Real.log (W : ℝ) := by
            rw [show (M : ℝ) = (b : ℝ) * (W : ℝ) by exact_mod_cast rfl, Real.log_mul hb_pos.ne' (by positivity)]
          have h2 : Real.log (b : ℝ) ≤ (1 / 128 : ℝ) * Real.log (N : ℝ) := by
            have hle := Real.log_le_log hb_pos (hb_le_log5.trans hlog5_le)
            rw [Real.log_rpow hN_pos] at hle; linarith
          have h3 : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hW)
          nlinarith only [h1, h2, h3, hlogN16]
        have hfac_le : 6 * Real.log (X : ℝ) + 2 + (1 + Real.log (M : ℝ)) * ((M : ℝ) / (M.totient : ℝ)) ≤
            10 * (W : ℝ) * (1 + Real.log (W : ℝ)) * Real.log (N : ℝ) * Real.sqrt (b : ℝ) := by
          have h1 : (1 + Real.log (M : ℝ)) * ((M : ℝ) / (M.totient : ℝ)) ≤
              ((1 + Real.log (W : ℝ)) * Real.log (N : ℝ)) * ((W : ℝ) * Real.sqrt (b : ℝ)) :=
            mul_le_mul hM_log_le hM_div_tot (by positivity) (by positivity)
          have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
          have hsb1 : (1 : ℝ) ≤ Real.sqrt (b : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ b by omega))
          have hlogW_nn : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hW)
          have h6 : 6 * Real.log (X : ℝ) + 2 ≤ 9 * (W : ℝ) * (1 + Real.log (W : ℝ)) * Real.log (N : ℝ) * Real.sqrt (b : ℝ) := by
            have ha : 6 * Real.log (X : ℝ) + 2 ≤ 9 * Real.log (N : ℝ) := by linarith only [hlogX_leN, hlogN16]
            have hb' : (1 : ℝ) ≤ (W : ℝ) * (1 + Real.log (W : ℝ)) * Real.sqrt (b : ℝ) :=
              one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hW1 (by linarith only [hlogW_nn])) hsb1
            have hc' : 9 * Real.log (N : ℝ) ≤ 9 * Real.log (N : ℝ) * ((W : ℝ) * (1 + Real.log (W : ℝ)) * Real.sqrt (b : ℝ)) :=
              le_mul_of_one_le_right (by linarith only [hlogN16]) hb'
            linarith only [ha, hc']
          linarith only [h1, h6]
        have hRHS_le1 : (6 * Real.log (X : ℝ) + 2 + (1 + Real.log (M : ℝ)) * ((M : ℝ) / (M.totient : ℝ))) * E_S +
            (2 + 8 * (M : ℝ)) / Real.sqrt (X : ℝ) ≤ 1 := by
          have hpart1 : (10 * (W : ℝ) * (1 + Real.log (W : ℝ)) * Real.log (N : ℝ) * Real.sqrt (b : ℝ)) *
              (((M : ℝ) / (M.totient : ℝ)) * (C_μ * 3 ^ 9 / (Real.log (Y : ℝ)) ^ 9)) ≤ 1 / 3 := by
            have h1 : Real.sqrt (b : ℝ) * ((M : ℝ) / (M.totient : ℝ)) ≤ (W : ℝ) * (Real.log (N : ℝ)) ^ 5 := by
              have hsq : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) := Real.mul_self_sqrt hb_pos.le
              calc Real.sqrt (b : ℝ) * ((M : ℝ) / (M.totient : ℝ))
                  ≤ Real.sqrt (b : ℝ) * ((W : ℝ) * Real.sqrt (b : ℝ)) := mul_le_mul_of_nonneg_left hM_div_tot (Real.sqrt_nonneg _)
                _ = (W : ℝ) * (b : ℝ) := by rw [mul_left_comm, hsq]
                _ ≤ (W : ℝ) * (Real.log (N : ℝ)) ^ 5 := by gcongr
            have h2 : ((1 / 32 : ℝ) * Real.log (N : ℝ)) ^ 9 ≤ (Real.log (Y : ℝ)) ^ 9 := pow_le_pow_left₀ (by positivity) hlogY_ge 9
            have h3 : 100000 * (W : ℝ) ^ 2 * (1 + Real.log (W : ℝ)) * C_μ * 3 ^ 9 * 32 ^ 9 < Real.log (N : ℝ) :=
              (max_lt_iff.mp hlogN_R).2
            calc (10 * (W : ℝ) * (1 + Real.log (W : ℝ)) * Real.log (N : ℝ) * Real.sqrt (b : ℝ)) *
                  (((M : ℝ) / (M.totient : ℝ)) * (C_μ * 3 ^ 9 / (Real.log (Y : ℝ)) ^ 9))
                = (10 * (W : ℝ) * (1 + Real.log (W : ℝ)) * Real.log (N : ℝ)) *
                  (Real.sqrt (b : ℝ) * ((M : ℝ) / (M.totient : ℝ))) * (C_μ * 3 ^ 9 / (Real.log (Y : ℝ)) ^ 9) := by ring
              _ ≤ (10 * (W : ℝ) * (1 + Real.log (W : ℝ)) * Real.log (N : ℝ)) *
                  ((W : ℝ) * (Real.log (N : ℝ)) ^ 5) * (C_μ * 3 ^ 9 / (((1 / 32 : ℝ) * Real.log (N : ℝ)) ^ 9)) := by
                  have : 0 ≤ 1 + Real.log (W : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hW : (1 : ℝ) ≤ (W : ℝ))]
                  gcongr
              _ = 10 * (W : ℝ) ^ 2 * (1 + Real.log (W : ℝ)) * C_μ * 3 ^ 9 * 32 ^ 9 / (Real.log (N : ℝ)) ^ 3 := by
                  have hne : Real.log (N : ℝ) ≠ 0 := by linarith
                  field_simp [hne]
              _ ≤ 10 * (W : ℝ) ^ 2 * (1 + Real.log (W : ℝ)) * C_μ * 3 ^ 9 * 32 ^ 9 / Real.log (N : ℝ) := by
                  have : 0 ≤ 1 + Real.log (W : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hW : (1 : ℝ) ≤ (W : ℝ))]
                  apply div_le_div_of_nonneg_left (by positivity) (by linarith)
                  have hpow3 : (Real.log (N : ℝ)) ^ 1 ≤ (Real.log (N : ℝ)) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
                  simpa using hpow3
              _ ≤ 1 / 3 := by
                  rw [div_le_iff₀ (by linarith)]
                  have : 0 ≤ 1 + Real.log (W : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hW : (1 : ℝ) ≤ (W : ℝ))]
                  linarith
          have hpart2 : (10 * (W : ℝ) * (1 + Real.log (W : ℝ)) * Real.log (N : ℝ) * Real.sqrt (b : ℝ)) *
              (C_W * (b : ℝ) * (Real.log (X : ℝ) + 1) / Real.sqrt (Nat.sqrt Y : ℝ)) ≤ 1 / 3 := by
            have hlogW_le : 1 + Real.log (W : ℝ) ≤ (W : ℝ) + 1 := by
              linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (W : ℝ) by positivity)]
            have hnum : (10 * (W : ℝ) * (1 + Real.log (W : ℝ)) * Real.log (N : ℝ) * Real.sqrt (b : ℝ)) *
                (C_W * (b : ℝ) * (Real.log (X : ℝ) + 1)) ≤ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 128 : ℝ) := by
              have hlog10 : 20 * (Real.log (N : ℝ)) ^ 10 ≤ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ 15 := by
                have h1 : (16 : ℝ) ^ 5 ≤ (Real.log (N : ℝ)) ^ 5 := pow_le_pow_left₀ (by norm_num) hlogN16.le 5
                have h2 : (Real.log (N : ℝ)) ^ 15 = (Real.log (N : ℝ)) ^ 10 * (Real.log (N : ℝ)) ^ 5 := by ring
                have hl10 : (0 : ℝ) < (Real.log (N : ℝ)) ^ 10 := by positivity
                have h16_5 : (1000 : ℝ) ≤ (16 : ℝ) ^ 5 := by norm_num
                rw [h2]; nlinarith only [h1, hl10, h16_5]
              calc (10 * (W : ℝ) * (1 + Real.log (W : ℝ)) * Real.log (N : ℝ) * Real.sqrt (b : ℝ)) *
                    (C_W * (b : ℝ) * (Real.log (X : ℝ) + 1))
                  ≤ (10 * (W : ℝ) * ((W : ℝ) + 1) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 3) *
                    (C_W * (Real.log (N : ℝ)) ^ 5 * (2 * Real.log (N : ℝ))) := by
                      have : 0 ≤ 1 + Real.log (W : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hW : (1 : ℝ) ≤ (W : ℝ))]
                      gcongr; linarith
                _ = 20 * (Real.log (N : ℝ)) ^ 10 * C_W * ((W : ℝ) * ((W : ℝ) + 1)) := by ring
                _ ≤ ((1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ 15) * (1 + C_W) * ((W : ℝ) + 1) ^ 3 * (1 + 1 / ε) := by
                    have hW3 : (W : ℝ) * ((W : ℝ) + 1) ≤ ((W : ℝ) + 1) ^ 3 := by
                      have hW0 : (0 : ℝ) ≤ (W : ℝ) := by positivity
                      have h1 : (W : ℝ) ≤ ((W : ℝ) + 1) ^ 2 := by nlinarith only [hW0]
                      calc (W : ℝ) * ((W : ℝ) + 1) ≤ ((W : ℝ) + 1) ^ 2 * ((W : ℝ) + 1) :=
                          mul_le_mul_of_nonneg_right h1 (by linarith only [hW0])
                        _ = ((W : ℝ) + 1) ^ 3 := by ring
                    have h1 : C_W * ((W : ℝ) * ((W : ℝ) + 1)) ≤ (1 + C_W) * ((W : ℝ) + 1) ^ 3 :=
                      mul_le_mul (by linarith only) hW3 (by positivity) (by positivity)
                    have h2 : (1 : ℝ) ≤ 1 + 1 / ε := by linarith only [show (0 : ℝ) < 1 / ε by positivity]
                    have h3 := mul_le_mul hlog10 h1 (by positivity) (by positivity)
                    have hnn3 : 0 ≤ ((1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ 15) * ((1 + C_W) * ((W : ℝ) + 1) ^ 3) := by positivity
                    have h4 := le_mul_of_one_le_right hnn3 h2
                    linarith only [h3, h4]
                _ = (1 / 3 : ℝ) * ((Real.log (N : ℝ)) ^ 15 * (1 + C_W) * ((W : ℝ) + 1) ^ 3 * (1 + 1 / ε)) := by ring
                _ ≤ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 128 : ℝ) := by gcongr
            calc (10 * (W : ℝ) * (1 + Real.log (W : ℝ)) * Real.log (N : ℝ) * Real.sqrt (b : ℝ)) *
                  (C_W * (b : ℝ) * (Real.log (X : ℝ) + 1) / Real.sqrt (Nat.sqrt Y : ℝ))
                = ((10 * (W : ℝ) * (1 + Real.log (W : ℝ)) * Real.log (N : ℝ) * Real.sqrt (b : ℝ)) *
                    (C_W * (b : ℝ) * (Real.log (X : ℝ) + 1))) / Real.sqrt (Nat.sqrt Y : ℝ) := by ring
              _ ≤ ((1 / 3 : ℝ) * (N : ℝ) ^ (1 / 128 : ℝ)) / (N : ℝ) ^ (1 / 128 : ℝ) :=
                  div_le_div₀ (by positivity) hnum (by positivity) hsqrt_sqrtY_ge
              _ = 1 / 3 := by field_simp [(Real.rpow_pos_of_pos hN_pos _).ne']
          have hpart3 : (2 + 8 * (M : ℝ)) / Real.sqrt (X : ℝ) ≤ 1 / 3 := by
            have hnum : 2 + 8 * (M : ℝ) ≤ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 128 : ℝ) := by
              have hM_le : 2 + 8 * (M : ℝ) ≤ 10 * (W : ℝ) * (Real.log (N : ℝ)) ^ 5 := by
                have : (M : ℝ) = (b : ℝ) * (W : ℝ) := by exact_mod_cast rfl
                have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
                have h16 : (16 : ℝ) ≤ (Real.log (N : ℝ)) ^ 5 := by
                  have := pow_le_pow_left₀ (by norm_num) hlogN16.le 5; linarith
                rw [this]; nlinarith only [hW1, h16, hb_le_log5]
              have hlog5 : 10 * (Real.log (N : ℝ)) ^ 5 ≤ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ 15 := by
                have h1 : (16 : ℝ) ^ 10 ≤ (Real.log (N : ℝ)) ^ 10 := pow_le_pow_left₀ (by norm_num) hlogN16.le 10
                have h2 : (Real.log (N : ℝ)) ^ 15 = (Real.log (N : ℝ)) ^ 5 * (Real.log (N : ℝ)) ^ 10 := by ring
                have hl5 : (0 : ℝ) < (Real.log (N : ℝ)) ^ 5 := by positivity
                have h16_10 : (1000 : ℝ) ≤ (16 : ℝ) ^ 10 := by norm_num
                rw [h2]; nlinarith only [h1, hl5, h16_10]
              calc 2 + 8 * (M : ℝ) ≤ 10 * (Real.log (N : ℝ)) ^ 5 * (W : ℝ) := by linarith
                _ ≤ ((1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ 15) * (1 + C_W) * ((W : ℝ) + 1) ^ 3 * (1 + 1 / ε) := by
                    have hW3 : (W : ℝ) ≤ (1 + C_W) * ((W : ℝ) + 1) ^ 3 := by
                      have hW0 : (0 : ℝ) ≤ (W : ℝ) := by positivity
                      have hW_cube : (W : ℝ) ≤ ((W : ℝ) + 1) ^ 3 := by
                        have h2 : (1 : ℝ) ≤ ((W : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith only [hW0])
                        calc (W : ℝ) ≤ (W : ℝ) + 1 := by linarith
                          _ ≤ ((W : ℝ) + 1) * ((W : ℝ) + 1) ^ 2 := le_mul_of_one_le_right (by linarith only [hW0]) h2
                          _ = ((W : ℝ) + 1) ^ 3 := by ring
                      exact hW_cube.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hCW_pos]))
                    have h2 : (1 : ℝ) ≤ 1 + 1 / ε := by linarith only [show (0 : ℝ) < 1 / ε by positivity]
                    have h3 := mul_le_mul hlog5 hW3 (by positivity) (by positivity)
                    have hnn3 : 0 ≤ ((1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ 15) * ((1 + C_W) * ((W : ℝ) + 1) ^ 3) := by positivity
                    have h4 := le_mul_of_one_le_right hnn3 h2
                    linarith only [h3, h4]
                _ = (1 / 3 : ℝ) * ((Real.log (N : ℝ)) ^ 15 * (1 + C_W) * ((W : ℝ) + 1) ^ 3 * (1 + 1 / ε)) := by ring
                _ ≤ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 128 : ℝ) := by gcongr
            calc (2 + 8 * (M : ℝ)) / Real.sqrt (X : ℝ)
                ≤ ((1 / 3 : ℝ) * (N : ℝ) ^ (1 / 128 : ℝ)) / (N : ℝ) ^ (1 / 128 : ℝ) :=
                  div_le_div₀ (by positivity) hnum (by positivity) hsqrtX_ge
              _ = 1 / 3 := by field_simp [(Real.rpow_pos_of_pos hN_pos _).ne']
          have hES_nn : 0 ≤ E_S := by positivity
          have hprod_le : (6 * Real.log (X : ℝ) + 2 + (1 + Real.log (M : ℝ)) * ((M : ℝ) / (M.totient : ℝ))) * E_S ≤
              (10 * (W : ℝ) * (1 + Real.log (W : ℝ)) * Real.log (N : ℝ) * Real.sqrt (b : ℝ)) * E_S :=
            mul_le_mul_of_nonneg_right hfac_le hES_nn
          have hsplit_ES : (10 * (W : ℝ) * (1 + Real.log (W : ℝ)) * Real.log (N : ℝ) * Real.sqrt (b : ℝ)) * E_S =
              (10 * (W : ℝ) * (1 + Real.log (W : ℝ)) * Real.log (N : ℝ) * Real.sqrt (b : ℝ)) *
                (((M : ℝ) / (M.totient : ℝ)) * (C_μ * 3 ^ 9 / (Real.log (Y : ℝ)) ^ 9)) +
              (10 * (W : ℝ) * (1 + Real.log (W : ℝ)) * Real.log (N : ℝ) * Real.sqrt (b : ℝ)) *
                (C_W * (b : ℝ) * (Real.log (X : ℝ) + 1) / Real.sqrt (Nat.sqrt Y : ℝ)) := by simp only [E_S]; ring
          linarith
        have hLM_le2 : |((M.totient : ℝ) / (M : ℝ)) *
            ∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a M),
              ((μ a : ℝ) / (a : ℝ)) * Real.log ((X : ℝ) / (a : ℝ))| ≤ 2 := by
          have h1 : |((M.totient : ℝ) / (M : ℝ)) *
              ∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a M),
                ((μ a : ℝ) / (a : ℝ)) * Real.log ((X : ℝ) / (a : ℝ)) - 1| ≤ 1 := hLM.trans hRHS_le1
          have := abs_sub_abs_le_abs_sub (((M.totient : ℝ) / (M : ℝ)) *
              ∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a M),
                ((μ a : ℝ) / (a : ℝ)) * Real.log ((X : ℝ) / (a : ℝ))) 1
          rw [abs_one] at this; linarith
        have hL_abs : |∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a M),
            ((μ a : ℝ) / (a : ℝ)) * Real.log ((X : ℝ) / (a : ℝ))| ≤ 2 * ((M : ℝ) / (M.totient : ℝ)) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (M.totient : ℝ) / (M : ℝ))] at hLM_le2
          have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
          have hMt_pos : (0 : ℝ) < (M.totient : ℝ) := by rw [hM_tot]; positivity
          calc |∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a M), ((μ a : ℝ) / (a : ℝ)) * Real.log ((X : ℝ) / (a : ℝ))|
              = ((M : ℝ) / (M.totient : ℝ)) * (((M.totient : ℝ) / (M : ℝ)) * |_|) := by
                field_simp [hM_pos.ne', hMt_pos.ne']
            _ ≤ ((M : ℝ) / (M.totient : ℝ)) * 2 := mul_le_mul_of_nonneg_left hLM_le2 (by positivity)
            _ = 2 * ((M : ℝ) / (M.totient : ℝ)) := by ring
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (W.totient : ℝ) / (W : ℝ)),
          abs_div, abs_of_pos (mul_pos hb_pos hbt_pos)]
        calc ((W.totient : ℝ) / (W : ℝ)) * (|(μ b : ℝ)| / ((b : ℝ) * (b.totient : ℝ))) * |_|
            ≤ ((W.totient : ℝ) / (W : ℝ)) * (1 / ((b : ℝ) * (b.totient : ℝ))) * (2 * ((M : ℝ) / (M.totient : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (abs_moebius_le_one b) (by positivity)) (by positivity))
                hL_abs (abs_nonneg _) (by positivity)
          _ = 2 / (b.totient : ℝ) ^ 2 := by
              rw [show (M : ℝ) = (b : ℝ) * (W : ℝ) by exact_mod_cast rfl, hM_tot]
              have hW_ne : (W : ℝ) ≠ 0 := by positivity
              field_simp [hW_ne, hWt_pos.ne', hb_pos.ne', hbt_pos.ne']
          _ ≤ 2 / ((b : ℝ) * Real.sqrt (b : ℝ)) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hb_sq_ge
    -- Sum hper_b over b ∈ Bset.filter (· ≤ B₀)
    have hsub_P0 : Bset.filter (· ≤ B₀) ⊆ Finset.Icc P₀ U := by
      intro b hb
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hb).1 with ⟨hbI, hbW, _⟩
      rcases Finset.mem_Icc.mp hbI with ⟨hb2, hbU⟩
      have hp_min := Nat.minFac_prime (by omega : b ≠ 1)
      have hb_ge_P0 : P₀ ≤ b := le_trans (hWp b hbW b.minFac hp_min (Nat.minFac_dvd b)) (Nat.minFac_le (by omega))
      exact Finset.mem_Icc.mpr ⟨hb_ge_P0, hbU⟩
    have htail_P0 := sum_inv_mul_sqrt_tail P₀ U (by omega)
    have htail_2 := sum_inv_mul_sqrt_tail 2 U le_rfl
    have hsub_2 : Bset.filter (· ≤ B₀) ⊆ Finset.Icc 2 U := fun b hb => (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    calc ∑ b ∈ Bset.filter (· ≤ B₀), |((W.totient : ℝ) / (W : ℝ)) * (((μ b : ℝ) / ((b : ℝ) * (b.totient : ℝ))) *
            ∑ a ∈ (Finset.Icc 1 (U / b)).filter (fun a => Nat.Coprime a (b * W)),
              ((μ a : ℝ) / (a : ℝ)) * (Real.log (N : ℝ) - 1 - Real.log ((a * b : ℕ) : ℝ)))|
        ≤ ∑ b ∈ Bset.filter (· ≤ B₀), ((ε / 64) * (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) + 2 / ((b : ℝ) * Real.sqrt (b : ℝ))) := by
          apply Finset.sum_le_sum; intro b hb
          rw [hsplit_inner b hb, ← mul_assoc, mul_add]
          exact (abs_add_le _ _).trans (add_le_add (hper_b b hb).1 (hper_b b hb).2)
      _ = (ε / 64) * (∑ b ∈ Bset.filter (· ≤ B₀), (1 : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ))) +
          2 * (∑ b ∈ Bset.filter (· ≤ B₀), (1 : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      _ ≤ (ε / 64) * (∑ b ∈ Finset.Icc 2 U, (1 : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ))) +
          2 * (∑ b ∈ Finset.Icc P₀ U, (1 : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ))) := by gcongr
      _ ≤ (ε / 64) * (2 / Real.sqrt ((2 - 1 : ℕ) : ℝ)) + 2 * (2 / Real.sqrt ((P₀ - 1 : ℕ) : ℝ)) := by gcongr
      _ = ε / 32 + 4 / Real.sqrt ((P₀ - 1 : ℕ) : ℝ) := by norm_num; ring
      _ < ε / 32 + ε / 4 := by linarith
      _ < 5 * ε / 16 := by linarith
  linarith

theorem leaf3_main (hBV : (∀ θ : ℝ, θ < 1 / 2 → ∀ A : ℝ, 0 < A →
    ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      ∃ M : ℕ → ℝ,
        (∀ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, ∀ a : (ZMod q)ˣ, ∀ t ≤ x,
          |∑ n ∈ Finset.Icc 1 t,
            ((if (n : ZMod q) = (a : ZMod q) then (1 : ℝ) else 0) - 1 / (q.totient : ℝ)) *
              (Λ n : ℝ)| ≤ M q) ∧
        ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, M q ≤ C * (x : ℝ) / (Real.log (x : ℝ)) ^ A)) (hPsi : (∃ C_ψ : ℝ, 0 < C_ψ ∧ ∀ N : ℕ, 8 ≤ N →
    |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) - (N : ℝ)| ≤ C_ψ * (N : ℝ) / (Real.log (N : ℝ)) ^ 9)) (hMu : (∃ C_μ : ℝ, 0 < C_μ ∧ ∀ N : ℕ, 8 ≤ N →
    |∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ)| ≤ C_μ / (Real.log (N : ℝ)) ^ 9)) :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro k m _ _ hinj _ i₁ i₂ hne ε hε
  set c₁ := m i₁
  set c₂ := m i₂
  have hc_ne : c₁ ≠ c₂ := fun h => hne (hinj h)
  set Δ := Nat.dist c₁ c₂
  have hΔ_pos : 1 ≤ Δ := by
    have : Δ ≠ 0 := by intro h0; dsimp only [Δ] at h0; unfold Nat.dist at h0; omega
    omega
  -- Choose P₀ ≥ 5 so that 4 / √(P₀ - 1) < ε / 4
  let P₀ : ℕ := max 5 (Nat.ceil ((20 / ε) ^ 2) + 2)
  have hP0_ge5 : 5 ≤ P₀ := le_max_left _ _
  have hP0_eps : 4 / Real.sqrt ((P₀ - 1 : ℕ) : ℝ) < ε / 4 := by
    have h1 : (20 / ε) ^ 2 < ((P₀ - 1 : ℕ) : ℝ) := by
      have hceil : (20 / ε) ^ 2 ≤ (Nat.ceil ((20 / ε) ^ 2) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil ((20 / ε) ^ 2) + 1 ≤ P₀ - 1 := by dsimp only [P₀]; omega
      have hle_r : (Nat.ceil ((20 / ε) ^ 2) : ℝ) + 1 ≤ ((P₀ - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    have h2 : 20 / ε < Real.sqrt ((P₀ - 1 : ℕ) : ℝ) := (Real.lt_sqrt (by positivity)).mpr h1
    have hs_pos : 0 < Real.sqrt ((P₀ - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < P₀ - 1 by omega))
    rw [div_lt_iff₀ hs_pos]
    have h3 := (div_lt_iff₀ hε).mp h2
    linarith
  let K₀ : ℕ := max Δ P₀
  let s₀ : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} :=
    ((Finset.Icc 3 K₀).filter Nat.Prime).attach.map
      ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp x.2).1).1⟩,
       fun a b h => Subtype.ext (by simpa using congr_arg Subtype.val h)⟩
  refine Filter.eventually_atTop.mpr ⟨s₀, fun s hs => ?_⟩
  intro W r hr
  have hW2 : 2 ∣ W := dvd_mul_right 2 _
  have hW_pos : 1 ≤ W := Nat.succ_le_of_lt (mul_pos two_pos (Finset.prod_pos fun (q : {q : ℕ // q.Prime ∧ 3 ≤ q}) _ => q.2.1.pos))
  have hWp_K0 : ∀ d, Nat.Coprime d W → ∀ p, p.Prime → p ∣ d → K₀ < p := by
    intro d hdW p hp hpd
    have hp2 : p ≠ 2 := by
      intro h2; subst h2
      have h1 : 2 ∣ Nat.gcd d W := Nat.dvd_gcd hpd hW2
      rw [hdW.gcd_eq_one] at h1; omega
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    by_contra hle
    push Not at hle
    have hmem_s0 : (⟨p, hp, hp3⟩ : {q : ℕ // q.Prime ∧ 3 ≤ q}) ∈ s₀ := by
      refine Finset.mem_map.mpr ⟨⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hle⟩, hp⟩⟩, Finset.mem_attach _ _, rfl⟩
    have hmem_s : (⟨p, hp, hp3⟩ : {q : ℕ // q.Prime ∧ 3 ≤ q}) ∈ s := hs hmem_s0
    have hpW : p ∣ W := dvd_trans (Finset.dvd_prod_of_mem (fun q : {q : ℕ // q.Prime ∧ 3 ≤ q} => (q : ℕ)) hmem_s) (dvd_mul_left _ 2)
    have h1 : p ∣ Nat.gcd d W := Nat.dvd_gcd hpd hpW
    rw [hdW.gcd_eq_one] at h1; exact hp.not_dvd_one h1
  have hWp : ∀ b, Nat.Coprime b W → ∀ p, p.Prime → p ∣ b → P₀ ≤ p := fun b hbW p hp hpb =>
    le_trans (le_max_right Δ P₀) (hWp_K0 b hbW p hp hpb).le
  have hWΔ : ∀ d, Nat.Coprime d W → Nat.Coprime d Δ := by
    intro d hdW
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd d Δ).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpd : p ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left d Δ)
    have hpΔ : p ∣ Δ := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right d Δ)
    have hgt : K₀ < p := hWp_K0 d hdW p hp hpd
    have hle : p ≤ Δ := Nat.le_of_dvd (by omega) hpΔ
    have : Δ ≤ K₀ := le_max_left Δ P₀
    omega
  -- Choose CRT units a_d for all d
  let a_d : (d : ℕ) → (ZMod (W * d))ˣ := fun d =>
    if h : Nat.Coprime d W then Classical.choose (crt_unit_exists h (hWΔ d h) (hr i₂)) else 1
  have ha_d : ∀ d, Nat.Coprime d W → ∀ n : ℕ,
      ((n + c₂ : ℕ) : ZMod (W * d)) = (a_d d : ZMod (W * d)) ↔ (n : ZMod W) = r ∧ d ∣ n + c₁ := by
    intro d hdW n
    dsimp only [a_d]
    rw [dif_pos hdW]
    exact Classical.choose_spec (crt_unit_exists hdW (hWΔ d hdW) (hr i₂)) n
  have h1 := leaf3_term1_bv (c₁ := c₁) (c₂ := c₂) hBV hW_pos a_d hε
  have h2 := leaf3_term2_ap (c₁ := c₁) (c₂ := c₂) hW_pos a_d hε
  have h3 := leaf3_term3_pnt (c₁ := c₁) (c₂ := c₂) hPsi hW_pos hW2 hε
  have h4 := leaf3_term4_main (c₁ := c₁) (c₂ := c₂) hMu hW_pos hW2 hP0_ge5 hWp hε hP0_eps
  filter_upwards [h1, h2, h3, h4, eventually_ge_atTop (max 16 ((c₁ + 1) ^ 4))] with N h1N h2N h3N h4N hNbig
  dsimp only at h1N h2N h3N h4N ⊢
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hNbig
  have hNc14 : (c₁ + 1) ^ 4 ≤ N := le_trans (le_max_right _ _) hNbig
  have hc1U : c₁ ≤ Nat.sqrt (Nat.sqrt N) + 1 := by
    have h1' : (c₁ + 1) ^ 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by
      calc (c₁ + 1) ^ 2 * (c₁ + 1) ^ 2 = (c₁ + 1) ^ 4 := by ring
        _ ≤ N := hNc14)
    have h2' : c₁ + 1 ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt.mpr (by simpa [sq] using h1')
    omega
  have hdec := leaf3_decomp hW_pos (by omega : 1 ≤ N) hc1U a_d ha_d
  dsimp only at hdec
  rw [hdec]
  set T1 := ((W.totient : ℝ) / (N : ℝ)) *
      ∑ d ∈ (Finset.Icc 1 (Nat.sqrt (Nat.sqrt N) + 1)).filter (fun d => Nat.Coprime d W),
        (μ d : ℝ) * ((W.totient : ℝ) / (W : ℝ)) *
          ∑ M ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt N) + 1 + c₂ - c₁) (N + c₂),
            (Real.log ((M : ℝ) + (c₁ : ℝ) - (c₂ : ℝ)) - Real.log (d : ℝ)) *
              (((if (M : ZMod (W * d)) = (a_d d : ZMod (W * d)) then (1 : ℝ) else 0) - 1 / ((W * d).totient : ℝ)) * (Λ M : ℝ))
  set T3 := ((W.totient : ℝ) / (N : ℝ)) *
      ∑ d ∈ (Finset.Icc 1 (Nat.sqrt (Nat.sqrt N) + 1)).filter (fun d => Nat.Coprime d W),
        (μ d : ℝ) * (1 / ((W : ℝ) * (d.totient : ℝ))) *
          ∑ M ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt N) + 1 + c₂ - c₁) (N + c₂),
            (Real.log ((M : ℝ) + (c₁ : ℝ) - (c₂ : ℝ)) - Real.log (d : ℝ)) * ((Λ M : ℝ) - 1)
  set T2 := ((W.totient : ℝ) / (N : ℝ)) *
      ∑ d ∈ (Finset.Icc 1 (Nat.sqrt (Nat.sqrt N) + 1)).filter (fun d => Nat.Coprime d W),
        (μ d : ℝ) *
          ∑ M ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt N) + 1 + c₂ - c₁) (N + c₂),
            (Real.log ((M : ℝ) + (c₁ : ℝ) - (c₂ : ℝ)) - Real.log (d : ℝ)) *
              ((if (M : ZMod (W * d)) = (a_d d : ZMod (W * d)) then (1 : ℝ) else 0) - 1 / ((W * d : ℕ) : ℝ))
  set T4 := ((W.totient : ℝ) / (W : ℝ)) *
      ∑ d ∈ (Finset.Icc 1 (Nat.sqrt (Nat.sqrt N) + 1)).filter (fun d => Nat.Coprime d W),
        (μ d : ℝ) * (1 / (d.totient : ℝ) - 1 / (d : ℝ)) *
          ((1 / (N : ℝ)) * ∑ M ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt N) + 1 + c₂ - c₁) (N + c₂),
            (Real.log ((M : ℝ) + (c₁ : ℝ) - (c₂ : ℝ)) - Real.log (d : ℝ)))
  have ht1 := abs_add_le (T1 + T3 - T2) T4
  have ht2 := abs_sub (T1 + T3) T2
  have ht3 := abs_add_le T1 T3
  linarith

end HLLeaf3
end HLLeaf3Section

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Finset Real Filter ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

/-- Orthogonality, induction of characters, and the summed Euler correction. -/
def H1 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∀ x Q : ℕ, 2 < x → ∃ M : ℕ → ℝ,
    (∀ q ∈ Icc 1 Q, ∀ a : (ZMod q)ˣ, ∀ t ≤ x,
      |∑ n ∈ Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1:ℝ) else 0)
        - 1/q.totient) * (Λ n : ℝ)| ≤ M q) ∧
    ∑ q ∈ Icc 1 Q, M q ≤ (1 + Real.log Q)^2 * (∑ d ∈ Icc 1 Q, P x d) +
      Q * Real.log Q * Real.log x / Real.log 2

/-- Siegel-Walfisz bound for nonprincipal primitive Dirichlet characters. -/
def H2 : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C > (0:ℝ), ∀ᶠ x : ℕ in atTop,
    ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (Real.log x)^B →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
      ‖∑ n ∈ Icc 1 y, (Λ n : ℂ) * χ (n : ZMod d)‖ ≤ C*x/(Real.log x)^A

/-- Vaughan's cumulative mean-value estimate for primitive Dirichlet characters. -/
def H3 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∃ C > (0:ℝ), ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
    ∑ d ∈ Icc 1 k, (d:ℝ) * P x d ≤
      C * (Real.log ((x:ℝ)*k))^3 * (x + (x:ℝ)^(5/6:ℝ)*k + (x:ℝ)^(1/2:ℝ)*k^2)

/-- Quantitative PNT for Chebyshev's `ψ` and logarithmic saving for `∑ μ(n)/n`. -/
def H4 : Prop :=
  (∃ C_ψ : ℝ, 0 < C_ψ ∧ ∀ N : ℕ, 8 ≤ N →
    |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) - (N : ℝ)| ≤ C_ψ * (N : ℝ) / (Real.log (N : ℝ)) ^ 9) ∧
  (∃ C_μ : ℝ, 0 < C_μ ∧ ∀ N : ℕ, 8 ≤ N →
    |∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ)| ≤ C_μ / (Real.log (N : ℝ)) ^ 9)

lemma finite_initial_bound (F : ℕ → ℝ) (B C : ℝ) (hC : 0 < C)
    (h : ∀ᶠ x : ℕ in atTop, F x ≤ C*x/(Real.log x)^B) :
    ∃ D > (0:ℝ), ∀ x : ℕ, 2 < x → F x ≤ D*x/(Real.log x)^B := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let T := ∑ i ∈ range N, |F i * (Real.log i)^B / i|
  have t0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C+T,by linarith,?_⟩
  intro x hx
  have xp : 0 < (x:ℝ) := by exact_mod_cast (by omega : 0 < x)
  have L : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1<x))
  have lb := Real.rpow_pos_of_pos L B
  by_cases hnx : N ≤ x
  · exact (hN x hnx).trans (by gcongr; linarith)
  have hk : F x * (Real.log x)^B / x ≤ T := (le_abs_self _).trans
    (single_le_sum (fun (i : ℕ) _ => abs_nonneg (F i * (Real.log i)^B / i))
      (mem_range.mpr (by omega : x < N)))
  apply (le_div_iff₀ lb).mpr
  exact (div_le_iff₀ xp).mp (by linarith : F x * (Real.log x)^B / x ≤ C+T)

lemma bv_prim_mean : H2 → H3 →
    (let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
      (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
        (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
          (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
    ∀ θ : ℝ, θ < 1/2 → ∀ B : ℝ, 0 < B → ∃ C > (0:ℝ), ∀ x : ℕ, 2 < x →
      ∑ d ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, P x d ≤ C*x/(Real.log x)^B) := by
  intro small large
  dsimp only
  intro θ ht B hB
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  obtain ⟨V,hV,vaughan⟩ := large
  obtain ⟨δ,hδ,hcap,hgap⟩ := BombieriVinogradov.RealAnalysis.exists_bounded_half_power_gap ht
  let A := B-2
  let E := A+8
  have epos : 0<E := by dsimp [E,A]; linarith
  have aB : A+2=B := by dsimp [A]; ring
  obtain ⟨S,hS,hs⟩ := small (B+E) E (by linarith) epos
  apply finite_initial_bound (fun x => ∑ d ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, P x d) B (S+72*V) (by positivity)
  have natlim := (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hs, natlim.eventually (eventually_ge_atTop (Real.exp 4)),
    natlim.eventually (BombieriVinogradov.RealAnalysis.eventually_log_rpow_le_rpow E hδ)] with x hs hx hsav
  let X := (x:ℝ)
  have hx4 : Real.exp 4 ≤ X := hx
  have xp : 0<X := (Real.exp_pos _).trans_le hx4
  have L4 : 4 ≤ Real.log X := (Real.le_log_iff_exp_le xp).2 hx4
  have lp : 0 < Real.log X := by linarith
  have x2 : 2 ≤ x := by
    have hh := Real.add_one_le_exp (4:ℝ)
    have : (2:ℝ) ≤ X := by linarith
    change (2:ℝ) ≤ (x:ℝ) at this
    exact_mod_cast this
  have x1 : 1 ≤ X := by change (1:ℝ) ≤ (x:ℝ); exact_mod_cast (by omega : 1≤x)
  let R := ⌊(Real.log X)^E⌋₊
  let Q := ⌊X^θ⌋₊
  have cut := BombieriVinogradov.RealAnalysis.polylog_floor_cutoff_bounds (B := E) hx4
    (by dsimp [E,A]; linarith)
  have hR : 1 ≤ R := cut.1
  have hP (d : ℕ) : 0 ≤ P x d := by
    dsimp [P]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro χ _
    exact (norm_nonneg _).trans (Finset.le_sup' (fun y => ‖∑ n ∈ Icc 1 y, (Λ n : ℂ) * χ (n : ZMod d)‖) (by simp : 0 ∈ range (x+1)))
  have sBound : ∑ d ∈ Icc 1 R, P x d ≤ S*X/(Real.log X)^B := by
    let K := S*X/(Real.log X)^(B+E)
    have kn : 0 ≤ K := by dsimp [K]; positivity
    have each (d : ℕ) (hd : d ∈ Icc 1 R) : P x d ≤ K := by
      have h1 := (mem_Icc.mp hd).1
      have dr : (d:ℝ) ≤ (Real.log X)^E := (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans cut.2.1
      have tot : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<d)
      dsimp only [P]
      apply (div_le_iff₀ tot).2
      let T := (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1
      have cc : T.card ≤ d.totient := by
        have bound := card_le_univ T
        haveI : NeZero d := ⟨by omega⟩
        simpa only [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using bound
      calc
        _ ≤ ∑ χ ∈ T, K := by
          dsimp only [T]
          apply sum_le_sum
          intro χ hc
          apply Finset.sup'_le
          intro y hy
          exact hs d h1 dr χ (mem_filter.mp (mem_erase.mp hc).2).2 (mem_erase.mp hc).1 y
            (by have := mem_range.mp hy; omega)
        _ = (T.card:ℝ)*K := by simp
        _ ≤ _ := by rw [mul_comm K]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast cc) kn
    calc
      _ ≤ ∑ _d ∈ Icc 1 R, K := sum_le_sum each
      _ = (R:ℝ)*K := by simp
      _ ≤ (Real.log X)^E*K := mul_le_mul_of_nonneg_right cut.2.1 kn
      _ = _ := by dsimp [K]; rw [Real.rpow_add lp B E]; field_simp <;> ring
  by_cases hrq : R ≤ Q
  · have hQ : 1 ≤ Q := hR.trans hrq
    have powQ : (Q:ℝ) ≤ X^θ := Nat.floor_le (Real.rpow_nonneg xp.le _)
    have qx : (Q:ℝ) ≤ X := powQ.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le x1 (by linarith : θ ≤ 1))
    have scale := BombieriVinogradov.RealAnalysis.log_mul_nat_nonneg x1 hQ
    have tail := BombieriVinogradov.RealAnalysis.sum_Ioc_div_le_of_scaled_quadratic_partial_sums
      (fun d => (d:ℝ)*P x d) (V*Real.log (X*Q)^3) X (X^(5/6:ℝ)) (X^(1/2:ℝ))
      (by positivity) xp.le (by positivity) (by positivity) (fun d => mul_nonneg (Nat.cast_nonneg _) (hP d)) hR hrq
      (fun k hk hq => (vaughan x k x2 hk).trans (by
        have logle := BombieriVinogradov.RealAnalysis.log_mul_nat_pow_le x1 hk hq 3
        change (V*Real.log (X*k)^3)*_ ≤ (V*Real.log (X*Q)^3)*_
        gcongr))
    have cutid : ∑ d ∈ Ioc R Q, P x d = ∑ d ∈ Ioc R Q, (d:ℝ)*P x d/d := by
      apply sum_congr rfl
      intro d hd
      have pos : (0:ℝ)<d := by exact_mod_cast (by have := (mem_Ioc.mp hd).1; omega : 0<d)
      field_simp
    have iB := BombieriVinogradov.WeightedBombieriVinogradov.normalized_inverse_term (A:=A) hx4 hV.le hQ qx cut.2.2
    have mB := BombieriVinogradov.WeightedBombieriVinogradov.normalized_mixed_term (A:=A) hx4 hV.le hQ qx hsav hcap
    have rB := BombieriVinogradov.WeightedBombieriVinogradov.normalized_root_term (A:=A) hx4 hV.le hQ qx powQ hsav hgap
    rw [aB] at iB mB rB
    have split := BombieriVinogradov.RealAnalysis.sum_Icc_le_sum_Icc_add_sum_Ioc (P x) hP R Q
    rw [cutid] at split
    change ∑ d ∈ Icc 1 Q, P x d ≤ (S+72*V)*X/(Real.log X)^B
    refine (split.trans (add_le_add sBound tail)).trans ?_
    change V*Real.log (X*Q)^3*(2*X/(R:ℝ)) ≤ _ at iB
    ring_nf at iB mB rB ⊢
    linarith only [iB,mB,rB]
  · have sub : Icc 1 Q ⊆ Icc 1 R := Icc_subset_Icc_right (by omega)
    refine (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => hP d)).trans (sBound.trans ?_)
    gcongr; linarith


lemma cutoff_log_cost {θ B : ℝ} (ht : θ < 1) (hb : 0 < B) :
    ∃ D > (0:ℝ), ∀ x : ℕ, 2 < x → (⌊(x:ℝ)^θ⌋₊:ℝ) * (Real.log x)^B ≤ D*x := by
  let e := (1-θ)/B
  have he : 0<e := div_pos (sub_pos.mpr ht) hb
  refine ⟨1/e^B, by positivity, ?_⟩
  intro x hx
  have xp : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  have x1 : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1≤x)
  have lw := rpow_le_rpow (log_nonneg x1) (log_natCast_le_rpow_div x he) hb.le
  rw [div_rpow (by positivity) he.le, ← rpow_mul xp.le] at lw
  have powId : θ+e*B = 1 := by dsimp [e]; field_simp; ring
  calc
    _ ≤ (x:ℝ)^θ * (x^(e*B)/e^B) :=
      mul_le_mul (Nat.floor_le (rpow_nonneg xp.le θ)) lw (rpow_nonneg (log_nonneg x1) _) (rpow_nonneg xp.le _)
    _ = (x:ℝ)^(θ+e*B)/e^B := by rw [rpow_add xp]; ring
    _ = _ := by rw [powId,rpow_one]; ring

lemma bv_combine : H1 →
    (let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
      (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
        (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
          (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
    ∀ θ : ℝ, θ < 1/2 → ∀ B : ℝ, 0 < B → ∃ C > (0:ℝ), ∀ x : ℕ, 2 < x →
      ∑ d ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, P x d ≤ C*x/(Real.log x)^B) →
    (∀ θ : ℝ, θ < 1 / 2 → ∀ A : ℝ, 0 < A →
      ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
        ∃ M : ℕ → ℝ,
          (∀ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, ∀ a : (ZMod q)ˣ, ∀ t ≤ x,
            |∑ n ∈ Finset.Icc 1 t,
              ((if (n : ZMod q) = (a : ZMod q) then (1 : ℝ) else 0) - 1 / (q.totient : ℝ)) *
                (Λ n : ℝ)| ≤ M q) ∧
          ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, M q ≤ C * (x : ℝ) / (Real.log (x : ℝ)) ^ A) := by
  intro lift prim θ ht A ha
  obtain ⟨C,hC,hm⟩ := prim θ ht (A+2) (by linarith)
  obtain ⟨D,hD,hd⟩ := cutoff_log_cost (B := A+2) (by linarith : θ<1) (by linarith)
  have l2 : 0 < Real.log 2 := log_pos (by norm_num)
  refine ⟨4*C+D/Real.log 2, by positivity, ?_⟩
  intro x hx
  let Q := ⌊(x:ℝ)^θ⌋₊
  obtain ⟨M,major,total⟩ := lift x Q hx
  refine ⟨M,major,total.trans ?_⟩
  have x3 : (3:ℝ) ≤ x := by exact_mod_cast (by omega : 3 ≤ x)
  have xp : (0:ℝ)<x := by linarith
  have x1 : (1:ℝ) ≤ x := by linarith
  have L : 1 ≤ Real.log x := (le_log_iff_exp_le xp).mpr (Real.exp_one_lt_d9.le.trans (by linarith))
  have lpos : 0 < Real.log x := by linarith
  have qx : (Q:ℝ) ≤ x := (Nat.floor_le (rpow_nonneg xp.le θ)).trans (by
    simpa using (rpow_le_rpow_of_exponent_le x1 (by linarith : θ ≤ 1)))
  have lq : 0 ≤ Real.log Q ∧ Real.log Q ≤ Real.log x := by
    by_cases z : Q=0
    · simp [z, lpos.le]
    have q1 : (1:ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    exact ⟨log_nonneg q1,log_le_log (by linarith) qx⟩
  have logs : (1+Real.log Q)^2 ≤ 4*(Real.log x)^2 := by
    have lo : 0 ≤ 2*Real.log x-(1+Real.log Q) := by linarith [lq.2]
    have hi : 0 ≤ 2*Real.log x+(1+Real.log Q) := by linarith [lq.1]
    nlinarith [mul_nonneg lo hi]
  have prod : (Real.log x)^(A+2) = (Real.log x)^A * (Real.log x)^2 := by rw [rpow_add lpos,rpow_two]
  have liftBound := mul_le_mul_of_nonneg_left (hm x hx) (sq_nonneg (1+Real.log Q))
  refine (add_le_add liftBound (le_refl _)).trans ?_
  have lA := rpow_pos_of_pos lpos A
  have first : (1+Real.log Q)^2 * (C*x/(Real.log x)^(A+2)) ≤ 4*C*x/(Real.log x)^A := by
    calc
      _ ≤ 4*(Real.log x)^2 * (C*x/(Real.log x)^(A+2)) := by gcongr
      _ = _ := by rw [prod]; field_simp
  have second : (Q:ℝ)*Real.log Q*Real.log x/Real.log 2 ≤ (D/Real.log 2)*x/(Real.log x)^A := by
    apply (le_div_iff₀ lA).mpr
    have est : (Q:ℝ) * (Real.log x)^A * (Real.log x)^2 ≤ D*x := by
      simpa only [prod, mul_assoc] using hd x hx
    have hqmul := mul_le_mul_of_nonneg_left lq.2 (show 0 ≤ (Q:ℝ)*Real.log x*(Real.log x)^A by positivity)
    calc
      _ = ((Q:ℝ)*Real.log Q*Real.log x*(Real.log x)^A)/Real.log 2 := by ring
      _ ≤ (D*x)/Real.log 2 := div_le_div_of_nonneg_right (by nlinarith) l2.le
      _ = _ := by ring
  calc
    _ ≤ 4*C*x/(Real.log x)^A + (D/Real.log 2)*x/(Real.log x)^A := add_le_add first second
    _ = _ := by ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  exact HLLeaf3.leaf3_main (bv_combine h1 (bv_prim_mean h2 h3)) h4.1 h4.2

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
