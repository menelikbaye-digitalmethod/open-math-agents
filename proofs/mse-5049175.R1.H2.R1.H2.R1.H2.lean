import OMAReductions.R_mse_5049175_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Finite.Extension

-- Credit: @thesky1231
/-!
# Finite exceptional partners for each fixed Faulhaber polynomial

Starting from the normalized Bernoulli numbers, Taylor convolution with the exponential
series gives an explicit error bound for the leading Fourier harmonics. Such bounds
are classical (K. Dilcher, J. Approx. Theory 49 (1987), 321–330). Applied to the
nonstandard algebraic roots of a fixed power sum, this bound gives a cutoff computed
from rational coefficients. The distance to the half-integer grid is bounded by
a nonzero integer polynomial evaluation after clearing powers of two.

For exponent six a 3-adic comparison of Bernoulli differences proves the quartic
cofactor coprime to every other power sum of exponent greater than one.
For exponent seven the nonstandard factor is a quartic irreducible modulo five.
Its complex roots have nonzero imaginary part of absolute value at least 1/8.
The explicit Fourier remainder excludes every partner of degree at least 90.
Kernel-checked finite differences at integers handle the smaller degrees.
For exponent eight the coefficient cutoff of its residual sextic is 256.
The cases below 256 use the same finite-difference argument. The ninth and tenth sums share one exceptional quadratic factor. Finite differences and explicit tail bounds exclude that factor and their remaining quartic and sextic factors from all later indices.

For exponents eleven and twelve, lifts of simple roots modulo small primes impose congruences on any partner index; finite-field irreducibility and an analytic root bound complete both rows.

A fixed first polynomial has finitely many roots. Root multiplicities at zero,
minus one and minus one half then recover the stated gcd bound over the rationals.
-/

open Filter Finset Polynomial Complex OMA.S_mse_5049175
open scoped Topology Real

namespace FaulhaberAsymptotics
noncomputable section

private def tau : ℂ := 2 * (Real.pi : ℂ) * I
private def zetaNat (k : ℕ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ)^k
private def scaledNumber (k : ℕ) : ℂ := tau^k / k.factorial * (bernoulliFun k 0 : ℝ)
private def remainderTerm (k : ℕ) : ℂ := scaledNumber k + (1 + (-1)^k)

/-- Only the n=1 term survives in the limit of the positive zeta sum. -/
private theorem scaled_eq (k : ℕ) (hk : 2 ≤ k) :
    scaledNumber k = -(zetaNat k : ℂ) * (1 + (-1)^k) := by
  have hs := hasSum_one_div_nat_pow_mul_fourier hk (x := 0) (by simp)
  have hr : Summable (fun n : ℕ => 1/(n:ℝ)^k) := by
    apply hasSum_zeta_two.summable.of_nonneg_of_le (fun n => by positivity)
    intro j
    by_cases hj : j=0
    · simp [hj,show k≠0 by omega]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast (show 1≤j by omega) : (1:ℝ) ≤ j) hk)
  have hc := Complex.hasSum_ofReal.mpr hr.hasSum
  have hmul := hc.mul_right ((1:ℂ)+(-1)^k)
  have eq := hs.unique (by simpa using hmul)
  dsimp [scaledNumber, tau, zetaNat]
  simp only [one_div]
  linear_combination -eq

private def expTerm (z : ℂ) (j : ℕ) : ℂ := z^j / j.factorial

private def scaledPoly (k : ℕ) (z : ℂ) : ℂ :=
  tau^k / k.factorial * ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval z

/-- Taylor coefficients split into a Bernoulli number and an exponential term. -/
private theorem convolution_formula (n : ℕ) (z : ℂ) :
    scaledPoly n z = ∑ j ∈ range (n+1), scaledNumber (n-j) * expTerm (tau*z) j := by
  simp only [scaledPoly, Polynomial.bernoulli_def, Polynomial.map_sum, Polynomial.map_monomial,
    Polynomial.eval_finsetSum, Polynomial.eval_monomial, map_mul, map_natCast, Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjn := mem_range_succ_iff.mp hj
  have he : (n.choose j : ℂ) * j.factorial * (n-j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  rw [scaledNumber, bernoulliFun_eval_zero, expTerm, mul_pow]
  have hpow : tau^n = tau^(n-j) * tau^j := by rw [← pow_add, Nat.sub_add_cancel hjn]
  rw [hpow]
  push_cast
  have hn0 : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hj0 : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hr0 : ((n-j).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-j)
  simp only [eq_ratCast]
  field_simp [hn0, hj0, hr0]
  linear_combination he * (tau^(n-j)*tau^j*z^j*(_root_.bernoulli (n-j):ℂ))

private theorem exp_terms (z : ℂ) : HasSum (expTerm z) (Complex.exp z) := by
  change HasSum (fun j : ℕ => z^j/(j.factorial : ℂ)) (Complex.exp z)
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

private theorem exp_convolution (z : ℂ) (n : ℕ) :
    (∑ j ∈ range (n+1), remainderTerm (n-j) * expTerm (tau*z) j) =
      scaledPoly n z + (∑ j ∈ range (n+1), expTerm (tau*z) j) +
      (-1 : ℂ)^n * (∑ j ∈ range (n+1), expTerm (-(tau*z)) j) := by
  rw [convolution_formula, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hle := mem_range_succ_iff.mp hj
  have hsign : (-1 : ℂ) ^ (n-j) = (-1)^n * (-1)^j := by
    calc
      _ = (-1 : ℂ)^(n-j) * ((-1)^j * (-1)^j) := by simp [← mul_pow]
      _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  rw [remainderTerm, hsign, show -(tau*z) = (-1:ℂ)*(tau*z) by ring]
  simp only [expTerm, mul_pow]
  ring

/-- The excess of the zeta value above one decays geometrically. -/
private theorem zeta_weight (k : ℕ) (hk : 2 ≤ k) :
    (2:ℝ)^k * |zetaNat k - 1| ≤ 8 := by
  let a (j : ℕ) : ℝ := 1/(j:ℝ)^k
  let b (j : ℕ) : ℝ := 1/(j:ℝ)^2
  have hb : Summable b := hasSum_zeta_two.summable
  have ha : Summable a := hb.of_nonneg_of_le (fun j => by dsimp [a]; positivity) (by
    intro j
    by_cases hj : j=0
    · simp [a,b,hj, show k ≠ 0 by omega]
    dsimp [a,b]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ j by omega) : (1:ℝ)≤ j) hk))
  have za := ha.sum_add_tsum_nat_add 2
  have zb := hb.sum_add_tsum_nat_add 2
  have sumA : ∑ j ∈ range 2, a j = 1 := by simp [sum_range_succ,a,show k ≠ 0 by omega]
  have sumB : ∑ j ∈ range 2, b j = 1 := by simp [sum_range_succ,b]
  have tailA : zetaNat k - 1 = ∑' j : ℕ, a (j+2) := by rw [sumA] at za; unfold zetaNat; linarith
  have boundB : (∑' j : ℕ, b (j+2)) ≤ 2 := by
    rw [sumB, show ∑' i, b i = Real.pi^2/6 from hasSum_zeta_two.tsum_eq] at zb
    nlinarith [Real.pi_lt_four, Real.pi_pos, mul_pos (sub_pos.mpr Real.pi_lt_four) (by positivity : 0 < 4+Real.pi)]
  rw [tailA, abs_of_nonneg (tsum_nonneg (fun j => by dsimp [a]; positivity)), ← tsum_mul_left]
  calc
    _ ≤ ∑' j : ℕ, 4*b (j+2) := by
      apply Summable.tsum_le_tsum _ (((summable_nat_add_iff 2).mpr ha).mul_left _)
        (((summable_nat_add_iff 2).mpr hb).mul_left _)
      intro j
      have htwo : (2:ℝ) ≤ ((j+2:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ j+2 by omega)
      have hpos : 0 < (((j+2:ℕ):ℝ)) := by positivity
      have ep := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) htwo (k-2)
      dsimp [a,b]
      rw [show k = (k-2)+2 by omega, pow_add, pow_add]
      field_simp
      nlinarith
    _ ≤ 8 := by rw [tsum_mul_left]; linarith

private theorem weighted_remainder (k : ℕ) :
    (2:ℝ)^k * ‖remainderTerm k‖ ≤ 16 := by
  rcases k with _|k
  · norm_num [remainderTerm,scaledNumber]
  rcases k with _|k
  · simp [remainderTerm,scaledNumber,bernoulliFun_one,tau,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hk : 2 ≤ k+2 := by omega
  have eq : remainderTerm (k+2) = (1-(zetaNat (k+2):ℂ))* (1+(-1)^(k+2)) := by
    rw [remainderTerm,scaled_eq _ hk]
    ring
  have hn : ‖(1 : ℂ) + (-1)^(k+2)‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(-1 : ℂ)^(k+2)‖ := norm_add_le _ _
      _ = _ := by simp; norm_num
  have rh : ‖(1:ℂ) - (zetaNat (k+2):ℂ)‖ = |zetaNat (k+2)-1| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  rw [eq,norm_mul,rh,←mul_assoc]
  exact (mul_le_mul (zeta_weight _ hk) hn (norm_nonneg _) (by norm_num)).trans (by norm_num)

private theorem positive_exp_series (r : ℝ) :
    HasSum (fun j:ℕ => r^j / (j.factorial:ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

private theorem weight_exp (w : ℂ) (j : ℕ) :
    (2:ℝ)^j * ‖expTerm w j‖ = (2*‖w‖)^j/(j.factorial:ℝ) := by
  simp [expTerm, norm_pow, mul_pow, mul_div_assoc]

private theorem convolution_error (n : ℕ) (w : ℂ) :
    (2:ℝ)^n * ‖∑ j ∈ range (n+1), remainderTerm (n-j) * expTerm w j‖ ≤
      16 * Real.exp (2*‖w‖) := by
  calc
    _ ≤ (2:ℝ)^n * ∑ j ∈ range (n+1), ‖remainderTerm (n-j) * expTerm w j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ j ∈ range (n+1), ((2:ℝ)^(n-j)*‖remainderTerm (n-j)‖)*((2:ℝ)^j*‖expTerm w j‖) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j hj
      have hn : (2:ℝ)^n = 2^(n-j)*2^j := by rw [←pow_add,Nat.sub_add_cancel (mem_range_succ_iff.mp hj)]
      rw [hn,norm_mul]; ring
    _ ≤ ∑ j ∈ range (n+1), 16*((2*‖w‖)^j/(j.factorial:ℝ)) := by
      apply sum_le_sum; intro j _
      rw [←weight_exp]
      exact mul_le_mul_of_nonneg_right (weighted_remainder _) (by positivity)
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have expSum := positive_exp_series (2*‖w‖)
      rw [←expSum.tsum_eq]
      exact expSum.summable.sum_le_tsum _ (by intros; positivity)

set_option maxHeartbeats 1200000 in
private theorem exp_tail_error (n : ℕ) (w : ℂ) :
    (2:ℝ)^n * ‖Complex.exp w - ∑ j ∈ range (n+1), expTerm w j‖ ≤ Real.exp (2*‖w‖) := by
  have ex := exp_terms w
  have hn : Summable (fun j:ℕ => ‖expTerm w j‖) := by
    simpa [expTerm,norm_div,norm_pow] using Real.summable_pow_div_factorial ‖w‖
  have tail : Complex.exp w - ∑ j ∈ range (n+1), expTerm w j = ∑' j, expTerm w (j+(n+1)) := by
    rw [←ex.tsum_eq,←ex.summable.sum_add_tsum_nat_add (n+1)]
    abel
  have U := positive_exp_series (2*‖w‖)
  rw [tail]
  calc
    _ ≤ (2:ℝ)^n * ∑' j:ℕ, ‖expTerm w (j+(n+1))‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ((summable_nat_add_iff (n+1)).mpr hn)) (by positivity)
    _ ≤ ∑' j:ℕ, (2*‖w‖)^(j+(n+1)) / ((j+(n+1)).factorial:ℝ) := by
      rw [←tsum_mul_left]
      apply Summable.tsum_le_tsum _ (((summable_nat_add_iff (n+1)).mpr hn).mul_left _)
        ((summable_nat_add_iff (n+1)).mpr U.summable)
      intro j
      rw [←weight_exp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show n ≤ j+(n+1) by omega)) (norm_nonneg _)
    _ ≤ _ := by
      have eq := U.summable.sum_add_tsum_nat_add (n+1)
      rw [U.tsum_eq] at eq
      have hpos : 0 ≤ ∑ j ∈ range (n+1), (2*‖w‖)^j/(j.factorial:ℝ) :=
        sum_nonneg (by intros; positivity)
      linarith

private theorem scaled_error (k : ℕ) (z : ℂ) :
    (2:ℝ)^k * ‖scaledPoly k z + (Complex.exp (tau*z) + (-1:ℂ)^k*Complex.exp (-(tau*z)))‖
      ≤ 18*Real.exp (2*‖tau*z‖) := by
  let w := tau*z
  let a := ∑ j ∈ range (k+1), remainderTerm (k-j)*expTerm w j
  let b := Complex.exp w - ∑ j ∈ range (k+1), expTerm w j
  let d := Complex.exp (-w) - ∑ j ∈ range (k+1), expTerm (-w) j
  have eq : scaledPoly k z + (Complex.exp (tau*z) + (-1:ℂ)^k*Complex.exp (-(tau*z))) =
      (a+b) + (-1:ℂ)^k*d := by dsimp [a,b,d,w]; rw [exp_convolution]; ring
  rw [eq]
  have h : ‖(a+b)+(-1:ℂ)^k*d‖ ≤ (‖a‖+‖b‖)+‖d‖ := by
    calc
      _ ≤ ‖a+b‖ + ‖(-1:ℂ)^k*d‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul]; simp; exact norm_add_le _ _
  have ha : (2:ℝ)^k * ‖a‖ ≤ 16*Real.exp (2*‖w‖) := convolution_error k w
  have hb : (2:ℝ)^k * ‖b‖ ≤ Real.exp (2*‖w‖) := exp_tail_error k w
  have hd : (2:ℝ)^k * ‖d‖ ≤ Real.exp (2*‖w‖) := by simpa [d] using exp_tail_error k (-w)
  have hsum := mul_le_mul_of_nonneg_left h (by positivity : 0≤ (2:ℝ)^k)
  rw [mul_add,mul_add] at hsum
  change _ ≤ 18 * Real.exp (2*‖w‖)
  linarith

theorem bernoulli_root_error (k : ℕ) (z : ℂ)
    (eq : ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval z =
      ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval 0) :
    (2:ℝ)^k * ‖(Complex.exp (2*(Real.pi:ℂ)*Complex.I*z) + (-1:ℂ)^k*Complex.exp (-(2*(Real.pi:ℂ)*Complex.I*z)))
      - (1+(-1:ℂ)^k)‖ ≤ 18*(Real.exp (2*‖2*(Real.pi:ℂ)*Complex.I*z‖)+1) := by
  let A := fun u:ℂ => scaledPoly k u + (Complex.exp (tau*u) + (-1:ℂ)^k*Complex.exp (-(tau*u)))
  have Heq : scaledPoly k z = scaledPoly k 0 := by simp [scaledPoly,eq]
  have diff : (Complex.exp (tau*z) + (-1:ℂ)^k*Complex.exp (-(tau*z))) - (1+(-1:ℂ)^k) = A z - A 0 := by
    dsimp [A]; rw [Heq]; simp
  change (2:ℝ)^k * ‖(Complex.exp (tau*z) + (-1:ℂ)^k*Complex.exp (-(tau*z))) - (1+(-1:ℂ)^k)‖ ≤ _
  rw [diff]
  have hb : (2:ℝ)^k * ‖A 0‖ ≤ 18 := by simpa [A] using scaled_error k 0
  have ha : (2:ℝ)^k * ‖A z‖ ≤ 18*Real.exp (2*‖tau*z‖) := scaled_error k z
  have hs := mul_le_mul_of_nonneg_left (norm_sub_le (A z) (A 0)) (by positivity : 0 ≤ (2:ℝ)^k)
  rw [mul_add] at hs
  change _ ≤ 18*(Real.exp (2*‖tau*z‖)+1)
  linarith

private theorem eval_sum (n : ℕ) (x : ℚ) :
    (f n).eval x = (Polynomial.bernoulli (n+1)).eval (1+x) / (n+1) -
      (Polynomial.bernoulli (n+1)).eval 0 / (n+1) := by
  simp [f,Polynomial.eval_comp,add_comm x 1,smul_eq_mul]
  ring

private theorem eval_step (n : ℕ) (x : ℚ) :
    (f n).eval (x+1) = (f n).eval x + (x+1)^n := by
  rw [eval_sum,eval_sum,Polynomial.bernoulli_eval_one_add (n+1) (x+1)]
  simp only [Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one]
  rw [add_comm 1 x]
  field_simp
  ring

private theorem eval_origin (n : ℕ) (hn : 0<n) : (f n).eval 0 = 0 := by
  rw [eval_sum, Polynomial.bernoulli_eval_one_add]
  simp [show n≠0 by omega]

private theorem eval_reflect (n : ℕ) (hn : 0<n) (x : ℚ) :
    (f n).eval (-x-1) = (-1)^(n+1) * (f n).eval x := by
  have hz := Polynomial.bernoulli_eval_one_sub (n+1) 1
  simp only [sub_self] at hz
  have h1 : (Polynomial.bernoulli (n+1)).eval 1 = (Polynomial.bernoulli (n+1)).eval 0 := by
    simpa only [add_zero, Nat.add_sub_cancel, zero_pow (show n≠0 by omega),mul_zero, add_zero]
      using Polynomial.bernoulli_eval_one_add (n+1) 0
  rw [h1] at hz
  rw [eval_sum, eval_sum, show (1:ℚ)+(-x-1)=1-(1+x) by ring, Polynomial.bernoulli_eval_one_sub]
  field_simp
  linear_combination -hz

private theorem integer_eval_ne_zero (n : ℕ) (hn : 0<n) (a : ℤ) (h0 : a≠0) (h1 : a≠-1) :
    (f n).eval (a : ℚ) ≠ 0 := by
  have hpos : ∀ j : ℕ, 0 < (f n).eval ((j+1:ℕ):ℚ) := by
    intro j
    induction j with
    | zero =>
      have hh := eval_step n 0
      simp [eval_origin n hn] at hh
      norm_num
      linarith
    | succ j ih =>
      rw [Nat.cast_succ,eval_step]
      positivity
  cases a with
  | ofNat k =>
    cases k with
    | zero => contradiction
    | succ k => exact (hpos k).ne'
  | negSucc k =>
    cases k with
    | zero => contradiction
    | succ k =>
      have he : ((Int.negSucc (k+1):ℤ):ℚ) = -((k+1:ℕ):ℚ)-1 := by push_cast; ring
      rw [he,eval_reflect n hn]
      exact mul_ne_zero (by norm_num) (hpos k).ne'

private theorem half_even (m : ℕ) (hm : 0 < m) (he : Even m) (a : ℤ) (ha : a≠0) :
    (f m).eval ((a:ℚ)-1/2) ≠ 0 := by
  let g (a : ℤ) := (f m).eval ((a:ℚ)-1/2)
  have hbase : g 0 = 0 := by
    have h := eval_reflect m hm (-1/2)
    have hs : (-1:ℚ)^(m+1) = -1 := by rw [pow_succ, he.neg_one_pow]; norm_num
    rw [hs] at h
    dsimp [g]
    norm_num at h ⊢
    linarith
  have hmono : StrictMono g := by
    apply strictMono_int_of_lt_succ
    intro i
    dsimp [g]
    rw [Int.cast_add, Int.cast_one, show (i:ℚ)+1-1/2=((i:ℚ)-1/2)+1 by ring, eval_step]
    apply lt_add_of_pos_right
    have hn : (i:ℚ)-1/2+1 ≠ 0 := by
      intro h
      have hh : (2:ℤ)*i = -1 := by exact_mod_cast (show (2:ℚ)*i = -1 by linarith)
      omega
    obtain ⟨v,hv⟩ := he
    rw [hv, pow_add]
    exact mul_self_pos.mpr (pow_ne_zero _ hn)
  intro h
  exact ha (hmono.injective (h.trans hbase.symm))

private theorem rat_root_transfer {q : ℚ} {P : ℚ[X]} (h : P.eval q ≠ 0) :
    (P.map (algebraMap ℚ ℂ)).eval (q:ℂ) ≠ 0 := by
  rw [← eq_ratCast (algebraMap ℚ ℂ) q, Polynomial.eval_map, Polynomial.eval₂_at_apply, eq_ratCast]
  exact_mod_cast h

/-!
## Rational half-lattice roots of power sums

The stronger rational-root classification was given by Karl Fabian and
Taichi Sakai at https://mathoverflow.net/questions/444681 . The following
half-lattice specialization uses von Staudt–Clausen and the exact shift
identity for power sums.
-/

namespace HalfPadic
open Polynomial Finset IsUltrametricDist OMA.S_mse_5049175
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private abbrev K := ℚ_[2]

private theorem norm_two : ‖(2:K)‖ = 1/2 := by
  simpa [one_div] using (Padic.norm_p (p:=2))

private theorem sub_le_max (a b : K) : ‖a-b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using norm_add_le_max a (-b)

private theorem norm_nat_le (n : ℕ) : ‖(n:K)‖ ≤ 1 := by
  exact_mod_cast (Padic.norm_int_le_one (p:=2) (n:ℤ))

private theorem norm_bernoulli_even (k : ℕ) : ‖(bernoulli (2*k):K)‖ ≤ 2 := by
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
  have eq := congrArg (fun t : ℚ => (t:K)) hz
  push_cast at eq
  rw [eq_comm, ← eq_sub_iff_add_eq] at eq
  rw [eq]
  apply (sub_le_max _ _).trans
  apply max_le
  · exact (by exact Padic.norm_int_le_one z : ‖(z:K)‖≤1).trans (by norm_num)
  · apply norm_sum_le_of_forall_le_of_nonneg (by norm_num)
    intro p hp
    have prime := (mem_filter.mp hp).2.1
    rw [one_div, norm_inv]
    by_cases same : p=2
    · subst p; norm_num [norm_two]
    · have unit : ‖(p:K)‖ = 1 := (Padic.norm_natCast_eq_one_iff (p:=2)).mpr ((Nat.coprime_primes (by decide) prime).mpr (Ne.symm same))
      norm_num [unit]

private theorem bernoulli_prime_norm (j : ℕ) : ‖(bernoulli' j : K)‖ ≤ 2 := by
  rcases Nat.even_or_odd j with ⟨a,rfl⟩ | odd
  · rw [← two_mul, ← bernoulli_eq_bernoulli'_of_ne_one (by omega : 2*a ≠ 1)]
    exact norm_bernoulli_even a
  · by_cases eq : j=1
    · subst j; rw [bernoulli'_one]; push_cast; norm_num [norm_two]
    · rw [← bernoulli_eq_bernoulli'_of_ne_one eq, bernoulli_eq_zero_of_odd odd
          (by obtain ⟨a,ha⟩ := odd; omega)]
      norm_num

private theorem strict_sum {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → K)
    (v : ℝ) (vp : 0 < v) (hb : ∀ i ∈ S, ‖f i‖ < v) :
    ‖∑ i ∈ S, f i‖ < v := by
  induction S using Finset.induction_on with
  | empty => simpa using vp
  | insert i S hi ih =>
    rw [sum_insert hi]
    exact (norm_add_le_max _ _).trans_lt (max_lt (hb i (mem_insert_self ..))
      (ih (fun j hj => hb j (mem_insert_of_mem hj))))

private theorem nonzero_of_unique {S : Finset ℕ} (f : ℕ → K) {r : ℕ} (hr : r ∈ S)
    (positive : 0 < ‖f r‖) (better : ∀ j ∈ S, j ≠ r → ‖f j‖ < ‖f r‖) :
    ∑ i ∈ S, f i ≠ 0 := by
  intro zero
  have bound := strict_sum (S.erase r) f ‖f r‖ positive (by
    intro j hj; exact better j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
  have eq := Finset.sum_erase_add S f hr
  rw [zero] at eq
  have hz : ∑ j ∈ S.erase r, f j = -f r := eq_neg_of_add_eq_zero_left eq
  rw [hz,norm_neg] at bound
  exact lt_irrefl _ bound

/-- Reversed normalized coefficients of the kth Bernoulli difference. -/
private noncomputable def row (k : ℕ) (y : K) : K :=
  ∑ j ∈ range k, (k.choose j:K)*(bernoulli' j:K)*y^j

private theorem bernoulli_unshift_reflect (k : ℕ) (w : K) :
    aeval (1+w) (Polynomial.bernoulli k) = (-1:K)^k * aeval (-w) (Polynomial.bernoulli k) := by
  have e := congrArg (aeval (-w) : ℚ[X] → K) (Polynomial.bernoulli_comp_one_sub_X k)
  simpa [aeval_comp] using e

/-- Reversal of the Bernoulli-power sum formula at a nonzero reciprocal. -/
private theorem row_bernoulli {k : ℕ} (y : K) (hy : y≠0) (hk : 2≤k) :
    y^k * (aeval (1+y⁻¹) (Polynomial.bernoulli k) - (bernoulli k:K)) = row k y := by
  rw [bernoulli_unshift_reflect]
  have full : y^k*((-1:K)^k*aeval (-y⁻¹) (Polynomial.bernoulli k)) =
      ∑ j ∈ range (k+1), (k.choose j:K)*(bernoulli' j:K)*y^j := by
    rw [Polynomial.bernoulli_def]
    simp only [map_sum, aeval_monomial, map_mul, map_natCast]
    rw [← mul_assoc, Finset.mul_sum, ← sum_range_reflect _ (k+1)]
    apply sum_congr rfl
    intro j hj
    have inside := mem_range_succ_iff.mp hj
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self inside, Nat.choose_symm inside]
    have e : y^k*(y⁻¹)^(k-j)=y^j := by
      rw [show k = j+(k-j) by omega]; simp [hy,pow_add]
    have signs : (-1:K)^k * (-1)^(k-j) = (-1:K)^j := by
      nth_rw 1 [show k=(k-j)+j by omega]
      rw [pow_add]; calc _ = ((-1:K)^(k-j)*(-1)^(k-j))*(-1)^j := by ring
                       _ = _ := by rw [← mul_pow]; simp
    rw [neg_pow, bernoulli'_eq_bernoulli]
    push_cast
    simp only [eq_ratCast]
    linear_combination ((bernoulli j:K)*(k.choose j:K)) *
      (e * ((-1:K)^k*(-1)^(k-j)) + y^j * signs)
  rw [mul_sub,full,Finset.sum_range_succ, row]
  simp [bernoulli_eq_bernoulli'_of_ne_one (by omega : k≠1),mul_comm]

private theorem faulhaber_root_row {k : ℕ} (y : K) (hy : y≠0) (hk : 2≤k)
    (zero : aeval y⁻¹ (f (k-1)) = 0) : row k y = 0 := by
  have e := zero
  simp only [f, Polynomial.smul_eq_C_mul, map_mul, map_sub, aeval_comp, aeval_C, aeval_X, map_add, map_one, eq_ratCast] at e
  rw [Nat.sub_add_cancel (by omega : 1≤k), Polynomial.bernoulli_eval_zero] at e
  have nz : (1 / (((k-1:ℕ):ℚ)+1) : ℚ) ≠ 0 := by positivity
  have Z : aeval (1+y⁻¹) (Polynomial.bernoulli k) - (bernoulli k:K) = 0 := by
    have nzK : (((1 / (((k-1:ℕ):ℚ)+1) : ℚ):K)) ≠ 0 := by exact_mod_cast nz
    simpa only [mul_eq_zero, nzK, false_or, add_comm] using e
  rw [← row_bernoulli y hy hk, Z, mul_zero]

/-- For even Bernoulli degree, the constant coefficient strictly dominates
the other terms of the reversed Bernoulli row at 2-adic norm one half. -/
private theorem even_row_nonzero {k : ℕ} (hp : 0 < k) (he : Even k) (y : ℚ_[2])
    (hy : ‖y‖ = 1/2) : row k y ≠ 0 := by
  unfold row
  apply nonzero_of_unique _ (r:=0) (mem_range.mpr hp) (by simp)
  intro j hj jne
  simp only [Nat.choose_zero_right, Nat.cast_one, bernoulli'_zero, Rat.cast_one,
    pow_zero, mul_one]
  by_cases one : j=1
  · subst j
    rw [Nat.choose_one_right, bernoulli'_one]
    obtain ⟨a,ea⟩ := he
    rw [show k=2*a by omega]
    push_cast
    rw [pow_one, show (2:K)*a*(1/2)=(a:K) by ring, norm_mul,hy,norm_one]
    nlinarith [norm_nat_le a]
  · have hpow : ‖y‖ ^ j ≤ (1/2:ℝ)^2 := by
      rw [hy]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [norm_mul,norm_mul,norm_pow,norm_one]
    calc _ ≤ 1*2*(1/2:ℝ)^2 := by
            gcongr
            · exact norm_nat_le _
            · exact bernoulli_prime_norm _
         _ < 1 := by norm_num

theorem odd_half_nonzero (m : ℕ) (hm : 0 < m) (ho : Odd m) (a : ℤ) :
    (f m).eval ((a:ℚ)-1/2) ≠ 0 := by
  let q : ℚ := (a:ℚ)-1/2
  let x : K := algebraMap ℚ K q
  have hx : ‖x‖=2 := by
    have v : ‖(-(1/2):K)‖ = 2 := by rw [norm_neg,norm_div,norm_one,norm_two]; norm_num
    have hlt : ‖(a:K)‖ < ‖(-(1/2):K)‖ := by rw [v]; exact (Padic.norm_int_le_one _).trans_lt (by norm_num)
    change ‖(algebraMap ℚ K) ((a:ℚ)-1/2)‖ = 2
    rw [map_sub,map_intCast,map_div₀,map_one,map_ofNat]
    rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le, v]
  have hx0 : x ≠ 0 := by intro z; rw [z,norm_zero] at hx; norm_num at hx
  intro zero
  have root : aeval x (f m) = 0 := by
    rw [show x = algebraMap ℚ K q by rfl, aeval_algebraMap_apply_eq_algebraMap_eval, show (f m).eval q = 0 from zero, map_zero]
  have vanish := faulhaber_root_row (k:=m+1) x⁻¹ (inv_ne_zero hx0) (by omega) (by simpa using root)
  apply even_row_nonzero (k:=m+1) (by omega) (by obtain ⟨j,hj⟩:=ho; exact ⟨j+1,by omega⟩) x⁻¹ _ vanish
  rw [norm_inv,hx]; norm_num

end HalfPadic

/-- Every half-lattice complex root of a positive-index power sum is one
of the three possible rational roots. -/
theorem standard_of_half_lattice_root (m : ℕ) (hm : 0 < m) (z : ℂ)
    (root : ((f m).map (algebraMap ℚ ℂ)).IsRoot z) (a : ℤ) (ha : 2*z = a) :
    z = 0 ∨ z = -1 ∨ z = -1/2 := by
  by_cases h0 : z = 0
  · exact Or.inl h0
  by_cases h1 : z = -1
  · exact Or.inr (Or.inl h1)
  by_cases hhalf : z = -1/2
  · exact Or.inr (Or.inr hhalf)
  exfalso
  rcases Int.even_or_odd a with ⟨b,hb⟩ | ⟨b,hb⟩
  · have ez : z = (b:ℂ) := by rw [hb] at ha; push_cast at ha; linear_combination ha/2
    have b0 : b ≠ 0 := by rintro rfl; exact h0 (by simpa using ez)
    have b1 : b ≠ -1 := by rintro rfl; exact h1 (by simpa using ez)
    apply rat_root_transfer (integer_eval_ne_zero m hm b b0 b1)
    simpa [Polynomial.IsRoot,ez] using root
  · have ez : z = (((b+1:ℤ):ℚ)-1/2:ℚ) := by
      rw [hb] at ha
      push_cast at ha ⊢
      linear_combination ha/2
    have b0 : b+1 ≠ 0 := by
      intro e
      rw [e] at ez
      exact hhalf (by simpa [div_eq_mul_inv] using ez)
    have h : (f m).eval (((b+1:ℤ):ℚ)-1/2) ≠ 0 := by
      rcases Nat.even_or_odd m with e | o
      · exact half_even m hm e _ b0
      · exact HalfPadic.odd_half_nonzero m hm o _
    apply rat_root_transfer h
    simpa only [Polynomial.IsRoot,ez] using root

end
end FaulhaberAsymptotics


/-!
The half-integer nonvanishing and the use of simple endpoint roots for even
indices follow dogaozden's low-index argument in PR #85309. Here they are
used with the second derivative at the endpoints for odd indices and with
root multiplicities after extending coefficients to the complex numbers.
-/

namespace FaulhaberComplexRootBridge

open Polynomial OMA.S_mse_5049175

private theorem even_bernoulli_ne_zero {n : ℕ} (h : Even n) (hn : 0 < n) :
    _root_.bernoulli n ≠ 0 := by
  obtain ⟨k, hk⟩ := h
  have he : n = 2 * k := by omega
  rw [he]
  intro hb
  have hs := hasSum_zeta_nat (k := k) (by omega)
  have hp := hs.summable.tsum_pos (fun i => by positivity) 1 (by norm_num)
  rw [hs.tsum_eq, hb] at hp
  norm_num at hp

private theorem odd_half_ne_zero {n : ℕ} (h : Odd n) (hn : 1 < n) : (f n).eval (-1 / 2) ≠ 0 := by
  have hb := even_bernoulli_ne_zero (n := n + 1)
    (by obtain ⟨k, hk⟩ := h; exact ⟨k + 1, by omega⟩) (by omega)
  intro hz
  have hh : (Polynomial.bernoulli (n + 1)).eval (2 : ℚ)⁻¹ = _root_.bernoulli (n + 1) := by
    simpa [f, eval_comp, show (-1 / 2 : ℚ) + 1 = 2⁻¹ by norm_num, sub_eq_zero, Nat.cast_add_one,
      show (n : ℚ) + 1 ≠ 0 by positivity] using hz
  have hr := bernoulliFun_eval_half (n + 1)
  rw [bernoulliFun, show (2 : ℝ)⁻¹ = (algebraMap ℚ ℝ) (2 : ℚ)⁻¹ by norm_num, eval_map_apply, hh] at hr
  change (_root_.bernoulli (n + 1) : ℝ) = _ at hr
  have hb' : (_root_.bernoulli (n + 1) : ℝ) ≠ 0 := by exact_mod_cast hb
  have hp : (1 : ℝ) < 2 ^ (n + 1) := one_lt_pow₀ (by norm_num) (by omega)
  have hfactor : 2 / (2 : ℝ) ^ (n + 1) - 1 = 1 :=
    mul_right_cancel₀ hb' (by linarith [hr] :
      (2 / (2 : ℝ) ^ (n + 1) - 1) * (_root_.bernoulli (n + 1) : ℝ) =
        1 * (_root_.bernoulli (n + 1) : ℝ))
  field_simp at hfactor
  linarith

private theorem power_sum_one {n : ℕ} (hn : 0 < n) : (f n).eval 1 = 1 := by
  have h := Polynomial.bernoulli_succ_eval 2 n
  simp only [Nat.succ_eq_add_one, Nat.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.cast_zero, Nat.cast_one, zero_pow (by omega : n ≠ 0), one_pow, zero_add] at h
  have hn' : (n : ℚ) + 1 ≠ 0 := by positivity
  simp [f, eval_comp, show (1 : ℚ) + 1 = 2 by norm_num, h, hn']

private theorem power_sum_ne_zero {n : ℕ} (hn : 0 < n) : f n ≠ 0 := by
  intro h
  simpa [h] using power_sum_one hn

private theorem first_derivative (n : ℕ) : (f n).derivative = (Polynomial.bernoulli n).comp (X + 1) := by
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [f, derivative_smul, derivative_sub, derivative_C, sub_zero,
    derivative_comp, derivative_bernoulli_add_one]
  simp only [derivative_add, derivative_X, derivative_one, add_zero, one_mul]
  have hconst : (n : ℚ[X]) + 1 = C ((n : ℚ) + 1) := by simp
  rw [hconst, C_mul_comp, smul_eq_C_mul, ← mul_assoc, ← C_mul]
  simp [hn]

private theorem second_derivative (n : ℕ) : (f n).derivative.derivative =
    (n : ℚ[X]) * (Polynomial.bernoulli (n - 1)).comp (X + 1) := by
  rw [first_derivative, derivative_comp, derivative_bernoulli]
  simp

private theorem endpoint_even {n : ℕ} (hn : 1 < n) (he : Even n) {q : ℚ} (hq : q = 0 ∨ q = -1) :
    (f n).rootMultiplicity q ≤ 1 := by
  have hb := even_bernoulli_ne_zero he (by omega)
  have hDeriv : (derivative (f n)).eval q ≠ 0 := by
    rcases hq with rfl | rfl <;>
      simp [first_derivative, eval_comp, ← bernoulli_eq_bernoulli'_of_ne_one (show n ≠ 1 by omega), hb]
  by_contra! h
  exact hDeriv (Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity h)

private theorem endpoint_odd {n : ℕ} (hn : 1 < n) (ho : Odd n) {q : ℚ} (hq : q = 0 ∨ q = -1) :
    (f n).rootMultiplicity q ≤ 2 := by
  have hb := even_bernoulli_ne_zero (n := n - 1)
    (by obtain ⟨k, hk⟩ := ho; exact ⟨k, by omega⟩) (by omega)
  have hDeriv : (derivative (derivative (f n))).eval q ≠ 0 := by
    rcases hq with rfl | rfl <;>
      simp [second_derivative, eval_comp, ← bernoulli_eq_bernoulli'_of_ne_one (show n - 1 ≠ 1 by
        obtain ⟨k, hk⟩ := ho; omega), hb, show n ≠ 0 by omega]
  by_contra! h
  exact hDeriv (Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity h)

private theorem half_even {n : ℕ} (hn : 1 < n) (he : Even n) : (f n).rootMultiplicity (-1 / 2) ≤ 1 := by
  have hDeriv : (derivative (f n)).eval (-1 / 2) ≠ 0 := by
    intro hz
    have hq : (Polynomial.bernoulli n).eval (2 : ℚ)⁻¹ = 0 := by
      simpa [first_derivative, eval_comp, show (-1 / 2 : ℚ) + 1 = 2⁻¹ by norm_num] using hz
    have heq := bernoulliFun_eval_half n
    rw [bernoulliFun, show (2 : ℝ)⁻¹ = (algebraMap ℚ ℝ) (2 : ℚ)⁻¹ by norm_num, eval_map_apply, hq] at heq
    have heq' : (2 / (2 : ℝ) ^ n - 1) * (_root_.bernoulli n : ℝ) = 0 := by simpa using heq.symm
    have hb : (_root_.bernoulli n : ℝ) ≠ 0 := by exact_mod_cast even_bernoulli_ne_zero he (by omega)
    have hp : (2 : ℝ) < 2 ^ n := by
      simpa only [pow_one] using pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hn
    have hlt : 2 / (2 : ℝ) ^ n < 1 := (div_lt_iff₀ (by positivity)).2 (by simpa using hp)
    exact (ne_of_lt (sub_neg.mpr hlt)) ((mul_eq_zero.mp heq').resolve_right hb)
  by_contra! h
  exact hDeriv (Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity h)

private theorem half_odd {n : ℕ} (hn : 1 < n) (ho : Odd n) : (f n).rootMultiplicity (-1 / 2) = 0 :=
  rootMultiplicity_eq_zero (odd_half_ne_zero ho hn)

private theorem one_endpoints {r : ℚ} (hr : r = 0 ∨ r = -1) : 1 ≤ (f 1).rootMultiplicity r := by
  apply (rootMultiplicity_pos (power_sum_ne_zero (by decide : 0 < 1))).2
  rcases hr with rfl | rfl <;>
    norm_num [IsRoot, f, Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_comp, Nat.choose]

private theorem two_special {r : ℚ} (hr : (r = 0 ∨ r = -1) ∨ r = -1 / 2) :
    1 ≤ (f 2).rootMultiplicity r := by
  apply (rootMultiplicity_pos (power_sum_ne_zero (by decide : 0 < 2))).2
  rcases hr with (rfl | rfl) | rfl <;>
    norm_num [IsRoot, f, Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_comp, Nat.choose]

private theorem three_endpoints {r : ℚ} (hr : r = 0 ∨ r = -1) : 2 ≤ (f 3).rootMultiplicity r := by
  rw [le_rootMultiplicity_iff (power_sum_ne_zero (by decide : 0 < 3))]
  have hform : f 3 = C (1 / 4) * (X * (X + 1)) ^ 2 := by
    apply Polynomial.funext
    intro x
    norm_num [f, Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_comp, Nat.choose]
    ring
  have hlin : X - C r ∣ X * (X + 1) := by
    apply dvd_iff_isRoot.2
    rcases hr with rfl | rfl <;> norm_num [IsRoot]
  exact hform ▸ (pow_dvd_pow_of_dvd hlin 2).mul_left (C (1 / 4))

private theorem gcd_local_le (n m : ℕ) (hn : 1 < n) (hm : 1 < m) {r : ℚ}
    (hr : (r = 0 ∨ r = -1) ∨ r = -1 / 2) :
    (gcd (f n) (f m)).rootMultiplicity r ≤
      (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1).rootMultiplicity r := by
  classical
  have hnz := power_sum_ne_zero (by omega : 0 < n)
  have hmz := power_sum_ne_zero (by omega : 0 < m)
  have hg₁ : (gcd (f n) (f m)).rootMultiplicity r ≤ (f n).rootMultiplicity r := by
    simpa only [count_roots] using (Multiset.le_iff_count.mp (roots.le_of_dvd hnz (gcd_dvd_left (f n) (f m)))) r
  have hg₂ : (gcd (f n) (f m)).rootMultiplicity r ≤ (f m).rootMultiplicity r := by
    simpa only [count_roots] using (Multiset.le_iff_count.mp (roots.le_of_dvd hmz (gcd_dvd_right (f n) (f m)))) r
  by_cases ho : Odd n ∧ Odd m
  · rw [if_pos ho]
    rcases hr with hEnd | rfl
    · exact hg₁.trans ((endpoint_odd hn ho.1 hEnd).trans (three_endpoints hEnd))
    · rw [half_odd hn ho.1] at hg₁
      exact hg₁.trans (Nat.zero_le _)
  rw [if_neg ho]
  by_cases he : Even n ∧ Even m
  · rw [if_pos he]
    have hg : (f n).rootMultiplicity r ≤ 1 := by
      rcases hr with hEnd | rfl
      · exact endpoint_even hn he.1 hEnd
      · exact half_even hn he.1
    exact hg₁.trans (hg.trans (two_special hr))
  rw [if_neg he]
  rcases Nat.even_or_odd n with hnE | hnO
  · have hmO : Odd m := Nat.not_even_iff_odd.mp (fun hmE => he ⟨hnE, hmE⟩)
    rcases hr with hEnd | rfl
    · exact hg₁.trans ((endpoint_even hn hnE hEnd).trans (one_endpoints hEnd))
    · rw [half_odd hm hmO] at hg₂
      exact hg₂.trans (Nat.zero_le _)
  · have hmE : Even m := Nat.not_odd_iff_even.mp (fun hmO => ho ⟨hnO, hmO⟩)
    rcases hr with hEnd | rfl
    · exact hg₂.trans ((endpoint_even hm hmE hEnd).trans (one_endpoints hEnd))
    · rw [half_odd hn hnO] at hg₁
      exact hg₁.trans (Nat.zero_le _)

/-- With no other common complex roots, the rational gcd has the desired upper bound. -/
theorem gcd_bound_of_complex_roots (n m : ℕ) (hn : 1 < n) (hm : 1 < m)
    (hCommon : ∀ z : ℂ, ((f n).map (algebraMap ℚ ℂ)).eval z = 0 →
      ((f m).map (algebraMap ℚ ℂ)).eval z = 0 → z = 0 ∨ z = -1 ∨ z = -1 / 2) :
    gcd (f n) (f m) ∣ (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1) := by
  classical
  let φ := algebraMap ℚ ℂ
  let g := gcd (f n) (f m)
  let b := if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1
  have hg : g ≠ 0 := gcd_ne_zero_of_left (power_sum_ne_zero (by omega : 0 < n))
  have hg' : g.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).2 hg
  have hd₁ : g.map φ ∣ (f n).map φ := (map_dvd_map' φ).2 (gcd_dvd_left _ _)
  have hd₂ : g.map φ ∣ (f m).map φ := (map_dvd_map' φ).2 (gcd_dvd_right _ _)
  have hRat (r : ℚ) (hr : (r = 0 ∨ r = -1) ∨ r = -1 / 2) :
      (g.map φ).rootMultiplicity (φ r) ≤ (b.map φ).rootMultiplicity (φ r) := by
    rw [← eq_rootMultiplicity_map φ.injective, ← eq_rootMultiplicity_map φ.injective]
    exact gcd_local_le n m hn hm hr
  apply (map_dvd_map' φ).1
  apply (IsAlgClosed.splits (g.map φ)).dvd_of_roots_le_roots hg'
  apply Multiset.le_iff_count.2
  intro z
  simp only [count_roots]
  by_cases hz : (g.map φ).IsRoot z
  · rcases hCommon z (hz.dvd hd₁) (hz.dvd hd₂) with rfl | rfl | rfl
    · simpa [φ] using hRat 0 (by norm_num)
    · simpa [φ] using hRat (-1) (by norm_num)
    · simpa [φ] using hRat (-1 / 2) (by norm_num)
  · rw [rootMultiplicity_eq_zero hz]
    exact Nat.zero_le _

theorem endpoint_multiplicity {n : ℕ} (hn : 1 < n) {q : ℚ} (hq : q = 0 ∨ q = -1) :
    (f n).rootMultiplicity q = if Even n then 1 else 2 := by
  have hRoot : (f n).IsRoot q := by
    rcases hq with rfl | rfl <;>
      simp [IsRoot, f, eval_comp, ← bernoulli_eq_bernoulli'_of_ne_one (show n + 1 ≠ 1 by omega)]
  have hNonzero := power_sum_ne_zero (by omega : 0 < n)
  by_cases h : Even n
  · rw [if_pos h]
    exact Nat.le_antisymm (endpoint_even hn h hq) ((rootMultiplicity_pos hNonzero).2 hRoot)
  · rw [if_neg h]
    have ho := Nat.not_even_iff_odd.mp h
    have hd : (derivative (f n)).IsRoot q := by
      rcases hq with rfl | rfl <;>
        simp [IsRoot, first_derivative, eval_comp, ← bernoulli_eq_bernoulli'_of_ne_one (show n ≠ 1 by omega),
          bernoulli_eq_zero_of_odd ho hn]
    exact Nat.le_antisymm (endpoint_odd hn ho hq) ((one_lt_rootMultiplicity_iff_isRoot hNonzero).2 ⟨hRoot, hd⟩)

theorem half_multiplicity {n : ℕ} (hn : 1 < n) :
    (f n).rootMultiplicity (-1 / 2) = if Even n then 1 else 0 := by
  by_cases he : Even n
  · rw [if_pos he]
    have hOdd : Odd (n + 1) := by obtain ⟨k, hk⟩ := he; exact ⟨k, by omega⟩
    have hb := bernoulli_eq_zero_of_odd hOdd (by omega : 1 < n + 1)
    have hrR := bernoulliFun_eval_half (n + 1)
    rw [hb, Rat.cast_zero, mul_zero, bernoulliFun,
      show (2 : ℝ)⁻¹ = (algebraMap ℚ ℝ) (2 : ℚ)⁻¹ by norm_num, eval_map_apply] at hrR
    have hrQ : (Polynomial.bernoulli (n + 1)).eval (2 : ℚ)⁻¹ = 0 := by
      apply (algebraMap ℚ ℝ).injective
      simpa only [map_zero] using hrR
    have hRoot : (f n).IsRoot (-1 / 2) := by
      simp [IsRoot, f, eval_comp, show (-1 / 2 : ℚ) + 1 = 2⁻¹ by norm_num, hrQ, hb]
    exact Nat.le_antisymm (half_even hn he) ((rootMultiplicity_pos (power_sum_ne_zero (by omega))).2 hRoot)
  · rw [if_neg he]
    exact half_odd hn (Nat.not_even_iff_odd.mp he)

end FaulhaberComplexRootBridge

open Complex Polynomial OMA.S_mse_5049175

namespace FaulhaberSeven

theorem quartic_root_bounds {z : ℂ} (h : 3 * (z ^ 2 + z) ^ 2 - 4 * (z ^ 2 + z) + 2 = 0) :
    ‖z + 1‖ ≤ 3 ∧ (1 / 8 : ℝ) ≤ |(z + 1).im| := by
  let t := z ^ 2 + z
  let w := z + (1 / 2 : ℂ)
  have ht : 3 * t ^ 2 - 4 * t + 2 = 0 := h
  have hre := congrArg Complex.re ht
  have him := congrArg Complex.im ht
  norm_num [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im] at hre him
  have hb : t.im ≠ 0 := by
    intro hb
    rw [hb] at hre
    nlinarith [sq_nonneg (t.re - 2 / 3)]
  have ha : t.re = 2 / 3 := by
    have he : (6 * t.re - 4) * t.im = 0 := by linear_combination him
    have hh : 6 * t.re - 4 = 0 := (mul_eq_zero.mp he).resolve_right hb
    linarith
  have hb2 : t.im ^ 2 = 2 / 9 := by
    rw [ha] at hre
    nlinarith
  have hw : w ^ 2 = t + (1 / 4 : ℂ) := by
    dsimp [w, t]
    ring
  have wr := congrArg Complex.re hw
  have wi := congrArg Complex.im hw
  norm_num [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] at wr wi
  have hd : w.re ^ 2 - w.im ^ 2 = 11 / 12 := by nlinarith [wr, ha]
  have hp : 2 * w.re * w.im = t.im := by linear_combination wi
  have hs : (w.re ^ 2 + w.im ^ 2) ^ 2 = 17 / 16 := by
    have hds := congrArg (fun x : ℝ => x ^ 2) hd
    have hps := congrArg (fun x : ℝ => x ^ 2) hp
    linear_combination hds + hps + hb2
  have huw : w.re ^ 2 + w.im ^ 2 ≤ 2 := by
    by_contra! hl
    nlinarith [mul_pos (sub_pos.mpr hl)
      (show 0 < w.re ^ 2 + w.im ^ 2 + 2 by positivity)]
  have hy : 1 / 64 ≤ w.im ^ 2 := by
    have hprod : w.re ^ 2 * w.im ^ 2 = 1 / 18 := by
      have hh := congrArg (fun x : ℝ => x ^ 2) hp
      linear_combination hh / 4 + hb2 / 4
    have hx : w.re ^ 2 ≤ 2 := by nlinarith [sq_nonneg w.im]
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg w.im)]
  constructor
  · have hwn : ‖w‖ ^ 2 ≤ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    have hnorm : ‖w‖ ≤ 2 := by nlinarith [norm_nonneg w]
    have he : z + 1 = w + (1 / 2 : ℂ) := by dsimp [w]; ring
    rw [he]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num [norm_div]
    calc
      ‖w + (1 / 2 : ℂ)‖ ≤ ‖w‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 := by rw [hhalf]; linarith
  · have hi : (z + 1).im = w.im := by norm_num [w, Complex.add_im]
    rw [hi]
    by_contra! hl
    nlinarith [sq_abs w.im, abs_nonneg w.im, mul_pos (sub_pos.mpr hl)
      (show 0 < (1 / 8 : ℝ) + |w.im| by positivity)]

private theorem bernoulli_four : _root_.bernoulli 4 = -1 / 30 := by decide +kernel
private theorem bernoulli_six : _root_.bernoulli 6 = 1 / 42 := by decide +kernel
private theorem bernoulli_eight : _root_.bernoulli 8 = -1 / 30 := by decide +kernel

theorem f_seven_factor :
    f 7 = C (1 / 24) *
      (X ^ 2 * (X + 1) ^ 2 * (3 * (X ^ 2 + X) ^ 2 - 4 * (X ^ 2 + X) + 2)) := by
  have h3 : _root_.bernoulli 3 = 0 := by decide +kernel
  have h5 : _root_.bernoulli 5 = 0 := by decide +kernel
  have h7 : _root_.bernoulli 7 = 0 := by decide +kernel
  apply Polynomial.funext
  intro x
  norm_num [f, Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Polynomial.bernoulli_eval_zero, Polynomial.bernoulli, Finset.sum_range_succ,
    h3, h5, h7, bernoulli_four, bernoulli_six, bernoulli_eight, Nat.choose]
  ring

theorem root_bounds {z : ℂ} (h : (f 7).eval₂ (algebraMap ℚ ℂ) z = 0)
    (h0 : z ≠ 0) (h1 : z ≠ -1) : ‖z + 1‖ ≤ 3 ∧ (1 / 8 : ℝ) ≤ |(z + 1).im| := by
  rw [f_seven_factor] at h
  norm_num [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_add] at h
  have hz1 : z + 1 ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using h1
  apply quartic_root_bounds
  exact h.resolve_left (not_or.mpr ⟨h0, hz1⟩)

private theorem exp_separation_positive {w : ℂ} (hw : (3 / 4 : ℝ) ≤ w.re) :
    (1 / 8 : ℝ) ≤ ‖exp w + exp (-w) - 2‖ ∧
    (1 / 8 : ℝ) ≤ ‖exp w - exp (-w)‖ := by
  have large : (7 / 4 : ℝ) ≤ ‖exp w‖ := by
    rw [Complex.norm_exp]
    linarith [Real.add_one_le_exp w.re]
  have small : ‖exp (-w)‖ ≤ (4 / 7 : ℝ) := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_neg]
    rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    rw [Complex.norm_exp] at large
    linarith
  have hbig : (3 / 4 : ℝ) ≤ ‖exp w - 1‖ := by
    have h := norm_sub_norm_le (exp w) (1 : ℂ)
    rw [norm_one] at h
    linarith
  have hsmall : (3 / 7 : ℝ) ≤ ‖1 - exp (-w)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (exp (-w))
    rw [norm_one] at h
    linarith
  have hprod : exp w * exp (-w) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  constructor
  · have heq : exp w + exp (-w) - 2 = (exp w - 1) * (1 - exp (-w)) := by
      linear_combination hprod
    rw [heq, norm_mul]
    exact (by norm_num : (1 / 8 : ℝ) ≤ (3 / 4) * (3 / 7)).trans
      (mul_le_mul hbig hsmall (by positivity) (norm_nonneg _))
  · linarith [norm_sub_norm_le (exp w) (exp (-w))]

theorem exp_separation {z : ℂ} (hz : (1 / 8 : ℝ) ≤ |z.im|) :
    let w := 2 * (Real.pi : ℂ) * I * z
    (1 / 8 : ℝ) ≤ ‖exp w + exp (-w) - 2‖ ∧
    (1 / 8 : ℝ) ≤ ‖exp w - exp (-w)‖ := by
  let w := 2 * (Real.pi : ℂ) * I * z
  change (1 / 8 : ℝ) ≤ ‖exp w + exp (-w) - 2‖ ∧
    (1 / 8 : ℝ) ≤ ‖exp w - exp (-w)‖
  have hreal : w.re = -(2 * Real.pi * z.im) := by
    norm_num [w, Complex.mul_re, Complex.mul_im]
  have hlarge : (3 / 4 : ℝ) ≤ |w.re| := by
    rw [hreal, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)]
    have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2 * Real.pi by positivity)
    linarith [Real.pi_gt_three]
  rcases le_or_gt 0 w.re with hw | hw
  · apply exp_separation_positive
    simpa [abs_of_nonneg hw] using hlarge
  · rw [abs_of_neg hw, ← Complex.neg_re] at hlarge
    obtain ⟨he, ho⟩ := exp_separation_positive hlarge
    rw [neg_neg, add_comm (exp (-w))] at he
    rw [neg_neg, norm_sub_rev] at ho
    exact ⟨he, ho⟩

theorem root_exp_separation {z : ℂ} (h : (f 7).eval₂ (algebraMap ℚ ℂ) z = 0)
    (h0 : z ≠ 0) (h1 : z ≠ -1) :
    let w := 2 * (Real.pi : ℂ) * I * (z + 1)
    (1 / 8 : ℝ) ≤ ‖exp w + exp (-w) - 2‖ ∧
    (1 / 8 : ℝ) ≤ ‖exp w - exp (-w)‖ :=
  exp_separation (root_bounds h h0 h1).2

end FaulhaberSeven

open Polynomial OMA.S_mse_5049175

namespace FaulhaberSeven

noncomputable def Q7 {R : Type*} [Ring R] : R[X] :=
  3 * X ^ 4 + 6 * X ^ 3 - X ^ 2 - 4 * X + 2

theorem no_common_root_of_not_dvd (hirr : Irreducible (Q7 : ℚ[X])) (m : ℕ)
    (hm : ¬ (Q7 : ℚ[X]) ∣ f m) {z : ℂ} (h : (f 7).eval₂ (algebraMap ℚ ℂ) z = 0)
    (h0 : z ≠ 0) (h1 : z ≠ -1) : ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  have he : (Q7 : ℚ[X]).aeval z = 0 := by
    rw [f_seven_factor] at h
    norm_num [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_add] at h
    have hz1 : z + 1 ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using h1
    have hq := h.resolve_left (not_or.mpr ⟨h0, hz1⟩)
    rw [show (Q7 : ℚ[X]) = 3 * (X ^ 2 + X) ^ 2 - 4 * (X ^ 2 + X) + 2 by unfold Q7; ring]
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X] using hq
  intro hf
  apply hm ((hirr.dvd_iff_aeval_eq_zero he).mp _)
  rwa [Polynomial.aeval_def, ← Polynomial.eval_map]

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private noncomputable def q5 : (ZMod 5)[X] :=
  X ^ 4 + C 2 * X ^ 3 + C 3 * X ^ 2 + C 2 * X + C 4

private theorem q5_no_linear :
    ∀ a : ZMod 5, a ^ 4 + 2 * a ^ 3 + 3 * a ^ 2 + 2 * a + 4 ≠ 0 := by decide +kernel

private theorem q5_no_quadratic :
    ∀ a b c d : ZMod 5, ¬ (a + c = 2 ∧ b + a*c + d = 3 ∧ a*d + b*c = 2 ∧ b*d = 4) := by
  decide +kernel

private theorem q5_irreducible : Irreducible q5 := by
  have hmon : q5.Monic := by unfold q5; monicity!
  have hdeg : q5.natDegree = 4 := by unfold q5; compute_degree!
  have hne : q5 ≠ 1 := by intro h; rw [h, natDegree_one] at hdeg; omega
  rw [hmon.irreducible_iff_lt_natDegree_lt hne]
  intro p hp hpd hdiv
  rw [hdeg, Finset.mem_Ioc] at hpd
  obtain ⟨r, hr⟩ := hdiv
  have hrm : r.Monic := hp.of_mul_monic_left (hr ▸ hmon)
  have hrd : 4 = p.natDegree + r.natDegree := by
    rw [← hdeg, hr, natDegree_mul hp.ne_zero hrm.ne_zero]
  have hd : p.natDegree = 1 ∨ p.natDegree = 2 := by omega
  rcases hd with hd | hd
  · obtain ⟨a, ha⟩ := isMonicOfDegree_one_iff.mp ⟨hd, hp⟩
    have he := congrArg (Polynomial.eval (-a)) hr
    rw [ha] at he
    apply q5_no_linear (-a)
    simpa [q5] using he
  · have hrd2 : r.natDegree = 2 := by omega
    obtain ⟨a, b, hpa⟩ := isMonicOfDegree_two_iff.mp ⟨hd, hp⟩
    obtain ⟨c, d, hrc⟩ := isMonicOfDegree_two_iff.mp ⟨hrd2, hrm⟩
    have hpoly : q5 = X ^ 4 + C (a + c) * X ^ 3 + C (b + a*c + d) * X ^ 2 +
        C (a*d + b*c) * X + C (b*d) := by
      rw [hr, hpa, hrc]
      simp only [map_add, map_mul]
      ring
    apply q5_no_quadratic a b c d
    have h3 := congrArg (fun s : (ZMod 5)[X] => s.coeff 3) hpoly
    have h2 := congrArg (fun s : (ZMod 5)[X] => s.coeff 2) hpoly
    have h1 := congrArg (fun s : (ZMod 5)[X] => s.coeff 1) hpoly
    have h0 := congrArg (fun s : (ZMod 5)[X] => s.coeff 0) hpoly
    simp only [q5, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h3 h2 h1 h0
    norm_num at h3 h2 h1 h0
    exact ⟨h3.symm, h2.symm, h1.symm, h0.symm⟩

private theorem q7_int_primitive : (Q7 : ℤ[X]).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have hc := (C_dvd_iff_dvd_coeff r (Q7 : ℤ[X])).mp hr 2
  have hcoeff : (Q7 : ℤ[X]).coeff 2 = -1 := by
    norm_num [Q7, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]
  rw [hcoeff] at hc
  exact isUnit_of_dvd_unit hc isUnit_neg_one

private theorem q7_int_irreducible : Irreducible (Q7 : ℤ[X]) := by
  let φ : ℤ →+* ZMod 5 := Int.castRingHom _
  have hm : (Q7 : ℤ[X]).map φ = q5 * C 3 := by
    have h3 : C (3 : ZMod 5) * C (3 : ZMod 5) = (-1 : (ZMod 5)[X]) := by
      rw [← C_mul, ← C_1, ← C_neg]
      congr 1
    have h4 : C (4 : ZMod 5) * C (3 : ZMod 5) = (2 : (ZMod 5)[X]) := by
      rw [← C_mul, ← C_ofNat 2]
      congr 1
    have h2 : C (2 : ZMod 5) * C (3 : ZMod 5) = (6 : (ZMod 5)[X]) := by
      simp only [C_ofNat]
      ring
    have h6 : (6 : (ZMod 5)[X]) = -4 := by
      rw [← C_ofNat 6, ← C_ofNat 4, ← C_neg]
      congr 1
    simp [Q7, q5, φ]
    simp only [C_ofNat] at h2 h3 h4 ⊢
    linear_combination -h2 * (X^3 + X) - h3 * X^2 - h4 - h6 * X
  have hirr : Irreducible ((Q7 : ℤ[X]).map φ) := by
    rw [hm, irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by decide)))]
    exact q5_irreducible
  have hlc : (Q7 : ℤ[X]).leadingCoeff = 3 := by
    have hn : (Q7 : ℤ[X]).natDegree = 4 := by unfold Q7; compute_degree!
    rw [← coeff_natDegree, hn]
    norm_num [Q7, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]
  have hlead : φ ((Q7 : ℤ[X]).leadingCoeff) ≠ 0 := by rw [hlc]; decide
  refine ⟨hirr.not_isUnit ∘ IsUnit.map (mapRingHom φ), fun a b hab => ?_⟩
  have hmul : (Q7 : ℤ[X]).map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
  have hcoeff : φ a.leadingCoeff * φ b.leadingCoeff ≠ 0 := by
    rwa [← map_mul, ← leadingCoeff_mul, ← hab]
  have unit_of_map (p : ℤ[X]) (hd : p ∣ (Q7 : ℤ[X]))
      (hl : φ p.leadingCoeff ≠ 0) (hu : IsUnit (p.map φ)) : IsUnit p := by
    have hdeg := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_map_eq_iff.mpr (Or.inl hl)] at hdeg
    rw [eq_C_of_natDegree_eq_zero hdeg] at hd ⊢
    exact isUnit_C.mpr (isPrimitive_iff_isUnit_of_C_dvd.mp q7_int_primitive _ hd)
  obtain ha | hb := hirr.isUnit_or_isUnit hmul
  · exact Or.inl (unit_of_map a ⟨b, hab⟩ (left_ne_zero_of_mul hcoeff) ha)
  · exact Or.inr (unit_of_map b ⟨a, hab.trans (mul_comm a b)⟩ (right_ne_zero_of_mul hcoeff) hb)

theorem q7_irreducible : Irreducible (Q7 : ℚ[X]) := by
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast q7_int_primitive).mp q7_int_irreducible
  simpa [Q7] using h

theorem finite_no_common_root (m : ℕ) (hm : ¬ (Q7 : ℚ[X]) ∣ f m)
    {z : ℂ} (h : (f 7).eval₂ (algebraMap ℚ ℂ) z = 0) (h0 : z ≠ 0) (h1 : z ≠ -1) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 :=
  no_common_root_of_not_dvd q7_irreducible m hm h h0 h1

end FaulhaberSeven

open Complex Polynomial OMA.S_mse_5049175

namespace FaulhaberSeven

/-- The explicit Bernoulli error bound needed for the seventh power sum. -/
def BernoulliRootError : Prop :=
  ∀ (k : ℕ) (z : ℂ),
    ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval z =
      ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval 0 →
    let w := 2 * (Real.pi : ℂ) * I * z
    (2 : ℝ) ^ k * ‖(exp w + (-1 : ℂ) ^ k * exp (-w)) - (1 + (-1 : ℂ) ^ k)‖ ≤
      18 * (Real.exp (2 * ‖w‖) + 1)

theorem bernoulli_large_ne (err : BernoulliRootError) (k : ℕ) (hk : 90 ≤ k)
    {z : ℂ} (hn : ‖z‖ ≤ 3) (hi : (1 / 8 : ℝ) ≤ |z.im|) :
    ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval z ≠
      ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval 0 := by
  intro heq
  let w := 2 * (Real.pi : ℂ) * I * z
  have he := err k z heq
  change (2 : ℝ) ^ k * ‖(exp w + (-1 : ℂ) ^ k * exp (-w)) - (1 + (-1 : ℂ) ^ k)‖ ≤
      18 * (Real.exp (2 * ‖w‖) + 1) at he
  obtain ⟨heven, hodd⟩ := exp_separation hi
  change (1 / 8 : ℝ) ≤ ‖exp w + exp (-w) - 2‖ at heven
  change (1 / 8 : ℝ) ≤ ‖exp w - exp (-w)‖ at hodd
  have hlead : (1 / 8 : ℝ) ≤
      ‖(exp w + (-1 : ℂ) ^ k * exp (-w)) - (1 + (-1 : ℂ) ^ k)‖ := by
    rcases Nat.even_or_odd k with h | h
    · rw [h.neg_one_pow]
      simpa [one_add_one_eq_two] using heven
    · rw [h.neg_one_pow]
      simpa [sub_eq_add_neg] using hodd
  have hw : 2 * ‖w‖ ≤ 48 := by
    have hw' : ‖w‖ = 2 * Real.pi * ‖z‖ := by
      simp [w, abs_of_nonneg Real.pi_pos.le]
    rw [hw']
    have h := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2 * Real.pi by positivity)
    linarith [Real.pi_lt_four]
  have hexp : Real.exp (2 * ‖w‖) ≤ (3 : ℝ) ^ 48 := calc
    _ ≤ Real.exp 48 := Real.exp_le_exp.mpr hw
    _ = Real.exp 1 ^ 48 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
  have hscale : (2 : ℝ) ^ 90 ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) hk
  have hlow := mul_le_mul_of_nonneg_left hlead (show 0 ≤ (2 : ℝ) ^ k by positivity)
  have hnumber : 18 * ((3 : ℝ) ^ 48 + 1) < (2 : ℝ) ^ 90 * (1 / 8) := by norm_num
  linarith

theorem f_large_no_common_root (err : BernoulliRootError) (m : ℕ) (hm : 90 ≤ m)
    {z : ℂ} (h : (f 7).eval₂ (algebraMap ℚ ℂ) z = 0) (h0 : z ≠ 0) (h1 : z ≠ -1) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  obtain ⟨hn, hi⟩ := root_bounds h h0 h1
  have hnz := bernoulli_large_ne err (m + 1) (by omega) hn hi
  simp only [f, Polynomial.smul_eq_C_mul, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, map_div₀, map_one, map_add, map_natCast]
  apply mul_ne_zero (one_div_ne_zero (by exact_mod_cast (show m + 1 ≠ 0 by omega)))
  apply sub_ne_zero.mpr
  simpa only [Polynomial.eval_zero_map] using hnz

end FaulhaberSeven

/-!
On nonnegative integers, the values of a polynomial quotient `f m / Q` would
be the ordinary power sums divided by the corresponding values of `Q`.
Its degree is at most `m + 1`, so its forward difference of order `m + 2`
would vanish. The exact rational witnesses below exclude these quotients.
-/

open OMA.S_mse_5049175 Polynomial Finset

namespace FaulhaberFiniteCertificate

private def sumTo {A : Type} [AddMonoid A] (g : ℕ → A) : ℕ → A
  | 0 => 0
  | n+1 => sumTo g n + g n

private theorem sumTo_eq {A : Type} [AddCommMonoid A] (g : ℕ → A) (n : ℕ) :
    sumTo g n = ∑ k ∈ range n, g k := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih, sum_range_succ]

private def powerSum (m k : ℕ) : ℕ := sumTo (fun i => i^m) (k+1)

private theorem powerSum_eval (m k : ℕ) : (f m).eval (k:ℚ) = (powerSum m k : ℚ) := by
  have h := sum_range_pow_eq_bernoulli_sub (k+1) m
  push_cast at h
  have hm : (m:ℚ) + 1 ≠ 0 := by positivity
  simp only [f, smul_eq_C_mul, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X,
    eval_one, bernoulli_eval_zero]
  rw [← h, powerSum, sumTo_eq]
  push_cast
  field_simp

private theorem degree_f (m : ℕ) : (f m).natDegree ≤ m+1 := by
  have hb : (Polynomial.bernoulli (m+1)).natDegree ≤ m+1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_bernoulli, if_neg (by omega)]
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_sub_le _ _).trans
  refine max_le ?_ (by simp)
  have hx : (X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
  exact natDegree_comp_le.trans (by simpa [hx] using hb)

private def binWeight (n k : ℕ) : ℤ :=
  (-1 : ℤ)^(n-k) * (n.factorial / (k.factorial * (n-k).factorial) : ℕ)

/-- The forward difference at zero of the putative quotient values. -/
def witness (value : ℕ → ℚ) (m : ℕ) : ℚ :=
  let n := m+2
  sumTo (fun k => (binWeight n k : ℚ) * ((powerSum m k : ℚ) / value k)) (n+1)

/-- A nonzero forward difference certifies that `Q` cannot divide `f m`. -/
theorem not_dvd_of_witness (Q : ℚ[X]) (value : ℕ → ℚ)
    (eval_eq : ∀ k : ℕ, Q.eval (k:ℚ) = value k) (nonzero : ∀ k, value k ≠ 0)
    {m : ℕ} (h : witness value m ≠ 0) : ¬ Q ∣ f m := by
  rintro ⟨q, hq⟩
  have eqv (i : ℕ) : q.eval (i:ℚ) = (powerSum m i : ℚ) / value i := by
    apply (eq_div_iff (nonzero i)).mpr
    rw [← powerSum_eval, hq, eval_mul, eval_eq, mul_comm]
  have deg : q.natDegree < m+2 := by
    by_cases hz : q = 0
    · simp [hz]
    have hnq : Q ≠ 0 := fun e => nonzero 0 (by rw [← eval_eq, e, eval_zero])
    have hd := degree_f m
    rw [hq, natDegree_mul hnq hz] at hd
    omega
  have e := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt deg) 0
  rw [fwdDiff_iter_eq_sum_shift] at e
  simp only [zero_add, nsmul_one, Pi.zero_apply, zsmul_eq_mul] at e
  apply h
  rw [witness, sumTo_eq]
  convert e using 1
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ m+2 := by simpa using hi
  simp [binWeight, Nat.choose_eq_factorial_div_factorial hi', eqv]

end FaulhaberFiniteCertificate

namespace FaulhaberSevenFinite

open FaulhaberFiniteCertificate

noncomputable def quartic : ℚ[X] :=
  3 * X^4 + 6 * X^3 - X^2 - 4 * X + 2

private def blockValue (k : ℕ) : ℚ :=
  let x : ℚ := k
  3 * x^4 + 6 * x^3 - x^2 - 4*x + 2

private theorem eval_quartic (k : ℕ) : quartic.eval (k : ℚ) = blockValue k := by
  simp [quartic, blockValue]

private theorem block_ne_zero (k : ℕ) : blockValue k ≠ 0 := by
  change 3 * (k:ℚ)^4 + 6 * (k:ℚ)^3 - (k:ℚ)^2 - 4*(k:ℚ) + 2 ≠ 0
  nlinarith [sq_nonneg (3*(k:ℚ)^2 + 3*(k:ℚ) - 2)]

theorem six_no_quartic : ¬ quartic ∣ f 6 := not_dvd_of_witness quartic blockValue eval_quartic block_ne_zero (by decide +kernel)

set_option maxHeartbeats 1200000 in
private theorem check_8_23 (m : ℕ) (lo : 8 ≤ m) (hi : m ≤ 23) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1200000 in
private theorem check_24_39 (m : ℕ) (lo : 24 ≤ m) (hi : m ≤ 39) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1200000 in
private theorem check_40_55 (m : ℕ) (lo : 40 ≤ m) (hi : m ≤ 55) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1200000 in
private theorem check_56_71 (m : ℕ) (lo : 56 ≤ m) (hi : m ≤ 71) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1200000 in
private theorem check_72_87 (m : ℕ) (lo : 72 ≤ m) (hi : m ≤ 87) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1200000 in
private theorem check_88_90 (m : ℕ) (lo : 88 ≤ m) (hi : m ≤ 90) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

/-- The quartic factor of the seventh Faulhaber polynomial divides none of the
power sums with exponents eight through ninety. -/
theorem finite_no_quartic (m : ℕ) (lo : 8 ≤ m) (hi : m ≤ 90) : ¬ quartic ∣ f m := by
  apply not_dvd_of_witness quartic blockValue eval_quartic block_ne_zero
  by_cases h : m ≤ 23
  · exact check_8_23 m lo h
  by_cases h : m ≤ 39
  · exact check_24_39 m (by omega) h
  by_cases h : m ≤ 55
  · exact check_40_55 m (by omega) h
  by_cases h : m ≤ 71
  · exact check_56_71 m (by omega) h
  by_cases h : m ≤ 87
  · exact check_72_87 m (by omega) h
  exact check_88_90 m (by omega) hi

end FaulhaberSevenFinite

namespace FaulhaberEightFinite

open FaulhaberFiniteCertificate

noncomputable def sextic : ℚ[X] :=
  5*X^6 + 15*X^5 + 5*X^4 - 15*X^3 - X^2 + 9*X - 3

private def blockValue (k : ℕ) : ℚ :=
  let t : ℚ := (k:ℚ)^2 + k
  5*t^2*(t-2) + 9*t-3

private theorem eval_sextic (k : ℕ) : sextic.eval (k : ℚ) = blockValue k := by
  simp [sextic, blockValue]
  ring

private theorem block_ne_zero (k : ℕ) : blockValue k ≠ 0 := by
  cases k with
  | zero => norm_num [blockValue]
  | succ j =>
    have h0 : (0:ℚ) ≤ j := by positivity
    have ht : (2:ℚ) ≤ ((j:ℚ)+1)^2 + (j+1) := by nlinarith [sq_nonneg (j:ℚ)]
    dsimp [blockValue]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg (((j:ℚ)+1)^2+(j+1))) (sub_nonneg.mpr ht)]

set_option maxHeartbeats 1800000 in
private theorem check_9_24 (m : ℕ) (lo : 9 ≤ m) (hi : m ≤ 24) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_25_40 (m : ℕ) (lo : 25 ≤ m) (hi : m ≤ 40) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_41_56 (m : ℕ) (lo : 41 ≤ m) (hi : m ≤ 56) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_57_72 (m : ℕ) (lo : 57 ≤ m) (hi : m ≤ 72) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_73_88 (m : ℕ) (lo : 73 ≤ m) (hi : m ≤ 88) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_89_104 (m : ℕ) (lo : 89 ≤ m) (hi : m ≤ 104) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_105_120 (m : ℕ) (lo : 105 ≤ m) (hi : m ≤ 120) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_121_136 (m : ℕ) (lo : 121 ≤ m) (hi : m ≤ 136) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_137_152 (m : ℕ) (lo : 137 ≤ m) (hi : m ≤ 152) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_153_168 (m : ℕ) (lo : 153 ≤ m) (hi : m ≤ 168) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_169_184 (m : ℕ) (lo : 169 ≤ m) (hi : m ≤ 184) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_185_200 (m : ℕ) (lo : 185 ≤ m) (hi : m ≤ 200) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_201_216 (m : ℕ) (lo : 201 ≤ m) (hi : m ≤ 216) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_217_232 (m : ℕ) (lo : 217 ≤ m) (hi : m ≤ 232) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_233_248 (m : ℕ) (lo : 233 ≤ m) (hi : m ≤ 248) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_249_255 (m : ℕ) (lo : 249 ≤ m) (hi : m ≤ 255) : witness blockValue m ≠ 0 := by
  interval_cases m <;> decide +kernel

/-- The nonstandard sextic factor of the eighth power sum divides none of the
power sums indexed from nine through 255. -/
theorem finite_no_sextic (m : ℕ) (lo : 9 ≤ m) (hi : m ≤ 255) : ¬ sextic ∣ f m := by
  apply not_dvd_of_witness sextic blockValue eval_sextic block_ne_zero
  by_cases h : m ≤ 24
  · exact check_9_24 m (by omega) h
  by_cases h : m ≤ 40
  · exact check_25_40 m (by omega) h
  by_cases h : m ≤ 56
  · exact check_41_56 m (by omega) h
  by_cases h : m ≤ 72
  · exact check_57_72 m (by omega) h
  by_cases h : m ≤ 88
  · exact check_73_88 m (by omega) h
  by_cases h : m ≤ 104
  · exact check_89_104 m (by omega) h
  by_cases h : m ≤ 120
  · exact check_105_120 m (by omega) h
  by_cases h : m ≤ 136
  · exact check_121_136 m (by omega) h
  by_cases h : m ≤ 152
  · exact check_137_152 m (by omega) h
  by_cases h : m ≤ 168
  · exact check_153_168 m (by omega) h
  by_cases h : m ≤ 184
  · exact check_169_184 m (by omega) h
  by_cases h : m ≤ 200
  · exact check_185_200 m (by omega) h
  by_cases h : m ≤ 216
  · exact check_201_216 m (by omega) h
  by_cases h : m ≤ 232
  · exact check_217_232 m (by omega) h
  by_cases h : m ≤ 248
  · exact check_233_248 m (by omega) h
  exact check_249_255 m (by omega) hi

end FaulhaberEightFinite

namespace FaulhaberSeven

/-- Every distinct partner of exponent seven in the remaining range has only
the two endpoint roots in common with it. -/
theorem seven_nonstandard_excluded (m : ℕ) (hm : 5 < m) (hne : m ≠ 7)
    {z : ℂ} (h : ((f 7).map (algebraMap ℚ ℂ)).IsRoot z) (h0 : z ≠ 0) (h1 : z ≠ -1) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  have hz : (f 7).eval₂ (algebraMap ℚ ℂ) z = 0 := by
    simpa only [Polynomial.IsRoot, Polynomial.eval_map] using h
  by_cases big : 90 ≤ m
  · exact f_large_no_common_root FaulhaberAsymptotics.bernoulli_root_error m big hz h0 h1
  apply finite_no_common_root m _ hz h0 h1
  by_cases six : m = 6
  · subst m; exact FaulhaberSevenFinite.six_no_quartic
  · exact FaulhaberSevenFinite.finite_no_quartic m (by omega) (by omega)

end FaulhaberSeven

/-!
# The common roots of the sixth power sum and another power sum

Write t = X(X + 1). The nonclassical factor of the sixth power sum is
3t² − 3t + 1. For every reciprocal root y of this factor in the algebraic
closure of the 3-adic numbers, the reciprocal equation gives ‖y‖⁴ = 1/3.
The Bernoulli polynomial identity expresses a common root as the vanishing
of a finite row with terms binom(k,j) B′(j) yʲ, where k = m + 1.

A first norm comparison leaves k ≡ 1 modulo 3. For k = 7 + h > 7 in
this residue class, subtract the vanishing seventh row. The order-four
term has norm 3 ‖h‖ and each other term has strictly smaller norm.
The estimate for all higher terms follows from von Staudt–Clausen and
the binomial translation divisibility bound below. Direct computations
handle the shorter rows. Rational coprimality then transfers the result
to the complex numbers.

The source problem is https://math.stackexchange.com/questions/5049175 .
-/

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

namespace FaulhaberSix

open Finset

/-- Every Mahler coefficient of a translation by a multiple of 3^l
loses at most the base-three logarithm of its order. -/
theorem choose_translation_dvd {h l j : ℕ} (div : 3^l ∣ h)
    {r : ℕ} (pos : 0 < r) (small : r ≤ j) :
    3^(l - Nat.log 3 j) ∣ h.choose r := by
  by_cases zero : h.choose r = 0
  · simp [zero]
  have rh : r ≤ h := by by_contra! contra; exact zero (Nat.choose_eq_zero_of_lt contra)
  have hpos : 0 < h := by omega
  obtain ⟨h',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  obtain ⟨r',rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have eq := Nat.add_one_mul_choose_eq h' r'
  have v := congrArg (padicValNat 3) eq
  rw [padicValNat.mul (by omega) (Nat.choose_pos (by omega)).ne',
      padicValNat.mul zero (by omega)] at v
  have logle := (padicValNat_le_nat_log (p:=3) (r'+1)).trans (Nat.log_mono_right (b:=3) small)
  have hd := (padicValNat_dvd_iff_le (by omega : h'+1≠0)).mp div
  apply (padicValNat_dvd_iff_le zero).mpr
  omega

/-- A finite-difference version of the Lipschitz estimate, valid also
when the bottom binomial entry exceeds the top one. -/
theorem choose_translate {h l : ℕ} (div : 3^l ∣ h) (a j : ℕ) :
    (3:ℤ)^(l-Nat.log 3 j) ∣ ((h+a).choose j:ℤ) - (a.choose j:ℤ) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul, Nat.cast_add, add_sub_cancel_right]
  push_cast
  apply Finset.dvd_sum
  intro i hi
  have D := choose_translation_dvd div (r:=i+1) (by omega)
    (by have := Finset.mem_range.mp hi; omega : i+1 ≤ j)
  have DD : (3:ℤ)^(l-Nat.log 3 j) ∣ (h.choose (i+1):ℤ) := by exact_mod_cast D
  exact dvd_mul_of_dvd_left DD _

/-- This strict inequality gives the unique leading 3-adic term
in the Bernoulli comparison at every index greater than four. -/
theorem four_log_lt {j : ℕ} (hj : 5 ≤ j) : 4 * Nat.log 3 j < j := by
  have power (l : ℕ) (hl : 2 ≤ l) : 4*l < 3^l := by
    induction l, hl using Nat.le_induction with
    | base => decide
    | succ l hl ih => rw [pow_succ]; omega
  by_cases small : Nat.log 3 j < 2
  · omega
  · exact (power _ (by omega)).trans_le (Nat.pow_log_le_self 3 (by omega))

end FaulhaberSix

namespace FaulhaberSix

abbrev K := PadicAlgCl 3
open Finset IsUltrametricDist

theorem norm_nat (n : ℕ) : ‖(n:K)‖ = ‖(n:ℚ_[3])‖ := by
  rw [← PadicAlgCl.norm_extends 3 (n:ℚ_[3])]
  congr 1

theorem norm_int (n : ℤ) : ‖(n:K)‖ = ‖(n:ℚ_[3])‖ := by
  rw [← PadicAlgCl.norm_extends 3 (n:ℚ_[3])]
  congr 1

theorem norm_nat_le (n : ℕ) : ‖(n:K)‖ ≤ 1 := by
  rw [norm_nat]
  exact_mod_cast Padic.norm_int_le_one (p:=3) (n:ℤ)

theorem norm_three : ‖(3:K)‖ = 1/3 := by
  simpa [norm_nat, one_div] using (norm_nat 3).trans (Padic.norm_p (p:=3))

theorem norm_two : ‖(2:K)‖ = 1 := (norm_nat 2).trans
  ((Padic.norm_natCast_eq_one_iff (p:=3)).mpr (by decide))

theorem sub_le_max (a b : K) : ‖a-b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using norm_add_le_max a (-b)

theorem sub_dominant (a b : K) (h : ‖a‖<‖b‖) : ‖a-b‖ = ‖b‖ := by
  have hab := sub_le_max a b
  have rev := sub_le_max a (a-b)
  rw [sub_sub_cancel] at rev
  rcases le_max_iff.mp rev with low | high
  · exact False.elim (h.not_ge low)
  · exact le_antisymm (hab.trans (max_le h.le le_rfl)) high

/-- The reciprocal of every nontrivial root of the sixth power sum has
3-adic norm whose fourth power is one third. -/
theorem sixth_root_norm {y : K} (eq : y^4-3*y^3+6*y+3 = 0) :
    ‖y‖ < 1 ∧ ‖y‖^4 = 1/3 := by
  have pol : y^4 = (3:K)*(y^3-2*y-1) := by linear_combination eq
  have norms := congrArg norm pol
  rw [norm_pow, norm_mul, norm_three] at norms
  have top : ‖y^3-2*y-1‖ ≤ max (max (‖y‖^3) ‖y‖) 1 := by
    refine (sub_le_max _ _).trans (max_le_max ?_ (by simp))
    have h := sub_le_max (y^(3:ℕ)) (2*y)
    rw [norm_pow,norm_mul,norm_two,one_mul] at h
    exact h
  have ly : ‖y‖ < 1 := by
    by_contra! ge
    have ub : ‖y‖ ≤ ‖y‖^3 := by simpa using pow_le_pow_right₀ ge (show 1≤3 by decide)
    rw [max_eq_left ub,max_eq_left (ge.trans ub)] at top
    have pp : 0 < ‖y‖^3 := by positivity
    have lower := mul_le_mul_of_nonneg_left ge pp.le
    nlinarith only [norms, top, lower,pp]
  have tail : ‖y^3-2*y‖ < 1 := by
    have small := sub_le_max (y^3) (2*y)
    simp only [norm_mul,norm_pow,norm_two,one_mul] at small
    exact small.trans_lt (max_lt (pow_lt_one₀ (norm_nonneg _) ly (by decide)) ly)
  have one := sub_dominant (y^3-2*y) 1 (by simpa using tail)
  simp only [norm_one] at one
  exact ⟨ly, by linarith⟩

/-- The von Staudt–Clausen denominator bound at 3, in the norm on the
algebraic closure, controls every Bernoulli coefficient at once. -/
theorem norm_bernoulli_even (k : ℕ) : ‖(bernoulli (2*k):K)‖ ≤ 3 := by
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
  have eq := congrArg (fun t : ℚ => (t:K)) hz
  push_cast at eq
  rw [eq_comm, ← eq_sub_iff_add_eq] at eq
  rw [eq]
  apply (sub_le_max _ _).trans
  apply max_le
  · exact (by rw [norm_int]; exact Padic.norm_int_le_one z : ‖(z:K)‖≤1).trans (by norm_num)
  · apply norm_sum_le_of_forall_le_of_nonneg (by norm_num)
    intro p hp
    have prime := (mem_filter.mp hp).2.1
    rw [one_div, norm_inv]
    by_cases same : p=3
    · subst p; norm_num [norm_three]
    · have unit : ‖(p:K)‖ = 1 := (norm_nat p).trans
        ((Padic.norm_natCast_eq_one_iff (p:=3)).mpr ((Nat.coprime_primes (by decide) prime).mpr (Ne.symm same)))
      norm_num [unit]

end FaulhaberSix

namespace FaulhaberSix

open Finset

theorem bernoulli_prime_norm (j : ℕ) : ‖(bernoulli' j : K)‖ ≤ 3 := by
  rcases Nat.even_or_odd j with ⟨a,rfl⟩ | odd
  · rw [← two_mul, ← bernoulli_eq_bernoulli'_of_ne_one (by omega : 2*a ≠ 1)]
    exact norm_bernoulli_even a
  · by_cases eq : j=1
    · subst j; rw [bernoulli'_one]; push_cast; norm_num [norm_two]
    · rw [← bernoulli_eq_bernoulli'_of_ne_one eq, bernoulli_eq_zero_of_odd odd
          (by obtain ⟨a,ha⟩ := odd; omega)]
      norm_num

theorem three_pow_dvd_norm {z : ℤ} {t : ℕ} (ht : (3:ℤ)^t ∣ z) :
    ‖(z:K)‖ ≤ (3:ℝ) ^ (-(t:ℤ)) := by
  rw [norm_int]
  exact (Padic.norm_int_le_pow_iff_dvd z t).mpr ht

theorem norm_nat_exact (h : ℕ) (hp : 0<h) :
    ‖(h:K)‖ = (3:ℝ)^(-(padicValNat 3 h : ℤ)) := by
  rw [norm_nat, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hp.ne'), Padic.valuation_natCast]
  norm_num

theorem choose_diff_norm (h a j : ℕ) (hp : 0<h) :
    ‖(((h+a).choose j:ℤ) - (a.choose j:ℤ) : K)‖ ≤ ‖(h:K)‖ * 3^(Nat.log 3 j) := by
  let l := padicValNat 3 h
  have trans := choose_translate (h:=h) (l:=l) pow_padicValNat_dvd a j
  have H := three_pow_dvd_norm trans
  rw [norm_nat_exact h hp]
  simp only [Int.cast_sub, Int.cast_natCast] at H ⊢
  refine H.trans ?_
  rw [← zpow_natCast (3:ℝ) (Nat.log 3 j), ← zpow_add₀ (by norm_num)]
  apply zpow_le_zpow_right₀ (by norm_num)
  change -((l-Nat.log 3 j : ℕ):ℤ) ≤ -(l:ℤ) + (Nat.log 3 j:ℤ)
  omega

theorem bernoulli_four_norm : ‖(bernoulli' 4:K)‖ = 3 := by
  rw [bernoulli'_four]
  push_cast
  have ten : ‖(10:K)‖=1 := (norm_nat 10).trans
    ((Padic.norm_natCast_eq_one_iff (p:=3)).mpr (by decide))
  rw [show (30:K)=3*10 by norm_num,norm_div,norm_mul,norm_neg,norm_one,norm_three,ten]
  norm_num

theorem choose_four_difference (h : ℕ) :
    24*((h+7).choose 4) = h*(h^3+22*h^2+179*h+638)+840 := by
  have he := Nat.descFactorial_eq_factorial_mul_choose (h+7) 4
  norm_num [Nat.descFactorial,Nat.factorial] at he

  rw [show h+7-3=h+4 by omega, show h+7-2=h+5 by omega] at he
  nlinarith [he]

theorem four_difference_norm {h : ℕ} (div : 3 ∣ h) :
    ‖(((h+7).choose 4:ℤ) - ((7:ℕ).choose 4:ℤ) : K)‖ = 3*‖(h:K)‖ := by
  let z := h^3+22*h^2+179*h+638
  have unit : ‖(z:K)‖=1 := (norm_nat z).trans ((Padic.norm_natCast_eq_one_iff (p:=3)).mpr
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by
      obtain ⟨t,rfl⟩ := div
      have zEq : z = 3*(9*t^3+66*t^2+179*t+212)+2 := by dsimp [z]; ring
      omega)))
  have n8 : ‖(8:K)‖=1 := (norm_nat 8).trans ((Padic.norm_natCast_eq_one_iff (p:=3)).mpr (by decide))
  have n24 : ‖(24:K)‖ = 1/3 := by
    rw [show (24:K)=3*8 by norm_num,norm_mul,norm_three,n8,mul_one]
  have he : (24:K)*(((h+7).choose 4:ℤ) - ((7:ℕ).choose 4:ℤ)) = (h:K)*(z:K) := by
    have e := congrArg (fun n : ℕ => (n:K)) (choose_four_difference h)
    push_cast at e ⊢
    dsimp [z]; push_cast
    norm_num only [show (7:ℕ).choose 4 = 35 by decide, Nat.cast_ofNat]
    linear_combination e
  have H := congrArg norm he
  rw [norm_mul,norm_mul,n24,unit,mul_one] at H
  linarith

/-- The term of binomial order four has strictly larger 3-adic norm
than every term of binomial order greater than four in the comparison
with the sixth power sum. -/
theorem higher_term_strict {y : K} (root : y^4-3*y^3+6*y+3=0)
    {h j : ℕ} (hp : 0<h) (hj : 5≤j) :
    ‖(((h+7).choose j:K) - ((7:ℕ).choose j:K)) * (bernoulli' j:K) * y^j‖ < 3*‖(h:K)‖ := by
  obtain ⟨lt1,four⟩ := sixth_root_norm root
  have pos : 0 < ‖y‖ := by by_contra! z; have zero := le_antisymm z (norm_nonneg y); rw [zero] at four; norm_num at four
  have gap := four_log_lt hj
  have compare : ‖y‖^j < ‖y‖^(4*Nat.log 3 j) := pow_lt_pow_right_of_lt_one₀ pos lt1 gap
  rw [pow_mul,four] at compare
  have weight : (3:ℝ)^(Nat.log 3 j)*‖y‖^j < 1 := by
    have := mul_lt_mul_of_pos_left compare (show 0<(3:ℝ)^Nat.log 3 j by positivity)
    simpa [← mul_pow] using this
  have ph : 0 < ‖(h:K)‖ := norm_pos_iff.mpr (by exact_mod_cast hp.ne')
  rw [norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ (‖(h:K)‖ * 3^(Nat.log 3 j)) * 3 * ‖y‖^j := by
      gcongr
      · exact choose_diff_norm h 7 j hp
      · exact bernoulli_prime_norm j
    _ = (3*‖(h:K)‖) * (3^Nat.log 3 j * ‖y‖^j) := by ring
    _ < _ := mul_lt_of_lt_one_right (by positivity) weight

end FaulhaberSix

namespace FaulhaberSix

open Finset IsUltrametricDist

theorem strict_sum {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → K)
    (v : ℝ) (vp : 0 < v) (hb : ∀ i ∈ S, ‖f i‖ < v) :
    ‖∑ i ∈ S, f i‖ < v := by
  induction S using Finset.induction_on with
  | empty => simpa using vp
  | insert i S hi ih =>
    rw [sum_insert hi]
    exact (norm_add_le_max _ _).trans_lt (max_lt (hb i (mem_insert_self ..))
      (ih (fun j hj => hb j (mem_insert_of_mem hj))))

theorem nonzero_of_unique {S : Finset ℕ} (f : ℕ → K) {r : ℕ} (hr : r ∈ S)
    (positive : 0 < ‖f r‖) (better : ∀ j ∈ S, j ≠ r → ‖f j‖ < ‖f r‖) :
    ∑ i ∈ S, f i ≠ 0 := by
  intro zero
  have bound := strict_sum (S.erase r) f ‖f r‖ positive (by
    intro j hj; exact better j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
  have eq := Finset.sum_erase_add S f hr
  rw [zero] at eq
  have hz : ∑ j ∈ S.erase r, f j = -f r := eq_neg_of_add_eq_zero_left eq
  rw [hz,norm_neg] at bound
  exact lt_irrefl _ bound

/-- Exact fourth-root scale of the positive characteristic-zero eigenvalue. -/
theorem y_square_inequalities {y : K} (root : y^4-3*y^3+6*y+3=0) :
    0<‖y‖ ∧ ‖y‖^2 < 1 ∧ 1 < 3*‖y‖^2 := by
  obtain ⟨lt1,four⟩ := sixth_root_norm root
  have pos : 0 < ‖y‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro zero; rw [←zero] at four; norm_num at four
  have lt2 : ‖y‖^2<1 := pow_lt_one₀ pos.le lt1 (by decide)
  have diff := pow_lt_pow_right_of_lt_one₀ pos lt1 (show 2<4 by decide)
  exact ⟨pos,lt2, by linarith⟩

theorem norm_ne_one_nat {n : ℕ} (hd : ¬ 3∣n) : ‖(n:K)‖ = 1 :=
  (norm_nat n).trans ((Padic.norm_natCast_eq_one_iff (p:=3)).mpr
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hd))

theorem norm_of_three_divides {n : ℕ} (hd : 3∣n) : ‖(n:K)‖ ≤ 1/3 := by
  obtain ⟨t,rfl⟩ := hd
  rw [Nat.cast_mul,norm_mul,show ((3:ℕ):K)=3 by norm_num,norm_three]
  nlinarith [norm_nat_le t]

theorem choose_two_identity (n : ℕ) : 2*(n.choose 2) = n*(n-1) := by
  have eq := Nat.descFactorial_eq_factorial_mul_choose n 2
  norm_num [Nat.descFactorial,Nat.factorial] at eq
  nlinarith [eq]

theorem choose_two_residue {n : ℕ} (hn : 1≤n) : 3 ∣ n.choose 2 ↔ n%3 ≠ 2 := by
  have eq := choose_two_identity n
  have mod := congrArg (·%3) eq
  rw [Nat.mul_mod (2:ℕ), Nat.mul_mod n] at mod
  have em := Nat.mod_lt n (by decide : 0<3)
  have nm := Nat.mod_lt (n-1) (by decide : 0<3)
  have cm := Nat.mod_lt (n.choose 2) (by decide : 0<3)
  have shift : ((n-1)%3+1)%3 = n%3 := by omega
  rw [Nat.dvd_iff_mod_eq_zero]
  interval_cases h : n % 3 <;> interval_cases hh : (n-1)%3 <;> omega

theorem choose_four_div_six {n : ℕ} (hd : 3∣n) : 3 ∣ n.choose 4 := by
  obtain ⟨t,rfl⟩ := hd
  cases t with
  | zero => decide
  | succ a =>
    let n := 3*(a+1)
    have h := Nat.descFactorial_eq_factorial_mul_choose n 4
    norm_num [Nat.descFactorial,Nat.factorial] at h
    have e : 24*n.choose 4 = 9*(a*(n-2)*(n-1)*(a+1)) := by
      rw [←h, show n-3=3*a by dsimp [n]; omega]
      dsimp [n]; ring

    change 3∣n.choose 4
    omega

end FaulhaberSix

namespace FaulhaberSix

open Polynomial Finset OMA.S_mse_5049175
open scoped Polynomial

/-- Reversed normalized coefficients of the kth Bernoulli difference. -/
noncomputable def row (k : ℕ) (y : K) : K :=
  ∑ j ∈ range k, (k.choose j:K)*(bernoulli' j:K)*y^j

theorem bernoulli_unshift_reflect (k : ℕ) (w : K) :
    aeval (1+w) (Polynomial.bernoulli k) = (-1:K)^k * aeval (-w) (Polynomial.bernoulli k) := by
  have e := congrArg (aeval (-w) : ℚ[X] → K) (Polynomial.bernoulli_comp_one_sub_X k)
  simpa [aeval_comp] using e

/-- Reversal of the Bernoulli-power sum formula at a nonzero reciprocal. -/
theorem row_bernoulli {k : ℕ} (y : K) (hy : y≠0) (hk : 2≤k) :
    y^k * (aeval (1+y⁻¹) (Polynomial.bernoulli k) - (bernoulli k:K)) = row k y := by
  rw [bernoulli_unshift_reflect]
  have full : y^k*((-1:K)^k*aeval (-y⁻¹) (Polynomial.bernoulli k)) =
      ∑ j ∈ range (k+1), (k.choose j:K)*(bernoulli' j:K)*y^j := by
    rw [Polynomial.bernoulli_def]
    simp only [map_sum, aeval_monomial, map_mul, map_natCast]
    rw [← mul_assoc, Finset.mul_sum, ← sum_range_reflect _ (k+1)]
    apply sum_congr rfl
    intro j hj
    have inside := mem_range_succ_iff.mp hj
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self inside, Nat.choose_symm inside]
    have e : y^k*(y⁻¹)^(k-j)=y^j := by
      rw [show k = j+(k-j) by omega]; simp [hy,pow_add]
    have signs : (-1:K)^k * (-1)^(k-j) = (-1:K)^j := by
      nth_rw 1 [show k=(k-j)+j by omega]
      rw [pow_add]; calc _ = ((-1:K)^(k-j)*(-1)^(k-j))*(-1)^j := by ring
                       _ = _ := by rw [← mul_pow]; simp
    rw [neg_pow, bernoulli'_eq_bernoulli]
    push_cast
    simp only [eq_ratCast]
    linear_combination ((bernoulli j:K)*(k.choose j:K)) *
      (e * ((-1:K)^k*(-1)^(k-j)) + y^j * signs)
  rw [mul_sub,full,Finset.sum_range_succ, row]
  simp [bernoulli_eq_bernoulli'_of_ne_one (by omega : k≠1),mul_comm]

theorem faulhaber_root_row {k : ℕ} (y : K) (hy : y≠0) (hk : 2≤k)
    (zero : aeval y⁻¹ (f (k-1)) = 0) : row k y = 0 := by
  have e := zero
  simp only [f, Polynomial.smul_eq_C_mul, map_mul, map_sub, aeval_comp, aeval_C, aeval_X, map_add, map_one, eq_ratCast] at e
  rw [Nat.sub_add_cancel (by omega : 1≤k), Polynomial.bernoulli_eval_zero] at e
  have nz : (1 / (((k-1:ℕ):ℚ)+1) : ℚ) ≠ 0 := by positivity
  have Z : aeval (1+y⁻¹) (Polynomial.bernoulli k) - (bernoulli k:K) = 0 := by
    have nzK : (((1 / (((k-1:ℕ):ℚ)+1) : ℚ):K)) ≠ 0 := by exact_mod_cast nz
    simpa only [mul_eq_zero, nzK, false_or, add_comm] using e
  rw [← row_bernoulli y hy hk, Z, mul_zero]

end FaulhaberSix

namespace FaulhaberSix
open Finset

noncomputable def term (n j : ℕ) (y : K) := (n.choose j:K)*(bernoulli' j:K)*y^j

private theorem b_one : ‖(bernoulli' 1:K)‖ = 1 := by
  rw [bernoulli'_one]; push_cast; simp [norm_two]

private theorem b_two : ‖(bernoulli' 2:K)‖ = 3 := by
  rw [bernoulli'_two]; push_cast
  rw [show (6:K)=3*2 by norm_num,norm_div,norm_one,norm_mul,norm_three,norm_two]
  norm_num

private theorem term_four {y : K} (root : y^4-3*y^3+6*y+3=0) (n : ℕ) :
    ‖term n 4 y‖ = ‖(n.choose 4:K)‖ := by
  rw [term,norm_mul,norm_mul,norm_pow,bernoulli_four_norm,(sixth_root_norm root).2]
  ring

private theorem term_two (n : ℕ) (y : K) :
    ‖term n 2 y‖ = ‖(n.choose 2:K)‖*3*‖y‖^2 := by
  rw [term,norm_mul,norm_mul,norm_pow,b_two]

private theorem term_one_lt {y : K} (root : y^4-3*y^3+6*y+3=0) (n : ℕ) :
    ‖term n 1 y‖ < 1 := by
  rw [term,norm_mul,norm_mul,pow_one,b_one,mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_nat_le _)).trans_lt (sixth_root_norm root).1

private theorem high_small {y : K} (root : y^4-3*y^3+6*y+3=0) (n j : ℕ) (hj : 5≤j) :
    ‖term n j y‖ < 1 := by
  have lo := pow_lt_pow_right_of_lt_one₀ (y_square_inequalities root).1 (sixth_root_norm root).1
    (show 4<j by omega)
  rw [(sixth_root_norm root).2] at lo
  rw [term,norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ (1:ℝ)*3*‖y‖^j := by
      gcongr
      · exact norm_nat_le _
      · exact bernoulli_prime_norm _
    _ < _ := by linarith

private theorem row_nonzero_zero {k : ℕ} {y : K} (root : y^4-3*y^3+6*y+3=0)
    (hk : 0<k) (h2 : 3 ∣ k.choose 2) (h4 : 4<k → 3∣k.choose 4) :
    row k y ≠ 0 := by
  change ∑ j ∈ range k, term k j y ≠ 0
  have zero : ‖term k 0 y‖=1 := by simp [term]
  apply nonzero_of_unique _ (mem_range.mpr hk) (by rw [zero]; norm_num)
  intro j inrange j0
  rw [zero]
  have idx := mem_range.mp inrange
  by_cases hi : 5≤j
  · exact high_small root k j hi
  interval_cases j
  · contradiction
  · exact term_one_lt root k
  · rw [term_two]
    have small := norm_of_three_divides h2
    have y2 := (y_square_inequalities root).2.1
    nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg ‖y‖)]
  · simp [term]
  · rw [term_four root]
    exact (norm_of_three_divides (h4 idx)).trans_lt (by norm_num)

private theorem row_nonzero_two {k : ℕ} {y : K} (root : y^4-3*y^3+6*y+3=0)
    (hk : 2 < k) (h2 : ¬3 ∣ k.choose 2) : row k y ≠ 0 := by
  change ∑ j ∈ range k, term k j y ≠ 0
  have large : 1 < ‖term k 2 y‖ := by
    rw [term_two,norm_ne_one_nat h2,one_mul]
    exact (y_square_inequalities root).2.2
  apply nonzero_of_unique _ (mem_range.mpr hk) (by linarith)
  intro j inrange neq
  apply lt_of_le_of_lt _ large
  by_cases hi : 5≤j
  · exact (high_small root k j hi).le
  interval_cases j
  · simp [term]
  · exact (term_one_lt root k).le
  · contradiction
  · simp [term]
  · rw [term_four root]; exact norm_nat_le _

/-- Uniform initial congruence restriction: a root of the sixth cofactor
can only be a root of a power sum of degree index k−1 with k≡1 mod 3. -/
theorem first_sieve {k : ℕ} (hk : 2<k) {y : K} (root : y^4-3*y^3+6*y+3=0)
    (zero : row k y = 0) : k%3=1 := by
  have small := Nat.mod_lt k (by decide : 0<3)
  have char2 := choose_two_residue (n:=k) (by omega)
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with eq | eq | eq
  · have div : 3∣k := Nat.dvd_iff_mod_eq_zero.mpr eq
    exact False.elim <| row_nonzero_zero root (by omega) (char2.mpr (by omega))
      (fun _ => choose_four_div_six div) zero
  · exact eq
  · exact False.elim <| row_nonzero_two root hk (by intro D; exact char2.mp D eq) zero

theorem fourth_row_nonzero {y : K} (root : y^4-3*y^3+6*y+3=0) : row 4 y ≠ 0 :=
  row_nonzero_zero root (by decide) (by decide) (by omega)

end FaulhaberSix

namespace FaulhaberSix
open Finset

noncomputable def deltaTerm (h j : ℕ) (y : K) : K :=
  (((h+7).choose j:K)-((7:ℕ).choose j:K))*(bernoulli' j:K)*y^j

theorem row_difference (h : ℕ) (y : K) :
    row (h+7) y - row 7 y = ∑ j ∈ range (h+7), deltaTerm h j y := by
  have extend : (∑ j ∈ range 7, ((7:ℕ).choose j:K)*(bernoulli' j:K)*y^j) =
      ∑ j ∈ range (h+7), ((7:ℕ).choose j:K)*(bernoulli' j:K)*y^j := by
    apply sum_subset (range_mono (by omega))
    intro j Hj notmem
    have low : 7≤j := by simpa using notmem
    rcases low.eq_or_lt with rfl | lt
    · simp [bernoulli'_eq_zero_of_odd (by decide : Odd 7) (by decide)]
    · simp [Nat.choose_eq_zero_of_lt lt]
  rw [row,row,extend,←sum_sub_distrib]
  exact sum_congr rfl (by intro j hj; unfold deltaTerm; ring)

theorem row_seven_zero {y : K} (root : y^4-3*y^3+6*y+3=0) : row 7 y = 0 := by
  have five : bernoulli' 5=0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have six : bernoulli' 6 = 1/42 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ,Nat.choose,five]
  rw [row]
  norm_num [Finset.sum_range_succ,Nat.choose,five,six]
  linear_combination ((y^2+3*y+2)/6)*root

theorem row_comparison {h : ℕ} (hp : 0<h) (div : 3∣h) {y : K} (root : y^4-3*y^3+6*y+3=0) :
    row (h+7) y ≠ row 7 y := by
  have ph : 0 < ‖(h:K)‖ := norm_pos_iff.mpr (by exact_mod_cast hp.ne')
  have maxterm : ‖deltaTerm h 4 y‖ = 3*‖(h:K)‖ := by
    have q := four_difference_norm div
    simp only [Int.cast_natCast] at q
    rw [deltaTerm,norm_mul,norm_mul,norm_pow,q,bernoulli_four_norm,(sixth_root_norm root).2]
    ring
  apply sub_ne_zero.mp
  rw [row_difference]
  apply nonzero_of_unique _ (r:=4) (mem_range.mpr (by omega)) (by rw [maxterm]; positivity)
  intro j hj unequal
  rw [maxterm]
  by_cases hi : 5≤j
  · exact higher_term_strict root hp hi
  have low (t : ℕ) (tlt : t<3) :
      ‖(((h+7).choose t:K)-((7:ℕ).choose t:K))‖ ≤ ‖(h:K)‖ := by
    have b := choose_diff_norm h 7 t hp
    have flat : Nat.log 3 t = 0 := by interval_cases t <;> decide
    simpa only [Int.cast_natCast,flat,pow_zero,mul_one] using b
  interval_cases j
  · simp [deltaTerm]; positivity
  · have b := low 1 (by decide)
    have one : ‖(bernoulli' 1:K)‖ = 1 := by rw [bernoulli'_one]; push_cast; simp [norm_two]
    rw [deltaTerm,norm_mul,norm_mul,pow_one,one,mul_one]
    have q := (sixth_root_norm root).1
    exact (mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans_lt
      (by nlinarith [mul_lt_mul_of_pos_left q ph])
  · have b := low 2 (by decide)
    rw [deltaTerm,norm_mul,norm_mul,norm_pow]
    calc _ ≤ ‖(h:K)‖*3*‖y‖^2 := by
            gcongr
            exact bernoulli_prime_norm 2
         _ < _ := by
           have q := (y_square_inequalities root).2.1
           nlinarith [mul_lt_mul_of_pos_left q ph]
  · simp [deltaTerm]; positivity
  · contradiction

end FaulhaberSix

namespace FaulhaberSix

open Polynomial OMA.S_mse_5049175

/-- A root of the reciprocal sixth cofactor cannot annihilate any other
Bernoulli difference with index at least three. -/
theorem row_ne_zero {k : ℕ} (hk : 2<k) (hne : k≠7) {y : K}
    (root : y^4-3*y^3+6*y+3=0) : row k y ≠ 0 := by
  intro zero
  have res := first_sieve hk root zero
  by_cases small : k≤7
  · have : k=4 := by omega
    subst k
    exact fourth_row_nonzero root zero
  · let h := k-7
    have hp : 0<h := by dsimp [h]; omega
    have div : 3∣h := by rw [Nat.dvd_iff_mod_eq_zero]; dsimp [h]; omega
    exact row_comparison hp div root (by rw [show h+7=k by dsimp [h]; omega,zero,row_seven_zero root])

noncomputable def sixthFactor : ℚ[X] :=
  C 3 * (X*(X+1))^2 - C 3 * (X*(X+1)) + 1

/-- Working in the algebraic closure of the 3-adic numbers excludes every
possible common factor over the rationals. -/
theorem sixth_coprime (m : ℕ) (hm : 1 < m) (hne : m ≠ 6) : IsCoprime sixthFactor (f m) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ K sixthFactor (f m)).mpr
  intro x
  by_cases root : aeval x sixthFactor=0
  · right
    have h : 3*(x*(x+1))^2 - 3*(x*(x+1))+1 = 0 := by simpa [sixthFactor] using root
    have nz : x≠0 := by rintro rfl; norm_num at h
    have inv : (x⁻¹)^4-3*(x⁻¹)^3+6*x⁻¹+3=0 := by field_simp [nz]; linear_combination h
    intro zero
    have vanish := faulhaber_root_row (k:=m+1) x⁻¹ (inv_ne_zero nz) (by omega)
      (by simpa using zero)
    exact row_ne_zero (by omega) (by omega) inv vanish
  · exact Or.inl root

end FaulhaberSix

namespace FaulhaberSix
open Polynomial OMA.S_mse_5049175

theorem six_form : f 6 = C (1 / 42) * (X * (X + 1)) * (C 2 * X + 1) * sixthFactor := by
  apply Polynomial.funext
  intro x
  have hb4 : _root_.bernoulli 4 = -1 / 30 := by decide +kernel
  have hb6 : _root_.bernoulli 6 = 1 / 42 := by decide +kernel
  norm_num [f, sixthFactor, Polynomial.bernoulli, Finset.sum_range_succ,
    Polynomial.eval_comp, Nat.choose, hb4, hb6]
  ring

/-- For every other exponent greater than one, only the three classical
rational roots can be shared with the sum of sixth powers. -/
theorem sixth_root_separation (m : ℕ) (hm : 1 < m) (hne : m ≠ 6) (z : ℂ)
    (root : ((f 6).map (algebraMap ℚ ℂ)).IsRoot z)
    (h₀ : z ≠ 0) (h₁ : z ≠ -1) (h₂ : z ≠ -1 / 2) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, six_form] at root
  rw [Polynomial.eval_map_algebraMap]
  have hz : z + 1 ≠ 0 := by intro e; apply h₁; linear_combination e
  have hd : 2 * z + 1 ≠ 0 := by intro e; apply h₂; linear_combination e / 2
  have hc : aeval z sixthFactor = 0 := by
    simpa [mul_eq_zero, h₀, hz, hd] using root
  exact ((Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).mp
    (sixth_coprime m hm hne) z).resolve_left (not_ne_iff.mpr hc)

end FaulhaberSix

open Polynomial Finset

namespace FaulhaberClearDenominators

/-- The least common multiple of all nonzero coefficient denominators. -/
def commonDenominator (q : ℚ[X]) : ℕ :=
  q.support.lcm (fun i => (q.coeff i).den)

@[simp] theorem commonDenominator_zero : commonDenominator 0 = 1 := by
  simp [commonDenominator]

theorem commonDenominator_pos (q : ℚ[X]) : 0 < commonDenominator q :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ => (q.coeff i).den_ne_zero)

theorem coefficient_den_dvd (q : ℚ[X]) (i : ℕ) : (q.coeff i).den ∣ commonDenominator q := by
  by_cases hz : q.coeff i = 0
  · simp [hz]
  · exact Finset.dvd_lcm (mem_support_iff.mpr hz)

theorem commonDenominator_dvd_iff (q : ℚ[X]) (d : ℕ) :
    commonDenominator q ∣ d ↔ ∀ i : ℕ, (q.coeff i).den ∣ d := by
  constructor
  · exact fun h i => (coefficient_den_dvd q i).trans h
  · exact fun h => Finset.lcm_dvd fun i _ => h i

def clearedCoeff (q : ℚ[X]) (i : ℕ) : ℤ :=
  (q.coeff i).num * (commonDenominator q / (q.coeff i).den : ℕ)

theorem cast_clearedCoeff (q : ℚ[X]) (i : ℕ) :
    (clearedCoeff q i : ℚ) = (commonDenominator q : ℚ) * q.coeff i := by
  have h := Nat.div_mul_cancel (coefficient_den_dvd q i)
  have hr : (↑(commonDenominator q / (q.coeff i).den) : ℚ) * (q.coeff i).den =
      (commonDenominator q : ℚ) := by exact_mod_cast h
  simp only [clearedCoeff, Int.cast_mul, Int.cast_natCast]
  rw [← Rat.mul_den_eq_num, ← hr]
  ring

/-- Compute the new integral coefficients on the original support. -/
def integralPolynomial (q : ℚ[X]) : ℤ[X] :=
  ⟨⟨⟨q.support, clearedCoeff q, fun i => by
    rw [mem_support_iff]
    have hs : (commonDenominator q : ℚ) ≠ 0 := by exact_mod_cast (commonDenominator_pos q).ne'
    have h : (clearedCoeff q i : ℚ) ≠ 0 ↔ q.coeff i ≠ 0 := by
      rw [cast_clearedCoeff]
      simp [hs]
    exact (by exact_mod_cast h.symm)⟩⟩⟩

@[simp] theorem integralPolynomial_coeff (q : ℚ[X]) (i : ℕ) :
    (integralPolynomial q).coeff i = clearedCoeff q i := rfl

@[simp] theorem integralPolynomial_support (q : ℚ[X]) :
    (integralPolynomial q).support = q.support := rfl

@[simp] theorem integralPolynomial_natDegree (q : ℚ[X]) :
    (integralPolynomial q).natDegree = q.natDegree := rfl

theorem map_integralPolynomial (q : ℚ[X]) :
    (integralPolynomial q).map (algebraMap ℤ ℚ) = C (commonDenominator q : ℚ) * q := by
  ext i
  rw [coeff_map, coeff_C_mul, integralPolynomial_coeff]
  exact cast_clearedCoeff q i

theorem integralPolynomial_ne_zero {q : ℚ[X]} (hq : q ≠ 0) : integralPolynomial q ≠ 0 := by
  intro h
  have e := map_integralPolynomial q
  rw [h, Polynomial.map_zero] at e
  have hm : (commonDenominator q : ℚ) ≠ 0 := by exact_mod_cast (commonDenominator_pos q).ne'
  exact (mul_ne_zero (C_ne_zero.mpr hm) hq) e.symm

theorem complex_map_integralPolynomial (q : ℚ[X]) :
    (integralPolynomial q).map (algebraMap ℤ ℂ) =
      C (commonDenominator q : ℂ) * q.map (algebraMap ℚ ℂ) := by
  have e := congrArg (Polynomial.map (algebraMap ℚ ℂ)) (map_integralPolynomial q)
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ, Polynomial.map_mul,
    Polynomial.map_C] at e
  simpa only [map_natCast] using e

theorem complex_eval_integralPolynomial (q : ℚ[X]) (z : ℂ) :
    ((integralPolynomial q).map (algebraMap ℤ ℂ)).eval z =
      (commonDenominator q : ℂ) * (q.map (algebraMap ℚ ℂ)).eval z := by
  rw [complex_map_integralPolynomial, eval_mul, eval_C]

theorem complex_root_iff (q : ℚ[X]) (z : ℂ) :
    ((integralPolynomial q).map (algebraMap ℤ ℂ)).eval z = 0 ↔
      (q.map (algebraMap ℚ ℂ)).eval z = 0 := by
  have hm : (commonDenominator q : ℂ) ≠ 0 := by exact_mod_cast (commonDenominator_pos q).ne'
  rw [complex_eval_integralPolynomial]
  simp [hm]

end FaulhaberClearDenominators

open Polynomial OMA.S_mse_5049175

namespace FaulhaberReducedPolynomial
noncomputable section

/-- Find the order of a rational root by testing each possible multiplicity.
All divisions use monic polynomials. -/
def vanishingOrder (a : ℚ) (p : ℚ[X]) : ℕ :=
  ((Finset.range (p.natDegree+1)).filter
    (fun k => p %ₘ ((X-C a)^k) = 0)).sup id

private theorem order_eq (a : ℚ) (p : ℚ[X]) (hp : p ≠ 0) :
    vanishingOrder a p = p.rootMultiplicity a := by
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    have h := (Finset.mem_filter.mp hk).2
    exact (le_rootMultiplicity_iff hp).mpr ((modByMonic_eq_zero_iff_dvd ((monic_X_sub_C a).pow k)).mp h)
  · apply Finset.le_sup (f:=id)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have hd := Polynomial.natDegree_le_of_dvd (pow_rootMultiplicity_dvd p a) hp
      change p.rootMultiplicity a < p.natDegree+1
      apply Nat.lt_succ_of_le
      simpa only [natDegree_pow, natDegree_X_sub_C, Nat.mul_one, Nat.one_mul] using hd
    · exact (modByMonic_eq_zero_iff_dvd ((monic_X_sub_C a).pow _)).mpr (pow_rootMultiplicity_dvd p a)

def strip (a : ℚ) (p : ℚ[X]) : ℚ[X] := p /ₘ (X - C a)^vanishingOrder a p

theorem strip_ne_zero {p : ℚ[X]} (hp : p ≠ 0) (a : ℚ) : strip a p ≠ 0 := by
  intro he
  rw [strip, order_eq _ _ hp] at he
  have hf := pow_mul_divByMonic_rootMultiplicity_eq p a
  rw [he,mul_zero] at hf
  exact hp hf.symm

private theorem zero_strip_iff (p : ℚ[X]) (hp : p ≠ 0) (a : ℚ) (z : ℂ) :
    (strip a p).eval₂ (algebraMap ℚ ℂ) z = 0 ↔
      p.eval₂ (algebraMap ℚ ℂ) z = 0 ∧ z ≠ (algebraMap ℚ ℂ) a := by
  rw [strip,order_eq _ _ hp]
  by_cases e : z = (algebraMap ℚ ℂ) a
  · subst z
    constructor
    · intro hx
      rw [eval₂_at_apply] at hx
      have hq := (algebraMap ℚ ℂ).injective (hx.trans (map_zero _).symm)
      exact ((eval_divByMonic_pow_rootMultiplicity_ne_zero a hp) hq).elim
    · rintro ⟨_,bad⟩
      exact (bad rfl).elim
  · have hf := congrArg (fun g : ℚ[X] => g.eval₂ (algebraMap ℚ ℂ) z) (pow_mul_divByMonic_rootMultiplicity_eq p a)
    simp only [eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C] at hf
    constructor
    · intro h
      exact ⟨by rw [←hf,h,mul_zero], e⟩
    · rintro ⟨h,_⟩
      exact (mul_eq_zero.mp (hf.trans h)).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr e))

/-- Remove all occurrences of each of the three standard roots. -/
def residual (n : ℕ) : ℚ[X] := strip (-1/2) (strip (-1) (strip 0 (f n)))

theorem residual_ne_zero (n : ℕ) (hn : f n ≠ 0) : residual n ≠ 0 :=
  strip_ne_zero (strip_ne_zero (strip_ne_zero hn _) _) _

theorem residual_root_iff (n : ℕ) (hn : f n ≠ 0) (z : ℂ) :
    ((residual n).map (algebraMap ℚ ℂ)).IsRoot z ↔
    ((f n).map (algebraMap ℚ ℂ)).IsRoot z ∧ z ≠ 0 ∧ z ≠ -1 ∧ z ≠ -1/2 := by
  simp only [IsRoot,eval_map,residual]
  rw [zero_strip_iff _ (strip_ne_zero (strip_ne_zero hn _) _) _ _,
    zero_strip_iff _ (strip_ne_zero hn _) _ _, zero_strip_iff _ hn _ _]
  push_cast
  tauto

end
end FaulhaberReducedPolynomial

open Polynomial

namespace FaulhaberGridSeparation

private theorem integer_norm_one_le {z : ℤ} (hz : z ≠ 0) : 1 ≤ ‖(z : ℂ)‖ := by
  rw [Complex.norm_intCast]
  have hp : (0 : ℤ) < |z| := abs_pos.mpr hz
  exact_mod_cast (show (1 : ℤ) ≤ |z| by omega)

/-- A nonzero half-integer evaluation of an integral polynomial has
absolute value at least the reciprocal of two raised to its degree. -/
theorem half_integer_value (P : ℤ[X]) (a : ℤ)
    (hne : (P.map (algebraMap ℤ ℂ)).eval ((a : ℂ) / 2) ≠ 0) :
    1 ≤ (2 : ℝ) ^ P.natDegree * ‖(P.map (algebraMap ℤ ℂ)).eval ((a : ℂ) / 2)‖ := by
  obtain ⟨z, b, hb, e⟩ := denomsClearable_natDegree (algebraMap ℤ ℂ) P a
    (b := (2:ℤ)) (bi := (1/2 : ℂ)) (by norm_num)
  change b * 2 = 1 at hb
  have hbi : b = (2 : ℂ)⁻¹ := by linear_combination hb / 2
  rw [hbi] at e
  change (z:ℂ) = (2:ℂ)^P.natDegree * (P.map (algebraMap ℤ ℂ)).eval ((a:ℂ) * 2⁻¹) at e
  rw [← div_eq_mul_inv] at e
  have hz : z ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at e
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hne) e.symm
  have one := integer_norm_one_le hz
  rw [e, norm_mul, norm_pow] at one
  simpa using one

private theorem prod_dist_le (s : Multiset ℂ) (x : ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ y ∈ s, ‖x - y‖ ≤ B) :
    ‖(s.map (x - ·)).prod‖ ≤ B ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h y (by simp)) (ih (fun z hz => h z (by simp [hz])))
      (norm_nonneg _) hB

/-- If `α` is a root, all other roots have norm at most `R`, and `x` is
within one unit of `α`, separate its linear factor in the product at `x`. -/
theorem near_root_value {P : ℂ[X]} (hP : P ≠ 0) {α x : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hr : ∀ z : ℂ, P.eval z = 0 → ‖z‖ ≤ R) (hα : P.eval α = 0)
    (hnear : ‖α-x‖ ≤ 1) :
    ‖P.eval x‖ ≤ ‖P.leadingCoeff‖ * ‖α-x‖ * (2*R+1)^P.natDegree := by
  classical
  have mem : α ∈ P.roots := (mem_roots hP).mpr hα
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem mem
  have rc : s.card ≤ P.natDegree := by
    have e := IsAlgClosed.card_roots_eq_natDegree (p := P)
    rw [hs, Multiset.card_cons] at e
    omega
  have hx : ‖x‖ ≤ 1 + R := by
    calc ‖x‖ = ‖(x-α) + α‖ := by simp
         _ ≤ ‖x-α‖ + ‖α‖ := norm_add_le _ _
         _ ≤ 1+R := add_le_add (by simpa [norm_sub_rev] using hnear) (hr α hα)
  have bd : ∀ y ∈ s, ‖x-y‖ ≤ 2*R+1 := by
    intro y hy
    have hmem : y ∈ P.roots := by rw [hs]; simp [hy]
    have hyR := hr y ((mem_roots hP).mp hmem)
    linarith [norm_sub_le x y]
  have prod := (prod_dist_le s x _ (by linarith) bd).trans
    (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 2*R+1) rc)
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots x, hs, Multiset.map_cons,
    Multiset.prod_cons, norm_mul, norm_mul, ← mul_assoc, norm_sub_rev x α]
  exact mul_le_mul_of_nonneg_left prod (by positivity)

/-- A uniform separation from every half-integer, expressed solely in terms
of the degree, absolute leading coefficient and a common root bound. -/
theorem half_grid_separation {P : ℤ[X]} (hP : P ≠ 0) {R : ℝ} (hR : 1 ≤ R)
    (hr : ∀ z : ℂ, (P.map (algebraMap ℤ ℂ)).eval z = 0 → ‖z‖ ≤ R)
    (hhalf : ∀ a : ℤ, (P.map (algebraMap ℤ ℂ)).eval ((a:ℂ)/2) ≠ 0)
    {α : ℂ} (hα : (P.map (algebraMap ℤ ℂ)).eval α = 0) (a : ℤ) :
    1 / ((2:ℝ)^P.natDegree * ‖(P.leadingCoeff:ℂ)‖ * (2*R+1)^P.natDegree) ≤
      ‖α-(a:ℂ)/2‖ := by
  let q := P.map (algebraMap ℤ ℂ)
  have inj : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  have hq : q ≠ 0 := fun he => hP ((Polynomial.map_eq_zero_iff inj).mp he)
  have hdeg : q.natDegree = P.natDegree := natDegree_map_eq_of_injective inj P
  have hlead : q.leadingCoeff = (P.leadingCoeff : ℂ) := leadingCoeff_map_of_injective inj P
  have hA := integer_norm_one_le (leadingCoeff_ne_zero.mpr hP)
  have base : 1 ≤ 2*R+1 := by linarith
  have den : 1 ≤ (2:ℝ)^P.natDegree * ‖(P.leadingCoeff:ℂ)‖ * (2*R+1)^P.natDegree := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA) (one_le_pow₀ base)
  by_cases hnear : ‖α-(a:ℂ)/2‖ ≤ 1
  · have top := near_root_value (P:=q) hq (by linarith : 0 ≤ R) hr hα hnear
    rw [hdeg, hlead] at top
    apply (div_le_iff₀ (by linarith : 0 < (2:ℝ)^P.natDegree * ‖(P.leadingCoeff:ℂ)‖ * (2*R+1)^P.natDegree)).mpr
    calc 1 ≤ (2:ℝ)^P.natDegree * ‖q.eval ((a:ℂ)/2)‖ := half_integer_value P a (hhalf a)
         _ ≤ _ := mul_le_mul_of_nonneg_left top (by positivity)
         _ = _ := by ring
  · exact ((div_le_one (by linarith)).mpr den).trans (le_of_not_ge hnear)

end FaulhaberGridSeparation

open Complex

namespace FaulhaberHarmonicDistance

private theorem norm_sin_sq (z : ℂ) :
    ‖sin z‖ ^ 2 = (Real.sin z.re) ^ 2 + (Real.sinh z.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sin_eq]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  linear_combination
    (Real.cosh_sq z.im) * (Real.sin z.re) ^ 2 +
      (Real.sin_sq_add_cos_sq z.re) * (Real.sinh z.im) ^ 2

private theorem sin_distance (t : ℂ) :
    2 * ‖t - (round t.re : ℂ)‖ ≤ ‖sin ((Real.pi : ℂ) * t)‖ := by
  let a : ℤ := round t.re
  have hr : |t.re - (a : ℝ)| ≤ 1 / 2 := abs_sub_round t.re
  have hz : |Real.pi * (t.re - (a : ℝ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_nonneg Real.pi_pos.le]
    nlinarith [mul_le_mul_of_nonneg_left hr Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hz
  rw [abs_mul, abs_of_nonneg Real.pi_pos.le] at hs
  have hp : 2 / Real.pi * Real.pi = 2 := by field_simp [Real.pi_ne_zero]
  rw [← mul_assoc, hp] at hs
  have htr : Real.pi * t.re = Real.pi * (t.re - (a : ℝ)) + (a : ℝ) * Real.pi := by ring
  have hrs : 2 * |t.re - (a : ℝ)| ≤ |Real.sin (Real.pi * t.re)| := by
    rwa [htr, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hys : 2 * |t.im| ≤ |Real.sinh (Real.pi * t.im)| := by
    have hy := (Real.self_le_sinh_iff).mpr (abs_nonneg (Real.pi * t.im))
    have habs : Real.sinh |Real.pi * t.im| = |Real.sinh (Real.pi * t.im)| := by
      rcases le_or_gt 0 (Real.pi * t.im) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
      · rw [abs_of_neg h, Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h.le)]
    rw [habs, abs_mul, abs_of_nonneg Real.pi_pos.le] at hy
    nlinarith [mul_le_mul_of_nonneg_right Real.two_le_pi (abs_nonneg t.im)]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  have hns := norm_sin_sq ((Real.pi : ℂ) * t)
  have hnt : ‖t - (a : ℂ)‖ ^ 2 = (t.re - (a : ℝ)) ^ 2 + t.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  change (2 * ‖t - (a : ℂ)‖) ^ 2 ≤ _
  rw [mul_pow, hnt, hns]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  have h1 := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hrs
  have h2 := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hys
  rw [mul_pow, sq_abs, sq_abs] at h1 h2
  nlinarith

private theorem even_identity (s : ℂ) :
    exp (2 * s * I) + exp (-(2 * s * I)) - 2 = -4 * (sin s)^2 := by
  have h := congrArg (fun x : ℂ => x ^ 2) (Complex.two_sin s)
  have hneg : -s * I = -(s * I) := by ring
  have hmul : exp (s * I) * exp (-(s * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hp : exp (2 * s * I) = exp (s * I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; push_cast; ring_nf
  have hn : exp (-(2 * s * I)) = exp (-(s * I)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; push_cast; ring_nf
  rw [hp, hn]
  rw [hneg] at h
  linear_combination h + (exp (-(s * I)) - exp (s * I)) ^ 2 * Complex.I_sq + 2 * hmul

private theorem odd_identity (s : ℂ) :
    exp (s * I) - exp (-(s * I)) = 2 * sin s * I := by
  have h := Complex.two_sin s
  rw [neg_mul] at h
  linear_combination -I * h - (exp (-(s * I)) - exp (s * I)) * Complex.I_sq

theorem harmonic_distance (t : ℂ) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ a : ℤ, d ≤ ‖t - (a : ℂ) / 2‖) (k : ℕ) :
    min (16 * d ^ 2) (8 * d) ≤
      ‖(exp (2 * (Real.pi : ℂ) * I * t) +
        (-1 : ℂ) ^ k * exp (-(2 * (Real.pi : ℂ) * I * t))) -
        (1 + (-1 : ℂ) ^ k)‖ := by
  rcases Nat.even_or_odd k with hk | hk
  · have hbase := h (2 * round t.re)
    push_cast at hbase
    rw [show (2 : ℂ) * ((round t.re : ℤ) : ℂ) / 2 = (round t.re : ℂ) by ring] at hbase
    have hs := sin_distance t
    have hl : 2 * d ≤ ‖sin ((Real.pi : ℂ) * t)‖ := by linarith
    rw [hk.neg_one_pow, one_mul, one_add_one_eq_two,
      show 2 * (Real.pi : ℂ) * I * t = 2 * ((Real.pi : ℂ) * t) * I by ring,
      even_identity, norm_mul, norm_pow]
    have hc : ‖(-4 : ℂ)‖ = 4 := by norm_num
    rw [hc]
    have hh := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hl
    exact (min_le_left _ _).trans (by nlinarith)
  · have hs := sin_distance (2 * t)
    have hbase := h (round (2 * t).re)
    have ht : 2 * t - (round (2 * t).re : ℂ) =
        2 * (t - (round (2 * t).re : ℂ) / 2) := by ring
    rw [ht, norm_mul] at hs
    have hc : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hc, show (Real.pi : ℂ) * (2 * t) = 2 * (Real.pi : ℂ) * t by ring] at hs
    rw [hk.neg_one_pow, neg_one_mul, add_neg_cancel, sub_zero, ← sub_eq_add_neg,
      show 2 * (Real.pi : ℂ) * I * t = (2 * (Real.pi : ℂ) * t) * I by ring,
      odd_identity, norm_mul, norm_mul, hc, Complex.norm_I, mul_one]
    exact (min_le_right _ _).trans (by linarith)

end FaulhaberHarmonicDistance

open Polynomial
open scoped NNReal

namespace FaulhaberExplicitRadius

/-- A rounded Cauchy bound based on the largest lower coefficient. -/
noncomputable def radius (p : ℤ[X]) : ℕ :=
  2 + (Finset.range p.natDegree).sup (fun i => (p.coeff i).natAbs) /
    max 1 p.leadingCoeff.natAbs

private theorem norm_intCast (n : ℤ) : ‖(n : ℂ)‖ = (n.natAbs : ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem norm_root_le (p : ℤ[X]) (hp : p ≠ 0) {z : ℂ}
    (hz : (p.map (Int.castRingHom ℂ)).IsRoot z) :
    ‖z‖ ≤ (radius p : ℝ) := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  let q := p.map f
  let M := (Finset.range p.natDegree).sup (fun i => (p.coeff i).natAbs)
  let A := p.leadingCoeff.natAbs
  have hA : 0 < A := Nat.pos_of_ne_zero
    (Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp))
  have hi : Function.Injective f := Int.cast_injective
  have hq : q ≠ 0 := by
    intro hq
    apply hp
    exact map_injective f hi (hq.trans (Polynomial.map_zero f).symm)
  have hdeg : q.natDegree = p.natDegree := natDegree_map_eq_of_injective hi p
  have hlead : ‖q.leadingCoeff‖₊ = (A : ℝ≥0) := by
    apply NNReal.coe_injective
    change ‖q.leadingCoeff‖ = _
    rw [show q.leadingCoeff = f p.leadingCoeff from leadingCoeff_map_of_injective hi p]
    exact norm_intCast _
  have hsup : (Finset.range q.natDegree).sup (fun i => ‖q.coeff i‖₊) ≤ (M : ℝ≥0) := by
    rw [hdeg]
    apply Finset.sup_le
    intro i hi'
    have hcoeff : ‖q.coeff i‖₊ = ((p.coeff i).natAbs : ℝ≥0) := by
      apply NNReal.coe_injective
      change ‖q.coeff i‖ = _
      rw [show q.coeff i = f (p.coeff i) from coeff_map f i]
      exact norm_intCast _
    rw [hcoeff]
    exact_mod_cast (Finset.le_sup (f := fun j => (p.coeff j).natAbs) hi' :
      (p.coeff i).natAbs ≤ M)
  have hdiv : (M : ℝ≥0) / (A : ℝ≥0) ≤ ((M / A : ℕ) : ℝ≥0) + 1 := by
    have ha : 0 < (A : ℝ≥0) := by exact_mod_cast hA
    apply (div_le_iff₀ ha).mpr
    have hnat : M < (M / A + 1) * A := (Nat.div_lt_iff_lt_mul hA).mp (by omega)
    exact_mod_cast hnat.le
  have hbound : q.cauchyBound ≤ (radius p : ℝ≥0) := by
    unfold cauchyBound
    rw [hlead]
    calc
      _ ≤ (M : ℝ≥0) / (A : ℝ≥0) + 1 :=
        add_le_add (div_le_div_of_nonneg_right hsup (by positivity)) (le_refl 1)
      _ ≤ (((M / A : ℕ) : ℝ≥0) + 1) + 1 := add_le_add hdiv (le_refl 1)
      _ = _ := by
        unfold radius
        change _ = ((2 + M / max 1 A : ℕ) : ℝ≥0)
        rw [max_eq_right (by omega), Nat.cast_add, Nat.cast_ofNat]
        ring
  have hh := (hz.norm_lt_cauchyBound hq).le.trans hbound
  exact_mod_cast hh

/-- The exponent is linear in the integer radius and logarithmic in the separation denominator. -/
def cutoff (R U : ℕ) : ℕ :=
  32 * R + 2 * (Nat.log 2 U + 1) + 2

theorem cutoff_strict (R U : ℕ) (hU : 0 < U) :
    18 * ((3 : ℝ) ^ (16 * R) + 1) <
      (2 : ℝ) ^ cutoff R U * (16 * (1 / (U : ℝ)) ^ 2) := by
  have hu : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hu2 : (0 : ℝ) < (U : ℝ) ^ 2 := by positivity
  let B : ℝ := (2 : ℝ) ^ (32 * R)
  let T : ℝ := (2 : ℝ) ^ (Nat.log 2 U + 1)
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hT : 0 < T := by positivity
  have huT : (U : ℝ) ≤ T := by
    change (U : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 U + 1)
    exact_mod_cast (Nat.lt_pow_succ_log_self (b := 2) (by decide) U).le
  have h3 : (3 : ℝ) ^ (16 * R) ≤ B := by
    calc
      (3 : ℝ) ^ (16 * R) ≤ (4 : ℝ) ^ (16 * R) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = B := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        congr 1
        omega
  have hpow : (2 : ℝ) ^ cutoff R U = B * T ^ 2 * 4 := by
    unfold cutoff
    rw [pow_add, pow_add, mul_comm 2 (Nat.log 2 U + 1),
      pow_mul (2 : ℝ) (Nat.log 2 U + 1) 2]
    change B * T ^ 2 * (2 : ℝ)^2 = B * T^2 * 4
    norm_num
  rw [hpow]
  rw [show (B * T ^ 2 * 4) * (16 * (1 / (U : ℝ)) ^ 2) =
      (64 * B * T ^ 2) / (U : ℝ)^2 by rw [div_pow, one_pow]; ring]
  apply (lt_div_iff₀ hu2).mpr
  calc
    _ ≤ (36 * B) * T ^ 2 :=
      mul_le_mul (by linarith) ((sq_le_sq₀ hu.le hT.le).mpr huT) hu2.le (by positivity)
    _ < _ := mul_lt_mul_of_pos_right (by linarith) (by positivity)

end FaulhaberExplicitRadius

open Complex Polynomial
open FaulhaberExplicitRadius OMA.S_mse_5049175

namespace FaulhaberExplicitCriterion

/-- The uniform error estimate used by the cutoff theorem. -/
def BernoulliRootError : Prop :=
  ∀ (k : ℕ) (z : ℂ),
    ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval z =
      ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval 0 →
    let w := 2 * (Real.pi : ℂ) * I * z
    (2 : ℝ) ^ k * ‖(exp w + (-1 : ℂ) ^ k * exp (-w)) - (1 + (-1 : ℂ) ^ k)‖ ≤
      18 * (Real.exp (2 * ‖w‖) + 1)

/-- The reciprocal denominator for a lower bound on the distance to the half-integer grid. -/
noncomputable def separationDenominator (P : ℤ[X]) : ℕ :=
  2 ^ (P.natDegree + 1) * max 1 P.leadingCoeff.natAbs * (2 * radius P + 1) ^ P.natDegree

/-- No Bernoulli polynomial of index at least this bound has its value at zero
at the translated roots of the supplied polynomial. -/
noncomputable def indexCutoff (P : ℤ[X]) : ℕ :=
  cutoff (radius P + 1) (separationDenominator P)

private theorem denominator_two_le (P : ℤ[X]) : 2 ≤ separationDenominator P := by
  unfold separationDenominator
  have hp : 1 ≤ (2 : ℕ) ^ P.natDegree := one_le_pow₀ (by decide)
  have hr : 1 ≤ (2 * radius P + 1) ^ P.natDegree := one_le_pow₀ (by omega)
  have hm : 1 ≤ max 1 P.leadingCoeff.natAbs := le_max_left _ _
  rw [pow_succ]
  nlinarith [mul_le_mul' (mul_le_mul' hp hm) hr]

theorem bernoulli_ne_with_bounds (err : BernoulliRootError) {P : ℤ[X]} (hP : P ≠ 0)
    (hh : ∀ a : ℤ, (P.map (algebraMap ℤ ℂ)).eval ((a : ℂ) / 2) ≠ 0)
    {R U : ℕ} (hRn : 1 ≤ R) (hUn : 2 ≤ U)
    (hr : ∀ x : ℂ, (P.map (algebraMap ℤ ℂ)).eval x = 0 → ‖x‖ ≤ (R : ℝ))
    (hDU : 2 ^ (P.natDegree + 1) * max 1 P.leadingCoeff.natAbs * (2 * R + 1) ^ P.natDegree ≤ U)
    {z : ℂ} (hz : (P.map (algebraMap ℤ ℂ)).eval z = 0) {k : ℕ} (hk : cutoff (R+1) U ≤ k) :
    ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval (z + 1) ≠
      ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval 0 := by
  let d : ℝ := 1 / (U : ℝ)
  let t := z + 1
  let w := 2 * (Real.pi : ℂ) * I * t
  have hR : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRn
  have hU : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hUn
  have hd : 0 ≤ d := by unfold d; positivity
  have hdhalf : d ≤ 1 / 2 := by
    unfold d
    exact one_div_le_one_div_of_le (by norm_num) hU
  have hcast : ‖(P.leadingCoeff : ℂ)‖ = (P.leadingCoeff.natAbs : ℝ) := by
    rw [Complex.norm_intCast, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hDpos : 0 < (2 : ℝ)^P.natDegree * ‖(P.leadingCoeff : ℂ)‖ *
      (2 * (R : ℝ) + 1)^P.natDegree := by
    have hne : (P.leadingCoeff : ℂ) ≠ 0 := by
      exact_mod_cast leadingCoeff_ne_zero.mpr hP
    positivity
  have hDle : (2 : ℝ)^P.natDegree * ‖(P.leadingCoeff : ℂ)‖ *
      (2 * (R : ℝ) + 1)^P.natDegree ≤ (U : ℝ) := by
    rw [hcast]
    exact_mod_cast (show 2 ^ P.natDegree * P.leadingCoeff.natAbs * (2*R+1)^P.natDegree ≤ U from
      (by rw [pow_succ] at hDU
          exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by decide : 0<2))
            (le_max_right 1 _))).trans hDU))
  have hgrid : ∀ a : ℤ, d ≤ ‖t - (a : ℂ) / 2‖ := by
    intro a
    have hs := FaulhaberGridSeparation.half_grid_separation hP hR hr hh hz (a - 2)
    have ht : z - ((a - 2 : ℤ) : ℂ) / 2 = t - (a : ℂ) / 2 := by
      push_cast
      unfold t
      ring
    rw [ht] at hs
    exact (one_div_le_one_div_of_le hDpos hDle).trans hs
  have hlead := FaulhaberHarmonicDistance.harmonic_distance t d hd hgrid k
  have hmin : min (16 * d^2) (8 * d) = 16 * d^2 := by
    apply min_eq_left
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hdhalf)]
  rw [hmin] at hlead
  have ht : ‖t‖ ≤ (R : ℝ) + 1 := by
    have hb := norm_add_le z (1 : ℂ)
    rw [norm_one] at hb
    exact hb.trans (add_le_add (hr z hz) (le_refl 1))
  have hw : 2 * ‖w‖ ≤ 16 * ((R : ℝ) + 1) := by
    have he : ‖w‖ = 2 * Real.pi * ‖t‖ := by
      simp [w, abs_of_nonneg Real.pi_pos.le]
    rw [he]
    have h := mul_le_mul (show 2 * Real.pi ≤ 8 by linarith [Real.pi_lt_four])
      ht (norm_nonneg _) (by norm_num)
    linarith
  have hexp : Real.exp (2 * ‖w‖) ≤ (3 : ℝ) ^ (16 * (R + 1)) := calc
    _ ≤ Real.exp (16 * ((R : ℝ) + 1)) := Real.exp_le_exp.mpr hw
    _ = Real.exp 1 ^ (16 * (R + 1)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
  intro heq
  have he := err k t heq
  change (2 : ℝ)^k * ‖(exp w + (-1 : ℂ)^k * exp (-w)) - (1 + (-1 : ℂ)^k)‖ ≤
    18 * (Real.exp (2 * ‖w‖) + 1) at he
  refine (not_lt_of_ge ?_) (cutoff_strict (R + 1) U (by omega : 0 < U))
  calc
    _ ≤ (2 : ℝ)^k * (16 * d^2) := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hk) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hlead (by positivity)
    _ ≤ _ := he
    _ ≤ _ := by linarith

theorem power_sum_ne_with_bounds (err : BernoulliRootError) {P : ℤ[X]} (hP : P ≠ 0)
    (hh : ∀ a : ℤ, (P.map (algebraMap ℤ ℂ)).eval ((a : ℂ) / 2) ≠ 0)
    {R U : ℕ} (hRn : 1 ≤ R) (hUn : 2 ≤ U)
    (hr : ∀ x : ℂ, (P.map (algebraMap ℤ ℂ)).eval x = 0 → ‖x‖ ≤ (R : ℝ))
    (hDU : 2 ^ (P.natDegree + 1) * max 1 P.leadingCoeff.natAbs * (2 * R + 1) ^ P.natDegree ≤ U)
    {z : ℂ} (hz : (P.map (algebraMap ℤ ℂ)).eval z = 0) {m : ℕ} (hm : cutoff (R+1) U ≤ m + 1) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  have hnz := bernoulli_ne_with_bounds err hP hh hRn hUn hr hDU hz hm
  simp only [f, Polynomial.smul_eq_C_mul, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, map_div₀, map_one, map_add, map_natCast]
  apply mul_ne_zero (one_div_ne_zero (by exact_mod_cast (show m + 1 ≠ 0 by omega)))
  apply sub_ne_zero.mpr
  simpa only [Polynomial.eval_zero_map] using hnz

theorem power_sum_ne (err : BernoulliRootError) {P : ℤ[X]} (hP : P ≠ 0)
    (hh : ∀ a : ℤ, (P.map (algebraMap ℤ ℂ)).eval ((a : ℂ) / 2) ≠ 0)
    {z : ℂ} (hz : (P.map (algebraMap ℤ ℂ)).eval z = 0) {m : ℕ} (hm : indexCutoff P ≤ m + 1) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  apply power_sum_ne_with_bounds err hP hh (R := radius P) (U := separationDenominator P)
  · unfold radius
    exact (by decide : 1 ≤ 2).trans (Nat.le_add_right _ _)
  · exact denominator_two_le P
  · exact fun x hx => norm_root_le P hP hx
  · exact le_refl _
  · exact hz
  · exact hm

end FaulhaberExplicitCriterion

open Polynomial OMA.S_mse_5049175

namespace FaulhaberEight

noncomputable def Q8 {R : Type*} [Ring R] : R[X] :=
  5 * X ^ 6 + 15 * X ^ 5 + 5 * X ^ 4 - 15 * X ^ 3 - X ^ 2 + 9 * X - 3

theorem f_eight_factor :
    f 8 = C (1 / 90) * (X * (X + 1) * (2 * X + 1) * Q8) := by
  have h3 : _root_.bernoulli 3 = 0 := by decide +kernel
  have h4 : _root_.bernoulli 4 = -1 / 30 := by decide +kernel
  have h5 : _root_.bernoulli 5 = 0 := by decide +kernel
  have h6 : _root_.bernoulli 6 = 1 / 42 := by decide +kernel
  have h7 : _root_.bernoulli 7 = 0 := by decide +kernel
  have h8 : _root_.bernoulli 8 = -1 / 30 := by decide +kernel
  have h9 : _root_.bernoulli 9 = 0 := by decide +kernel
  apply Polynomial.funext
  intro x
  norm_num [f, Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Polynomial.bernoulli_eval_zero, Polynomial.bernoulli,
    Finset.sum_range_succ, h3, h4, h5, h6, h7, h8, h9, Nat.choose, Q8]
  ring

theorem root_sextic_iff {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ -1)
    (h2 : z ≠ -(1 / 2)) :
    (f 8).eval₂ (algebraMap ℚ ℂ) z = 0 ↔ (Q8 : ℚ[X]).aeval z = 0 := by
  rw [f_eight_factor]
  have hz1 : z + 1 ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using h1
  have hz2 : 2 * z + 1 ≠ 0 := by
    intro hz2
    exact h2 (by linear_combination hz2 / 2)
  simp [Polynomial.aeval_def, Polynomial.eval₂_mul, Polynomial.eval₂_add, h0, hz1, hz2]

/-- The sextic cuts out precisely the nonstandard complex roots of the eighth sum. -/
theorem sextic_root_iff_nonstandard {z : ℂ} :
    (Q8 : ℚ[X]).aeval z = 0 ↔
      (f 8).eval₂ (algebraMap ℚ ℂ) z = 0 ∧ z ≠ 0 ∧ z ≠ -1 ∧ z ≠ -(1/2) := by
  constructor
  · intro h
    have h0 : z ≠ 0 := by rintro rfl; norm_num [Q8, map_ofNat] at h
    have h1 : z ≠ -1 := by rintro rfl; norm_num [Q8, map_ofNat] at h
    have h2 : z ≠ -(1/2) := by rintro rfl; norm_num [Q8, map_ofNat] at h
    exact ⟨(root_sextic_iff h0 h1 h2).mpr h, h0, h1, h2⟩
  · rintro ⟨h, h0, h1, h2⟩
    exact (root_sextic_iff h0 h1 h2).mp h

private theorem q8_int_primitive : (Q8 : ℤ[X]).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have hc := (C_dvd_iff_dvd_coeff r (Q8 : ℤ[X])).mp hr 2
  have hcoeff : (Q8 : ℤ[X]).coeff 2 = -1 := by
    norm_num [Q8, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]
  rw [hcoeff] at hc
  exact isUnit_of_dvd_unit hc isUnit_neg_one

private theorem q8_leading : (Q8 : ℤ[X]).leadingCoeff = 5 := by
  have hn : (Q8 : ℤ[X]).natDegree = 6 := by unfold Q8; compute_degree!
  rw [← coeff_natDegree, hn]
  norm_num [Q8, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]

private theorem map_degree_of_dvd {F : Type*} [Field F] (φ : ℤ →+* F)
    (hn : φ 5 ≠ 0) {q : ℤ[X]} (hq : q ∣ (Q8 : ℤ[X])) :
    (q.map φ).natDegree = q.natDegree := by
  obtain ⟨r, hr⟩ := hq
  have he : φ q.leadingCoeff * φ r.leadingCoeff = φ 5 := by
    rw [← map_mul, ← leadingCoeff_mul, ← hr, q8_leading]
  exact natDegree_map_eq_iff.mpr (Or.inl (left_ne_zero_of_mul (he ▸ hn)))

private theorem degree_of_dvd_irreducible {F : Type*} [Field F]
    {d p : F[X]} (hp : Irreducible p) (hd : d ∣ p) :
    d.natDegree = 0 ∨ d.natDegree = p.natDegree := by
  obtain ⟨r, hr⟩ := hd
  obtain hu | hu := hp.isUnit_or_isUnit hr
  · exact Or.inl (natDegree_eq_zero_of_isUnit hu)
  · right
    rw [hr, natDegree_mul (by rintro rfl; simp_all) hu.ne_zero,
      natDegree_eq_zero_of_isUnit hu, add_zero]

private local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem degree_divides_three (q : ℤ[X]) (hq : q ∣ (Q8 : ℤ[X])) :
    3 ∣ q.natDegree := by
  let φ : ℤ →+* ZMod 2 := Int.castRingHom _
  let g : (ZMod 2)[X] := X^3 + X^2 + 1
  let h : (ZMod 2)[X] := X^3 + X + 1
  have hg : g.natDegree = 3 := by unfold g; compute_degree!
  have hh : h.natDegree = 3 := by unfold h; compute_degree!
  have hgi : Irreducible g := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hg]; decide)
    have hc : ∀ x : ZMod 2, x^3 + x^2 + 1 ≠ 0 := by decide +kernel
    simpa [g, IsRoot.def] using hc
  have hhi : Irreducible h := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hh]; decide)
    have hc : ∀ x : ZMod 2, x^3 + x + 1 ≠ 0 := by decide +kernel
    simpa [h, IsRoot.def] using hc
  have hf : (Q8 : ℤ[X]).map φ = g * h := by
    have ho : (2 : (ZMod 2)[X]) = 0 := by
      rw [← C_ofNat 2, show (2 : ZMod 2) = 0 by decide, map_zero]
    simp [Q8, g, h, φ]
    linear_combination ho * (2 * X^6 + 7 * X^5 + 2 * X^4 - 9 * X^3 - X^2 + 4 * X - 2)
  have hq2 : q.map φ ∣ g * h := hf ▸ _root_.map_dvd (mapRingHom φ) hq
  obtain ⟨a, b, ha, hb, he⟩ := exists_dvd_and_dvd_of_dvd_mul hq2
  have ha0 : a ≠ 0 := by rintro rfl; exact hgi.ne_zero (zero_dvd_iff.mp ha)
  have hb0 : b ≠ 0 := by rintro rfl; exact hhi.ne_zero (zero_dvd_iff.mp hb)
  rw [← map_degree_of_dvd φ (by decide) hq, he, natDegree_mul ha0 hb0]
  have ha' := degree_of_dvd_irreducible hgi ha
  have hb' := degree_of_dvd_irreducible hhi hb
  omega

private theorem degree_divides_two (q : ℤ[X]) (hq : q ∣ (Q8 : ℤ[X])) :
    2 ∣ q.natDegree := by
  let φ : ℤ →+* ZMod 13 := Int.castRingHom _
  let g : (ZMod 13)[X] := X^2 + X + 5
  let h : (ZMod 13)[X] := X^2 + 8 * X + 5
  let j : (ZMod 13)[X] := X^2 + 7 * X + 11
  have hg : g.natDegree = 2 := by unfold g; compute_degree!
  have hh : h.natDegree = 2 := by unfold h; compute_degree!
  have hj : j.natDegree = 2 := by unfold j; compute_degree!
  have hgi : Irreducible g := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hg]; decide)
    have hc : ∀ x : ZMod 13, x^2 + x + 5 ≠ 0 := by decide +kernel
    simpa [g, IsRoot.def] using hc
  have hhi : Irreducible h := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hh]; decide)
    have hc : ∀ x : ZMod 13, x^2 + 8*x + 5 ≠ 0 := by decide +kernel
    simpa [h, IsRoot.def] using hc
  have hji : Irreducible j := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hj]; decide)
    have hc : ∀ x : ZMod 13, x^2 + 7*x + 11 ≠ 0 := by decide +kernel
    simpa [j, IsRoot.def] using hc
  have hf : (Q8 : ℤ[X]).map φ = ((g * h) * j) * C 5 := by
    have ho : (13 : (ZMod 13)[X]) = 0 := by
      rw [← C_ofNat 13, show (13 : ZMod 13) = 0 by decide, map_zero]
    simp [Q8, g, h, j, φ]
    simp only [C_ofNat]
    linear_combination ho * (-5 * X^5 - 35 * X^4 - 105 * X^3 - 207 * X^2 - 257 * X - 106)
  have hq13 : q.map φ ∣ ((g * h) * j) * C 5 := hf ▸ _root_.map_dvd (mapRingHom φ) hq
  obtain ⟨a, u, ha, hu, he⟩ := exists_dvd_and_dvd_of_dvd_mul hq13
  obtain ⟨b, c, hb, hc, hh'⟩ := exists_dvd_and_dvd_of_dvd_mul ha
  obtain ⟨d, e, hd, he', hb'⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  have huN : (C (5 : ZMod 13) : (ZMod 13)[X]) ≠ 0 := by simp; decide
  have hu0 : u ≠ 0 := by rintro rfl; exact huN (zero_dvd_iff.mp hu)
  have hc0 : c ≠ 0 := by rintro rfl; exact hji.ne_zero (zero_dvd_iff.mp hc)
  have hd0 : d ≠ 0 := by rintro rfl; exact hgi.ne_zero (zero_dvd_iff.mp hd)
  have he0 : e ≠ 0 := by rintro rfl; exact hhi.ne_zero (zero_dvd_iff.mp he')
  rw [← map_degree_of_dvd φ (by decide) hq, he, hh', hb',
    natDegree_mul (mul_ne_zero (mul_ne_zero hd0 he0) hc0) hu0,
    natDegree_mul (mul_ne_zero hd0 he0) hc0, natDegree_mul hd0 he0]
  have du := natDegree_le_of_dvd hu huN
  rw [natDegree_C] at du
  have dc := degree_of_dvd_irreducible hji hc
  have dd := degree_of_dvd_irreducible hgi hd
  have de := degree_of_dvd_irreducible hhi he'
  omega

private theorem q8_int_irreducible : Irreducible (Q8 : ℤ[X]) := by
  have hn : (Q8 : ℤ[X]).natDegree = 6 := by unfold Q8; compute_degree!
  have hnz : (Q8 : ℤ[X]) ≠ 0 := by intro h; rw [h, natDegree_zero] at hn; omega
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab => ?_⟩
  have ha : a ∣ (Q8 : ℤ[X]) := ⟨b, hab⟩
  have hb : b ∣ (Q8 : ℤ[X]) := ⟨a, hab.trans (mul_comm _ _)⟩
  have hna : a ≠ 0 := by rintro rfl; exact hnz (by simpa using hab)
  have hnb : b ≠ 0 := by rintro rfl; exact hnz (by simpa using hab)
  have hs : 6 = a.natDegree + b.natDegree := by rw [← hn, hab, natDegree_mul hna hnb]
  have h3 := degree_divides_three a ha
  have h2 := degree_divides_two a ha
  have hd : a.natDegree = 0 ∨ b.natDegree = 0 := by omega
  have unit_of_degree_zero {p : ℤ[X]} (hp : p ∣ (Q8 : ℤ[X]))
      (hd : p.natDegree = 0) : IsUnit p := by
    rw [eq_C_of_natDegree_eq_zero hd] at hp ⊢
    exact isUnit_C.mpr (isPrimitive_iff_isUnit_of_C_dvd.mp q8_int_primitive _ hp)
  exact hd.imp (unit_of_degree_zero ha) (unit_of_degree_zero hb)

theorem q8_irreducible : Irreducible (Q8 : ℚ[X]) := by
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast q8_int_primitive).mp q8_int_irreducible
  simpa [Q8] using h

theorem q8_half_nonzero (a : ℤ) :
    ((Q8 : ℤ[X]).map (algebraMap ℤ ℂ)).eval ((a : ℂ) / 2) ≠ 0 := by
  intro h
  let z : ℂ := (a : ℂ) / 2
  have hQ : (Q8 : ℚ[X]).aeval z = 0 := by
    simp only [Q8, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat,
      map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X] at h ⊢
    exact h
  have hlin : (X - C ((a : ℚ) / 2)).aeval z = 0 := by
    simp [z]
  have hd := (q8_irreducible.dvd_iff_aeval_eq_zero hQ).mp hlin
  have hdeg := natDegree_le_of_dvd hd (X_sub_C_ne_zero ((a:ℚ)/2))
  have h6 : (Q8 : ℚ[X]).natDegree = 6 := by unfold Q8; compute_degree!
  rw [h6, natDegree_X_sub_C] at hdeg
  omega

theorem finite_no_common_root (m : ℕ) (hm : ¬ (Q8 : ℚ[X]) ∣ f m)
    {z : ℂ} (h : (f 8).eval₂ (algebraMap ℚ ℂ) z = 0)
    (h0 : z ≠ 0) (h1 : z ≠ -1) (h2 : z ≠ -(1 / 2)) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  have he := (root_sextic_iff h0 h1 h2).mp h
  intro hf
  apply hm ((q8_irreducible.dvd_iff_aeval_eq_zero he).mp _)
  rwa [Polynomial.aeval_def, ← Polynomial.eval_map]

end FaulhaberEight



open Polynomial OMA.S_mse_5049175
open FaulhaberExplicitRadius FaulhaberExplicitCriterion

namespace FaulhaberEight

private theorem q8_degree : (Q8 : ℤ[X]).natDegree = 6 := by
  unfold Q8
  compute_degree!

private theorem q8_leading_abs : (Q8 : ℤ[X]).leadingCoeff.natAbs = 5 := by
  rw [← coeff_natDegree, q8_degree]
  norm_num [Q8, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]

private theorem q8_sup :
    (Finset.range (Q8 : ℤ[X]).natDegree).sup (fun i => ((Q8 : ℤ[X]).coeff i).natAbs) = 15 := by
  have hc : ((Q8 : ℤ[X]).coeff 5).natAbs = 15 := by
    norm_num [Q8, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    rw [q8_degree, Finset.mem_range] at hi
    interval_cases i <;>
      norm_num [Q8, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]
  · rw [← hc]
    exact Finset.le_sup (f := fun i => ((Q8 : ℤ[X]).coeff i).natAbs)
      (by rw [q8_degree, Finset.mem_range]; decide)

theorem q8_radius : radius (Q8 : ℤ[X]) = 5 := by
  rw [radius, q8_sup, q8_leading_abs]
  decide +kernel

theorem q8_indexCutoff : indexCutoff (Q8 : ℤ[X]) = 256 := by
  rw [indexCutoff, separationDenominator, q8_radius, q8_degree, q8_leading_abs]
  decide +kernel

private theorem q8_int_ne_zero : (Q8 : ℤ[X]) ≠ 0 := by
  intro h
  have hd := q8_degree
  rw [h, natDegree_zero] at hd
  omega

private theorem q8_int_root {z : ℂ}
    (h : (Q8 : ℚ[X]).aeval z = 0) : ((Q8 : ℤ[X]).map (algebraMap ℤ ℂ)).eval z = 0 := by
  simp only [Q8, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat,
    map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X] at h ⊢
  exact h

/-- For any larger exponent, the eighth sum has no common root outside the
three standard locations. -/
theorem standard_roots_only (err : BernoulliRootError) (m : ℕ) (hm : 8 < m) {z : ℂ}
    (h8 : ((f 8).map (algebraMap ℚ ℂ)).eval z = 0)
    (hz : ((f m).map (algebraMap ℚ ℂ)).eval z = 0) :
    z = 0 ∨ z = -1 ∨ z = -(1 / 2) := by
  by_contra hstandard
  obtain ⟨h0, hrest⟩ := not_or.mp hstandard
  obtain ⟨h1, h2⟩ := not_or.mp hrest
  rw [Polynomial.eval_map] at h8
  by_cases hfinite : m ≤ 255
  · have hnd : ¬ (Q8 : ℚ[X]) ∣ f m := by
      simpa only [Q8, FaulhaberEightFinite.sextic] using
        FaulhaberEightFinite.finite_no_sextic m (by omega) hfinite
    exact finite_no_common_root m hnd h8 h0 h1 h2 hz
  · have hQ := q8_int_root ((root_sextic_iff h0 h1 h2).mp h8)
    have hk : indexCutoff (Q8 : ℤ[X]) ≤ m + 1 := by rw [q8_indexCutoff]; omega
    exact power_sum_ne err q8_int_ne_zero q8_half_nonzero hQ hk hz

end FaulhaberEight

namespace FaulhaberEffective

open OMA.S_mse_5049175

noncomputable def partnerCutoff (n : ℕ) : ℕ :=
  FaulhaberExplicitCriterion.indexCutoff
    (FaulhaberClearDenominators.integralPolynomial (FaulhaberReducedPolynomial.residual n))

/-- A bound from the coefficients alone excludes all nonstandard common roots beyond it. -/
theorem no_common_root_after (n m : ℕ) (hn : 0 < n) (hm : partnerCutoff n ≤ m + 1)
    (z : ℂ) (hnz : ((f n).map (algebraMap ℚ ℂ)).IsRoot z)
    (h0 : z ≠ 0) (h1 : z ≠ -1) (hhalf : z ≠ -1/2) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  let q := FaulhaberReducedPolynomial.residual n
  let P := FaulhaberClearDenominators.integralPolynomial q
  have fn0 : f n ≠ 0 := FaulhaberComplexRootBridge.power_sum_ne_zero hn
  have hp : P ≠ 0 := FaulhaberClearDenominators.integralPolynomial_ne_zero
    (FaulhaberReducedPolynomial.residual_ne_zero n fn0)
  have hh (a : ℤ) : (P.map (algebraMap ℤ ℂ)).eval ((a:ℂ)/2) ≠ 0 := by
    intro root
    have qr := (FaulhaberClearDenominators.complex_root_iff q _).mp root
    obtain ⟨fr, hz0, hz1, hzh⟩ := (FaulhaberReducedPolynomial.residual_root_iff n fn0 _).mp qr
    rcases FaulhaberAsymptotics.standard_of_half_lattice_root n hn _ fr a (by ring) with h | h | h
    · exact hz0 h
    · exact hz1 h
    · exact hzh h
  have qr := (FaulhaberReducedPolynomial.residual_root_iff n fn0 z).mpr ⟨hnz,h0,h1,hhalf⟩
  have hz := (FaulhaberClearDenominators.complex_root_iff q z).mpr qr
  exact FaulhaberExplicitCriterion.power_sum_ne FaulhaberAsymptotics.bernoulli_root_error hp hh hz hm

end FaulhaberEffective

namespace FaulhaberLinearRadius

open Polynomial Finset OMA.S_mse_5049175
open scoped Polynomial

/-- Reversed normalized coefficients of the kth Bernoulli difference. -/
noncomputable def row (k : ℕ) (y : ℂ) : ℂ :=
  ∑ j ∈ range k, (k.choose j:ℂ)*(bernoulli' j:ℂ)*y^j

theorem bernoulli_unshift_reflect (k : ℕ) (w : ℂ) :
    aeval (1+w) (Polynomial.bernoulli k) = (-1:ℂ)^k * aeval (-w) (Polynomial.bernoulli k) := by
  have e := congrArg (aeval (-w) : ℚ[X] → ℂ) (Polynomial.bernoulli_comp_one_sub_X k)
  simpa [aeval_comp] using e

/-- Reversal of the Bernoulli-power sum formula at a nonzero reciprocal. -/
theorem row_bernoulli {k : ℕ} (y : ℂ) (hy : y≠0) (hk : 2≤k) :
    y^k * (aeval (1+y⁻¹) (Polynomial.bernoulli k) - (bernoulli k:ℂ)) = row k y := by
  rw [bernoulli_unshift_reflect]
  have full : y^k*((-1:ℂ)^k*aeval (-y⁻¹) (Polynomial.bernoulli k)) =
      ∑ j ∈ range (k+1), (k.choose j:ℂ)*(bernoulli' j:ℂ)*y^j := by
    rw [Polynomial.bernoulli_def]
    simp only [map_sum, aeval_monomial, map_mul, map_natCast]
    rw [← mul_assoc, Finset.mul_sum, ← sum_range_reflect _ (k+1)]
    apply sum_congr rfl
    intro j hj
    have inside := mem_range_succ_iff.mp hj
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self inside, Nat.choose_symm inside]
    have e : y^k*(y⁻¹)^(k-j)=y^j := by
      rw [show k = j+(k-j) by omega]; simp [hy,pow_add]
    have signs : (-1:ℂ)^k * (-1)^(k-j) = (-1:ℂ)^j := by
      nth_rw 1 [show k=(k-j)+j by omega]
      rw [pow_add]; calc _ = ((-1:ℂ)^(k-j)*(-1)^(k-j))*(-1)^j := by ring
                       _ = _ := by rw [← mul_pow]; simp
    rw [neg_pow, bernoulli'_eq_bernoulli]
    push_cast
    simp only [eq_ratCast]
    linear_combination ((bernoulli j:ℂ)*(k.choose j:ℂ)) *
      (e * ((-1:ℂ)^k*(-1)^(k-j)) + y^j * signs)
  rw [mul_sub,full,Finset.sum_range_succ, row]
  simp [bernoulli_eq_bernoulli'_of_ne_one (by omega : k≠1),mul_comm]

theorem faulhaber_root_row {k : ℕ} (y : ℂ) (hy : y≠0) (hk : 2≤k)
    (zero : aeval y⁻¹ (f (k-1)) = 0) : row k y = 0 := by
  have e := zero
  simp only [f, Polynomial.smul_eq_C_mul, map_mul, map_sub, aeval_comp, aeval_C, aeval_X, map_add, map_one, eq_ratCast] at e
  rw [Nat.sub_add_cancel (by omega : 1≤k), Polynomial.bernoulli_eval_zero] at e
  have nz : (1 / (((k-1:ℕ):ℚ)+1) : ℚ) ≠ 0 := by positivity
  have Z : aeval (1+y⁻¹) (Polynomial.bernoulli k) - (bernoulli k:ℂ) = 0 := by
    have nzK : (((1 / (((k-1:ℕ):ℚ)+1) : ℚ):ℂ)) ≠ 0 := by exact_mod_cast nz
    simpa only [mul_eq_zero, nzK, false_or, add_comm] using e
  rw [← row_bernoulli y hy hk, Z, mul_zero]


private theorem tail_factorial (n : ℕ) :
    (∑ j ∈ range n, (1:ℚ) / (j+2).factorial) ≤ 1 - 1 / (n+1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, show n.succ+1=n+2 by omega]
    have h : (2:ℚ) / (n+2).factorial ≤ 1 / (n+1).factorial := by
      rw [show n+2=(n+1)+1 by omega, Nat.factorial_succ (n+1)]
      push_cast
      have hp : (0:ℚ) < (n+1).factorial := by positivity
      have hn : (0:ℚ) < (n:ℚ)+1+1 := by positivity
      field_simp
      nlinarith [mul_nonneg (by positivity : (0:ℚ) ≤ n) hp.le]
    rw [show (2:ℚ)/(n+2).factorial = 1/(n+2).factorial + 1/(n+2).factorial by ring] at h
    linarith

/-- The normalized absolute Bernoulli numbers never exceed one. -/
theorem abs_bernoulli_le_factorial (n : ℕ) : |(_root_.bernoulli n)| ≤ n.factorial := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n; simp
    have e := _root_.sum_bernoulli (n+1)
    rw [Finset.sum_range_succ, if_neg (by omega), Nat.choose_succ_self_right] at e
    let g (k:ℕ) : ℚ := (n+1).choose k * _root_.bernoulli k
    have hrec : (n+1:ℕ) * _root_.bernoulli n = -(∑ k ∈ range n, g k) := by
      dsimp [g]; linear_combination e
    have part : |(n+1:ℕ) * (_root_.bernoulli n)| ≤
        ((n+1).factorial : ℚ) * ∑ k ∈ range n, (1:ℚ)/(n+1-k).factorial := by
      rw [hrec, abs_neg, mul_sum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro k hk
      have hkn := mem_range.mp hk
      have hchoose : 0 ≤ ((n+1).choose k : ℚ) := by positivity
      have id : ((n+1).choose k : ℚ) * k.factorial * (n+1-k).factorial = (n+1).factorial :=
        by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n+1)
      dsimp [g]
      rw [abs_mul, abs_of_nonneg hchoose]
      apply (mul_le_mul_of_nonneg_left (ih k hkn) hchoose).trans
      rw [← id]
      field_simp
      exact le_rfl
    have reverse : (∑ k ∈ range n, (1:ℚ)/(n+1-k).factorial) =
        ∑ k ∈ range n, (1:ℚ)/(k+2).factorial := by
      rw [← sum_range_reflect (fun k => (1:ℚ)/(k+2).factorial) n]
      apply sum_congr rfl
      intro k hk
      have hkn := mem_range.mp hk
      rw [show n+1-k = n-1-k+2 by omega]
    rw [reverse, abs_mul, abs_of_nonneg (by positivity : (0:ℚ) ≤ (n+1:ℕ))] at part
    have val : (∑ j ∈ range n, (1:ℚ)/(j+2).factorial) ≤ 1 :=
      (tail_factorial n).trans (by linarith [show (0:ℚ) ≤ 1/(n+1).factorial by positivity])
    have last := part.trans (mul_le_mul_of_nonneg_left val (by positivity))
    rw [mul_one, Nat.factorial_succ, Nat.cast_mul] at last
    exact (mul_le_mul_iff_right₀ (by positivity : (0:ℚ)<(n+1:ℕ))).mp last

private theorem norm_bernoulli_prime (j : ℕ) : ‖(bernoulli' j : ℂ)‖ ≤ j.factorial := by
  rw [show (bernoulli' j : ℂ) = (((bernoulli' j : ℚ):ℝ):ℂ) by norm_cast,
    Complex.norm_real, Real.norm_eq_abs]
  have h : |bernoulli' j| ≤ (j.factorial : ℚ) := by
    rw [bernoulli'_eq_bernoulli, abs_mul, abs_pow]; simpa using abs_bernoulli_le_factorial j
  exact_mod_cast h

private theorem half_geometric (n : ℕ) :
    (∑ j ∈ range n, (1/2:ℝ)^(j+1)) = 1 - (1/2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

private theorem coefficient_bound (k j : ℕ) :
    (k.choose j : ℝ) * (j.factorial : ℝ) ≤ (k:ℝ)^j := by
  rw [mul_comm]
  exact_mod_cast ((Nat.descFactorial_eq_factorial_mul_choose k j).symm ▸
    (Nat.descFactorial_le_pow k j) : _)

/-- Every complex zero of the positive-exponent Faulhaber polynomial is
inside the disk of radius twice its degree. -/
theorem norm_root_le (n : ℕ) (hn : 0<n) {z : ℂ}
    (hz : ((f n).map (algebraMap ℚ ℂ)).eval z = 0) : ‖z‖ ≤ 2 * ((n:ℝ)+1) := by
  by_contra! hlarge
  have zn : z ≠ 0 := by intro e; rw [e,norm_zero] at hlarge; linarith [Nat.cast_nonneg (α:=ℝ) n]
  let y := z⁻¹
  let k := n+1
  have hy : (k:ℝ)*‖y‖ ≤ 1/2 := by
    rw [show ‖y‖ = (‖z‖)⁻¹ by simp [y], ← div_eq_mul_inv]
    apply (div_le_iff₀ (norm_pos_iff.mpr zn)).mpr
    dsimp [k]; push_cast; linarith
  have zero := faulhaber_root_row (k:=k) y (inv_ne_zero zn) (by dsimp [k]; omega)
    (by simpa [k,y,Polynomial.aeval_def,Polynomial.eval_map] using hz)
  let term (j : ℕ) : ℂ := (k.choose j:ℂ)*(bernoulli' j:ℂ)*y^j
  have almost (j : ℕ) (hj : j ≤ k) : ‖term j‖ ≤ (1/2:ℝ)^j := by
    simp only [term,norm_mul,norm_pow,Complex.norm_natCast]
    calc (k.choose j : ℝ) * ‖(bernoulli' j : ℂ)‖ * ‖y‖ ^ j
        ≤ (k.choose j : ℝ) * (j.factorial : ℝ) * ‖y‖^j := by gcongr; exact norm_bernoulli_prime j
      _ ≤ (k:ℝ)^j * ‖y‖^j := by gcongr; exact coefficient_bound k j
      _ = ((k:ℝ)*‖y‖)^j := (mul_pow _ _ _).symm
      _ ≤ (1/2:ℝ)^j := pow_le_pow_left₀ (by positivity) hy _
  change (∑ j ∈ range (n+1), term j) = 0 at zero
  rw [sum_range_succ'] at zero
  have one : term 0 = 1 := by simp [term]
  rw [one] at zero
  have minus : (∑ j ∈ range n, term (j+1)) = -1 := by linear_combination zero
  have normed := norm_sum_le (range n) (fun j => term (j+1))
  rw [minus] at normed
  have bound := normed.trans <| sum_le_sum (fun j hj => almost (j+1) (by have := mem_range.mp hj; dsimp [k]; omega))
  rw [half_geometric] at bound
  simp only [norm_neg,norm_one] at bound
  linarith [show (0:ℝ)<(1/2:ℝ)^n by positivity]

end FaulhaberLinearRadius

namespace FaulhaberIntegerModel

open Polynomial Finset
open OMA.S_mse_5049175 (f)

private abbrev integers : Subring ℚ := (algebraMap ℤ ℚ).range

private lemma factorial_div_mem {N p : ℕ} (hp : 0 < p) (h : p ≤ N) :
    (N.factorial : ℚ) / p ∈ integers := by
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hp h
  refine ⟨q, ?_⟩
  change ((q : ℤ) : ℚ) = (N.factorial : ℚ) / p
  rw [hq]
  push_cast
  field_simp

private lemma scaled_bernoulli_mem {N i : ℕ} (hi : i + 1 ≤ N) :
    (N.factorial : ℚ) * _root_.bernoulli i ∈ integers := by
  rcases Nat.even_or_odd i with he | ho
  · obtain ⟨k, hk⟩ := he
    have hk' : i = 2 * k := by omega
    subst i
    let S := (range (2 * k + 2)).filter (fun p : ℕ => p.Prime ∧ (p - 1) ∣ 2 * k)
    have hV : _root_.bernoulli (2 * k) + ∑ p ∈ S, (1 : ℚ) / p ∈ integers :=
      Bernoulli.vonStaudt_clausen k
    have hF : (N.factorial : ℚ) ∈ integers := ⟨N.factorial, by simp⟩
    have hS : (∑ p ∈ S, ((N.factorial : ℚ) / p)) ∈ integers := by
      apply Subring.sum_mem
      intro p hp
      obtain ⟨hp₁, hp₂⟩ := mem_filter.mp hp
      exact factorial_div_mem hp₂.1.pos (by simp at hp₁; omega)
    have h := integers.sub_mem (integers.mul_mem hF hV) hS
    simpa [mul_add, Finset.mul_sum, div_eq_mul_inv, two_mul] using h
  · by_cases h : i = 1
    · subst i
      simpa [_root_.bernoulli_one, div_eq_mul_inv] using
        integers.neg_mem (factorial_div_mem (N := N) (p := 2) (by decide) hi)
    · obtain ⟨j, hj⟩ := ho
      have hodd : Odd i := ⟨j, hj⟩
      simp [_root_.bernoulli_eq_zero_of_odd hodd (by omega)]

private lemma bernoulli_degree (k : ℕ) : (Polynomial.bernoulli k).natDegree = k := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [coeff_bernoulli, Nat.not_le_of_gt hi]
  · simp [coeff_bernoulli, _root_.bernoulli_zero]

private lemma bernoulli_monic (k : ℕ) : (Polynomial.bernoulli k).Monic := by
  rw [Monic, leadingCoeff, bernoulli_degree]
  simp [coeff_bernoulli, _root_.bernoulli_zero]

private lemma unscale (n : ℕ) :
    C ((n+1 : ℕ) : ℚ) * f n =
      (Polynomial.bernoulli (n + 1)).comp (X + 1) -
        C ((Polynomial.bernoulli (n + 1)).eval 0) := by
  rw [f, smul_eq_C_mul, ← mul_assoc, ← map_mul]
  push_cast
  have h : (n : ℚ) + 1 ≠ 0 := by positivity
  simp [div_eq_mul_inv, h]

/-- Clear the Bernoulli denominators with one factorial, preserving the exact degree. -/
theorem exists_integer_model (n : ℕ) (_hn : 0 < n) :
    ∃ G : ℤ[X],
      G.map (algebraMap ℤ ℚ) = C (((n+2).factorial : ℕ) : ℚ) * (C ((n+1 : ℕ) : ℚ) * f n) ∧
      G.natDegree = n + 1 ∧ G.leadingCoeff.natAbs = (n+2).factorial := by
  let k := n + 1
  let d := (n + 2).factorial
  let B := Polynomial.bernoulli k
  let Q := B.comp (X + 1) - C (B.eval 0)
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 2)
  have hB : C (d : ℚ) * B ∈ lifts (algebraMap ℤ ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_C_mul, coeff_bernoulli]
    split_ifs with hi
    · rw [← mul_assoc]
      exact integers.mul_mem
        (scaled_bernoulli_mem (N := n + 2) (i := k - i) (by dsimp [k]; omega))
        ⟨k.choose i, by simp⟩
    · simp
  obtain ⟨H, hH⟩ := (mem_lifts _).mp hB
  let G := H.comp (X + 1) - C (H.eval 0)
  have hG : G.map (algebraMap ℤ ℚ) = C (d : ℚ) * Q := by
    have h : (H.map (algebraMap ℤ ℚ)).coeff 0 = (C (d : ℚ) * B).coeff 0 :=
      congrArg (fun P : ℚ[X] => P.coeff 0) hH
    rw [coeff_map, coeff_C_mul, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero] at h
    change (Int.castRingHom ℚ) (H.eval 0) = _ at h
    change H.map (Int.castRingHom ℚ) = _ at hH
    dsimp [G, Q]
    rw [Polynomial.map_sub, Polynomial.map_comp, hH]
    simp only [Polynomial.map_add, map_X, Polynomial.map_one, map_C, h, C_mul_comp, mul_sub, C_mul]
  have hOne : (X + 1 : ℚ[X]).natDegree = 1 := by
    simpa only [C_1] using natDegree_X_add_C (1 : ℚ)
  have hcomp : (B.comp (X + 1)).natDegree = k := by
    rw [natDegree_comp, hOne, mul_one, bernoulli_degree]
  have hmComp : (B.comp (X + 1)).Monic := by
    have hmonic : (X + 1 : ℚ[X]).Monic := by
      simpa only [C_1] using monic_X_add_C (1 : ℚ)
    exact (bernoulli_monic k).comp hmonic (by rw [hOne]; decide)
  have hlt : (C (B.eval 0)).natDegree < (B.comp (X + 1)).natDegree := by
    simp [hcomp, k]
  have hqDeg : Q.natDegree = k := by
    change (B.comp (X + 1) - C (B.eval 0)).natDegree = k
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hcomp]
  have hqMonic : Q.Monic := by
    exact (leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt)).trans hmComp
  have hinj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [hG, unscale]
  · rw [← natDegree_map_eq_of_injective hinj, hG, natDegree_C_mul hd, hqDeg]
  · have h : ((G.leadingCoeff : ℤ) : ℚ) = (d : ℚ) := by
      change (algebraMap ℤ ℚ) G.leadingCoeff = _
      rw [← leadingCoeff_map_of_injective hinj, hG, leadingCoeff_mul, leadingCoeff_C,
        hqMonic.leadingCoeff, mul_one]
    have hc : G.leadingCoeff = (d : ℤ) := by exact_mod_cast h
    simp [hc, d]

end FaulhaberIntegerModel

open Polynomial Finset OMA.S_mse_5049175
open FaulhaberReducedPolynomial FaulhaberClearDenominators
namespace FaulhaberDegreeBound

private theorem strip_dvd (a : ℚ) (p : ℚ[X]) (hp : p ≠ 0) : strip a p ∣ p := by
  let t := (X-C a)^vanishingOrder a p
  have hle : vanishingOrder a p ≤ p.rootMultiplicity a := by
    apply Finset.sup_le
    intro k hk
    exact (le_rootMultiplicity_iff hp).mpr
      ((modByMonic_eq_zero_iff_dvd ((monic_X_sub_C a).pow k)).mp (Finset.mem_filter.mp hk).2)
  have hd : t ∣ p := (le_rootMultiplicity_iff hp).mp hle
  have hm : p %ₘ t = 0 := (modByMonic_eq_zero_iff_dvd ((monic_X_sub_C a).pow _)).mpr hd
  have he := modByMonic_add_div p t
  rw [hm,zero_add] at he
  exact ⟨t, he.symm.trans (mul_comm _ _)⟩

private theorem residual_dvd (n : ℕ) (hn : f n ≠ 0) : residual n ∣ f n :=
  (strip_dvd _ _ (strip_ne_zero (strip_ne_zero hn _) _)).trans
    ((strip_dvd _ _ (strip_ne_zero hn _)).trans (strip_dvd _ _ hn))

/-- Clearing the residual and then removing the content preserves its roots.
The primitive part divides every integral scalar multiple of the original power sum. -/
theorem primitive_residual (n : ℕ) (fn : f n ≠ 0) (G : ℤ[X]) (s : ℚ)
    (hg : G.map (algebraMap ℤ ℚ) = C s * f n) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P ∣ G ∧
      ∀ z : ℂ, (P.map (algebraMap ℤ ℂ)).eval z = 0 ↔
        ((f n).map (algebraMap ℚ ℂ)).IsRoot z ∧ z ≠ 0 ∧ z ≠ -1 ∧ z ≠ -1/2 := by
  let q := residual n
  let T := integralPolynomial q
  have Tne : T ≠ 0 := integralPolynomial_ne_zero (residual_ne_zero n fn)
  have cont : T.content ≠ 0 := fun h => Tne (content_eq_zero_iff.mp h)
  have pdiv : T.primPart ∣ T :=
    ⟨C T.content, T.eq_C_content_mul_primPart.trans (mul_comm _ _)⟩
  have pnon : T.primPart ≠ 0 := fun h => by
    have e := T.eq_C_content_mul_primPart
    rw [h,mul_zero] at e
    exact Tne e
  refine ⟨T.primPart,pnon,?_,?_⟩
  · apply (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ T.isPrimitive_primPart).mpr
    change T.primPart.map (algebraMap ℤ ℚ) ∣ G.map (algebraMap ℤ ℚ)
    have hd : (commonDenominator q : ℚ) ≠ 0 := by exact_mod_cast (commonDenominator_pos q).ne'
    have hq : q = C ((commonDenominator q : ℚ)⁻¹) * T.map (algebraMap ℤ ℚ) := by
      rw [map_integralPolynomial, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd, C_1, one_mul]
    have hpart : T.primPart.map (algebraMap ℤ ℚ) ∣ q := by
      rw [hq]
      exact dvd_mul_of_dvd_right ((mapRingHom _).map_dvd pdiv) _
    rw [hg]
    exact dvd_mul_of_dvd_right (hpart.trans (residual_dvd n fn)) _
  · intro z
    have hv := congrArg (fun a : ℤ[X] => (a.map (algebraMap ℤ ℂ)).eval z)
      T.eq_C_content_mul_primPart
    change (T.map (algebraMap ℤ ℂ)).eval z = _ at hv
    simp only [Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C] at hv
    have cn : algebraMap ℤ ℂ T.content ≠ 0 := (map_ne_zero_iff _ (Int.cast_injective)).2 cont
    have hiff : (T.map (algebraMap ℤ ℂ)).eval z = 0 ↔
        (T.primPart.map (algebraMap ℤ ℂ)).eval z = 0 := by rw [hv]; simp only [mul_eq_zero, cn, false_or]
    exact hiff.symm.trans ((complex_root_iff q z).trans (residual_root_iff n fn z))

end FaulhaberDegreeBound

open FaulhaberExplicitRadius
namespace FaulhaberDegreeBound

def degreeCutoff (n : ℕ) : ℕ := 100 * (n+2) * (Nat.log 2 (n+2) + 1)

private def bits (n : ℕ) : ℕ := Nat.log 2 (n+2) + 1
def uniformDen (n : ℕ) : ℕ := 2 ^ ((4 + 2 * bits n) * (n+2))

theorem two_le_uniformDen (n : ℕ) : 2 ≤ uniformDen n := by
  change 2^1 ≤ 2^_
  apply Nat.pow_le_pow_right (by decide)
  have : 1 ≤ (4 + 2 * bits n) * (n+2) := by nlinarith
  exact this

theorem size_bound (n D A : ℕ) (hd : D ≤ n+1) (ha : A ≤ (n+2).factorial) :
    2 ^ (D+1) * max 1 A * (2 * (2*(n+1)) + 1)^D ≤ uniformDen n := by
  let K := n+2
  let b := bits n
  have Kpos : 0 < K := by dsimp [K]; omega
  have hb : K ≤ 2^b := (Nat.lt_pow_succ_log_self (b:=2) (by decide) K).le
  have hA : max 1 A ≤ (2^b)^K := by
    refine (max_le (Nat.factorial_pos _ ) ha).trans ?_
    exact (Nat.factorial_le_pow K).trans (Nat.pow_le_pow_left hb K)
  have hbase : 2*(2*(n+1))+1 ≤ 2^(b+3) := by
    rw [pow_add]
    change _ ≤ 2^b * 8
    dsimp [K] at hb
    omega
  have hdK : D ≤ K := by dsimp [K]; omega
  have hR : (2*(2*(n+1))+1)^D ≤ (2^(b+3))^K :=
    (Nat.pow_le_pow_left hbase D).trans (Nat.pow_le_pow_right (by positivity) hdK)
  calc
    _ ≤ 2^K * ((2^b)^K) * ((2^(b+3))^K) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by dsimp [K]; omega)) hA) hR
    _ = uniformDen n := by
      rw [←pow_mul, ←pow_mul, ←pow_add, ←pow_add]
      unfold uniformDen
      congr 1
      dsimp [K,b]
      ring

theorem cutoff_degree_le (n : ℕ) :
    cutoff (2*(n+1)+1) (uniformDen n) ≤ degreeCutoff n := by
  simp only [cutoff,uniformDen,Nat.log_pow (by decide : 1<2),degreeCutoff,bits]
  nlinarith [Nat.zero_le (Nat.log 2 (n+2)*n)]

end FaulhaberDegreeBound

open Polynomial OMA.S_mse_5049175 FaulhaberExplicitCriterion
namespace FaulhaberDegreeBound

/-- All nonstandard intersections are in a single explicit strip of width O(n log n). -/
theorem no_common_root_above_degree_bound {n m : ℕ} (hn : 0 < n)
    (hm : degreeCutoff n ≤ m+1) {z : ℂ} (hz : ((f n).map (algebraMap ℚ ℂ)).IsRoot z)
    (h0 : z ≠ 0) (h1 : z ≠ -1) (hhalf : z ≠ -1/2) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  obtain ⟨G, hg, hd, hl⟩ := FaulhaberIntegerModel.exists_integer_model n hn
  have hG : G ≠ 0 := by
    rintro rfl
    simp at hd
  have fn : f n ≠ 0 := by
    intro h
    rw [h, mul_zero, mul_zero] at hg
    exact hG ((Polynomial.map_injective _ (Int.cast_injective)).eq_iff.mp (hg.trans (Polynomial.map_zero _).symm))
  rw [← mul_assoc, ← C_mul] at hg
  obtain ⟨P, hp, hdiv, roots⟩ := primitive_residual n fn G _ hg
  have hpD : P.natDegree ≤ n+1 := (Polynomial.natDegree_le_of_dvd hdiv hG).trans hd.le
  have hpA : P.leadingCoeff.natAbs ≤ (n+2).factorial := by
    rw [←hl]
    apply Nat.le_of_dvd
    · rw [hl]; exact Nat.factorial_pos _
    · exact Int.natAbs_dvd_natAbs.mpr (Polynomial.leadingCoeff_dvd_leadingCoeff hdiv)
  have grid (a : ℤ) : (P.map (algebraMap ℤ ℂ)).eval ((a:ℂ)/2) ≠ 0 := by
    intro h
    obtain ⟨fr,hz0,hz1,hzh⟩ := (roots _).mp h
    rcases FaulhaberAsymptotics.standard_of_half_lattice_root n hn _ fr a (by ring) with h | h | h
    · exact hz0 h
    · exact hz1 h
    · exact hzh h
  have hrad (x : ℂ) (hx : (P.map (algebraMap ℤ ℂ)).eval x = 0) : ‖x‖ ≤ ((2*(n+1):ℕ):ℝ) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
      FaulhaberLinearRadius.norm_root_le n hn ((roots x).mp hx).1
  exact power_sum_ne_with_bounds FaulhaberAsymptotics.bernoulli_root_error hp grid
    (by omega : 1 ≤ 2*(n+1)) (two_le_uniformDen n) hrad
    (size_bound n _ _ hpD hpA) ((roots z).mpr ⟨hz,h0,h1,hhalf⟩) ((cutoff_degree_le n).trans hm)

end FaulhaberDegreeBound

open Polynomial OMA.S_mse_5049175
open FaulhaberExplicitCriterion FaulhaberExplicitRadius FaulhaberClearDenominators FaulhaberReducedPolynomial
namespace FaulhaberDegreeBound

noncomputable def refinedCutoff (n : ℕ) : ℕ :=
  let P := integralPolynomial (residual n)
  let R := min (radius P) (2*(n+1))
  cutoff (R+1) (2^(P.natDegree+1) * max 1 P.leadingCoeff.natAbs * (2*R+1)^P.natDegree)

theorem no_common_root_after_refined (n m : ℕ) (hn : 0<n) (fn : f n ≠ 0) (hm : refinedCutoff n ≤ m+1)
    {z : ℂ} (hz : ((f n).map (algebraMap ℚ ℂ)).IsRoot z)
    (h0 : z ≠ 0) (h1 : z ≠ -1) (hhalf : z ≠ -1/2) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  let q := residual n
  let P := integralPolynomial q
  let R := min (radius P) (2*(n+1))
  have hP : P ≠ 0 := integralPolynomial_ne_zero (residual_ne_zero n fn)
  have roots (x : ℂ) := (complex_root_iff q x).trans (residual_root_iff n fn x)
  have hrad (x : ℂ) (hx : (P.map (algebraMap ℤ ℂ)).eval x = 0) : ‖x‖ ≤ (R:ℝ) := by
    unfold R
    rw [Nat.cast_min]
    apply le_min (norm_root_le P hP hx)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
      FaulhaberLinearRadius.norm_root_le n hn ((roots x).mp hx).1
  have hR : 1 ≤ R := by
    apply le_min
    · unfold radius; exact (by decide : 1 ≤ 2).trans (Nat.le_add_right _ _)
    · omega
  have grid (a : ℤ) : (P.map (algebraMap ℤ ℂ)).eval ((a:ℂ)/2) ≠ 0 := by
    intro h
    obtain ⟨fr,hz0,hz1,hzh⟩ := (roots _).mp h
    rcases FaulhaberAsymptotics.standard_of_half_lattice_root n hn _ fr a (by ring) with h | h | h
    · exact hz0 h
    · exact hz1 h
    · exact hzh h
  have hU : 2 ≤ 2^(P.natDegree+1) * max 1 P.leadingCoeff.natAbs * (2*R+1)^P.natDegree := by
    rw [pow_succ]
    have h1 : 0 < (2:ℕ)^P.natDegree := by positivity
    have h2 : 0 < max 1 P.leadingCoeff.natAbs := (le_max_left 1 _)
    have h3 : 0 < (2*R+1)^P.natDegree := by positivity
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 2^P.natDegree from h1) (show 1 ≤ max 1 P.leadingCoeff.natAbs from h2)) (show 1 ≤ (2*R+1)^P.natDegree from h3)]
  exact power_sum_ne_with_bounds FaulhaberAsymptotics.bernoulli_root_error hP grid hR hU hrad
    (le_refl _) ((roots z).mpr ⟨hz,h0,h1,hhalf⟩) hm

end FaulhaberDegreeBound

open OMA.S_mse_5049175 Polynomial
open FaulhaberFiniteCertificate FaulhaberExplicitRadius FaulhaberExplicitCriterion

namespace FaulhaberGoldenFactor

/-- The only nonstandard irreducible factor shared by the ninth and tenth power sums. -/
noncomputable def Q {R : Type*} [Ring R] : R[X] := X^2 + X - 1

private theorem degree_int : (Q : ℤ[X]).natDegree = 2 := by unfold Q; compute_degree!

theorem irreducible : Irreducible (Q : ℚ[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : (Q : ℚ[X]).natDegree = 2 := by unfold Q; compute_degree!
    simp [h]
  · intro x hx
    have h : x^2 + x - 1 = 0 := by simpa [Polynomial.IsRoot, Q] using hx
    have hs : ¬ IsSquare (5 : ℚ) := by norm_num
    exact hs ⟨2*x+1, by nlinarith⟩

private def value (k : ℕ) : ℚ := (k:ℚ)^2 + k - 1

private theorem value_ne_zero (k : ℕ) : value k ≠ 0 := by
  cases k with
  | zero => norm_num [value]
  | succ k =>
    dsimp [value]
    push_cast
    nlinarith [sq_nonneg (k:ℚ), Nat.cast_nonneg (α := ℚ) k]

private theorem index_bound : indexCutoff (Q : ℤ[X]) = 148 := by
  have lead : (Q : ℤ[X]).leadingCoeff.natAbs = 1 := by
    rw [← coeff_natDegree, degree_int]
    norm_num [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
  have sup : (Finset.range (Q : ℤ[X]).natDegree).sup (fun i => ((Q : ℤ[X]).coeff i).natAbs) = 1 := by
    rw [degree_int]
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      rw [Finset.mem_range] at hi
      interval_cases i <;> norm_num [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
    · have hc : ((Q : ℤ[X]).coeff 0).natAbs = 1 := by
        norm_num [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
      rw [← hc]
      exact Finset.le_sup (f := fun i => ((Q : ℤ[X]).coeff i).natAbs) (by decide)
  have rad : radius (Q : ℤ[X]) = 3 := by rw [radius, sup, lead]; decide +kernel
  rw [indexCutoff, separationDenominator, rad, degree_int, lead]
  decide +kernel

private theorem int_root {z : ℂ} : (Q : ℚ[X]).aeval z = 0 ↔
    ((Q : ℤ[X]).map (algebraMap ℤ ℂ)).eval z = 0 := by
  simp [Q]

private theorem half_nonzero (a : ℤ) : ((Q : ℤ[X]).map (algebraMap ℤ ℂ)).eval ((a : ℂ)/2) ≠ 0 := by
  intro h
  let z : ℂ := (a : ℂ) / 2
  have hq : (Q : ℚ[X]).aeval z = 0 := int_root.mpr h
  have hlin : (X - C ((a : ℚ) / 2)).aeval z = 0 := by simp [z]
  have hd := (irreducible.dvd_iff_aeval_eq_zero hq).mp hlin
  have hdeg := natDegree_le_of_dvd hd (X_sub_C_ne_zero ((a:ℚ)/2))
  have hdegQ : (Q : ℚ[X]).natDegree = 2 := by unfold Q; compute_degree!
  rw [hdegQ, natDegree_X_sub_C] at hdeg
  omega

set_option maxHeartbeats 1800000 in
private theorem check_11_26 (m : ℕ) (lo : 11 ≤ m) (hi : m ≤ 26) : witness value m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_27_42 (m : ℕ) (lo : 27 ≤ m) (hi : m ≤ 42) : witness value m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_43_58 (m : ℕ) (lo : 43 ≤ m) (hi : m ≤ 58) : witness value m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_59_74 (m : ℕ) (lo : 59 ≤ m) (hi : m ≤ 74) : witness value m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_75_90 (m : ℕ) (lo : 75 ≤ m) (hi : m ≤ 90) : witness value m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_91_106 (m : ℕ) (lo : 91 ≤ m) (hi : m ≤ 106) : witness value m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_107_122 (m : ℕ) (lo : 107 ≤ m) (hi : m ≤ 122) : witness value m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_123_138 (m : ℕ) (lo : 123 ≤ m) (hi : m ≤ 138) : witness value m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem check_139_146 (m : ℕ) (lo : 139 ≤ m) (hi : m ≤ 146) : witness value m ≠ 0 := by
  interval_cases m <;> decide +kernel

private theorem finiteWitness (m : ℕ) (lo : 10 < m) (hi : m ≤ 146) : witness value m ≠ 0 := by
  by_cases h : m ≤ 26
  · exact check_11_26 m (by omega) h
  by_cases h : m ≤ 42
  · exact check_27_42 m (by omega) h
  by_cases h : m ≤ 58
  · exact check_43_58 m (by omega) h
  by_cases h : m ≤ 74
  · exact check_59_74 m (by omega) h
  by_cases h : m ≤ 90
  · exact check_75_90 m (by omega) h
  by_cases h : m ≤ 106
  · exact check_91_106 m (by omega) h
  by_cases h : m ≤ 122
  · exact check_107_122 m (by omega) h
  by_cases h : m ≤ 138
  · exact check_123_138 m (by omega) h
  exact check_139_146 m (by omega) hi

/-- Beyond exponent ten, the quadratic factor shared by the ninth and tenth sums never recurs. -/
theorem excludes_later (err : BernoulliRootError) {m : ℕ} (hm : 10 < m) {z : ℂ}
    (hz : (Q : ℚ[X]).aeval z = 0) : ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  by_cases hs : m ≤ 146
  · have nd := not_dvd_of_witness (Q : ℚ[X]) value (fun k => by simp [Q,value]) value_ne_zero (finiteWitness m hm hs)
    intro hf
    apply nd ((irreducible.dvd_iff_aeval_eq_zero hz).mp _)
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
  · have hn : (Q : ℤ[X]) ≠ 0 := by intro he; have hd := degree_int; rw [he, natDegree_zero] at hd; omega
    exact power_sum_ne err hn half_nonzero (int_root.mp hz) (by rw [index_bound]; omega)

end FaulhaberGoldenFactor

open Polynomial OMA.S_mse_5049175

namespace FaulhaberNineQuartic

/-- The factor `2 (X²+X)² - 3 (X²+X) + 3` of the ninth Faulhaber polynomial. -/
noncomputable def Q9 {R : Type*} [Ring R] : R[X] :=
  2 * X^4 + 4 * X^3 - X^2 - 3 * X + 3

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private noncomputable def qmod7 : (ZMod 7)[X] :=
  X ^ 4 + C 2 * X ^ 3 + C 3 * X ^ 2 + C 2 * X + C 5

private theorem qmod7_no_linear :
    ∀ a : ZMod 7, a ^ 4 + 2 * a ^ 3 + 3 * a ^ 2 + 2 * a + 5 ≠ 0 := by decide +kernel

private theorem qmod7_no_quadratic :
    ∀ a b c d : ZMod 7, ¬ (a + c = 2 ∧ b + a*c + d = 3 ∧ a*d + b*c = 2 ∧ b*d = 5) := by
  decide +kernel

private theorem qmod7_irreducible : Irreducible qmod7 := by
  have hmon : qmod7.Monic := by unfold qmod7; monicity!
  have hdeg : qmod7.natDegree = 4 := by unfold qmod7; compute_degree!
  have hne : qmod7 ≠ 1 := by intro h; rw [h, natDegree_one] at hdeg; omega
  rw [hmon.irreducible_iff_lt_natDegree_lt hne]
  intro p hp hpd hdiv
  rw [hdeg, Finset.mem_Ioc] at hpd
  obtain ⟨r, hr⟩ := hdiv
  have hrm : r.Monic := hp.of_mul_monic_left (hr ▸ hmon)
  have hrd : 4 = p.natDegree + r.natDegree := by
    rw [← hdeg, hr, natDegree_mul hp.ne_zero hrm.ne_zero]
  have hd : p.natDegree = 1 ∨ p.natDegree = 2 := by omega
  rcases hd with hd | hd
  · obtain ⟨a, ha⟩ := isMonicOfDegree_one_iff.mp ⟨hd, hp⟩
    have he := congrArg (Polynomial.eval (-a)) hr
    rw [ha] at he
    apply qmod7_no_linear (-a)
    simpa [qmod7] using he
  · have hrd2 : r.natDegree = 2 := by omega
    obtain ⟨a, b, hpa⟩ := isMonicOfDegree_two_iff.mp ⟨hd, hp⟩
    obtain ⟨c, d, hrc⟩ := isMonicOfDegree_two_iff.mp ⟨hrd2, hrm⟩
    have hpoly : qmod7 = X ^ 4 + C (a + c) * X ^ 3 + C (b + a*c + d) * X ^ 2 +
        C (a*d + b*c) * X + C (b*d) := by
      rw [hr, hpa, hrc]
      simp only [map_add, map_mul]
      ring
    apply qmod7_no_quadratic a b c d
    have h3 := congrArg (fun s : (ZMod 7)[X] => s.coeff 3) hpoly
    have h2 := congrArg (fun s : (ZMod 7)[X] => s.coeff 2) hpoly
    have h1 := congrArg (fun s : (ZMod 7)[X] => s.coeff 1) hpoly
    have h0 := congrArg (fun s : (ZMod 7)[X] => s.coeff 0) hpoly
    simp only [qmod7, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h3 h2 h1 h0
    norm_num at h3 h2 h1 h0
    exact ⟨h3.symm, h2.symm, h1.symm, h0.symm⟩

private theorem q9_int_primitive : (Q9 : ℤ[X]).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have hc := (C_dvd_iff_dvd_coeff r (Q9 : ℤ[X])).mp hr 2
  have hcoeff : (Q9 : ℤ[X]).coeff 2 = -1 := by
    norm_num [Q9, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]
  rw [hcoeff] at hc
  exact isUnit_of_dvd_unit hc isUnit_neg_one

private theorem q9_int_irreducible : Irreducible (Q9 : ℤ[X]) := by
  let φ : ℤ →+* ZMod 7 := Int.castRingHom _
  have hm : (Q9 : ℤ[X]).map φ = qmod7 * C 2 := by
    have h7 : (7 : (ZMod 7)[X]) = 0 := by
      rw [← C_ofNat 7, show (7 : ZMod 7) = 0 by decide, map_zero]
    simp [Q9, qmod7, φ, C_ofNat]
    linear_combination -h7 * (X^2 + X + 1)
  have hirr : Irreducible ((Q9 : ℤ[X]).map φ) := by
    rw [hm, irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by decide)))]
    exact qmod7_irreducible
  have hlc : (Q9 : ℤ[X]).leadingCoeff = 2 := by
    have hn : (Q9 : ℤ[X]).natDegree = 4 := by unfold Q9; compute_degree!
    rw [← coeff_natDegree, hn]
    norm_num [Q9, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]
  have hlead : φ ((Q9 : ℤ[X]).leadingCoeff) ≠ 0 := by rw [hlc]; decide
  refine ⟨hirr.not_isUnit ∘ IsUnit.map (mapRingHom φ), fun a b hab => ?_⟩
  have hmul : (Q9 : ℤ[X]).map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
  have hcoeff : φ a.leadingCoeff * φ b.leadingCoeff ≠ 0 := by
    rwa [← map_mul, ← leadingCoeff_mul, ← hab]
  have unit_of_map (p : ℤ[X]) (hd : p ∣ (Q9 : ℤ[X]))
      (hl : φ p.leadingCoeff ≠ 0) (hu : IsUnit (p.map φ)) : IsUnit p := by
    have hdeg := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_map_eq_iff.mpr (Or.inl hl)] at hdeg
    rw [eq_C_of_natDegree_eq_zero hdeg] at hd ⊢
    exact isUnit_C.mpr (isPrimitive_iff_isUnit_of_C_dvd.mp q9_int_primitive _ hd)
  obtain ha | hb := hirr.isUnit_or_isUnit hmul
  · exact Or.inl (unit_of_map a ⟨b, hab⟩ (left_ne_zero_of_mul hcoeff) ha)
  · exact Or.inr (unit_of_map b ⟨a, hab.trans (mul_comm a b)⟩ (right_ne_zero_of_mul hcoeff) hb)

theorem q9_irreducible : Irreducible (Q9 : ℚ[X]) := by
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast q9_int_primitive).mp q9_int_irreducible
  simpa [Q9] using h


theorem q9_half_nonzero (a : ℤ) :
    ((Q9 : ℤ[X]).map (algebraMap ℤ ℂ)).eval ((a : ℂ) / 2) ≠ 0 := by
  intro h
  let z : ℂ := (a : ℂ) / 2
  have hQ : (Q9 : ℚ[X]).aeval z = 0 := by
    simp only [Q9, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat,
      map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X] at h ⊢
    exact h
  have hlin : (X - C ((a : ℚ) / 2)).aeval z = 0 := by
    simp [z]
  have hd := (q9_irreducible.dvd_iff_aeval_eq_zero hQ).mp hlin
  have hdeg := natDegree_le_of_dvd hd (X_sub_C_ne_zero ((a:ℚ)/2))
  have h4 : (Q9 : ℚ[X]).natDegree = 4 := by unfold Q9; compute_degree!
  rw [h4, natDegree_X_sub_C] at hdeg
  omega

end FaulhaberNineQuartic

open OMA.S_mse_5049175 Polynomial Finset

namespace FaulhaberNineQuartic

private def blockValue (k : ℕ) : ℚ :=
  let x : ℚ := k
  2*x^4 + 4*x^3 - x^2 - 3*x + 3

private theorem eval_quartic (k : ℕ) : (Q9 : ℚ[X]).eval (k : ℚ) = blockValue k := by
  simp [Q9, blockValue]

private theorem block_ne_zero (k : ℕ) : blockValue k ≠ 0 := by
  change 2*(k:ℚ)^4 + 4*(k:ℚ)^3 - (k:ℚ)^2 - 3*(k:ℚ) + 3 ≠ 0
  nlinarith [sq_nonneg (4*(k:ℚ)^2 + 4*(k:ℚ) - 3)]

private def witness := FaulhaberFiniteCertificate.witness blockValue

set_option maxHeartbeats 3000000 in
private theorem check_11_22 (m : ℕ) (lo : 11 ≤ m) (hi : m ≤ 22) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check_23_34 (m : ℕ) (lo : 23 ≤ m) (hi : m ≤ 34) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check_35_46 (m : ℕ) (lo : 35 ≤ m) (hi : m ≤ 46) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check_47_58 (m : ℕ) (lo : 47 ≤ m) (hi : m ≤ 58) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check_59_70 (m : ℕ) (lo : 59 ≤ m) (hi : m ≤ 70) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check_71_82 (m : ℕ) (lo : 71 ≤ m) (hi : m ≤ 82) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check_83_94 (m : ℕ) (lo : 83 ≤ m) (hi : m ≤ 94) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check_95_106 (m : ℕ) (lo : 95 ≤ m) (hi : m ≤ 106) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check_107_118 (m : ℕ) (lo : 107 ≤ m) (hi : m ≤ 118) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check_119_130 (m : ℕ) (lo : 119 ≤ m) (hi : m ≤ 130) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check_131_142 (m : ℕ) (lo : 131 ≤ m) (hi : m ≤ 142) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check_143_154 (m : ℕ) (lo : 143 ≤ m) (hi : m ≤ 154) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check_155_166 (m : ℕ) (lo : 155 ≤ m) (hi : m ≤ 166) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check_167_178 (m : ℕ) (lo : 167 ≤ m) (hi : m ≤ 178) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check_179_190 (m : ℕ) (lo : 179 ≤ m) (hi : m ≤ 190) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check_191_198 (m : ℕ) (lo : 191 ≤ m) (hi : m ≤ 198) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

/-- The ninth Faulhaber quartic divides none of the power sums of indices 11 through 198. -/
theorem finite_no_quartic (m : ℕ) (lo : 11 ≤ m) (hi : m ≤ 198) : ¬ (Q9 : ℚ[X]) ∣ f m := by
  apply FaulhaberFiniteCertificate.not_dvd_of_witness _ blockValue eval_quartic block_ne_zero
  by_cases h : m ≤ 22
  · exact check_11_22 m (by omega) h
  by_cases h : m ≤ 34
  · exact check_23_34 m (by omega) h
  by_cases h : m ≤ 46
  · exact check_35_46 m (by omega) h
  by_cases h : m ≤ 58
  · exact check_47_58 m (by omega) h
  by_cases h : m ≤ 70
  · exact check_59_70 m (by omega) h
  by_cases h : m ≤ 82
  · exact check_71_82 m (by omega) h
  by_cases h : m ≤ 94
  · exact check_83_94 m (by omega) h
  by_cases h : m ≤ 106
  · exact check_95_106 m (by omega) h
  by_cases h : m ≤ 118
  · exact check_107_118 m (by omega) h
  by_cases h : m ≤ 130
  · exact check_119_130 m (by omega) h
  by_cases h : m ≤ 142
  · exact check_131_142 m (by omega) h
  by_cases h : m ≤ 154
  · exact check_143_154 m (by omega) h
  by_cases h : m ≤ 166
  · exact check_155_166 m (by omega) h
  by_cases h : m ≤ 178
  · exact check_167_178 m (by omega) h
  by_cases h : m ≤ 190
  · exact check_179_190 m (by omega) h
  exact check_191_198 m (by omega) hi

end FaulhaberNineQuartic

open Polynomial OMA.S_mse_5049175
open FaulhaberExplicitRadius FaulhaberExplicitCriterion

namespace FaulhaberNineQuartic

private theorem q9_degree : (Q9 : ℤ[X]).natDegree = 4 := by
  unfold Q9
  compute_degree!

private theorem q9_leading_abs : (Q9 : ℤ[X]).leadingCoeff.natAbs = 2 := by
  rw [← coeff_natDegree, q9_degree]
  norm_num [Q9, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]

private theorem q9_sup :
    (Finset.range (Q9 : ℤ[X]).natDegree).sup (fun i => ((Q9 : ℤ[X]).coeff i).natAbs) = 4 := by
  have hc : ((Q9 : ℤ[X]).coeff 3).natAbs = 4 := by
    norm_num [Q9, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    rw [q9_degree, Finset.mem_range] at hi
    interval_cases i <;>
      norm_num [Q9, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]
  · rw [← hc]
    exact Finset.le_sup (f := fun i => ((Q9 : ℤ[X]).coeff i).natAbs)
      (by rw [q9_degree, Finset.mem_range]; decide)

theorem q9_indexCutoff : indexCutoff (Q9 : ℤ[X]) = 200 := by
  rw [indexCutoff, separationDenominator, radius, q9_sup, q9_degree, q9_leading_abs]
  decide +kernel

private theorem q9_int_ne_zero : (Q9 : ℤ[X]) ≠ 0 := by
  intro h
  have hd := q9_degree
  rw [h, natDegree_zero] at hd
  omega

private theorem q9_int_root {z : ℂ}
    (h : (Q9 : ℚ[X]).aeval z = 0) : ((Q9 : ℤ[X]).map (algebraMap ℤ ℂ)).eval z = 0 := by
  simp only [Q9, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat,
    map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X] at h ⊢
  exact h

/-- Roots in the quartic factor of the ninth sum cannot occur in any sum of powers of index
above ten. -/
theorem no_quartic_common_root (err : BernoulliRootError) {m : ℕ} (hm : 10 < m)
    {z : ℂ} (hq : (Q9 : ℚ[X]).aeval z = 0) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  by_cases h : m ≤ 198
  · intro hroot
    apply finite_no_quartic m (by omega) h
    apply (q9_irreducible.dvd_iff_aeval_eq_zero hq).mp
    simpa only [Polynomial.aeval_def, ← Polynomial.eval_map] using hroot
  · apply power_sum_ne err q9_int_ne_zero q9_half_nonzero (q9_int_root hq)
    rw [q9_indexCutoff]
    omega

/-- The ninth power sum has the standard double roots and the two indicated factors. -/
theorem f_nine_factor :
    f 9 = C (1 / 20) * (X ^ 2 * (X + 1)^2 * (X^2 + X - 1) * Q9) := by
  have h3 : _root_.bernoulli 3 = 0 := by decide +kernel
  have h4 : _root_.bernoulli 4 = -1 / 30 := by decide +kernel
  have h5 : _root_.bernoulli 5 = 0 := by decide +kernel
  have h6 : _root_.bernoulli 6 = 1 / 42 := by decide +kernel
  have h7 : _root_.bernoulli 7 = 0 := by decide +kernel
  have h8 : _root_.bernoulli 8 = -1 / 30 := by decide +kernel
  have h9 : _root_.bernoulli 9 = 0 := by decide +kernel
  have h10 : _root_.bernoulli 10 = 5 / 66 := by decide +kernel
  apply Polynomial.funext
  intro x
  norm_num [f, Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Polynomial.bernoulli_eval_zero, Polynomial.bernoulli,
    Finset.sum_range_succ, h3, h4, h5, h6, h7, h8, h9, h10, Nat.choose, Q9]
  ring
end FaulhaberNineQuartic

open Polynomial OMA.S_mse_5049175
open scoped Polynomial

namespace FaulhaberTenSextic

/-- The nonstandard sextic factor of the tenth Faulhaber polynomial. -/
noncomputable def Q10 {R : Type*} [Ring R] : R[X] :=
  3*X^6 + 9*X^5 + 2*X^4 - 11*X^3 + 3*X^2 + 10*X - 5

private local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private noncomputable def qmod2 : (ZMod 2)[X] :=
  X^6 + X^5 + X^3 + X^2 + 1

private theorem qmod2_no_linear : ∀ a : ZMod 2, qmod2.eval a ≠ 0 := by
  have h : ∀ a : ZMod 2, a^6 + a^5 + a^3 + a^2 + 1 ≠ 0 := by decide +kernel
  simpa [qmod2] using h

private theorem no_low_divisor {s q r : (ZMod 2)[X]} (hm : s.Monic)
    (eq : qmod2 = s*q+r) (hr : r.degree < s.degree) (hn : r ≠ 0) :
    qmod2 %ₘ s ≠ 0 := by
  rw [eq, add_modByMonic, (modByMonic_eq_zero_iff_dvd hm).mpr (dvd_mul_right _ _),
    zero_add, (modByMonic_eq_self_iff hm).mpr hr]
  exact hn

private theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide +kernel

private theorem qmod2_no_quadratic :
    ∀ a b : ZMod 2, qmod2 %ₘ (X^2 + C a * X + C b) ≠ 0 := by
  intro a b
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp only [C_0, zero_mul, add_zero]
    apply no_low_divisor (q := (X^4 + X^3 + X + 1)) (r := (1))
    · monicity!
    · have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [← C_ofNat 2, show (2 : ZMod 2) = 0 by decide, map_zero]
      unfold qmod2
      linear_combination h2 * (0)
    · apply degree_lt_degree
      have hs : (X^2 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
      have hr : (1 : (ZMod 2)[X]).natDegree = 0 := by compute_degree!
      rw [hs, hr]
      decide
    · intro h
      have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
      norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one] at e
  · simp only [C_0, C_1, zero_mul, add_zero]
    apply no_low_divisor (q := (X^4 + X^3 + X^2)) (r := (1))
    · monicity!
    · have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [← C_ofNat 2, show (2 : ZMod 2) = 0 by decide, map_zero]
      unfold qmod2
      linear_combination h2 * (-X^4)
    · apply degree_lt_degree
      have hs : (X^2 + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
      have hr : (1 : (ZMod 2)[X]).natDegree = 0 := by compute_degree!
      rw [hs, hr]
      decide
    · intro h
      have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
      norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one] at e
  · simp only [C_0, C_1, one_mul, add_zero]
    apply no_low_divisor (q := (X^4 + X)) (r := (1))
    · monicity!
    · have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [← C_ofNat 2, show (2 : ZMod 2) = 0 by decide, map_zero]
      unfold qmod2
      linear_combination h2 * (0)
    · apply degree_lt_degree
      have hs : (X^2 + X : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
      have hr : (1 : (ZMod 2)[X]).natDegree = 0 := by compute_degree!
      rw [hs, hr]
      decide
    · intro h
      have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
      norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one] at e
  · simp only [C_1, one_mul]
    apply no_low_divisor (q := (X^4 + X^2)) (r := (1))
    · monicity!
    · have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [← C_ofNat 2, show (2 : ZMod 2) = 0 by decide, map_zero]
      unfold qmod2
      linear_combination h2 * (-X^4)
    · apply degree_lt_degree
      have hs : (X^2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
      have hr : (1 : (ZMod 2)[X]).natDegree = 0 := by compute_degree!
      rw [hs, hr]
      decide
    · intro h
      have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
      norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one] at e

private theorem qmod2_no_cubic :
    ∀ a b c : ZMod 2, qmod2 %ₘ (X^3 + C a * X^2 + C b * X + C c) ≠ 0 := by
  intro a b c
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl
  · simp only [C_0, zero_mul, add_zero]
    apply no_low_divisor (q := (X^3 + X^2 + 1)) (r := (X^2 + 1))
    · monicity!
    · have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [← C_ofNat 2, show (2 : ZMod 2) = 0 by decide, map_zero]
      unfold qmod2
      linear_combination h2 * (0)
    · apply degree_lt_degree
      have hs : (X^3 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
      have hr : (X^2 + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
      rw [hs, hr]
      decide
    · intro h
      have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 2) h
      norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one] at e
  · simp only [C_0, C_1, zero_mul, add_zero]
    apply no_low_divisor (q := (X^3 + X^2)) (r := (1))
    · monicity!
    · have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [← C_ofNat 2, show (2 : ZMod 2) = 0 by decide, map_zero]
      unfold qmod2
      linear_combination h2 * (0)
    · apply degree_lt_degree
      have hs : (X^3 + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
      have hr : (1 : (ZMod 2)[X]).natDegree = 0 := by compute_degree!
      rw [hs, hr]
      decide
    · intro h
      have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
      norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one] at e
  · simp only [C_0, C_1, zero_mul, one_mul, add_zero]
    apply no_low_divisor (q := (X^3 + X^2 + X)) (r := (1))
    · monicity!
    · have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [← C_ofNat 2, show (2 : ZMod 2) = 0 by decide, map_zero]
      unfold qmod2
      linear_combination h2 * (-X^4)
    · apply degree_lt_degree
      have hs : (X^3 + X : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
      have hr : (1 : (ZMod 2)[X]).natDegree = 0 := by compute_degree!
      rw [hs, hr]
      decide
    · intro h
      have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
      norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one] at e
  · simp only [C_0, C_1, zero_mul, one_mul, add_zero]
    apply no_low_divisor (q := (X^3 + X^2 + X + 1)) (r := (X^2))
    · monicity!
    · have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [← C_ofNat 2, show (2 : ZMod 2) = 0 by decide, map_zero]
      unfold qmod2
      linear_combination h2 * (-X^4 - X^3 - X^2 - X)
    · apply degree_lt_degree
      have hs : (X^3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
      have hr : (X^2 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
      rw [hs, hr]
      decide
    · intro h
      have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 2) h
      norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one] at e
  · simp only [C_0, C_1, zero_mul, one_mul, add_zero]
    apply no_low_divisor (q := (X^3 + 1)) (r := (1))
    · monicity!
    · have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [← C_ofNat 2, show (2 : ZMod 2) = 0 by decide, map_zero]
      unfold qmod2
      linear_combination h2 * (0)
    · apply degree_lt_degree
      have hs : (X^3 + X^2 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
      have hr : (1 : (ZMod 2)[X]).natDegree = 0 := by compute_degree!
      rw [hs, hr]
      decide
    · intro h
      have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
      norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one] at e
  · simp only [C_0, C_1, zero_mul, one_mul, add_zero]
    apply no_low_divisor (q := (X^3)) (r := (X^2 + 1))
    · monicity!
    · have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [← C_ofNat 2, show (2 : ZMod 2) = 0 by decide, map_zero]
      unfold qmod2
      linear_combination h2 * (0)
    · apply degree_lt_degree
      have hs : (X^3 + X^2 + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
      have hr : (X^2 + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
      rw [hs, hr]
      decide
    · intro h
      have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 2) h
      norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one] at e
  · simp only [C_0, C_1, one_mul, add_zero]
    apply no_low_divisor (q := (X^3 + X)) (r := (1))
    · monicity!
    · have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [← C_ofNat 2, show (2 : ZMod 2) = 0 by decide, map_zero]
      unfold qmod2
      linear_combination h2 * (-X^4)
    · apply degree_lt_degree
      have hs : (X^3 + X^2 + X : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
      have hr : (1 : (ZMod 2)[X]).natDegree = 0 := by compute_degree!
      rw [hs, hr]
      decide
    · intro h
      have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
      norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one] at e
  · simp only [C_1, one_mul]
    apply no_low_divisor (q := (X^3 + X + 1)) (r := (X^2))
    · monicity!
    · have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [← C_ofNat 2, show (2 : ZMod 2) = 0 by decide, map_zero]
      unfold qmod2
      linear_combination h2 * (-X^4 - X^3 - X^2 - X)
    · apply degree_lt_degree
      have hs : (X^3 + X^2 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
      have hr : (X^2 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
      rw [hs, hr]
      decide
    · intro h
      have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 2) h
      norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one] at e

private theorem qmod2_irreducible : Irreducible qmod2 := by
  have hmon : qmod2.Monic := by unfold qmod2; monicity!
  have hdeg : qmod2.natDegree = 6 := by unfold qmod2; compute_degree!
  have hne : qmod2 ≠ 1 := by intro h; rw [h, natDegree_one] at hdeg; omega
  rw [hmon.irreducible_iff_lt_natDegree_lt hne]
  intro p hp hpd hdiv
  rw [hdeg, Finset.mem_Ioc] at hpd
  obtain ⟨r, hr⟩ := hdiv
  have hrm : r.Monic := hp.of_mul_monic_left (hr ▸ hmon)
  have hrd : 6 = p.natDegree + r.natDegree := by
    rw [← hdeg, hr, natDegree_mul hp.ne_zero hrm.ne_zero]
  have hd : p.natDegree = 1 ∨ p.natDegree = 2 ∨ p.natDegree = 3 := by omega
  rcases hd with hd | hd | hd
  · obtain ⟨a, ha⟩ := isMonicOfDegree_one_iff.mp ⟨hd, hp⟩
    have he := congrArg (Polynomial.eval (-a)) hr
    rw [ha] at he
    have ha0 : (-a : ZMod 2) + a = 0 := neg_add_cancel a
    exact qmod2_no_linear (-a) (by simpa only [eval_mul, eval_add, eval_X, eval_C, ha0, zero_mul] using he)
  · obtain ⟨a,b,hp'⟩ := isMonicOfDegree_two_iff.mp ⟨hd,hp⟩
    have hrem := (modByMonic_eq_zero_iff_dvd hp).mpr (show p ∣ qmod2 from ⟨r,hr⟩)
    rw [hp'] at hrem
    exact qmod2_no_quadratic a b hrem
  · have hp3 : p.coeff 3 = 1 := by rw [← hd, coeff_natDegree, hp.leadingCoeff]
    have hp' : p = X^3 + C (p.coeff 2)*X^2 + C (p.coeff 1)*X + C (p.coeff 0) := by
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow, hd]
      simp [Finset.sum_range_succ, hp3]
      ring
    have hrem := (modByMonic_eq_zero_iff_dvd hp).mpr (show p ∣ qmod2 from ⟨r,hr⟩)
    rw [hp'] at hrem
    exact qmod2_no_cubic _ _ _ hrem

private theorem q10_int_primitive : (Q10 : ℤ[X]).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have hc2 := (C_dvd_iff_dvd_coeff r (Q10 : ℤ[X])).mp hr 4
  have hc3 := (C_dvd_iff_dvd_coeff r (Q10 : ℤ[X])).mp hr 6
  have h2 : (Q10 : ℤ[X]).coeff 4 = 2 := by
    norm_num [Q10, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]
  have h3 : (Q10 : ℤ[X]).coeff 6 = 3 := by
    norm_num [Q10, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]
  rw [h2] at hc2
  rw [h3] at hc3
  exact isUnit_of_dvd_unit (by simpa using dvd_sub hc3 hc2) isUnit_one

private theorem q10_int_irreducible : Irreducible (Q10 : ℤ[X]) := by
  let φ : ℤ →+* ZMod 2 := Int.castRingHom _
  have hm : (Q10 : ℤ[X]).map φ = qmod2 := by
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      rw [← C_ofNat 2, show (2 : ZMod 2) = 0 by decide, map_zero]
    simp [Q10, qmod2, φ]
    linear_combination h2 * (X^6 + 4*X^5 + X^4 - 6*X^3 + X^2 + 5*X - 3)
  have hirr : Irreducible ((Q10 : ℤ[X]).map φ) := hm ▸ qmod2_irreducible
  have hlc : (Q10 : ℤ[X]).leadingCoeff = 3 := by
    have hn : (Q10 : ℤ[X]).natDegree = 6 := by unfold Q10; compute_degree!
    rw [← coeff_natDegree, hn]
    norm_num [Q10, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]
  have hlead : φ ((Q10 : ℤ[X]).leadingCoeff) ≠ 0 := by rw [hlc]; decide
  refine ⟨hirr.not_isUnit ∘ IsUnit.map (mapRingHom φ), fun a b hab => ?_⟩
  have hmul : (Q10 : ℤ[X]).map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
  have hcoeff : φ a.leadingCoeff * φ b.leadingCoeff ≠ 0 := by
    rwa [← map_mul, ← leadingCoeff_mul, ← hab]
  have unit_of_map (p : ℤ[X]) (hd : p ∣ (Q10 : ℤ[X]))
      (hl : φ p.leadingCoeff ≠ 0) (hu : IsUnit (p.map φ)) : IsUnit p := by
    have hdeg := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_map_eq_iff.mpr (Or.inl hl)] at hdeg
    rw [eq_C_of_natDegree_eq_zero hdeg] at hd ⊢
    exact isUnit_C.mpr (isPrimitive_iff_isUnit_of_C_dvd.mp q10_int_primitive _ hd)
  obtain ha | hb := hirr.isUnit_or_isUnit hmul
  · exact Or.inl (unit_of_map a ⟨b, hab⟩ (left_ne_zero_of_mul hcoeff) ha)
  · exact Or.inr (unit_of_map b ⟨a, hab.trans (mul_comm a b)⟩ (right_ne_zero_of_mul hcoeff) hb)

theorem q10_irreducible : Irreducible (Q10 : ℚ[X]) := by
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast q10_int_primitive).mp q10_int_irreducible
  simpa [Q10] using h


theorem q10_half_nonzero (a : ℤ) :
    ((Q10 : ℤ[X]).map (algebraMap ℤ ℂ)).eval ((a : ℂ) / 2) ≠ 0 := by
  intro h
  let z : ℂ := (a : ℂ) / 2
  have hQ : (Q10 : ℚ[X]).aeval z = 0 := by
    simp only [Q10, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat,
      map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X] at h ⊢
    exact h
  have hlin : (X - C ((a : ℚ) / 2)).aeval z = 0 := by
    simp [z]
  have hd := (q10_irreducible.dvd_iff_aeval_eq_zero hQ).mp hlin
  have hdeg := natDegree_le_of_dvd hd (X_sub_C_ne_zero ((a:ℚ)/2))
  have h4 : (Q10 : ℚ[X]).natDegree = 6 := by unfold Q10; compute_degree!
  rw [h4, natDegree_X_sub_C] at hdeg
  omega

end FaulhaberTenSextic

open OMA.S_mse_5049175 Polynomial Finset

namespace FaulhaberTenSextic

private def blockValue (k : ℕ) : ℚ :=
  let x : ℚ := k
  3*x^6 + 9*x^5 + 2*x^4 - 11*x^3 + 3*x^2 + 10*x - 5

private theorem eval_sextic (k : ℕ) : (Q10 : ℚ[X]).eval (k : ℚ) = blockValue k := by
  simp [Q10, blockValue]

private theorem block_ne_zero (k : ℕ) : blockValue k ≠ 0 := by
  cases k with
  | zero => norm_num [blockValue]
  | succ k =>
    let x : ℚ := (k:ℚ) + 1
    have hx : 1 ≤ x := by dsimp [x]; linarith [show (0 : ℚ) ≤ k by positivity]
    have hs : 0 ≤ x^2 + x - 2 := by nlinarith [sq_nonneg (x-1)]
    have eq : blockValue (k+1) =
        3*(x^2+x-2)^3 + 11*(x^2+x-2)^2 + 18*(x^2+x-2) + 11 := by
      simp only [blockValue, Nat.cast_add, Nat.cast_one, x]
      ring
    rw [eq]
    exact ne_of_gt (by positivity)

private def witness := FaulhaberFiniteCertificate.witness blockValue

set_option maxHeartbeats 4000000 in
private theorem check_11_22 (m : ℕ) (lo : 11 ≤ m) (hi : m ≤ 22) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_23_34 (m : ℕ) (lo : 23 ≤ m) (hi : m ≤ 34) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_35_46 (m : ℕ) (lo : 35 ≤ m) (hi : m ≤ 46) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_47_58 (m : ℕ) (lo : 47 ≤ m) (hi : m ≤ 58) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_59_70 (m : ℕ) (lo : 59 ≤ m) (hi : m ≤ 70) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_71_82 (m : ℕ) (lo : 71 ≤ m) (hi : m ≤ 82) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_83_94 (m : ℕ) (lo : 83 ≤ m) (hi : m ≤ 94) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_95_106 (m : ℕ) (lo : 95 ≤ m) (hi : m ≤ 106) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_107_118 (m : ℕ) (lo : 107 ≤ m) (hi : m ≤ 118) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_119_130 (m : ℕ) (lo : 119 ≤ m) (hi : m ≤ 130) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_131_142 (m : ℕ) (lo : 131 ≤ m) (hi : m ≤ 142) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_143_154 (m : ℕ) (lo : 143 ≤ m) (hi : m ≤ 154) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_155_166 (m : ℕ) (lo : 155 ≤ m) (hi : m ≤ 166) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_167_178 (m : ℕ) (lo : 167 ≤ m) (hi : m ≤ 178) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_179_190 (m : ℕ) (lo : 179 ≤ m) (hi : m ≤ 190) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_191_202 (m : ℕ) (lo : 191 ≤ m) (hi : m ≤ 202) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_203_214 (m : ℕ) (lo : 203 ≤ m) (hi : m ≤ 214) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_215_226 (m : ℕ) (lo : 215 ≤ m) (hi : m ≤ 226) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_227_238 (m : ℕ) (lo : 227 ≤ m) (hi : m ≤ 238) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_239_250 (m : ℕ) (lo : 239 ≤ m) (hi : m ≤ 250) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_251_252 (m : ℕ) (lo : 251 ≤ m) (hi : m ≤ 252) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

/-- The tenth Faulhaber sextic divides none of the power sums of indices 11 through 252. -/
theorem finite_no_sextic (m : ℕ) (lo : 11 ≤ m) (hi : m ≤ 252) : ¬ (Q10 : ℚ[X]) ∣ f m := by
  apply FaulhaberFiniteCertificate.not_dvd_of_witness _ blockValue eval_sextic block_ne_zero
  by_cases h : m ≤ 22
  · exact check_11_22 m (by omega) h
  by_cases h : m ≤ 34
  · exact check_23_34 m (by omega) h
  by_cases h : m ≤ 46
  · exact check_35_46 m (by omega) h
  by_cases h : m ≤ 58
  · exact check_47_58 m (by omega) h
  by_cases h : m ≤ 70
  · exact check_59_70 m (by omega) h
  by_cases h : m ≤ 82
  · exact check_71_82 m (by omega) h
  by_cases h : m ≤ 94
  · exact check_83_94 m (by omega) h
  by_cases h : m ≤ 106
  · exact check_95_106 m (by omega) h
  by_cases h : m ≤ 118
  · exact check_107_118 m (by omega) h
  by_cases h : m ≤ 130
  · exact check_119_130 m (by omega) h
  by_cases h : m ≤ 142
  · exact check_131_142 m (by omega) h
  by_cases h : m ≤ 154
  · exact check_143_154 m (by omega) h
  by_cases h : m ≤ 166
  · exact check_155_166 m (by omega) h
  by_cases h : m ≤ 178
  · exact check_167_178 m (by omega) h
  by_cases h : m ≤ 190
  · exact check_179_190 m (by omega) h
  by_cases h : m ≤ 202
  · exact check_191_202 m (by omega) h
  by_cases h : m ≤ 214
  · exact check_203_214 m (by omega) h
  by_cases h : m ≤ 226
  · exact check_215_226 m (by omega) h
  by_cases h : m ≤ 238
  · exact check_227_238 m (by omega) h
  by_cases h : m ≤ 250
  · exact check_239_250 m (by omega) h
  exact check_251_252 m (by omega) hi

end FaulhaberTenSextic

open Polynomial OMA.S_mse_5049175
open FaulhaberExplicitRadius FaulhaberExplicitCriterion

namespace FaulhaberTenSextic

private theorem q10_degree : (Q10 : ℤ[X]).natDegree = 6 := by
  unfold Q10
  compute_degree!

private theorem q10_leading_abs : (Q10 : ℤ[X]).leadingCoeff.natAbs = 3 := by
  rw [← coeff_natDegree, q10_degree]
  norm_num [Q10, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]

private theorem q10_sup :
    (Finset.range (Q10 : ℤ[X]).natDegree).sup (fun i => ((Q10 : ℤ[X]).coeff i).natAbs) = 11 := by
  have hc : ((Q10 : ℤ[X]).coeff 3).natAbs = 11 := by
    norm_num [Q10, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    rw [q10_degree, Finset.mem_range] at hi
    interval_cases i <;>
      norm_num [Q10, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]
  · rw [← hc]
    exact Finset.le_sup (f := fun i => ((Q10 : ℤ[X]).coeff i).natAbs)
      (by rw [q10_degree, Finset.mem_range]; decide)

theorem q10_indexCutoff : indexCutoff (Q10 : ℤ[X]) = 254 := by
  rw [indexCutoff, separationDenominator, radius, q10_sup, q10_degree, q10_leading_abs]
  decide +kernel

private theorem q10_int_ne_zero : (Q10 : ℤ[X]) ≠ 0 := by
  intro h
  have hd := q10_degree
  rw [h, natDegree_zero] at hd
  omega

private theorem q10_int_root {z : ℂ}
    (h : (Q10 : ℚ[X]).aeval z = 0) : ((Q10 : ℤ[X]).map (algebraMap ℤ ℂ)).eval z = 0 := by
  simp only [Q10, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat,
    map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X] at h ⊢
  exact h

/-- Roots in the sextic factor of the tenth sum cannot occur in any sum of powers of index
above ten. -/
theorem no_sextic_common_root (err : BernoulliRootError) {m : ℕ} (hm : 10 < m)
    {z : ℂ} (hq : (Q10 : ℚ[X]).aeval z = 0) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  by_cases h : m ≤ 252
  · intro hroot
    apply finite_no_sextic m (by omega) h
    apply (q10_irreducible.dvd_iff_aeval_eq_zero hq).mp
    simpa only [Polynomial.aeval_def, ← Polynomial.eval_map] using hroot
  · apply power_sum_ne err q10_int_ne_zero q10_half_nonzero (q10_int_root hq)
    rw [q10_indexCutoff]
    omega

/-- The tenth power sum has the standard roots and the two indicated factors. -/
theorem f_ten_factor :
    f 10 = C (1 / 66) * (X * (X + 1) * (2*X + 1) * (X^2 + X - 1) * Q10) := by
  have h3 : _root_.bernoulli 3 = 0 := by decide +kernel
  have h4 : _root_.bernoulli 4 = -1 / 30 := by decide +kernel
  have h5 : _root_.bernoulli 5 = 0 := by decide +kernel
  have h6 : _root_.bernoulli 6 = 1 / 42 := by decide +kernel
  have h7 : _root_.bernoulli 7 = 0 := by decide +kernel
  have h8 : _root_.bernoulli 8 = -1 / 30 := by decide +kernel
  have h9 : _root_.bernoulli 9 = 0 := by decide +kernel
  have h10 : _root_.bernoulli 10 = 5 / 66 := by decide +kernel
  have h11 : _root_.bernoulli 11 = 0 := by decide +kernel
  apply Polynomial.funext
  intro x
  norm_num [f, Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Polynomial.bernoulli_eval_zero, Polynomial.bernoulli,
    Finset.sum_range_succ, h3, h4, h5, h6, h7, h8, h9, h10, h11, Nat.choose, Q10]
  ring
end FaulhaberTenSextic

open Polynomial OMA.S_mse_5049175
namespace FaulhaberNineTen

/-- Beyond the exceptional pair, all later partners of the ninth and tenth powers
have only the standard common roots. -/
theorem no_later_common (err : FaulhaberExplicitCriterion.BernoulliRootError)
    {n m : ℕ} (hn : n = 9 ∨ n = 10) (hm : 10 < m) {z : ℂ}
    (hnz : ((f n).map (algebraMap ℚ ℂ)).IsRoot z)
    (h0 : z ≠ 0) (h1 : z ≠ -1) (hhalf : z ≠ -(1:ℂ)/2) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  by_cases hg : (FaulhaberGoldenFactor.Q : ℚ[X]).aeval z = 0
  · exact FaulhaberGoldenFactor.excludes_later err hm hg
  have hgold : z^2 + z - 1 ≠ 0 := by simpa [FaulhaberGoldenFactor.Q] using hg
  have hplus : z + 1 ≠ 0 := fun e => h1 (by linear_combination e)
  have htwice : 2*z + 1 ≠ 0 := fun e => hhalf (by linear_combination e/2)
  have he : (f n).aeval z = 0 := by
    simpa only [Polynomial.IsRoot, Polynomial.aeval_def, ← Polynomial.eval_map] using hnz
  rcases hn with rfl | rfl
  · apply FaulhaberNineQuartic.no_quartic_common_root err hm
    rw [FaulhaberNineQuartic.f_nine_factor] at he
    simpa [h0, hplus, hgold] using he
  · apply FaulhaberTenSextic.no_sextic_common_root err hm
    rw [FaulhaberTenSextic.f_ten_factor] at he
    simpa [map_ofNat, h0, hplus, htwice, hgold] using he

end FaulhaberNineTen

open Polynomial
namespace FaulhaberExact

/-- Dense rational coefficients, with the leading coefficient first. -/
noncomputable def decode : List ℚ → ℚ[X]
  | [] => 0
  | c :: t => C c * X ^ t.length + decode t

def trim : List ℚ → List ℚ
  | [] => []
  | c :: t => if c = 0 then trim t else c :: t

private theorem trim_spec (l : List ℚ) : decode (trim l) = decode l ∧
    (trim l).length ≤ l.length ∧ (∀ c t, trim l = c :: t → c ≠ 0) := by
  induction l with
  | nil => simp [trim, decode]
  | cons a l ih =>
    by_cases h : a = 0
    · subst a
      simpa [trim,decode] using And.intro ih.1 (And.intro (Nat.le_succ_of_le ih.2.1) ih.2.2)
    · simp [trim,h]

private theorem appendZeros (v : List ℚ) (d : ℕ) :
    decode (v ++ List.replicate d 0) = decode v * X^d := by
  induction v with
  | nil =>
    simp only [List.nil_append, decode, zero_mul]
    induction d with
    | zero => rfl
    | succ d ih => simp [List.replicate_succ, decode, ih]
  | cons a v ih =>
    simp [decode,ih,pow_add]
    ring

/-- Subtract a scalar multiple of a same-length coefficient vector. -/
def subtractMultiple (q : ℚ) : List ℚ → List ℚ → List ℚ
  | a :: s, b :: t => (a-q*b) :: subtractMultiple q s t
  | _, _ => []

private theorem sub_spec (q : ℚ) (s t : List ℚ) (h : s.length = t.length) :
    (subtractMultiple q s t).length = s.length ∧
    decode (subtractMultiple q s t) = decode s - C q * decode t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [subtractMultiple,decode]
  | cons a s ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      have h' : s.length = t.length := by simpa using h
      obtain ⟨hl,hd⟩ := ih t h'
      simp [subtractMultiple,decode,hl,hd,h']
      ring

def reduceStep (a b : ℚ) (s t : List ℚ) : List ℚ :=
  subtractMultiple (a/b) s (t ++ List.replicate (s.length-t.length) 0)

private theorem step_spec {a b : ℚ} (hb : b ≠ 0) {s t : List ℚ} (ht : t.length ≤ s.length) :
    (reduceStep a b s t).length = s.length ∧
    decode (a::s) = decode (reduceStep a b s t) + (C (a/b) * X^(s.length-t.length)) * decode (b::t) := by
  have hl : s.length = (t ++ List.replicate (s.length-t.length) (0:ℚ)).length := by simp; omega
  obtain ⟨hlen,hd⟩ := sub_spec (a/b) s _ hl
  refine ⟨hlen, ?_⟩
  rw [reduceStep,hd,appendZeros,decode,decode]
  have hx : (X : ℚ[X])^s.length = X^t.length * X^(s.length-t.length) := by
    rw [← pow_add]; congr 1; omega
  rw [hx]
  have hc : C (a/b) * C b = (C a : ℚ[X]) := by rw [← map_mul, div_mul_cancel₀ _ hb]
  linear_combination -(X^t.length * X^(s.length-t.length))*hc

/-- Division with a nonzero leading coefficient, retaining any leading zeros of the remainder. -/
def remainder (b : ℚ) (t : List ℚ) : ℕ → List ℚ → List ℚ
  | 0, s => s
  | _+1, [] => []
  | k+1, a::s =>
    if t.length ≤ s.length then remainder b t k (reduceStep a b s t) else a::s

private theorem remainder_spec (b : ℚ) (hb : b ≠ 0) (t : List ℚ) (k : ℕ) (l : List ℚ) (hk : l.length ≤ k) :
    (remainder b t k l).length ≤ t.length ∧
    ∃ q : ℚ[X], decode l = decode (remainder b t k l) + q * decode (b::t) := by
  induction k generalizing l with
  | zero =>
    have : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l
    exact ⟨Nat.zero_le _,0, by simp [remainder]⟩
  | succ k ih =>
    cases l with
    | nil => exact ⟨Nat.zero_le _,0, by simp [remainder]⟩
    | cons a s =>
      by_cases h : t.length ≤ s.length
      · have hs := step_spec (a:=a) hb h
        have hk' : (reduceStep a b s t).length ≤ k := by simp only [List.length_cons] at hk; omega
        obtain ⟨hl,q,he⟩ := ih (reduceStep a b s t) hk'
        simp only [remainder, if_pos h]
        refine ⟨hl, q + C (a/b)*X^(s.length-t.length), ?_⟩
        rw [hs.2, he]; ring
      · simp only [remainder, if_neg h, List.length_cons]
        exact ⟨by omega,0,by simp⟩

/-- Euclid's algorithm with fuel supplied by the smaller coefficient vector. -/
def gcdList : ℕ → List ℚ → List ℚ → List ℚ
  | 0, a, _ => trim a
  | k+1, a, b =>
    match trim b with
    | [] => trim a
    | h :: t => gcdList k (h::t) (remainder h t a.length a)

set_option maxHeartbeats 800000 in
private theorem associated_gcdList (k : ℕ) (a b : List ℚ) (hk : b.length ≤ k) :
    Associated (decode (gcdList k a b)) (gcd (decode a) (decode b)) := by
  induction k generalizing a b with
  | zero =>
    have e : b = [] := List.length_eq_zero_iff.mp (by omega)
    subst b
    simp only [gcdList, (trim_spec a).1, decode]
    exact associated_gcd_left_iff.mpr (dvd_zero _)
  | succ k ih =>
    rw [gcdList]
    split
    next e =>
      have hb : decode b = 0 := by rw [← (trim_spec b).1,e]; rfl
      rw [(trim_spec a).1,hb]
      exact associated_gcd_left_iff.mpr (dvd_zero _)
    next h t e =>
      have hlen := (trim_spec b).2.1
      rw [e,List.length_cons] at hlen
      have hb : decode (h::t) = decode b := by rw [← e,(trim_spec b).1]
      obtain ⟨hr,q,eqr⟩ := remainder_spec h ((trim_spec b).2.2 h t e) t a.length a (by rfl)
      apply (ih _ _ (hr.trans (by omega))).trans
      rw [← dvd_dvd_iff_associated]
      constructor
      · apply GCDMonoid.dvd_gcd
        · rw [eqr]
          exact dvd_add (gcd_dvd_right _ _) (dvd_mul_of_dvd_right (gcd_dvd_left _ _) _)
        · rw [← hb]; exact gcd_dvd_left _ _
      · apply GCDMonoid.dvd_gcd
        · rw [hb]; exact gcd_dvd_right _ _
        · have hr' : decode (remainder h t a.length a) = decode a - q * decode b := by
            rw [eqr, hb]; ring
          rw [hr']
          exact dvd_sub (gcd_dvd_left _ _) (dvd_mul_of_dvd_right (gcd_dvd_right _ _) _)

theorem exactGCD (a b : List ℚ) :
    Associated (decode (gcdList b.length a b)) (gcd (decode a) (decode b)) :=
  associated_gcdList _ _ _ le_rfl

private theorem coeff_above (l : List ℚ) (i : ℕ) (h : l.length ≤ i) : (decode l).coeff i = 0 := by
  induction l with
  | nil => simp [decode]
  | cons a t ih =>
    have hn : t.length ≠ i := by simp only [List.length_cons] at h; omega
    have hi : t.length ≤ i := by simp only [List.length_cons] at h; omega
    simp [decode,coeff_C_mul,coeff_X_pow,Ne.symm hn,ih hi]

private theorem head_coeff (a : ℚ) (t : List ℚ) : (decode (a::t)).coeff t.length = a := by
  simp [decode,coeff_C_mul,coeff_X_pow,coeff_above t t.length le_rfl]

private theorem trim_nil_iff (l : List ℚ) : trim l = [] ↔ decode l = 0 := by
  constructor
  · intro h; rw [← (trim_spec l).1,h]; rfl
  · intro h
    cases e : trim l with
    | nil => rfl
    | cons a t =>
      exfalso
      have he : decode (a::t) = 0 := by rw [← e,(trim_spec l).1,h]
      apply (trim_spec l).2.2 a t e
      simpa [head_coeff] using congrArg (fun p : ℚ[X] => p.coeff t.length) he

/-- Test divisibility by exact rational polynomial division. -/
def dividesList (d l : List ℚ) : Bool :=
  match trim d with
  | [] => (trim l).isEmpty
  | a::t => (trim (remainder a t l.length l)).isEmpty

theorem dividesList_iff (d l : List ℚ) : dividesList d l = true ↔ decode d ∣ decode l := by
  rw [dividesList]
  split
  next e =>
    rw [(trim_nil_iff d).mp e,zero_dvd_iff]
    simpa only [List.isEmpty_iff] using trim_nil_iff l
  next a t e =>
    have ha := (trim_spec d).2.2 a t e
    have ed : decode d = decode (a::t) := by rw [← e,(trim_spec d).1]
    let r := remainder a t l.length l
    obtain ⟨hr,q,hq⟩ := remainder_spec a ha t _ l le_rfl
    change r.length ≤ t.length at hr
    change decode l = decode r + q * decode (a::t) at hq
    change (trim r).isEmpty = true ↔ _
    rw [List.isEmpty_iff, trim_nil_iff, ed]
    constructor
    · intro he
      rw [hq,he,zero_add]
      exact dvd_mul_left _ _
    · intro hd
      by_contra hn
      have hrem : decode (a::t) ∣ decode r := by
        have he : decode r = decode l - q * decode (a::t) := by rw [hq]; ring
        rw [he]
        exact dvd_sub hd (dvd_mul_left _ _)
      have h1 := natDegree_le_of_dvd hrem hn
      have hl : t.length ≤ (decode (a::t)).natDegree :=
        le_natDegree_of_ne_zero (by rwa [head_coeff])
      have hi : (decode r).natDegree < r.length := by
        by_contra! h
        have hz := coeff_above r (decode r).natDegree h
        rw [coeff_natDegree] at hz
        exact (leadingCoeff_ne_zero.mpr hn) hz
      omega

end FaulhaberExact

open Polynomial Finset OMA.S_mse_5049175
namespace FaulhaberExact

/-- The positive-sign Bernoulli numbers up to a given index, retaining previous values. -/
def bernoulliTable : ℕ → List ℚ
  | 0 => []
  | n+1 =>
    let v := bernoulliTable n
    v ++ [1 - ∑ j ∈ range n, ((Nat.fast_choose n j : ℚ) / (n-j+1)) * v.getD j 0]

private theorem table_spec (n : ℕ) :
    (bernoulliTable n).length = n ∧ ∀ j < n, (bernoulliTable n).getD j 0 = bernoulli' j := by
  induction n with
  | zero => simp [bernoulliTable]
  | succ n ih =>
    simp only [bernoulliTable, List.length_append, ih.1,List.length_cons,List.length_nil,zero_add]
    refine ⟨trivial,?_⟩
    intro j hj
    by_cases h : j < n
    · rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega : j < (bernoulliTable n).length)]
      exact ih.2 j h
    · have hjn : j = n := by omega
      subst j
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : (bernoulliTable n).length ≤ n),ih.1,Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      rw [bernoulli'_def]
      congr 1
      exact sum_congr rfl (fun i hi => by rw [ih.2 i (mem_range.mp hi)]; simp only [Nat.fast_choose, ← Nat.choose_eq_descFactorial_div_factorial])

private def scalar (bs : List ℚ) (n j : ℕ) : ℚ :=
  bs.getD j 0 * Nat.fast_choose (n+1) j / ((n:ℚ)+1)

/-- Descending coefficients of the power sum, followed by its zero constant term. -/
def row (n : ℕ) : List ℚ :=
  let bs := bernoulliTable (n+1)
  (List.range (n+1)).map (scalar bs n) ++ [0]

private theorem decode_append (l : List ℚ) (v : ℚ) :
    decode (l ++ [v]) = decode l * X + C v := by
  induction l with
  | nil => simp [decode]
  | cons a l ih =>
    simp [decode,ih,pow_succ]; ring

private theorem natural_eval (n k : ℕ) (hn : 0 < n) :
    (f n).eval (k:ℚ) = ∑ i ∈ Ico 1 (k+1), (i:ℚ)^n := by
  have e := sum_range_pow_eq_bernoulli_sub (k+1) n
  push_cast at e
  have hn' : n ≠ 0 := by omega
  rw [sum_Ico_eq_sub _ (by omega : 1 ≤ k+1)]
  simp only [sum_range_one, Nat.cast_zero, zero_pow hn', sub_zero]
  simp only [f,smul_eq_C_mul,eval_mul,eval_C,eval_sub,eval_comp,eval_add,eval_X,eval_one,bernoulli_eval_zero]
  rw [← e]
  field_simp

private theorem eval_coeffs (coeffs : ℕ → ℚ) (k : ℕ) (x : ℚ) :
    (decode (((List.range k).map coeffs) ++ [0])).eval x =
      ∑ i ∈ range k, coeffs i * x^(k-i) := by
  induction k with
  | zero => simp [decode]
  | succ k ih =>
    have shift (i : ℕ) (hi : i ∈ range k) :
        coeffs i * x ^ (k+1-i) = (coeffs i * x^(k-i)) * x := by
      rw [show k+1-i=(k-i)+1 by have := mem_range.mp hi; omega, pow_succ]; ring
    rw [List.range_succ,List.map_append,List.map_singleton,List.append_assoc]
    rw [show ((List.range k).map coeffs ++ ([coeffs k] ++ [0])) =
      (((List.range k).map coeffs ++ [coeffs k]) ++ [0]) by simp]
    rw [decode_append,decode_append,eval_add,eval_mul,eval_add,eval_mul,eval_X,eval_C,eval_C]
    have prev := ih
    rw [decode_append,eval_add,eval_mul,eval_X,eval_C,add_zero] at prev
    rw [sum_range_succ,sum_congr rfl shift,← sum_mul,← prev]
    simp; ring

theorem row_correct (n : ℕ) (hn : 0 < n) : decode (row n) = f n := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨k,rfl⟩
  change (decode (row n)).eval (k : ℚ) = (f n).eval (k : ℚ)
  rw [natural_eval n k hn, sum_Ico_pow, row,eval_coeffs]
  apply sum_congr rfl
  intro i hi
  rw [scalar,(table_spec (n+1)).2 i (mem_range.mp hi),Nat.fast_choose, ← Nat.choose_eq_descFactorial_div_factorial]
  ring

end FaulhaberExact

open Polynomial OMA.S_mse_5049175
namespace FaulhaberExact

def expectedIndex (n m : ℕ) : ℕ :=
  if Odd n ∧ Odd m then 3 else if Even n ∧ Even m then 2 else 1

/-- Checks the upper divisibility in the gcd conjecture by exact rational arithmetic. -/
def pairPasses (n m : ℕ) : Bool :=
  let a := row n
  let b := row m
  dividesList (gcdList a.length b a) (row (expectedIndex n m))

theorem pairPasses_iff (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    pairPasses n m = true ↔ gcd (f n) (f m) ∣ f (expectedIndex n m) := by
  have hp : 0 < expectedIndex n m := by
    unfold expectedIndex
    split_ifs <;> decide
  rw [pairPasses,dividesList_iff,row_correct _ hp]
  have same := exactGCD (row m) (row n)
  rw [row_correct m hm,row_correct n hn,gcd_comm] at same
  exact same.dvd_iff_dvd_left

def eligiblePair (n m : ℕ) : Prop :=
  1 < m ∧ n ≠ m ∧ ¬ (n = 9 ∧ m = 10) ∧ ¬ (n = 10 ∧ m = 9)

instance (n m : ℕ) : Decidable (eligiblePair n m) := by unfold eligiblePair; infer_instance

/-- Return the first exceptional partner, if one exists anywhere on this row. -/
def firstException (n : ℕ) : Option ℕ :=
  (List.range (FaulhaberDegreeBound.degreeCutoff n)).find? fun m =>
    decide (eligiblePair n m) && !pairPasses n m

private theorem tail_dvd (n m : ℕ) (hn : 1 < n) (hm : 1 < m)
    (hfar : FaulhaberDegreeBound.degreeCutoff n ≤ m+1) :
    gcd (f n) (f m) ∣ f (expectedIndex n m) := by
  have h := FaulhaberComplexRootBridge.gcd_bound_of_complex_roots n m hn hm (by
    intro z h1 h2
    by_contra! hbad
    exact FaulhaberDegreeBound.no_common_root_above_degree_bound (by omega) hfar h1 hbad.1 hbad.2.1 hbad.2.2 h2)
  unfold expectedIndex
  split_ifs at * <;> assumption

/-- An empty answer certifies all infinitely many eligible partners of this exponent. -/
theorem firstException_none_iff (n : ℕ) (hn : 1 < n) :
    firstException n = none ↔ ∀ m, eligiblePair n m → gcd (f n) (f m) ∣ f (expectedIndex n m) := by
  rw [firstException,List.find?_eq_none]
  constructor
  · intro h m hm
    have hm' := hm.1
    by_cases hsmall : m < FaulhaberDegreeBound.degreeCutoff n
    · have e := h m (List.mem_range.mpr hsmall)
      exact (pairPasses_iff n m (by omega) (by omega)).mp (by simpa [hm] using e)
    · exact tail_dvd n m hn hm' (by omega)
  · intro h m _
    by_cases hm : eligiblePair n m
    · have pass := (pairPasses_iff n m (by omega) (by have := hm.1; omega)).mpr (h m hm)
      simp [pass]
    · simp [hm]

/-- A returned index is an actual counterexample. -/
theorem firstException_some_sound {n m : ℕ} (hn : 1 < n) (h : firstException n = some m) :
    eligiblePair n m ∧ ¬ gcd (f n) (f m) ∣ f (expectedIndex n m) := by
  have pass := List.find?_some h
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at pass
  refine ⟨pass.1, ?_⟩
  intro hg
  have htrue := (pairPasses_iff n m (by omega) (by have := pass.1.1; omega)).mpr hg
  simp [htrue] at pass
end FaulhaberExact

open Polynomial

namespace FaulhaberModularList

variable {K : Type*} [CommRing K]

/-- Coefficients in ascending order. Trailing zeros are permitted. -/
noncomputable def toPoly : List K → K[X]
  | [] => 0
  | a :: as => C a + X * toPoly as

def plus : List K → List K → List K
  | [], ys => ys
  | xs, [] => xs
  | a :: as, b :: bs => (a+b) :: plus as bs

def scale (a : K) : List K → List K := List.map (a * ·)

def times : List K → List K → List K
  | [], _ => []
  | a :: as, bs => plus (scale a bs) (0 :: times as bs)

def evalAt (x : K) : List K → K
  | [] => 0
  | a :: as => a + x * evalAt x as

/-- Equality of coefficient lists up to trailing zeros. -/
def agrees [DecidableEq K] : List K → List K → Bool
  | [], ys => ys.all (· == 0)
  | xs, [] => xs.all (· == 0)
  | a :: as, b :: bs => (a == b) && agrees as bs

theorem toPoly_plus (xs ys : List K) :
    toPoly (plus xs ys) = toPoly xs + toPoly ys := by
  induction xs generalizing ys with
  | nil => simp [plus, toPoly]
  | cons a as ih =>
    cases ys with
    | nil => simp [plus, toPoly]
    | cons b bs => simp only [plus, toPoly, map_add, ih]; ring

theorem toPoly_scale (a : K) (xs : List K) :
    toPoly (scale a xs) = C a * toPoly xs := by
  induction xs with
  | nil => simp [scale, toPoly]
  | cons b bs ih =>
    simp only [scale, List.map_cons, toPoly] at ih ⊢
    rw [map_mul, ih]
    ring

theorem toPoly_times (xs ys : List K) :
    toPoly (times xs ys) = toPoly xs * toPoly ys := by
  induction xs with
  | nil => simp [times, toPoly]
  | cons a as ih =>
    simp only [times, toPoly_plus, toPoly_scale, toPoly, map_zero, zero_add, ih]
    ring

theorem eval_toPoly (a : K) (xs : List K) :
    (toPoly xs).eval a = evalAt a xs := by
  induction xs with
  | nil => simp [toPoly, evalAt]
  | cons b bs ih => simp [toPoly, evalAt, ih]

private theorem toPoly_all_zero [DecidableEq K] (xs : List K)
    (h : xs.all (· == 0) = true) : toPoly xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have hand : a = 0 ∧ as.all (· == 0) = true := by simpa using h
    simp [toPoly, hand.1, ih hand.2]

theorem toPoly_of_agrees [DecidableEq K] (xs ys : List K) (h : agrees xs ys = true) :
    toPoly xs = toPoly ys := by
  induction xs generalizing ys with
  | nil => exact (toPoly_all_zero ys h).symm
  | cons a as ih =>
    cases ys with
    | nil => exact toPoly_all_zero (a :: as) h
    | cons b bs =>
      have hand : a = b ∧ agrees as bs = true := by simpa [agrees] using h
      simp only [toPoly, hand.1, ih bs hand.2]

theorem degree_toPoly (xs : List K) : (toPoly xs).natDegree ≤ xs.length - 1 := by
  induction xs with
  | nil => simp [toPoly]
  | cons a as ih =>
    cases as with
    | nil => simp [toPoly]
    | cons b bs =>
      apply (natDegree_add_le _ _).trans
      rw [natDegree_C]
      apply max_le (Nat.zero_le _)
      have hX : (X : K[X]).natDegree ≤ 1 := natDegree_X_le
      exact natDegree_mul_le.trans (by simp only [List.length_cons] at ih ⊢; omega)

/-- Soundness of an explicit finite-field Bézout identity on coefficient lists. -/
theorem coprime_of_bezout [DecidableEq K] (xs ys left right : List K)
    (h : agrees (plus (times left xs) (times right ys)) [1] = true) :
    IsCoprime (toPoly xs) (toPoly ys) := by
  have e := toPoly_of_agrees _ _ h
  simp only [toPoly_plus, toPoly_times, toPoly, mul_zero, add_zero, C_1] at e
  exact ⟨toPoly left, toPoly right, e⟩

/-- The Euclidean remainder can stand in for a long second polynomial. -/
theorem coprime_of_remainder [DecidableEq K] (xs ys q r left right : List K)
    (division : agrees ys (plus (times q xs) r) = true)
    (bezout : agrees (plus (times left xs) (times right r)) [1] = true) :
    IsCoprime (toPoly xs) (toPoly ys) := by
  have he := toPoly_of_agrees _ _ division
  rw [toPoly_plus, toPoly_times] at he
  obtain ⟨s, t, h⟩ := coprime_of_bezout xs r left right bezout
  refine ⟨s - t * toPoly q, t, ?_⟩
  rw [he]
  linear_combination h


end FaulhaberModularList

open Polynomial OMA.S_mse_5049175
namespace FaulhaberEleven
noncomputable def Q {R : Type*} [Ring R] : R[X] :=
  2*X^8 + 8*X^7 + 4*X^6 - 16*X^5 - 5*X^4 + 26*X^3 - 3*X^2 - 20*X + 10

theorem factor_eleven : f 11 =
    C (1 / 24) * (X^2 * (X + 1)^2 * Q) := by
  have h3 : _root_.bernoulli 3 = 0 := by decide +kernel
  have h4 : _root_.bernoulli 4 = -1 / 30 := by decide +kernel
  have h5 : _root_.bernoulli 5 = 0 := by decide +kernel
  have h6 : _root_.bernoulli 6 = 1 / 42 := by decide +kernel
  have h7 : _root_.bernoulli 7 = 0 := by decide +kernel
  have h8 : _root_.bernoulli 8 = -1 / 30 := by decide +kernel
  have h9 : _root_.bernoulli 9 = 0 := by decide +kernel
  have h10 : _root_.bernoulli 10 = 5 / 66 := by decide +kernel
  have h11 : _root_.bernoulli 11 = 0 := by decide +kernel
  have h12 : _root_.bernoulli 12 = -691 / 2730 := by decide +kernel
  apply Polynomial.funext
  intro x
  norm_num [f, Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Polynomial.bernoulli_eval_zero, Polynomial.bernoulli,
    Finset.sum_range_succ, h3, h4, h5, h6, h7, h8, h9, h10, h11,h12,Nat.choose,Q]
  ring



end FaulhaberEleven

open Polynomial OMA.S_mse_5049175
namespace FaulhaberTwelve
noncomputable def Q {R : Type*} [Ring R] : R[X] :=
  105*X^10 + 525*X^9 + 525*X^8 - 1050*X^7 - 1190*X^6 + 2310*X^5 +
    1420*X^4 - 3285*X^3 - 287*X^2 + 2073*X - 691

theorem factor_twelve : f 12 =
    C (1 / 2730) * (X * (X + 1) * (2*X+1) * Q) := by
  have h3 : _root_.bernoulli 3 = 0 := by decide +kernel
  have h4 : _root_.bernoulli 4 = -1 / 30 := by decide +kernel
  have h5 : _root_.bernoulli 5 = 0 := by decide +kernel
  have h6 : _root_.bernoulli 6 = 1 / 42 := by decide +kernel
  have h7 : _root_.bernoulli 7 = 0 := by decide +kernel
  have h8 : _root_.bernoulli 8 = -1 / 30 := by decide +kernel
  have h9 : _root_.bernoulli 9 = 0 := by decide +kernel
  have h10 : _root_.bernoulli 10 = 5 / 66 := by decide +kernel
  have h11 : _root_.bernoulli 11 = 0 := by decide +kernel
  have h12 : _root_.bernoulli 12 = -691 / 2730 := by decide +kernel
  have h13 : _root_.bernoulli 13 = 0 := by decide +kernel
  apply Polynomial.funext
  intro x
  norm_num [f, Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Polynomial.bernoulli_eval_zero, Polynomial.bernoulli,
    Finset.sum_range_succ, h3, h4, h5, h6, h7, h8, h9, h10, h11,h12,h13,Nat.choose,Q]
  ring



end FaulhaberTwelve

open Polynomial
open scoped nonZeroDivisors
namespace FaulhaberPadicSieve

private theorem eval_cast (P : ℤ[X]) {n : ℕ} (x : ℤ) :
    ((P.eval x : ℤ) : ZMod n) = (P.map (Int.castRingHom (ZMod n))).eval (x : ZMod n) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (Int.castRingHom (ZMod n)) x (p := P)).symm

theorem lift_step {p : ℕ} [Fact p.Prime] (Q : ℤ[X]) {j : ℕ} (hj : 0 < j)
    {x : ℤ} (hx : (p : ℤ)^j ∣ Q.eval x)
    (hd : ((Q.derivative.eval x : ℤ) : ZMod p) ≠ 0) :
    ∃ y : ℤ, x ≤ y ∧ y ≡ x [ZMOD (p : ℤ)^j] ∧
      (p : ℤ)^(j+1) ∣ Q.eval y ∧ ((Q.derivative.eval y : ℤ) : ZMod p) ≠ 0 := by
  obtain ⟨b, hb⟩ := hx
  let t : ZMod p := -(b : ZMod p) / ((Q.derivative.eval x : ℤ) : ZMod p)
  let d : ℤ := t.val
  have hcast : (d : ZMod p) = t := by simp [d]
  have hsolve : (p : ℤ) ∣ b + Q.derivative.eval x * d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hcast, show t = -(b : ZMod p) / ((Q.derivative.eval x : ℤ) : ZMod p) from rfl]
    field_simp [hd]
    simp
  have hjp : (p : ℤ) ∣ (p : ℤ)^j := dvd_pow_self _ (Nat.ne_of_gt hj)
  refine ⟨x + d * (p : ℤ)^j, ?_, ?_, ?_, ?_⟩
  · exact le_add_of_nonneg_right (by positivity)
  · apply Int.modEq_iff_dvd.mpr
    rw [show x - (x+d*(p : ℤ)^j) = (p : ℤ)^j * (-d) by ring]
    exact dvd_mul_right _ _
  · obtain ⟨c, hc⟩ := Q.exists_mul_sq_add_linear_part_eq_eval_add x (d * (p : ℤ)^j)
    obtain ⟨a, ha⟩ := hsolve
    obtain ⟨w, hw⟩ := hjp
    rw [← hc, hb]
    refine ⟨c * d^2 * w + a, ?_⟩
    calc
      _ = (p : ℤ)^j * (c * d^2 * (p : ℤ)^j + (b + Q.derivative.eval x * d)) := by ring
      _ = (p : ℤ)^j * (c * d^2 * ((p : ℤ) * w) + (p : ℤ) * a) := by
        rw [ha]
        exact congrArg (fun v : ℤ => (p : ℤ)^j * (c*d^2*v + (p : ℤ)*a)) hw
      _ = _ := by rw [pow_succ]; ring
  · rw [eval_cast, Int.cast_add, Int.cast_mul]
    have zero : (((p : ℤ)^j : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hjp
    rw [zero, mul_zero, add_zero, ← eval_cast]
    exact hd

theorem lift {p : ℕ} [Fact p.Prime] (Q : ℤ[X]) {j : ℕ} (hj : 0 < j)
    {x : ℤ} (hx : (p : ℤ)^j ∣ Q.eval x)
    (hd : ((Q.derivative.eval x : ℤ) : ZMod p) ≠ 0) (k : ℕ) :
    ∃ y : ℤ, x ≤ y ∧ y ≡ x [ZMOD (p : ℤ)^j] ∧ (p : ℤ)^(j+k) ∣ Q.eval y := by
  suffices ∃ y : ℤ, x ≤ y ∧ y ≡ x [ZMOD (p : ℤ)^j] ∧
      (p : ℤ)^(j+k) ∣ Q.eval y ∧ ((Q.derivative.eval y : ℤ) : ZMod p) ≠ 0 by
    obtain ⟨y, h1, h2, h3, _⟩ := this
    exact ⟨y, h1, h2, h3⟩
  induction k with
  | zero => exact ⟨x, le_rfl, Int.ModEq.refl _, by simpa using hx, hd⟩
  | succ k ih =>
    obtain ⟨y, h1, h2, h3, h4⟩ := ih
    obtain ⟨z, hz1, hz2, hz3, hz4⟩ := lift_step Q (j := j+k) (by omega) h3 h4
    exact ⟨z, h1.trans hz1, (hz2.of_dvd (pow_dvd_pow _ (by omega))).trans h2, hz3, hz4⟩

/-- Rejection using a natural-valued representative of a rational polynomial on natural inputs.
The last hypothesis is satisfied by a denominator and its cleared quotient if Q divides F. -/
theorem no_integer_model {p a : ℕ} [hp : Fact p.Prime] (Q : ℤ[X])
    (ha : (p : ℤ)^2 ∣ Q.eval (a : ℤ))
    (hd : ((Q.derivative.eval (a : ℤ) : ℤ) : ZMod p) ≠ 0)
    (S : ℕ → ℕ) (hclass : ∀ b : ℕ, (b : ℤ) ≡ (a : ℤ) [ZMOD (p : ℤ)^2] → ¬ p ∣ S b)
    (D : ℤ) (hD : D ≠ 0) (G : ℤ[X])
    (he : ∀ b : ℕ, D * (S b : ℤ) = Q.eval (b : ℤ) * G.eval (b : ℤ)) : False := by
  let k := D.natAbs.factorization p
  obtain ⟨z, hz, hza, hQ⟩ := lift Q (by decide : 0 < 2) ha hd k
  let b := z.toNat
  have hz0 : 0 ≤ z := le_trans (Int.natCast_nonneg a) hz
  have hb : (b : ℤ) = z := Int.toNat_of_nonneg hz0
  have hc : ¬p ∣ S b := hclass b (by simpa [hb] using hza)
  have hm : (p : ℤ)^(2+k) ∣ D * (S b : ℤ) := by
    rw [he, hb]
    exact hQ.trans (dvd_mul_right _ _)
  have hnat := Int.natAbs_dvd_natAbs.mpr hm
  simp only [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul] at hnat
  have hD0 : D.natAbs ≠ 0 := by simpa using hD
  have hS0 : S b ≠ 0 := fun h => hc (h ▸ dvd_zero p)
  have hle := (hp.out.pow_dvd_iff_le_factorization (mul_ne_zero hD0 hS0)).mp hnat
  rw [Nat.factorization_mul hD0 hS0, Finsupp.add_apply] at hle
  have hpos : 1 ≤ (S b).factorization p := by dsimp [k] at hle; omega
  exact hc (by simpa using (hp.out.pow_dvd_iff_le_factorization hS0).mpr hpos)

private theorem clear_denominators (F : ℚ[X]) :
    ∃ (D : ℤ) (G : ℤ[X]), D ≠ 0 ∧ G.map (algebraMap ℤ ℚ) = C (D : ℚ) * F := by
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples ℤ⁰ F.support F.coeff
  have hd0 : (D : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp D.prop
  suffices C ((D : ℤ) : ℚ) * F ∈ lifts (algebraMap ℤ ℚ) by
    obtain ⟨G, hG⟩ := (mem_lifts _).mp this
    exact ⟨D, G, hd0, hG⟩
  rw [lifts_iff_coeff_lifts]
  intro i
  rw [coeff_C_mul]
  by_cases hi : i ∈ F.support
  · obtain ⟨a, ha⟩ := hD i hi
    exact ⟨a, ha⟩
  · rw [notMem_support_iff.mp hi, mul_zero]
    exact ⟨0, map_zero _⟩

/-- A simple lifted root where all natural evaluations are units excludes a rational divisor. -/
theorem not_dvd {p a : ℕ} [Fact p.Prime] (Q : ℤ[X]) (F : ℚ[X])
    (ha : (p : ℤ)^2 ∣ Q.eval (a : ℤ))
    (hd : ((Q.derivative.eval (a : ℤ) : ℤ) : ZMod p) ≠ 0)
    (S : ℕ → ℕ) (hclass : ∀ b : ℕ, (b : ℤ) ≡ (a : ℤ) [ZMOD (p : ℤ)^2] → ¬ p ∣ S b)
    (hS : ∀ b : ℕ, F.eval (b : ℚ) = (S b : ℚ)) : ¬ Q.map (algebraMap ℤ ℚ) ∣ F := by
  rintro ⟨R, hR⟩
  obtain ⟨D, G, hD, hG⟩ := clear_denominators R
  apply no_integer_model Q ha hd S hclass D hD G
  intro b
  have hval : (D : ℚ) * F.eval (b : ℚ) =
      (Q.map (algebraMap ℤ ℚ)).eval (b : ℚ) * (G.map (algebraMap ℤ ℚ)).eval (b : ℚ) := by
    rw [hR, hG, eval_mul, eval_mul, eval_C]
    ring
  rw [hS] at hval
  have cast_eval (P : ℤ[X]) :
      ((P.eval (b : ℤ) : ℤ) : ℚ) = (P.map (algebraMap ℤ ℚ)).eval (b : ℚ) := by
    rw [eval_map]
    exact (eval₂_at_apply (algebraMap ℤ ℚ) (b : ℤ) (p := P)).symm
  rw [← cast_eval Q, ← cast_eval G] at hval
  exact_mod_cast hval

end FaulhaberPadicSieve

open Finset
namespace FaulhaberPadicSieve

/-- Sum the powers from zero up to, but excluding, the endpoint. -/
def residues (p m b : ℕ) : ZMod p := ∑ i ∈ range b, (i : ZMod p)^m

private theorem split_blocks (p m q b : ℕ) : residues p m (p*q+b) =
    residues p m (p*q) + residues p m b := by
  unfold residues
  rw [sum_range_add]
  simp

private theorem whole_blocks (p m q : ℕ) :
    residues p m (p*q) = (q : ZMod p) * residues p m p := by
  induction q with
  | zero => simp [residues]
  | succ q ih =>
    rw [Nat.mul_succ, split_blocks, ih, Nat.cast_succ, add_mul, one_mul]

theorem endpoints_periodic (p m b : ℕ) : residues p m b = residues p m (b % (p*p)) := by
  let q := b / (p*p)
  have he : (p*p)*q + b%(p*p) = b := Nat.div_add_mod b (p*p)
  calc
    residues p m b = residues p m (p*(p*q)+b%(p*p)) := by rw [← mul_assoc, he]
    _ = _ := by rw [split_blocks, whole_blocks]; simp

theorem short_exponent {p : ℕ} [hp : Fact p.Prime] (x : ZMod p) {m : ℕ} (hm : 0 < m) :
    x^m = x^((m-1)%(p-1)+1) := by
  by_cases hx : x = 0
  · simp [hx, hm.ne']
  · let q := (m-1)/(p-1)
    let r := (m-1)%(p-1)
    have h : (p-1)*q+r=m-1 := Nat.div_add_mod (m-1) (p-1)
    have he : (p-1)*q+(r+1) = m := by omega
    calc
      x^m = x^((p-1)*q+(r+1)) := congrArg (x^·) he.symm
      _ = x^(r+1) := by rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]

theorem certificate {p a m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (h : residues p ((m-1)%(p-1)+1) ((a+1)%(p*p)) ≠ 0) (b : ℕ)
    (hb : (b : ℤ) ≡ (a : ℤ) [ZMOD (p : ℤ)^2]) :
    ¬p ∣ ∑ i ∈ range (b+1), i^m := by
  have hb' : b ≡ a [MOD p*p] := by
    apply Int.natCast_modEq_iff.mp
    simpa [pow_two] using hb
  have he : (b+1)%(p*p) = (a+1)%(p*p) := hb'.add_right 1
  intro hd
  have hzero : residues p m (b+1) = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    simpa [residues] using this
  apply h
  rw [endpoints_periodic, he] at hzero
  convert hzero using 1
  apply sum_congr rfl
  intro i _
  exact (short_exponent (p:=p) (i:ZMod p) hm).symm

theorem five_twelve {m : ℕ} (hm : 0 < m) (h4 : ¬4 ∣ m) (b : ℕ)
    (hb : (b : ℤ) ≡ 6 [ZMOD (5:ℤ)^2]) : ¬5 ∣ ∑ i ∈ range (b+1), i^m := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply certificate (a:=6) hm _ b hb
  have h : (m-1)%4 ≤ 2 := by omega
  change residues 5 ((m-1)%4+1) 7 ≠ 0
  generalize (m-1)%4 = r at *
  interval_cases r <;> decide +kernel


private theorem eval_small (p m a : ℕ) : residues p m a =
    ((a/p : ℕ) : ZMod p) * residues p m p + residues p m (a%p) := by
  calc
    residues p m a = residues p m (p*(a/p)+a%p) := by rw [Nat.div_add_mod]
    _ = _ := by rw [split_blocks, whole_blocks]

def smallValue (p a e : ℕ) : ZMod p :=
    ((a/p : ℕ) : ZMod p) * residues p e p + residues p e (a%p)

theorem by_value {p a m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (ha : a+1 < p*p) (h : smallValue p (a+1) ((m-1)%(p-1)+1) ≠ 0) (b : ℕ)
    (hb : (b : ℤ) ≡ (a : ℤ) [ZMOD (p : ℤ)^2]) :
    ¬p ∣ ∑ i ∈ range (b+1), i^m := by
  apply certificate hm _ b hb
  rw [Nat.mod_eq_of_lt ha, eval_small]
  exact h

theorem eleven19 {m : ℕ} (h : m%18 ≠ 11) :
    smallValue 19 84 ((m-1)%18+1) ≠ 0 ∨ smallValue 19 278 ((m-1)%18+1) ≠ 0 := by
  have hn : (m-1)%18 ≠ 10 := by omega
  have hl : (m-1)%18 < 18 := Nat.mod_lt _ (by decide)
  generalize (m-1)%18 = r at *
  interval_cases r <;> first | contradiction | decide +kernel

theorem eleven29 {m : ℕ} (h1 : m%28 ≠ 11) (h2 : m%28 ≠ 12) (h3 : m%28 ≠ 22) :
    smallValue 29 253 ((m-1)%28+1) ≠ 0 ∨ smallValue 29 589 ((m-1)%28+1) ≠ 0 := by
  have hn1 : (m-1)%28 ≠ 10 := by omega
  have hn2 : (m-1)%28 ≠ 11 := by omega
  have hn3 : (m-1)%28 ≠ 21 := by omega
  have hl : (m-1)%28 < 28 := Nat.mod_lt _ (by decide)
  generalize (m-1)%28 = r at *
  interval_cases r <;> first | contradiction | decide +kernel

end FaulhaberPadicSieve

open Polynomial FaulhaberModularList
namespace FaulhaberEleven

local instance : Fact (Nat.Prime 59) := ⟨by decide⟩

private def coefficients : List (ZMod 59) := [5, 49, 28, 13, 27, 51, 2, 4, 1]
private noncomputable def qmod : (ZMod 59)[X] := toPoly coefficients
private noncomputable def mk :=
  Ideal.Quotient.mk (Ideal.span ({qmod} : Set (ZMod 59)[X]))

private theorem mk_mul {a b c : List (ZMod 59)} (q : List (ZMod 59))
    (h : agrees (times a b) (plus (times q coefficients) c) = true) :
    mk (toPoly a) * mk (toPoly b) = mk (toPoly c) := by
  have he := toPoly_of_agrees _ _ h
  rw [toPoly_times, toPoly_plus, toPoly_times] at he
  have hzero : mk qmod = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [← map_mul, he, map_add, map_mul]
  change mk (toPoly q) * mk qmod + mk (toPoly c) = mk (toPoly c)
  rw [hzero, mul_zero, zero_add]

private theorem power1 : mk (toPoly ([0, 1] : List (ZMod 59))) ^ 59 =
    mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) := by
  have h2 : mk (toPoly ([0, 1] : List (ZMod 59))) ^ 2 = mk (toPoly ([0, 0, 1] : List (ZMod 59))) := by
    change mk (toPoly ([0, 1] : List (ZMod 59))) ^ (1+1) = _
    rw [pow_add, pow_one]
    exact mk_mul [] (by decide +kernel)
  have h3 : mk (toPoly ([0, 1] : List (ZMod 59))) ^ 3 = mk (toPoly ([0, 0, 0, 1] : List (ZMod 59))) := by
    change mk (toPoly ([0, 1] : List (ZMod 59))) ^ (2+1) = _
    rw [pow_add, h2, pow_one]
    exact mk_mul [] (by decide +kernel)
  have h6 : mk (toPoly ([0, 1] : List (ZMod 59))) ^ 6 = mk (toPoly ([0, 0, 0, 0, 0, 0, 1] : List (ZMod 59))) := by
    change mk (toPoly ([0, 1] : List (ZMod 59))) ^ (3+3) = _
    rw [pow_add, h3]
    exact mk_mul [] (by decide +kernel)
  have h7 : mk (toPoly ([0, 1] : List (ZMod 59))) ^ 7 = mk (toPoly ([0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 59))) := by
    change mk (toPoly ([0, 1] : List (ZMod 59))) ^ (6+1) = _
    rw [pow_add, h6, pow_one]
    exact mk_mul [] (by decide +kernel)
  have h14 : mk (toPoly ([0, 1] : List (ZMod 59))) ^ 14 = mk (toPoly ([47, 49, 37, 24, 35, 25, 26, 35] : List (ZMod 59))) := by
    change mk (toPoly ([0, 1] : List (ZMod 59))) ^ (7+7) = _
    rw [pow_add, h7]
    exact mk_mul [26, 54, 14, 19, 14, 55, 1] (by decide +kernel)
  have h28 : mk (toPoly ([0, 1] : List (ZMod 59))) ^ 28 = mk (toPoly ([57, 5, 27, 25, 41, 47, 32, 42] : List (ZMod 59))) := by
    change mk (toPoly ([0, 1] : List (ZMod 59))) ^ (14+14) = _
    rw [pow_add, h14]
    exact mk_mul [41, 11, 7, 26, 24, 47, 45] (by decide +kernel)
  have h29 : mk (toPoly ([0, 1] : List (ZMod 59))) ^ 29 = mk (toPoly ([26, 5, 9, 12, 12, 23, 22, 41] : List (ZMod 59))) := by
    change mk (toPoly ([0, 1] : List (ZMod 59))) ^ (28+1) = _
    rw [pow_add, h28, pow_one]
    exact mk_mul [42] (by decide +kernel)
  have h58 : mk (toPoly ([0, 1] : List (ZMod 59))) ^ 58 = mk (toPoly ([39, 30, 18, 37, 46, 45, 8, 33] : List (ZMod 59))) := by
    change mk (toPoly ([0, 1] : List (ZMod 59))) ^ (29+29) = _
    rw [pow_add, h29]
    exact mk_mul [33, 53, 28, 33, 44, 36, 29] (by decide +kernel)
  have h59 : mk (toPoly ([0, 1] : List (ZMod 59))) ^ 59 = mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) := by
    change mk (toPoly ([0, 1] : List (ZMod 59))) ^ (58+1) = _
    rw [pow_add, h58, pow_one]
    exact mk_mul [33] (by decide +kernel)
  exact h59

private theorem power2 : mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ 59 =
    mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) := by
  have h2 : mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ 2 = mk (toPoly ([58, 46, 22, 32, 16, 21, 33, 6] : List (ZMod 59))) := by
    change mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ (1+1) = _
    rw [pow_add, pow_one]
    exact mk_mul [29, 50, 53, 42, 52, 49, 36] (by decide +kernel)
  have h3 : mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ 3 = mk (toPoly ([0, 4, 23, 10, 9, 27, 43, 9] : List (ZMod 59))) := by
    change mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ (2+1) = _
    rw [pow_add, h2, pow_one]
    exact mk_mul [33, 31, 18, 23, 4, 56, 23] (by decide +kernel)
  have h6 : mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ 6 = mk (toPoly ([57, 34, 33, 34, 57, 19, 14, 8] : List (ZMod 59))) := by
    change mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ (3+3) = _
    rw [pow_add, h3]
    exact mk_mul [24, 53, 39, 32, 19, 37, 22] (by decide +kernel)
  have h7 : mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ 7 = mk (toPoly ([52, 50, 21, 29, 30, 11, 36, 53] : List (ZMod 59))) := by
    change mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ (6+1) = _
    rw [pow_add, h6, pow_one]
    exact mk_mul [32, 47, 1, 28, 48, 58, 11] (by decide +kernel)
  have h14 : mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ 14 = mk (toPoly ([55, 40, 33, 42, 4, 4, 5, 16] : List (ZMod 59))) := by
    change mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ (7+7) = _
    rw [pow_add, h7]
    exact mk_mul [46, 3, 6, 29, 33, 14, 36] (by decide +kernel)
  have h28 : mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ 28 = mk (toPoly ([51, 8, 53, 54, 8, 6, 41, 42] : List (ZMod 59))) := by
    change mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ (14+14) = _
    rw [pow_add, h14]
    exact mk_mul [52, 3, 54, 52, 29, 21, 20] (by decide +kernel)
  have h29 : mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ 29 = mk (toPoly ([1, 2, 6, 55, 7, 14, 5, 58] : List (ZMod 59))) := by
    change mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ (28+1) = _
    rw [pow_add, h28, pow_one]
    exact mk_mul [16, 15, 34, 49, 9, 57, 43] (by decide +kernel)
  have h58 : mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ 58 = mk (toPoly ([34, 15, 33, 39, 33, 45, 33, 25] : List (ZMod 59))) := by
    change mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ (29+29) = _
    rw [pow_add, h29]
    exact mk_mul [17, 20, 24, 17, 51, 45, 1] (by decide +kernel)
  have h59 : mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ 59 = mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) := by
    change mk (toPoly ([12, 15, 50, 2, 31, 15, 38, 53] : List (ZMod 59))) ^ (58+1) = _
    rw [pow_add, h58, pow_one]
    exact mk_mul [46, 22, 21, 9, 27, 54, 27] (by decide +kernel)
  exact h59

private theorem power3 : mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ 59 =
    mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) := by
  have h2 : mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ 2 = mk (toPoly ([37, 43, 7, 22, 53, 30, 57, 19] : List (ZMod 59))) := by
    change mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ (1+1) = _
    rw [pow_add, pow_one]
    exact mk_mul [40, 39, 31, 50, 13, 21, 7] (by decide +kernel)
  have h3 : mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ 3 = mk (toPoly ([31, 56, 25, 12, 35, 36, 50, 6] : List (ZMod 59))) := by
    change mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ (2+1) = _
    rw [pow_add, h2, pow_one]
    exact mk_mul [13, 14, 33, 28, 40, 12, 52] (by decide +kernel)
  have h6 : mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ 6 = mk (toPoly ([31, 9, 12, 13, 6, 23, 54, 13] : List (ZMod 59))) := by
    change mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ (3+3) = _
    rw [pow_add, h3]
    exact mk_mul [9, 38, 40, 19, 33, 43, 36] (by decide +kernel)
  have h7 : mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ 7 = mk (toPoly ([9, 53, 56, 30, 14, 32, 51, 50] : List (ZMod 59))) := by
    change mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ (6+1) = _
    rw [pow_add, h6, pow_one]
    exact mk_mul [28, 17, 8, 1, 53, 12, 48] (by decide +kernel)
  have h14 : mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ 14 = mk (toPoly ([50, 50, 22, 28, 38, 6, 24, 41] : List (ZMod 59))) := by
    change mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ (7+7) = _
    rw [pow_add, h7]
    exact mk_mul [18, 28, 18, 1, 46, 56, 22] (by decide +kernel)
  have h28 : mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ 28 = mk (toPoly ([17, 22, 37, 31, 53, 56, 40, 42] : List (ZMod 59))) := by
    change mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ (14+14) = _
    rw [pow_add, h14]
    exact mk_mul [1, 30, 43, 36, 33, 23, 29] (by decide +kernel)
  have h29 : mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ 29 = mk (toPoly ([35, 30, 56, 6, 38, 55, 56, 44] : List (ZMod 59))) := by
    change mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ (28+1) = _
    rw [pow_add, h28, pow_one]
    exact mk_mul [20, 58, 7, 22, 45, 52, 28] (by decide +kernel)
  have h58 : mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ 58 = mk (toPoly ([48, 42, 20, 16, 20, 54, 33, 16] : List (ZMod 59))) := by
    change mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ (29+29) = _
    rw [pow_add, h29]
    exact mk_mul [23, 21, 0, 9, 28, 16, 48] (by decide +kernel)
  have h59 : mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ 59 = mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) := by
    change mk (toPoly ([1, 37, 27, 24, 20, 30, 22, 40] : List (ZMod 59))) ^ (58+1) = _
    rw [pow_add, h58, pow_one]
    exact mk_mul [29, 57, 52, 32, 33, 56, 50] (by decide +kernel)
  exact h59

private theorem bezout3 : IsCoprime qmod (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59)) - X) := by
  have h := coprime_of_bezout coefficients [21, 52, 8, 13, 0, 36, 36, 44] [34, 7, 6, 10, 35, 36, 12] [6, 39, 1, 53, 15, 56, 50, 48] (by decide +kernel)
  have e := toPoly_of_agrees (plus ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59)) [0,-1]) [21, 52, 8, 13, 0, 36, 36, 44] (by decide +kernel)
  rw [toPoly_plus] at e
  have he : toPoly ([0,-1] : List (ZMod 59)) = -X := by simp [toPoly]
  rw [he, ← sub_eq_add_neg] at e
  simpa only [qmod, e] using h

private theorem power4 : mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ 59 =
    mk (toPoly ([58, 58] : List (ZMod 59))) := by
  have h2 : mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ 2 = mk (toPoly ([52, 41, 3, 25, 57, 45, 50, 15] : List (ZMod 59))) := by
    change mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ (1+1) = _
    rw [pow_add, pow_one]
    exact mk_mul [7, 38, 28, 28, 16, 26, 48] (by decide +kernel)
  have h3 : mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ 3 = mk (toPoly ([1, 4, 27, 55, 18, 49, 6, 47] : List (ZMod 59))) := by
    change mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ (2+1) = _
    rw [pow_add, h2, pow_one]
    exact mk_mul [53, 38, 21, 18, 4, 41, 11] (by decide +kernel)
  have h6 : mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ 6 = mk (toPoly ([43, 14, 50, 23, 52, 37, 23, 39] : List (ZMod 59))) := by
    change mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ (3+3) = _
    rw [pow_add, h3]
    exact mk_mul [27, 41, 41, 8, 36, 47, 26] (by decide +kernel)
  have h7 : mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ 7 = mk (toPoly ([27, 25, 0, 36, 47, 9, 23, 37] : List (ZMod 59))) := by
    change mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ (6+1) = _
    rw [pow_add, h6, pow_one]
    exact mk_mul [10, 34, 38, 35, 48, 36, 5] (by decide +kernel)
  have h14 : mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ 14 = mk (toPoly ([53, 8, 5, 12, 34, 13, 43, 54] : List (ZMod 59))) := by
    change mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ (7+7) = _
    rw [pow_add, h7]
    exact mk_mul [29, 55, 48, 40, 42, 2, 12] (by decide +kernel)
  have h28 : mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ 28 = mk (toPoly ([18, 28, 34, 10, 6, 45, 45, 54] : List (ZMod 59))) := by
    change mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ (14+14) = _
    rw [pow_add, h14]
    exact mk_mul [39, 6, 0, 39, 13, 1, 25] (by decide +kernel)
  have h29 : mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ 29 = mk (toPoly ([49, 7, 54, 1, 54, 49, 49, 38] : List (ZMod 59))) := by
    change mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ (28+1) = _
    rw [pow_add, h28, pow_one]
    exact mk_mul [54, 2, 53, 47, 43, 25, 16] (by decide +kernel)
  have h58 : mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ 58 = mk (toPoly ([42, 24, 44, 18, 49, 5, 4, 41] : List (ZMod 59))) := by
    change mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ (29+29) = _
    rw [pow_add, h29]
    exact mk_mul [47, 14, 10, 22, 58, 13, 28] (by decide +kernel)
  have h59 : mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ 59 = mk (toPoly ([58, 58] : List (ZMod 59))) := by
    change mk (toPoly ([21, 53, 8, 13, 0, 36, 36, 44] : List (ZMod 59))) ^ (58+1) = _
    rw [pow_add, h58, pow_one]
    exact mk_mul [35, 38, 56, 14, 15, 41, 34] (by decide +kernel)
  exact h59

private theorem bezout4 : IsCoprime qmod (toPoly ([58, 58] : List (ZMod 59)) - X) := by
  have h := coprime_of_bezout coefficients [58, 57] [32] [41, 11, 48, 25, 47, 4, 56, 16] (by decide +kernel)
  have e := toPoly_of_agrees (plus ([58, 58] : List (ZMod 59)) [0,-1]) [58, 57] (by decide +kernel)
  rw [toPoly_plus] at e
  have he : toPoly ([0,-1] : List (ZMod 59)) = -X := by simp [toPoly]
  rw [he, ← sub_eq_add_neg] at e
  simpa only [qmod, e] using h
private theorem reduced_coprime {d : ℕ} {R : (ZMod 59)[X]}
    (hee : mk X ^ (59^d) = mk R) (hc : IsCoprime qmod (R-X)) :
    IsCoprime qmod (X^(59^d)-X) := by
  have e : qmod ∣ (X^(59^d)-X) - (R-X) := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change mk ((X^(59^d)-X) - (R-X)) = 0
    rw [map_sub, map_sub, map_sub, map_pow, hee, sub_self]
  obtain ⟨H, hH⟩ := e
  obtain ⟨A, B, hB⟩ := hc
  refine ⟨A-B*H, B, ?_⟩
  linear_combination hB + B*hH

private theorem coprime3 : IsCoprime qmod (X^(59^3)-X) := by
  apply reduced_coprime _ bezout3
  have hx : toPoly ([0,1] : List (ZMod 59)) = X := by simp [toPoly]
  simp only [← hx, show 59^3 = (59:ℕ)*59*59 from rfl, pow_mul, power1, power2, power3]

private theorem coprime4 : IsCoprime qmod (X^(59^4)-X) := by
  apply reduced_coprime _ bezout4
  have hx : toPoly ([0,1] : List (ZMod 59)) = X := by simp [toPoly]
  simp only [← hx, show 59^4 = (59:ℕ)*59*59*59 from rfl, pow_mul,
    power1, power2, power3, power4]

private theorem qmod_eq :
    qmod = X^8 + 4*X^7 + 2*X^6 + 51*X^5 + 27*X^4 + 13*X^3 + 28*X^2 + 49*X + 5 := by
  simp [qmod, coefficients, toPoly, C_ofNat]
  ring

private theorem qmod_irreducible : Irreducible qmod := by
  have hm : qmod.Monic := by rw [qmod_eq]; monicity!
  have hn : qmod.natDegree = 8 := by rw [qmod_eq]; compute_degree!
  have h1 : qmod ≠ 1 := by intro h; rw [h, natDegree_one] at hn; omega
  rw [hm.irreducible_iff_lt_natDegree_lt h1]
  intro f hf hd hdiv
  rw [hn, Finset.mem_Ioc] at hd
  obtain ⟨g, hg⟩ := hdiv
  have hgm := hf.of_mul_monic_left (hg ▸ hm)
  have hdeg : 8 = f.natDegree + g.natDegree := by
    rw [← hn, hg, natDegree_mul hf.ne_zero hgm.ne_zero]
  have exclude (P : (ZMod 59)[X]) (hP : P ≠ 0) (hp : 0 < P.natDegree)
      (hq : P.natDegree ≤ 4) (hdiv : P ∣ qmod) : False := by
    have hpu : ¬ IsUnit P := fun h => (Nat.ne_of_gt hp) (natDegree_eq_zero_of_isUnit h)
    obtain ⟨D, hD, hDP⟩ := WfDvdMonoid.exists_irreducible_factor hpu hP
    have hdl := hD.natDegree_pos
    have hdu := (natDegree_le_of_dvd hDP hP).trans hq
    have hcard : Nat.card (ZMod 59) = 59 := by simp [Nat.card_eq_fintype_card]
    by_cases hs : D.natDegree = 3
    · have hx := hD.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (show D.natDegree ∣ 3 by simp [hs])
      rw [hcard] at hx
      exact hD.not_isUnit (coprime3.isUnit_of_dvd' (hDP.trans hdiv) hx)
    · have h4 : D.natDegree ∣ 4 := by
        have hh : D.natDegree = 1 ∨ D.natDegree = 2 ∨ D.natDegree = 4 := by omega
        rcases hh with hh | hh | hh <;> rw [hh] <;> decide
      have hx := hD.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp h4
      rw [hcard] at hx
      exact hD.not_isUnit (coprime4.isUnit_of_dvd' (hDP.trans hdiv) hx)
  by_cases hsmall : f.natDegree ≤ 4
  · exact exclude f hf.ne_zero hd.1 hsmall ⟨g, hg⟩
  · exact exclude g hgm.ne_zero (by omega) (by omega) ⟨f, hg.trans (mul_comm _ _)⟩

private theorem q_int_primitive : (Q : ℤ[X]).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have ha := (C_dvd_iff_dvd_coeff r (Q : ℤ[X])).mp hr 8
  have hb := (C_dvd_iff_dvd_coeff r (Q : ℤ[X])).mp hr 4
  have ha' : (Q : ℤ[X]).coeff 8 = 2 := by
    norm_num [Q, coeff_add, coeff_sub, coeff_natCast_mul, coeff_X_pow, coeff_X]
  have hb' : (Q : ℤ[X]).coeff 4 = -5 := by
    norm_num [Q, coeff_add, coeff_sub, coeff_natCast_mul, coeff_X_pow, coeff_X]
  rw [ha'] at ha
  rw [hb'] at hb
  have hone : r ∣ (1 : ℤ) := by
    have h := dvd_add (dvd_mul_of_dvd_left ha 3) hb
    norm_num at h
    exact h
  exact isUnit_of_dvd_unit hone isUnit_one

private theorem q_int_irreducible : Irreducible (Q : ℤ[X]) := by
  let φ : ℤ →+* ZMod 59 := Int.castRingHom _
  have hm : (Q : ℤ[X]).map φ = (2 : (ZMod 59)[X]) * qmod := by
    have hz : (59 : (ZMod 59)[X]) = 0 := by
      rw [← C_ofNat 59, show (59 : ZMod 59) = 0 by decide, map_zero]
    rw [qmod_eq]
    simp [Q, φ]
    linear_combination hz * (-2*X - X^2 - X^4 - 2*X^5)
  have hirr : Irreducible ((Q : ℤ[X]).map φ) := by
    rw [hm, mul_comm, irreducible_mul_isUnit]
    · exact qmod_irreducible
    · rw [← C_ofNat 2]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by decide))
  have hlc : (Q : ℤ[X]).leadingCoeff = 2 := by
    have hn : (Q : ℤ[X]).natDegree = 8 := by unfold Q; compute_degree!
    rw [← coeff_natDegree, hn]
    norm_num [Q, coeff_add, coeff_sub, coeff_natCast_mul, coeff_X_pow, coeff_X]
  have hlead : φ ((Q : ℤ[X]).leadingCoeff) ≠ 0 := by rw [hlc]; decide
  refine ⟨hirr.not_isUnit ∘ IsUnit.map (mapRingHom φ), fun a b hab => ?_⟩
  have hmul : (Q : ℤ[X]).map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
  have hcoeff : φ a.leadingCoeff * φ b.leadingCoeff ≠ 0 := by
    rwa [← map_mul, ← leadingCoeff_mul, ← hab]
  have unit_of_map (p : ℤ[X]) (hd : p ∣ (Q : ℤ[X]))
      (hl : φ p.leadingCoeff ≠ 0) (hu : IsUnit (p.map φ)) : IsUnit p := by
    have hdeg := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_map_eq_iff.mpr (Or.inl hl)] at hdeg
    rw [eq_C_of_natDegree_eq_zero hdeg] at hd ⊢
    exact isUnit_C.mpr (isPrimitive_iff_isUnit_of_C_dvd.mp q_int_primitive _ hd)
  obtain ha | hb := hirr.isUnit_or_isUnit hmul
  · exact Or.inl (unit_of_map a ⟨b, hab⟩ (left_ne_zero_of_mul hcoeff) ha)
  · exact Or.inr (unit_of_map b ⟨a, hab.trans (mul_comm a b)⟩ (right_ne_zero_of_mul hcoeff) hb)

theorem q_irreducible : Irreducible (Q : ℚ[X]) := by
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast q_int_primitive).mp
    q_int_irreducible
  simpa [Q] using h

end FaulhaberEleven

open Polynomial

namespace FaulhaberTwelve

private noncomputable def qmod : (ZMod 2)[X] := X^10 + X^9 + X^8 + X^3 + X^2 + X + 1

private theorem two_zero : (2 : (ZMod 2)[X]) = 0 := by
  rw [← C_ofNat 2, show (2 : ZMod 2) = 0 by decide, map_zero]

private theorem certificates (d : ℕ) (hl : 1 ≤ d) (hu : d ≤ 5) :
    IsCoprime qmod (X^(2^d) - X) := by
  interval_cases d
  · refine ⟨1, X^8 + X^6 + X^5 + X^4 + X^3 + X^2 + 1, ?_⟩
    norm_num [qmod]
    linear_combination two_zero * (X^10 + X^8 + X^2)
  · refine ⟨1, X^6 + X^5 + X^4 + X^3 + X^2 + X + 1, ?_⟩
    norm_num [qmod]
    linear_combination two_zero * (X^10 + X^9 + X^8)
  · refine ⟨1, X^2 + X + 1, ?_⟩
    norm_num [qmod]
    linear_combination two_zero * (X^10 + X^9 + X^8)
  · refine ⟨X^14 + X^13 + X^12 + X^11 + X^10 + X^9 + X^7 + X^6 + X^5 + X^3 + X^2 + X + 1, X^8 + X^6 + X^5 + X^4 + X^3 + X, ?_⟩
    norm_num [qmod]
    linear_combination two_zero * (X^24 + X^23 + 2*X^22 + 2*X^21 + 2*X^20 + 2*X^19 + X^18 + 2*X^17 + 2*X^16 + 3*X^15 + 3*X^14 + 3*X^13 + 3*X^12 + 3*X^11 + 3*X^10 + 2*X^9 + 2*X^8 + X^7 + X^6 + X^5 + X^4 + 2*X^3 + X^2 + X)
  · refine ⟨X^22 + X^21 + X^19 + X^18 + X^16 + X^14 + X^13 + X^12 + X^11 + X^6 + X^4 + X^2 + 1, 1, ?_⟩
    norm_num [qmod]
    linear_combination two_zero * (X^32 + X^31 + X^30 + X^29 + X^28 + X^27 + X^26 + X^25 + 2*X^24 + 2*X^23 + 3*X^22 + 3*X^21 + 2*X^20 + 2*X^19 + X^18 + X^17 + 2*X^16 + 2*X^15 + 3*X^14 + 2*X^13 + 2*X^12 + X^11 + X^10 + X^9 + X^8 + X^7 + X^6 + X^5 + X^4 + X^3 + X^2)

private theorem qmod_irreducible : Irreducible qmod := by
  have hm : qmod.Monic := by unfold qmod; monicity!
  have hn : qmod.natDegree = 10 := by unfold qmod; compute_degree!
  have h1 : qmod ≠ 1 := by intro h; rw [h, natDegree_one] at hn; omega
  rw [hm.irreducible_iff_lt_natDegree_lt h1]
  intro f hf hd hdiv
  rw [hn, Finset.mem_Ioc] at hd
  obtain ⟨g, hg⟩ := hdiv
  have hgm := hf.of_mul_monic_left (hg ▸ hm)
  have hdeg : 10 = f.natDegree + g.natDegree := by
    rw [← hn, hg, natDegree_mul hf.ne_zero hgm.ne_zero]
  have exclude (P : (ZMod 2)[X]) (hP : P ≠ 0) (hp : 0 < P.natDegree)
      (hq : P.natDegree ≤ 5) (hdiv : P ∣ qmod) : False := by
    have hpu : ¬ IsUnit P := fun h => (Nat.ne_of_gt hp) (natDegree_eq_zero_of_isUnit h)
    obtain ⟨D, hD, hDP⟩ := WfDvdMonoid.exists_irreducible_factor hpu hP
    have hdl := hD.natDegree_pos
    have hdu := (natDegree_le_of_dvd hDP hP).trans hq
    have hname : Nat.card (ZMod 2) = 2 := by simp [Nat.card_eq_fintype_card]
    have hx := hD.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl D.natDegree)
    rw [hname] at hx
    exact hD.not_isUnit ((certificates D.natDegree hdl hdu).isUnit_of_dvd'
      (hDP.trans hdiv) hx)
  by_cases hsmall : f.natDegree ≤ 5
  · exact exclude f hf.ne_zero hd.1 hsmall ⟨g, hg⟩
  · exact exclude g hgm.ne_zero (by omega) (by omega) ⟨f, hg.trans (mul_comm _ _)⟩

private theorem q_int_primitive : (Q : ℤ[X]).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have ha := (C_dvd_iff_dvd_coeff r (Q : ℤ[X])).mp hr 10
  have hb := (C_dvd_iff_dvd_coeff r (Q : ℤ[X])).mp hr 0
  have ha' : (Q : ℤ[X]).coeff 10 = 105 := by
    norm_num [Q, coeff_add, coeff_sub, coeff_natCast_mul, coeff_X_pow, coeff_X]
  have hb' : (Q : ℤ[X]).coeff 0 = -691 := by
    norm_num [Q, coeff_add, coeff_sub, coeff_natCast_mul, coeff_X_pow, coeff_X]
  rw [ha'] at ha
  rw [hb'] at hb
  have hone : r ∣ (1 : ℤ) := by
    have h := dvd_add (dvd_mul_of_dvd_left ha (-204)) (dvd_mul_of_dvd_left hb (-31))
    norm_num at h
    exact h
  exact isUnit_of_dvd_unit hone isUnit_one

private theorem q_int_irreducible : Irreducible (Q : ℤ[X]) := by
  let φ : ℤ →+* ZMod 2 := Int.castRingHom _
  have hm : (Q : ℤ[X]).map φ = qmod := by
    simp [Q, qmod, φ]
    linear_combination two_zero *
      (52*X^10 + 262*X^9 + 262*X^8 - 525*X^7 - 595*X^6 + 1155*X^5 +
        710*X^4 - 1643*X^3 - 144*X^2 + 1036*X - 346)
  have hirr : Irreducible ((Q : ℤ[X]).map φ) := hm ▸ qmod_irreducible
  have hlc : (Q : ℤ[X]).leadingCoeff = 105 := by
    have hn : (Q : ℤ[X]).natDegree = 10 := by unfold Q; compute_degree!
    rw [← coeff_natDegree, hn]
    norm_num [Q, coeff_add, coeff_sub, coeff_natCast_mul, coeff_X_pow, coeff_X]
  have hlead : φ ((Q : ℤ[X]).leadingCoeff) ≠ 0 := by rw [hlc]; decide
  refine ⟨hirr.not_isUnit ∘ IsUnit.map (mapRingHom φ), fun a b hab => ?_⟩
  have hmul : (Q : ℤ[X]).map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
  have hcoeff : φ a.leadingCoeff * φ b.leadingCoeff ≠ 0 := by
    rwa [← map_mul, ← leadingCoeff_mul, ← hab]
  have unit_of_map (p : ℤ[X]) (hd : p ∣ (Q : ℤ[X]))
      (hl : φ p.leadingCoeff ≠ 0) (hu : IsUnit (p.map φ)) : IsUnit p := by
    have hdeg := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_map_eq_iff.mpr (Or.inl hl)] at hdeg
    rw [eq_C_of_natDegree_eq_zero hdeg] at hd ⊢
    exact isUnit_C.mpr (isPrimitive_iff_isUnit_of_C_dvd.mp q_int_primitive _ hd)
  obtain ha | hb := hirr.isUnit_or_isUnit hmul
  · exact Or.inl (unit_of_map a ⟨b, hab⟩ (left_ne_zero_of_mul hcoeff) ha)
  · exact Or.inr (unit_of_map b ⟨a, hab.trans (mul_comm a b)⟩ (right_ne_zero_of_mul hcoeff) hb)

theorem q_irreducible : Irreducible (Q : ℚ[X]) := by
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast q_int_primitive).mp
    q_int_irreducible
  simpa [Q] using h

end FaulhaberTwelve

open Complex Polynomial OMA.S_mse_5049175
open FaulhaberExplicitRadius FaulhaberExplicitCriterion

namespace FaulhaberEleven

private theorem degree_Q : (Q : ℤ[X]).natDegree = 8 := by
  unfold Q
  compute_degree!

private theorem lead_Q : (Q : ℤ[X]).leadingCoeff.natAbs = 2 := by
  rw [← coeff_natDegree, degree_Q]
  norm_num [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]

private theorem ne_Q : (Q : ℤ[X]) ≠ 0 := by
  intro h
  have d := degree_Q
  rw [h, natDegree_zero] at d
  omega

private theorem Qeval (z : ℂ) :
    ((Q : ℤ[X]).map (algebraMap ℤ ℂ)).eval z =
      2*(z^2+z)^4 - 8*(z^2+z)^3 + 17*(z^2+z)^2 - 20*(z^2+z) + 10 := by
  simp [Q]
  ring

private theorem half_nonzero (a : ℤ) : ((Q : ℤ[X]).map (algebraMap ℤ ℂ)).eval ((a : ℂ)/2) ≠ 0 := by
  rw [Qeval]
  let t : ℝ := ((a : ℝ)/2)^2 + (a : ℝ)/2
  have hpos : 0 < 2*t^4 - 8*t^3 + 17*t^2 - 20*t + 10 := by
    have he : 2*(t-1)^4 + 4*(t-1)^2 + (t-2)^2 = 2*t^4 - 8*t^3 + 17*t^2 - 20*t + 10 := by ring
    rw [← he]
    nlinarith [sq_nonneg ((t-1)^2), sq_nonneg (5*t-6)]
  have he : 2*(((a:ℂ)/2)^2 + (a:ℂ)/2)^4 - 8*(((a:ℂ)/2)^2 + (a:ℂ)/2)^3 +
       17*(((a:ℂ)/2)^2 + (a:ℂ)/2)^2 - 20*(((a:ℂ)/2)^2 + (a:ℂ)/2) + 10 =
       ((2*t^4 - 8*t^3 + 17*t^2 - 20*t + 10 : ℝ) : ℂ) := by
    simp [t]
  rw [he]
  exact_mod_cast hpos.ne'

private theorem norm_root_Q (z : ℂ) (hz : ((Q : ℤ[X]).map (algebraMap ℤ ℂ)).eval z = 0) :
    ‖z‖ ≤ (3 : ℝ) := by
  let t := z^2 + z
  have ht : 2*t^4 = 8*t^3 - 17*t^2 + 20*t - 10 := by
    rw [Qeval] at hz
    dsimp [t]
    linear_combination hz
  have hnorm : 2 * ‖t‖^4 ≤ 8 * ‖t‖^3 + 17 * ‖t‖^2 + 20 * ‖t‖ + 10 := by
    calc
      2 * ‖t‖^4 = ‖2*t^4‖ := by simp
      _ = ‖8*t^3 - 17*t^2 + 20*t - 10‖ := by rw [ht]
      _ ≤ ‖8*t^3 - 17*t^2 + 20*t‖ + ‖(10:ℂ)‖ := norm_sub_le _ _
      _ ≤ (‖8*t^3 - 17*t^2‖ + ‖20*t‖) + ‖(10:ℂ)‖ :=
        add_le_add_left (norm_add_le _ _) _
      _ ≤ (‖8*t^3‖ + ‖17*t^2‖ + ‖20*t‖) + ‖(10:ℂ)‖ :=
        add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _
      _ = _ := by simp
  have hlt : ‖t‖ < 6 := by
    by_contra! hl
    let u := ‖t‖ - 6
    have hu : 0 ≤ u := sub_nonneg.mpr hl
    have h : 0 < 2*u^4 + 40*u^3 + 271*u^2 + 640*u + 122 := by positivity
    have e : 2 * ‖t‖^4 - (8 * ‖t‖^3 + 17 * ‖t‖^2 + 20 * ‖t‖ + 10) =
        2*u^4 + 40*u^3 + 271*u^2 + 640*u + 122 := by dsimp [u]; ring
    linarith
  have hsq : ‖z‖^2 ≤ ‖t‖ + ‖z‖ := by
    rw [← norm_pow, show z^2 = t-z by dsimp [t]; ring]
    exact norm_sub_le _ _
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < ‖z‖ + 2 by positivity)]

theorem no_root_tail (err : BernoulliRootError) {m : ℕ} (hm : 195 ≤ m)
    {z : ℂ} (hz : ((f 11).map (algebraMap ℚ ℂ)).IsRoot z)
    (h0 : z ≠ 0) (h1 : z ≠ -1) : ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  have hz1 : z + 1 ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using h1
  have hf : (aeval z) (f 11) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact hz
  rw [factor_eleven] at hf
  have hQ : (aeval z) (Q : ℚ[X]) = 0 := by
    simpa [h0, hz1] using hf
  have hQ' : ((Q : ℤ[X]).map (algebraMap ℤ ℂ)).eval z = 0 := by
    simp only [Q, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_ofNat, Polynomial.eval₂_X,
      map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X] at hQ ⊢
    exact hQ
  let U : ℕ := 2^9 * 2 * 7^8
  apply FaulhaberExplicitCriterion.power_sum_ne_with_bounds err ne_Q half_nonzero
    (R := 3) (U := U) (by decide) (by decide) (fun x hx => norm_root_Q x hx) _ hQ'
  · have hcut : cutoff 4 U = 196 := by decide +kernel
    change cutoff 4 U ≤ m + 1
    rw [hcut]
    omega
  · rw [degree_Q, lead_Q]; decide +kernel

end FaulhaberEleven

open Complex Polynomial OMA.S_mse_5049175
open FaulhaberExplicitRadius FaulhaberExplicitCriterion
namespace FaulhaberTwelve

private theorem degree_Q : (Q : ℤ[X]).natDegree = 10 := by unfold Q; compute_degree!

private theorem lead_Q : (Q : ℤ[X]).leadingCoeff.natAbs = 105 := by
  rw [← coeff_natDegree, degree_Q]
  norm_num [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]

private theorem ne_Q : (Q : ℤ[X]) ≠ 0 := by
  intro h
  have d := degree_Q
  rw [h,natDegree_zero] at d
  omega

private def residualValue {R : Type*} [Ring R] (t : R) : R :=
  105*t^5 - 525*t^4 + 1435*t^3 - 2360*t^2 + 2073*t - 691

private theorem Qeval (z : ℂ) : ((Q : ℤ[X]).map (algebraMap ℤ ℂ)).eval z = residualValue (z^2+z) := by
  simp [Q,residualValue]; ring

private theorem half_nonzero (a : ℤ) : ((Q : ℤ[X]).map (algebraMap ℤ ℂ)).eval ((a : ℂ)/2) ≠ 0 := by
  rw [Qeval]
  by_cases mid : -3 ≤ a ∧ a ≤ 1
  · obtain ⟨lo,hi⟩ := mid
    interval_cases a <;> norm_num [residualValue]
  let x : ℝ := a
  let t := (x/2)^2 + x/2
  have ht : 2 ≤ t := by
    have ends : a ≤ -4 ∨ 2 ≤ a := by omega
    rcases ends with l|r
    · have hl : x ≤ -4 := by dsimp [x]; exact_mod_cast l
      dsimp [t]; nlinarith [mul_nonneg_of_nonpos_of_nonpos (show x-2≤0 by linarith) (show x+4≤0 by linarith)]
    · have hr : 2 ≤ x := by dsimp [x]; exact_mod_cast r
      dsimp [t]; nlinarith [mul_nonneg (show 0≤x-2 by linarith) (show 0≤x+4 by linarith)]
  have hpos : 0 < residualValue t := by
    have hu : 0 ≤ t - 2 := by linarith
    have he : residualValue t = 105*(t-2)^5+525*(t-2)^4+1435*(t-2)^3+
        2050*(t-2)^2+1453*(t-2)+455 := by unfold residualValue; ring
    rw [he]; positivity
  have he : residualValue (((a:ℂ)/2)^2+(a:ℂ)/2) = ((residualValue t : ℝ):ℂ) := by
    simp [t,x,residualValue]
  rw [he]
  exact_mod_cast hpos.ne'

private theorem norm_root_Q (z : ℂ) (hz : ((Q : ℤ[X]).map (algebraMap ℤ ℂ)).eval z = 0) : ‖z‖ ≤ (4:ℝ) := by
  let t := z^2+z
  have ht : 105*t^5 = 525*t^4-1435*t^3+2360*t^2-2073*t+691 := by
    rw [Qeval] at hz
    dsimp [t,residualValue] at *
    linear_combination hz
  have lower : 105*‖t‖^5 ≤ 525*‖t‖^4+1435*‖t‖^3+2360*‖t‖^2+2073*‖t‖+691 := by
    calc
      105*‖t‖^5 = ‖105*t^5‖ := by simp
      _ = ‖525*t^4-1435*t^3+2360*t^2-2073*t+691‖ := by rw [ht]
      _ ≤ ‖525*t^4-1435*t^3+2360*t^2-2073*t‖+‖(691:ℂ)‖ := norm_add_le _ _
      _ ≤ ‖525*t^4-1435*t^3+2360*t^2‖+‖2073*t‖+‖(691:ℂ)‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖525*t^4-1435*t^3‖+‖2360*t^2‖+‖2073*t‖+‖(691:ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖525*t^4‖+‖1435*t^3‖+‖2360*t^2‖+‖2073*t‖+‖(691:ℂ)‖ := by gcongr; exact norm_sub_le _ _
      _ = _ := by simp
  have hsmall : ‖t‖ < 8 := by
    by_contra! h
    let u := ‖t‖-8
    have hu : 0 ≤ u := sub_nonneg.mpr h
    have pos : 0 < 105*u^5+3675*u^4+48965*u^3+299200*u^2+759847*u+387205 := by positivity
    have eq : 105*‖t‖^5 - (525*‖t‖^4+1435*‖t‖^3+2360*‖t‖^2+2073*‖t‖+691) =
        105*u^5+3675*u^4+48965*u^3+299200*u^2+759847*u+387205 := by dsimp [u]; ring
    linarith
  have hsq : ‖z‖^2 ≤ ‖t‖ + ‖z‖ := by
    rw [← norm_pow, show z^2 = t-z by dsimp [t]; ring]
    exact norm_sub_le _ _
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < ‖z‖+3 by positivity)]

theorem no_root_tail (err : BernoulliRootError) {m : ℕ} (hm : 261 ≤ m)
    {z : ℂ} (hz : ((f 12).map (algebraMap ℚ ℂ)).IsRoot z)
    (h0 : z ≠ 0) (h1 : z ≠ -1) (hh : z ≠ -(1:ℂ)/2) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  have hz1 : z + 1 ≠ 0 := fun e => h1 (by linear_combination e)
  have hz2 : 2*z + 1 ≠ 0 := fun e => hh (by linear_combination e / 2)
  have hf : (aeval z) (f 12) = 0 := by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
  rw [factor_twelve] at hf
  have hQ : (aeval z) (Q : ℚ[X]) = 0 := by simpa [map_ofNat,h0,hz1,hz2] using hf
  have hQ' : ((Q : ℤ[X]).map (algebraMap ℤ ℂ)).eval z = 0 := by
    simpa [Q, map_ofNat] using hQ
  let U : ℕ := 2^11 * 105 * 9^10
  apply FaulhaberExplicitCriterion.power_sum_ne_with_bounds err ne_Q half_nonzero
    (R:=4) (U:=U) (by decide) (by decide) (fun x hx => norm_root_Q x hx) _ hQ'
  · have bound : cutoff 5 U = 262 := by decide +kernel
    change cutoff 5 U ≤ m+1
    rw [bound]; omega
  · rw [degree_Q,lead_Q]; decide +kernel

end FaulhaberTwelve

open Polynomial OMA.S_mse_5049175 FaulhaberPadicSieve

namespace FaulhaberEleven

private theorem eval_nat_sum (m a : ℕ) :
    (f m).eval (a : ℚ) = ((∑ i ∈ Finset.range (a+1), i^m : ℕ) : ℚ) := by
  have h := sum_range_pow_eq_bernoulli_sub (a + 1) m
  push_cast at h
  simp only [f, smul_eq_C_mul, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X,
    eval_one, bernoulli_eval_zero]
  rw [← h]
  push_cast
  field_simp

private theorem reject {p a m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (ha : (p : ℤ)^2 ∣ (Q : ℤ[X]).eval (a : ℤ))
    (hd : ((((Q : ℤ[X]).derivative.eval (a : ℤ)) : ℤ) : ZMod p) ≠ 0)
    (hrange : a + 1 < p*p)
    (hv : smallValue p (a+1) ((m-1)%(p-1)+1) ≠ 0) : ¬ (Q : ℚ[X]) ∣ f m := by
  have hmap : (Q : ℤ[X]).map (algebraMap ℤ ℚ) = (Q : ℚ[X]) := by simp [Q]
  rw [← hmap]
  exact FaulhaberPadicSieve.not_dvd Q (f m) ha hd _ (by_value hm hrange hv) (eval_nat_sum m)

private theorem finite_not_dvd {m : ℕ} (hm : 11 < m) (hu : m < 195) :
    ¬ (Q : ℚ[X]) ∣ f m := by
  by_cases h : m%18 = 11
  · have hf : m%28 ≠ 11 ∧ m%28 ≠ 12 ∧ m%28 ≠ 22 := by omega
    let : Fact (Nat.Prime 29) := ⟨by decide⟩
    rcases eleven29 hf.1 hf.2.1 hf.2.2 with hv | hv
    · apply reject (p := 29) (a := 252) (by omega) _ _ (by decide) hv
      · norm_num [Q]
      · norm_num [Q, derivative_mul, derivative_add, derivative_sub, derivative_pow]
        decide +kernel
    · apply reject (p := 29) (a := 588) (by omega) _ _ (by decide) hv
      · norm_num [Q]
      · norm_num [Q, derivative_mul, derivative_add, derivative_sub, derivative_pow]
        decide +kernel
  · let : Fact (Nat.Prime 19) := ⟨by decide⟩
    rcases eleven19 h with hv | hv
    · apply reject (p := 19) (a := 83) (by omega) _ _ (by decide) hv
      · norm_num [Q]
      · norm_num [Q, derivative_mul, derivative_add, derivative_sub, derivative_pow]
        decide +kernel
    · apply reject (p := 19) (a := 277) (by omega) _ _ (by decide) hv
      · norm_num [Q]
      · norm_num [Q, derivative_mul, derivative_add, derivative_sub, derivative_pow]
        decide +kernel

/-- The eleventh Faulhaber polynomial has no nonstandard common root with any later row.
Small-prime certificates handle the finite interval before the analytic tail. -/
theorem no_later_common (err : FaulhaberExplicitCriterion.BernoulliRootError)
    {m : ℕ} (hm : 11 < m) {z : ℂ} (hz : ((f 11).map (algebraMap ℚ ℂ)).IsRoot z)
    (h0 : z ≠ 0) (h1 : z ≠ -1) : ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  by_cases ht : 195 ≤ m
  · exact no_root_tail err ht hz h0 h1
  · intro hf
    apply finite_not_dvd hm (Nat.lt_of_not_ge ht)
    have hz1 : z + 1 ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using h1
    have h11 : (aeval z) (f 11) = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact hz
    rw [factor_eleven] at h11
    have hQ : (aeval z) (Q : ℚ[X]) = 0 := by simpa [h0, hz1] using h11
    exact (q_irreducible.dvd_iff_aeval_eq_zero hQ).mp
      (by simpa only [Polynomial.aeval_def, ← Polynomial.eval_map] using hf)

end FaulhaberEleven

open Polynomial Finset OMA.S_mse_5049175
namespace FaulhaberPadicSieve

theorem rat_values (m b : ℕ) : (f m).eval (b : ℚ) = (↑(∑ i ∈ range (b+1), i^m) : ℚ) := by
  have h := sum_range_pow_eq_bernoulli_sub (b+1) m
  push_cast at h
  simp only [f, smul_eq_C_mul, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X,
    eval_one, bernoulli_eval_zero]
  rw [← h]
  push_cast
  field_simp

theorem exclude {p a m : ℕ} [Fact p.Prime] (hm : 0 < m) (Q : ℤ[X])
    (ha : (p:ℤ)^2 ∣ Q.eval (a:ℤ)) (hd : ((Q.derivative.eval (a:ℤ):ℤ) : ZMod p) ≠ 0)
    (hlt : a+1 < p*p) (hv : smallValue p (a+1) ((m-1)%(p-1)+1) ≠ 0) :
    ¬Q.map (algebraMap ℤ ℚ) ∣ f m :=
  not_dvd Q (f m) ha hd _ (by_value hm hlt hv) (rat_values m)

theorem twelve_nondiv {m : ℕ} (hm : 0 < m) (h4 : ¬4 ∣ m) : ¬(FaulhaberTwelve.Q : ℚ[X]) ∣ f m := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc := not_dvd (p:=5) (a:=6) (FaulhaberTwelve.Q : ℤ[X]) (f m) (by norm_num [FaulhaberTwelve.Q])
    (by norm_num [FaulhaberTwelve.Q, derivative_mul, derivative_pow]; decide +kernel)
    _ (five_twelve hm h4) (rat_values m)
  simpa [FaulhaberTwelve.Q, Polynomial.map_ofNat] using hc

theorem coprime_eval {Q F : ℚ[X]} (hirr : Irreducible Q) (hd : ¬Q ∣ F) {z : ℂ}
    (hz : (Q.map (algebraMap ℚ ℂ)).eval z = 0) : (F.map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  obtain ⟨A,B,h⟩ := hirr.coprime_iff_not_dvd.mpr hd
  intro hf
  have ev := congrArg (fun U : ℚ[X] => (U.map (algebraMap ℚ ℂ)).eval z) h
  simp [hz,hf] at ev

theorem twelve_excludes {m : ℕ} (hm : 0 < m) (h4 : ¬4 ∣ m) {z : ℂ}
    (hz : ((f 12).map (algebraMap ℚ ℂ)).IsRoot z) (h0 : z ≠ 0) (h1 : z ≠ -1)
    (hh : z ≠ -1/2) : ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  apply coprime_eval FaulhaberTwelve.q_irreducible (twelve_nondiv hm h4)
  have hza : z+1 ≠ 0 := fun e => h1 (by linear_combination e)
  have hzb : (2:ℂ)*z+1 ≠ 0 := fun e => hh (by linear_combination e/2)
  simpa [FaulhaberTwelve.factor_twelve, Polynomial.IsRoot.def, h0, hza, hzb] using hz


namespace TwelveSmall
open FaulhaberTwelve

private theorem qlift {p a m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (ha : (p:ℤ)^2 ∣ (Q : ℤ[X]).eval (a:ℤ)) (hd : (((Q:ℤ[X]).derivative.eval (a:ℤ):ℤ) : ZMod p) ≠ 0)
    (hlt : a+1 < p*p) (hv : smallValue p (a+1) ((m-1)%(p-1)+1) ≠ 0) : ¬(Q:ℚ[X]) ∣ f m := by
  simpa [Q, Polynomial.map_ofNat] using exclude hm (Q : ℤ[X]) ha hd hlt hv

private theorem rule7 {m : ℕ} (hm : 0 < m) (hx : m%6 ≠ 0) : ¬(Q:ℚ[X]) ∣ f m := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have tab : smallValue 7 9 ((m-1)%6+1) ≠ 0 ∨ smallValue 7 17 ((m-1)%6+1) ≠ 0 ∨ smallValue 7 33 ((m-1)%6+1) ≠ 0 ∨ smallValue 7 41 ((m-1)%6+1) ≠ 0 := by
    have hn0 : (m-1)%6 ≠ 5 := by omega
    have hl : (m-1)%6 < 6 := Nat.mod_lt _ (by decide)
    generalize (m-1)%6 = r at *
    interval_cases r <;> first | contradiction | decide +kernel
  rcases tab with h0 | h1 | h2 | h3
  · exact qlift (p:=7) (a:=8) hm (by norm_num [Q]) (by norm_num [Q, derivative_mul, derivative_pow]; decide +kernel) (by decide) h0
  · exact qlift (p:=7) (a:=16) hm (by norm_num [Q]) (by norm_num [Q, derivative_mul, derivative_pow]; decide +kernel) (by decide) h1
  · exact qlift (p:=7) (a:=32) hm (by norm_num [Q]) (by norm_num [Q, derivative_mul, derivative_pow]; decide +kernel) (by decide) h2
  · exact qlift (p:=7) (a:=40) hm (by norm_num [Q]) (by norm_num [Q, derivative_mul, derivative_pow]; decide +kernel) (by decide) h3

private theorem rule17 {m : ℕ} (hm : 0 < m) (hx : m%16 ≠ 4 ∧ m%16 ≠ 12) : ¬(Q:ℚ[X]) ∣ f m := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have tab : smallValue 17 32 ((m-1)%16+1) ≠ 0 ∨ smallValue 17 258 ((m-1)%16+1) ≠ 0 := by
    have hn0 : (m-1)%16 ≠ 3 := by omega
    have hn1 : (m-1)%16 ≠ 11 := by omega
    have hl : (m-1)%16 < 16 := Nat.mod_lt _ (by decide)
    generalize (m-1)%16 = r at *
    interval_cases r <;> first | contradiction | decide +kernel
  rcases tab with h0 | h1
  · exact qlift (p:=17) (a:=31) hm (by norm_num [Q]) (by norm_num [Q, derivative_mul, derivative_pow]; decide +kernel) (by decide) h0
  · exact qlift (p:=17) (a:=257) hm (by norm_num [Q]) (by norm_num [Q, derivative_mul, derivative_pow]; decide +kernel) (by decide) h1

private theorem rule29 {m : ℕ} (hm : 0 < m) (hx : m%28 ≠ 11 ∧ m%28 ≠ 12 ∧ m%28 ≠ 22) : ¬(Q:ℚ[X]) ∣ f m := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  have tab : smallValue 29 398 ((m-1)%28+1) ≠ 0 ∨ smallValue 29 444 ((m-1)%28+1) ≠ 0 := by
    have hn0 : (m-1)%28 ≠ 10 := by omega
    have hn1 : (m-1)%28 ≠ 11 := by omega
    have hn2 : (m-1)%28 ≠ 21 := by omega
    have hl : (m-1)%28 < 28 := Nat.mod_lt _ (by decide)
    generalize (m-1)%28 = r at *
    interval_cases r <;> first | contradiction | decide +kernel
  rcases tab with h0 | h1
  · exact qlift (p:=29) (a:=397) hm (by norm_num [Q]) (by norm_num [Q, derivative_mul, derivative_pow]; decide +kernel) (by decide) h0
  · exact qlift (p:=29) (a:=443) hm (by norm_num [Q]) (by norm_num [Q, derivative_mul, derivative_pow]; decide +kernel) (by decide) h1

private theorem rule37 {m : ℕ} (hm : 0 < m) (hx : m%36 ≠ 12 ∧ m%36 ≠ 24) : ¬(Q:ℚ[X]) ∣ f m := by
  let : Fact (Nat.Prime 37) := ⟨by decide⟩
  have tab : smallValue 37 374 ((m-1)%36+1) ≠ 0 ∨ smallValue 37 996 ((m-1)%36+1) ≠ 0 := by
    have hn0 : (m-1)%36 ≠ 11 := by omega
    have hn1 : (m-1)%36 ≠ 23 := by omega
    have hl : (m-1)%36 < 36 := Nat.mod_lt _ (by decide)
    generalize (m-1)%36 = r at *
    interval_cases r <;> first | contradiction | decide +kernel
  rcases tab with h0 | h1
  · exact qlift (p:=37) (a:=373) hm (by norm_num [Q]) (by norm_num [Q, derivative_mul, derivative_pow]; decide +kernel) (by decide) h0
  · exact qlift (p:=37) (a:=995) hm (by norm_num [Q]) (by norm_num [Q, derivative_mul, derivative_pow]; decide +kernel) (by decide) h1

theorem finite {m : ℕ} (hlo : 13 ≤ m) (hhi : m ≤ 260) : ¬(Q:ℚ[X]) ∣ f m := by
  have hor : ¬4 ∣ m ∨ (m%6 ≠ 0) ∨ (m%16 ≠ 4 ∧ m%16 ≠ 12) ∨ (m%28 ≠ 11 ∧ m%28 ≠ 12 ∧ m%28 ≠ 22) ∨ (m%36 ≠ 12 ∧ m%36 ≠ 24) := by
    interval_cases m <;> decide +kernel
  rcases hor with h | h | h | h | h
  · exact twelve_nondiv (by omega) h
  · exact rule7 (by omega) h
  · exact rule17 (by omega) h
  · exact rule29 (by omega) h
  · exact rule37 (by omega) h
end TwelveSmall

end FaulhaberPadicSieve


namespace FaulhaberTwelve
open Polynomial OMA.S_mse_5049175 FaulhaberPadicSieve
theorem no_later_common (err : FaulhaberExplicitCriterion.BernoulliRootError) {m : ℕ} (hm : 12 < m)
    {z : ℂ} (hz : ((f 12).map (algebraMap ℚ ℂ)).IsRoot z)
    (h0 : z ≠ 0) (h1 : z ≠ -1) (hh : z ≠ -(1:ℂ)/2) : ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  by_cases h : 261 ≤ m
  · exact no_root_tail err h hz h0 h1 hh
  · apply coprime_eval q_irreducible (TwelveSmall.finite (by omega) (by omega))
    have hza : z+1 ≠ 0 := fun e => h1 (by linear_combination e)
    have hzb : (2:ℂ)*z+1 ≠ 0 := fun e => hh (by linear_combination e/2)
    simpa [factor_twelve, Polynomial.IsRoot.def, h0, hza, hzb] using hz
end FaulhaberTwelve


open Polynomial OMA.S_mse_5049175
namespace FaulhaberExact

/-- The complete executable test has no exception on either newly certified row. -/
theorem no_exception_eleven_twelve (n : ℕ) (hn : n = 11 ∨ n = 12) : firstException n = none := by
  apply (firstException_none_iff n (by omega)).mpr
  intro m hm
  have hmpos := hm.1
  have hne := hm.2.1
  by_cases hsmall : m ≤ 12
  · apply (pairPasses_iff n m (by omega) (by omega)).mp
    rcases hn with rfl | rfl <;> interval_cases m <;> first | omega | decide +kernel
  · have hroot : ∀ z : ℂ, ((f n).map (algebraMap ℚ ℂ)).eval z = 0 →
        ((f m).map (algebraMap ℚ ℂ)).eval z = 0 → z = 0 ∨ z = -1 ∨ z = -1/2 := by
      intro z hz hz'
      by_contra! hbad
      rcases hn with rfl | rfl
      · exact FaulhaberEleven.no_later_common FaulhaberAsymptotics.bernoulli_root_error (by omega) hz hbad.1 hbad.2.1 hz'
      · exact FaulhaberTwelve.no_later_common FaulhaberAsymptotics.bernoulli_root_error (by omega) hz hbad.1 hbad.2.1 hbad.2.2 hz'
    have h := FaulhaberComplexRootBridge.gcd_bound_of_complex_roots n m (by omega) hmpos hroot
    unfold expectedIndex
    split_ifs at * <;> assumption

end FaulhaberExact


theorem OMA.solution : OMA.R_mse_5049175_R1_H2_R1_H2_R1.H2 := by
  classical
  intro n hn
  let exceptional (k : ℕ) : Prop := ∃ z : ℂ, z ∉ ({0, -1, -1/2} : Set ℂ) ∧
    ((f n).map (algebraMap ℚ ℂ)).IsRoot z ∧ ((f k).map (algebraMap ℚ ℂ)).IsRoot z
  let B := min (FaulhaberDegreeBound.refinedCutoff n) (FaulhaberDegreeBound.degreeCutoff n)
  have limit (m : ℕ) (hex : exceptional m) : m + 1 < B := by
    obtain ⟨z,hz,hnz,hmz⟩ := hex
    have h0 : z ≠ 0 := fun e => hz (by simp [e])
    have h1 : z ≠ -1 := fun e => hz (by simp [e])
    have hhalf : z ≠ -(1:ℂ)/2 := fun e => hz (by simp [e])
    apply lt_min
    · by_contra! far
      exact FaulhaberDegreeBound.no_common_root_after_refined n m (by omega)
        (FaulhaberComplexRootBridge.power_sum_ne_zero (by omega)) far hnz h0 h1 hhalf hmz
    · by_contra! far
      exact FaulhaberDegreeBound.no_common_root_above_degree_bound (by omega) far hnz h0 h1 hhalf hmz
  let S := (Finset.range B).filter exceptional
  have members (m : ℕ) : m ∈ S ↔ exceptional m := by
    constructor
    · exact fun hm => (Finset.mem_filter.mp hm).2
    · intro hex
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := limit m hex; omega), hex⟩
  have small (m : ℕ) (hnBig : 5 < n) (hmBig : 5 < m) (hne : n ≠ m)
      (hle : min n m ≤ 12) (h9 : ¬ (n = 9 ∧ m = 10)) (h10 : ¬ (n = 10 ∧ m = 9)) : m ∉ S := by
    intro hmS
    obtain ⟨z, hz, hnz, hmz⟩ := (members m).mp hmS
    have h0 : z ≠ 0 := fun e => hz (by simp [e])
    have h1 : z ≠ -1 := fun e => hz (by simp [e])
    have hhalf : z ≠ -(1:ℂ)/2 := fun e => hz (by simp [e])
    have he : n = 6 ∨ n = 7 ∨ m = 6 ∨ m = 7 ∨ (n = 8 ∧ 8 < m) ∨ (m = 8 ∧ 8 < n) ∨ (n = 9 ∨ n = 10) ∧ 10 < m ∨ (m = 9 ∨ m = 10) ∧ 10 < n ∨ (n = 11 ∧ 11 < m) ∨ (m = 11 ∧ 11 < n) ∨ (n = 12 ∧ 12 < m) ∨ (m = 12 ∧ 12 < n) := by omega
    rcases he with rfl | rfl | rfl | rfl | ⟨rfl, hm8⟩ | ⟨rfl, hn8⟩ | ⟨h, hm⟩ | ⟨h, hn⟩ | ⟨rfl, hm⟩ | ⟨rfl, hn⟩ | ⟨rfl, hm⟩ | ⟨rfl, hn⟩
    · exact FaulhaberSix.sixth_root_separation m (by omega) hne.symm z hnz h0 h1 hhalf hmz
    · exact FaulhaberSeven.seven_nonstandard_excluded m hmBig hne.symm hnz h0 h1 hmz
    · exact FaulhaberSix.sixth_root_separation n (by omega) hne z hmz h0 h1 hhalf hnz
    · exact FaulhaberSeven.seven_nonstandard_excluded n hnBig hne hmz h0 h1 hnz
    · have loc := FaulhaberEight.standard_roots_only FaulhaberAsymptotics.bernoulli_root_error m hm8 hnz hmz
      exact hz (by simpa [neg_div] using loc)
    · have loc := FaulhaberEight.standard_roots_only FaulhaberAsymptotics.bernoulli_root_error n hn8 hmz hnz
      exact hz (by simpa [neg_div] using loc)
    · exact FaulhaberNineTen.no_later_common FaulhaberAsymptotics.bernoulli_root_error h hm hnz h0 h1 hhalf hmz
    · exact FaulhaberNineTen.no_later_common FaulhaberAsymptotics.bernoulli_root_error h hn hmz h0 h1 hhalf hnz
    · exact FaulhaberEleven.no_later_common FaulhaberAsymptotics.bernoulli_root_error hm hnz h0 h1 hmz
    · exact FaulhaberEleven.no_later_common FaulhaberAsymptotics.bernoulli_root_error hn hmz h0 h1 hnz
    · exact FaulhaberTwelve.no_later_common FaulhaberAsymptotics.bernoulli_root_error hm hnz h0 h1 hhalf hmz
    · exact FaulhaberTwelve.no_later_common FaulhaberAsymptotics.bernoulli_root_error hn hmz h0 h1 hhalf hnz
  refine ⟨S, members, fun m hm => limit m ((members m).mp hm), small, ?_⟩
  intro m hm outside
  apply FaulhaberComplexRootBridge.gcd_bound_of_complex_roots n m hn hm
  intro z hnz hmz
  by_contra h
  exact outside ((members m).mpr ⟨z, by simpa using h, hnz, hmz⟩)
