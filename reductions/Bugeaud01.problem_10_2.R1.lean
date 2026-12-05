import FormalConjectures.Books.BugeaudDistributionModuloOne.IntDistanceDistribution
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Substantive Reduction of `Bugeaud01.problem_10_2`

Credit: @Cameron-Lyons

Following Hermite (1873), Pisot (1938), Mahler (1953), and Bugeaud (2012, Chapter 1 & Problem 10.2),
this file proves four unconditional Diophantine and analytic theorems in Lean 4 and reduces
`Bugeaud01.problem_10_2` (`¬ Tendsto (fun n => distToNearestInt (Real.exp n)) atTop (𝓝 0)`) to
Kronecker's classical Hankel-determinant linear-recurrence theorem (`H1`, known unconditionally) and
a dyadic Vijayaraghavan–Pisot block-maximum dichotomy (`H2`, which holds both for Pisot numbers and
for equidistributed powers such as `e^n`, so `H2` alone cannot exclude geometric decay):

1. **Hermite's transcendence theorem (`transcendental_exp_one`, `transcendental_exp_nat`,
   `distToNearestInt_exp_pos`)**:
   proves unconditionally that `Real.exp 1` is transcendental over `ℚ` via
   `LindemannWeierstrass.exp_polynomial_approx` applied to `∏_{k=1}^d (X - k)`, and deduces that
   for every `n ≥ 1`, `Real.exp n` is transcendental over `ℚ` and `0 < distToNearestInt (Real.exp n)`.
2. **Mahler's logarithmic linear-form equivalence (`mahler_log_bridge`,
   `tendsto_distToNearestInt_zero_iff_mahler`)**:
   proves unconditionally for `n ≥ 1` and `m_n := (round (Real.exp n)).toNat` (`3 ≤ m_n`) that
   `(1 / 2) * distToNearestInt (Real.exp n) ≤ m_n * |Real.log m_n - n| ≤ 2 * distToNearestInt (Real.exp n)`.
3. **Nearest-integer linear-recurrence obstruction and `2 × 2` Hankel oscillation
   (`not_eventually_linear_recurrence_round_exp`, `hankel_two_infinitely_often_nonzero`)**:
   proves unconditionally from Hermite's theorem that `round (Real.exp n)` satisfies no non-trivial
   eventual integer linear recurrence, and in particular
   `round (Real.exp n) * round (Real.exp (n + 2)) ≠ round (Real.exp (n + 1)) ^ 2` for infinitely
   many `n`.
4. **Pisot's bidiagonal Hankel determinant bound and exponential-decay exclusion
   (`hankel_det_bound`, `pisot_no_exp_decay_of_kronecker`)**:
   multiplies the `(d + 1) × (d + 1)` Hankel matrix `(round (Real.exp (n + i + j)))` on the right
   by the unit upper-bidiagonal Toeplitz matrix eliminating `e^{n + i + j}` across columns `1..d`,
   proving `|det H_d(n)| ≤ (d + 1)! * (e^{n + d} + 1) * ((e + 1) * δ) ^ d`, so any exponential
   decay `distToNearestInt (Real.exp n) ≤ e^{-η n}` forces `det H_d(n) = 0` eventually (`d * η > 1`),
   contradicting `H1` + Hermite's theorem.
-/

-- Reduction Bugeaud01.problem_10_2.R1 of Bugeaud Collection of Conjectures and Open Questions: Fractional Parts of Powers — problem 10 2
-- Credit: @Cameron-Lyons
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open Filter Finset Polynomial
open scoped Topology Classical

namespace OMA.R_Bugeaud01_problem_10_2_R1

/- ### Section 1: Hermite's theorem — `Real.exp 1` is transcendental over `ℚ` -/

lemma no_int_poly_eval_exp_one_of_eval_zero_ne_zero {q : ℤ[X]} (hq0 : q.eval 0 ≠ 0) :
    Polynomial.aeval (Real.exp 1) q ≠ 0 := by
  intro hroot
  set d : ℕ := q.natDegree
  by_cases hd0 : d = 0
  · have hqC : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hcoeff0 : q.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
    rw [hqC, Polynomial.aeval_C, eq_intCast] at hroot
    exact hcoeff0 (Int.cast_eq_zero.mp hroot)
  · have hd1 : 1 ≤ d := by omega
    let f : ℤ[X] := ∏ k ∈ Finset.Icc 1 d, (X - C (k : ℤ))
    have hf_eval0 : f.eval 0 ≠ 0 := by
      dsimp only [f]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        zero_sub, neg_ne_zero]
      exact_mod_cast (show k ≠ 0 by omega)
    have hf_ne : f ≠ 0 := by
      intro hf0; rw [hf0] at hf_eval0; simp at hf_eval0
    have hf_roots : ∀ k ∈ Finset.Icc 1 d, ((k : ℤ) : ℂ) ∈ f.aroots ℂ := by
      intro k hk
      change ((k : ℤ) : ℂ) ∈ (f.map (algebraMap ℤ ℂ)).roots
      rw [Polynomial.mem_roots ((Polynomial.map_ne_zero_iff
        (show Function.Injective (algebraMap ℤ ℂ) from Int.cast_injective)).mpr hf_ne)]
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      dsimp only [f]
      rw [map_prod]
      refine Finset.prod_eq_zero hk ?_
      simp
    obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf_eval0
    let B : ℝ := max |c| 1
    let A : ℝ := ∑ k ∈ Finset.Icc 1 d, |(q.coeff k : ℝ)|
    have htend : Tendsto (fun m : ℕ => ((A + 1) * B) * (B ^ m / (m.factorial : ℝ)))
        atTop (𝓝 (((A + 1) * B) * 0)) :=
      (Real.summable_pow_div_factorial B).tendsto_atTop_zero.const_mul _
    rw [mul_zero] at htend
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
    let bound : ℕ := max (M₀ + 1) (max (q.eval 0).natAbs (f.eval 0).natAbs + 1)
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes bound
    have hp_gt_f0 : p > (f.eval 0).natAbs := by omega
    have hp_gt_q0 : p > (q.eval 0).natAbs := by omega
    have hp_M0 : M₀ ≤ p - 1 := by omega
    have hsmall : (A + 1) * (B ^ p / ((p - 1).factorial : ℝ)) < 1 := by
      have hm := hM₀ (p - 1) hp_M0
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_prime.pos
      calc
        (A + 1) * (B ^ p / ((p - 1).factorial : ℝ))
            = (A + 1) * (B ^ (p - 1 + 1) / ((p - 1).factorial : ℝ)) := by rw [hp1]
        _ = ((A + 1) * B) * (B ^ (p - 1) / ((p - 1).factorial : ℝ)) := by rw [pow_succ]; ring
        _ < 1 := hm
    obtain ⟨np, hnp_ndvd, gp, -, happrox⟩ := hc p hp_gt_f0 hp_prime
    let Z : ℤ := np * q.coeff 0 + (p : ℤ) * ∑ k ∈ Finset.Icc 1 d, q.coeff k * gp.eval (k : ℤ)
    have hZ_ne : Z ≠ 0 := by
      intro hZ0
      have hp_dvd : (p : ℤ) ∣ np * q.coeff 0 :=
        ⟨-(∑ k ∈ Finset.Icc 1 d, q.coeff k * gp.eval (k : ℤ)), by dsimp only [Z] at hZ0; linarith⟩
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
      rcases hp_int.dvd_or_dvd hp_dvd with h1 | h2
      · exact hnp_ndvd h1
      · have hq0_eq : q.coeff 0 = q.eval 0 := Polynomial.coeff_zero_eq_eval_zero q
        rw [hq0_eq] at h2
        have hnat : p ∣ (q.eval 0).natAbs := Int.natCast_dvd.mp h2
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hq0) hnat
        omega
    have hq_sum_real :
        (q.coeff 0 : ℝ) + ∑ k ∈ Finset.Icc 1 d, (q.coeff k : ℝ) * (Real.exp 1) ^ k = 0 := by
      have hae : Polynomial.aeval (Real.exp 1) q =
          ∑ k ∈ Finset.range (d + 1), q.coeff k • (Real.exp 1) ^ k :=
        Polynomial.aeval_eq_sum_range (Real.exp 1)
      rw [hroot] at hae
      have hrange : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have hsymm : ∑ k ∈ Finset.range (d + 1), q.coeff k • (Real.exp 1) ^ k = 0 := hae.symm
      rw [hrange, Finset.sum_insert (by simp)] at hsymm
      simpa [zsmul_eq_mul] using hsymm
    have hq_sum_complex :
        (q.coeff 0 : ℂ) + ∑ k ∈ Finset.Icc 1 d, (q.coeff k : ℂ) * Complex.exp (k : ℂ) = 0 := by
      have hc0 : (((q.coeff 0 : ℝ) +
          ∑ k ∈ Finset.Icc 1 d, (q.coeff k : ℝ) * (Real.exp 1) ^ k : ℝ) : ℂ) = 0 := by
        rw [hq_sum_real, Complex.ofReal_zero]
      push_cast at hc0
      refine Eq.trans ?_ hc0
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [← Complex.exp_nat_mul, mul_one]
    have hZ_eq :
        (Z : ℂ) = -∑ k ∈ Finset.Icc 1 d,
          (q.coeff k : ℂ) * ((np : ℂ) * Complex.exp (k : ℂ) -
            (p : ℂ) * Polynomial.aeval ((k : ℤ) : ℂ) gp) := by
      have hgp_eval : ∀ k : ℕ,
          Polynomial.aeval ((k : ℤ) : ℂ) gp = ((gp.eval (k : ℤ) : ℤ) : ℂ) := fun k => by
        simpa using Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (k : ℤ) gp
      have hmul_zero : (np : ℂ) *
          ((q.coeff 0 : ℂ) + ∑ k ∈ Finset.Icc 1 d, (q.coeff k : ℂ) * Complex.exp (k : ℂ)) = 0 := by
        rw [hq_sum_complex, mul_zero]
      have hexp_sum :
          ∑ k ∈ Finset.Icc 1 d,
            (q.coeff k : ℂ) * ((np : ℂ) * Complex.exp (k : ℂ) -
              (p : ℂ) * Polynomial.aeval ((k : ℤ) : ℂ) gp) =
            (np : ℂ) * (∑ k ∈ Finset.Icc 1 d, (q.coeff k : ℂ) * Complex.exp (k : ℂ)) -
              (p : ℂ) * (∑ k ∈ Finset.Icc 1 d, (q.coeff k : ℂ) * ((gp.eval (k : ℤ) : ℤ) : ℂ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hgp_eval k]
        ring
      rw [hexp_sum]
      dsimp only [Z]
      push_cast
      linear_combination hmul_zero
    have hZ_norm_lt : ‖(Z : ℂ)‖ < 1 := by
      rw [hZ_eq, norm_neg]
      have hterm : ∀ k ∈ Finset.Icc 1 d,
          ‖(q.coeff k : ℂ) * ((np : ℂ) * Complex.exp (k : ℂ) -
              (p : ℂ) * Polynomial.aeval ((k : ℤ) : ℂ) gp)‖ ≤
            |(q.coeff k : ℝ)| * (B ^ p / ((p - 1).factorial : ℝ)) := by
        intro k hk
        rw [norm_mul, Complex.norm_intCast]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hap := happrox (hf_roots k hk)
        simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_natCast] at hap
        refine hap.trans (div_le_div_of_nonneg_right ?_ (by positivity))
        calc
          c ^ p ≤ |c ^ p| := le_abs_self _
          _ = |c| ^ p := abs_pow c p
          _ ≤ B ^ p := pow_le_pow_left₀ (abs_nonneg c) (le_max_left _ _) p
      calc
        ‖∑ k ∈ Finset.Icc 1 d,
            (q.coeff k : ℂ) * ((np : ℂ) * Complex.exp (k : ℂ) -
              (p : ℂ) * Polynomial.aeval ((k : ℤ) : ℂ) gp)‖
            ≤ ∑ k ∈ Finset.Icc 1 d,
                ‖(q.coeff k : ℂ) * ((np : ℂ) * Complex.exp (k : ℂ) -
                  (p : ℂ) * Polynomial.aeval ((k : ℤ) : ℂ) gp)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 d, |(q.coeff k : ℝ)| * (B ^ p / ((p - 1).factorial : ℝ)) :=
              Finset.sum_le_sum hterm
        _ = A * (B ^ p / ((p - 1).factorial : ℝ)) := by rw [← Finset.sum_mul]
        _ ≤ (A + 1) * (B ^ p / ((p - 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ < 1 := hsmall
    have hZ_ge1 : (1 : ℝ) ≤ ‖(Z : ℂ)‖ := by
      rw [Complex.norm_intCast]
      have h1 : (1 : ℤ) ≤ |Z| := Int.one_le_abs hZ_ne
      exact_mod_cast h1
    linarith

lemma no_int_poly_eval_exp_one :
    ∀ m : ℕ, ∀ q : ℤ[X], q.natDegree = m → q ≠ 0 → Polynomial.aeval (Real.exp 1) q ≠ 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro q hdeg hq_ne hroot
    by_cases hq0 : q.eval 0 = 0
    · obtain ⟨q₁, hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
      simp only [map_zero, sub_zero] at hq_eq
      have hq₁_ne : q₁ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq_eq; exact hq_ne hq_eq
      have hdeg_lt : q₁.natDegree < m := by
        rw [← hdeg, hq_eq, Polynomial.natDegree_mul Polynomial.X_ne_zero hq₁_ne,
          Polynomial.natDegree_X]
        omega
      have hroot₁ : Polynomial.aeval (Real.exp 1) q₁ = 0 := by
        rw [hq_eq, map_mul, Polynomial.aeval_X] at hroot
        exact (mul_eq_zero.mp hroot).resolve_left (Real.exp_ne_zero 1)
      exact ih q₁.natDegree hdeg_lt q₁ rfl hq₁_ne hroot₁
    · exact no_int_poly_eval_exp_one_of_eval_zero_ne_zero hq0 hroot

lemma rat_poly_to_int_poly {x : ℝ} (h : IsAlgebraic ℚ x) :
    ∃ q : ℤ[X], q ≠ 0 ∧ Polynomial.aeval x q = 0 := by
  obtain ⟨p, hp_ne, hp_root⟩ := h
  let d : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  let q : ℤ[X] := ∑ i ∈ p.support, C ((p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ)) * X ^ i
  have hq_map : q.map (algebraMap ℤ ℚ) = C (d : ℚ) * p := by
    ext i
    simp only [q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hi : i ∈ p.support
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_one, eq_intCast, Int.cast_mul, Int.cast_natCast]
        have hdvd : (p.coeff i).den ∣ d := Finset.dvd_prod_of_mem _ hi
        have hden_ne : ((p.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (p.coeff i).pos.ne'
        have hmul : ((d / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ) = (d : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hrat := Rat.num_div_den (p.coeff i)
        calc
          ((p.coeff i).num : ℚ) * ((d / (p.coeff i).den : ℕ) : ℚ)
              = (((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ)) *
                  (((d / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ)) := by
                    field_simp [hden_ne]
          _ = p.coeff i * (d : ℚ) := by rw [hrat, hmul]
          _ = (d : ℚ) * p.coeff i := mul_comm _ _
      · intro b _ hbi; simp [hbi.symm]
      · intro h; exact absurd hi h
    · rw [Finset.sum_eq_zero]
      · have h0 : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
        simp [h0]
      · intro b hb; simp [show i ≠ b by intro h; subst h; exact hi hb]
  refine ⟨q, ?_, ?_⟩
  · intro hq0
    rw [hq0, Polynomial.map_zero] at hq_map
    rcases mul_eq_zero.mp hq_map.symm with hC0 | hp0
    · exact hd_ne (Polynomial.C_eq_zero.mp hC0)
    · exact hp_ne hp0
  · rw [Polynomial.aeval_map_algebraMap ℚ x q |>.symm, hq_map, map_mul, hp_root, mul_zero]

/-- **Hermite's theorem (1873)**: `Real.exp 1` is transcendental over `ℚ`. -/
theorem transcendental_exp_one : Transcendental ℚ (Real.exp 1) := by
  intro halg
  obtain ⟨q, hq_ne, hroot⟩ := rat_poly_to_int_poly halg
  exact no_int_poly_eval_exp_one q.natDegree q rfl hq_ne hroot

theorem transcendental_exp_nat {n : ℕ} (hn : 1 ≤ n) : Transcendental ℚ (Real.exp n) := by
  intro halg
  have hpow : (Real.exp 1) ^ n = Real.exp n := by
    rw [← Real.exp_nat_mul, mul_one]
  have halg1 : IsAlgebraic ℚ (Real.exp 1) := by
    refine IsAlgebraic.of_pow (by omega : 0 < n) ?_
    rwa [hpow]
  exact transcendental_exp_one halg1

theorem distToNearestInt_exp_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < distToNearestInt (Real.exp n) := by
  unfold distToNearestInt
  rw [abs_pos, sub_ne_zero]
  intro heq
  refine transcendental_exp_nat hn ?_
  rw [heq]
  exact isAlgebraic_algebraMap (round (Real.exp n) : ℚ)

/- ### Section 2: Mahler's logarithmic linear-form bridge (`[Mah53]`) -/

lemma round_exp_ge_three {n : ℕ} (hn : 1 ≤ n) : 3 ≤ round (Real.exp n) := by
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hen : Real.exp 1 ≤ Real.exp n := Real.exp_le_exp.mpr (by exact_mod_cast hn)
  have hsub := abs_sub_round (Real.exp n)
  have hlo : (2.2 : ℝ) < (round (Real.exp n) : ℝ) := by linarith [(abs_le.mp hsub).2]
  have hint : (2 : ℤ) < round (Real.exp n) := by
    by_contra! hle
    have : (round (Real.exp n) : ℝ) ≤ 2 := by exact_mod_cast hle
    linarith
  omega

/-- **Mahler's two-sided logarithmic linear-form equivalence (`[Mah53]`)**: for `n ≥ 1` and
`m := (round (Real.exp n)).toNat`, `3 ≤ m` and `m * |log m - n|` is within a factor of `2` of
`distToNearestInt (Real.exp n)`. -/
theorem mahler_log_bridge {n : ℕ} (hn : 1 ≤ n) :
    let m : ℕ := (round (Real.exp n)).toNat
    3 ≤ m ∧
      distToNearestInt (Real.exp n) / 2 ≤ (m : ℝ) * |Real.log (m : ℝ) - (n : ℝ)| ∧
      (m : ℝ) * |Real.log (m : ℝ) - (n : ℝ)| ≤ 2 * distToNearestInt (Real.exp n) := by
  intro m
  have hr3 : (3 : ℤ) ≤ round (Real.exp n) := round_exp_ge_three hn
  have hm3 : 3 ≤ m := by
    dsimp only [m]
    omega
  have hm_cast : (m : ℝ) = (round (Real.exp n) : ℝ) := by
    dsimp only [m]
    have hnn : 0 ≤ round (Real.exp n) := by omega
    exact_mod_cast Int.toNat_of_nonneg hnn
  set x : ℝ := Real.exp n
  set y : ℝ := (m : ℝ)
  have hy3 : (3 : ℝ) ≤ y := by dsimp only [y]; exact_mod_cast hm3
  have hy_pos : 0 < y := by linarith
  have hx_pos : 0 < x := Real.exp_pos n
  have hdist_eq : distToNearestInt (Real.exp n) = |x - y| := by
    unfold distToNearestInt
    rw [hm_cast]
  have habs_le : |x - y| ≤ 1 / 2 := by
    rw [← hdist_eq]
    exact abs_sub_round (Real.exp n)
  have hx_ge_half_y : y / 2 ≤ x := by linarith [(abs_le.mp habs_le).1]
  have hx_le_two_y : x ≤ 2 * y := by linarith [(abs_le.mp habs_le).2]
  have hlog_xy : Real.log (x / y) = (n : ℝ) - Real.log y := by
    rw [Real.log_div hx_pos.ne' hy_pos.ne', Real.log_exp]
  have hlog_yx : Real.log (y / x) = Real.log y - (n : ℝ) := by
    rw [Real.log_div hy_pos.ne' hx_pos.ne', Real.log_exp]
  have hub1 : Real.log (x / y) ≤ (x - y) / y := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx_pos hy_pos)
    have hrw : x / y - 1 = (x - y) / y := by field_simp [hy_pos.ne']
    linarith
  have hub2 : Real.log (y / x) ≤ (y - x) / x := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
    have hrw : y / x - 1 = (y - x) / x := by field_simp [hx_pos.ne']
    linarith
  refine ⟨hm3, ?_, ?_⟩
  · rw [hdist_eq]
    rcases le_total y x with hyx | hxy
    · have hxy_nn : 0 ≤ x - y := by linarith
      have hdiv_neg : -((y - x) / x) = (x - y) / x := by ring
      have hlog_ge : (x - y) / x ≤ (n : ℝ) - Real.log y := by linarith
      have habs_x : |x - y| = x - y := abs_of_nonneg hxy_nn
      have habs_log : |Real.log y - (n : ℝ)| = (n : ℝ) - Real.log y := by
        rw [abs_sub_comm]
        exact abs_of_nonneg (by linarith [div_nonneg hxy_nn hx_pos.le])
      rw [habs_x, habs_log]
      have hstep : (x - y) / (2 * y) ≤ (x - y) / x :=
        div_le_div_of_nonneg_left hxy_nn hx_pos hx_le_two_y
      have hm_step := mul_le_mul_of_nonneg_left (hstep.trans hlog_ge) hy_pos.le
      have hsimp : y * ((x - y) / (2 * y)) = (x - y) / 2 := by field_simp [hy_pos.ne']
      linarith
    · have hyx_nn : 0 ≤ y - x := by linarith
      have hdiv_neg : -((x - y) / y) = (y - x) / y := by ring
      have hlog_ge : (y - x) / y ≤ Real.log y - (n : ℝ) := by linarith
      have habs_x : |x - y| = y - x := by rw [abs_sub_comm]; exact abs_of_nonneg hyx_nn
      have habs_log : |Real.log y - (n : ℝ)| = Real.log y - (n : ℝ) :=
        abs_of_nonneg (by linarith [div_nonneg hyx_nn hy_pos.le])
      rw [habs_x, habs_log]
      have hm_step := mul_le_mul_of_nonneg_left hlog_ge hy_pos.le
      have hsimp : y * ((y - x) / y) = y - x := mul_div_cancel₀ _ hy_pos.ne'
      linarith
  · rw [hdist_eq]
    have habs_log_le : |Real.log y - (n : ℝ)| ≤ 2 * |x - y| / y := by
      rw [abs_le]
      constructor
      · have h1 : -(2 * |x - y| / y) ≤ -((x - y) / y) := by
          have : x - y ≤ 2 * |x - y| := by linarith [le_abs_self (x - y), abs_nonneg (x - y)]
          have hd := div_le_div_of_nonneg_right this hy_pos.le
          linarith
        linarith
      · have h1 : (y - x) / x ≤ 2 * |x - y| / y := by
          by_cases hyx : y - x ≤ 0
          · exact (div_nonpos_of_nonpos_of_nonneg hyx hx_pos.le).trans (by positivity)
          · push Not at hyx
            have habs_eq : |x - y| = y - x := by rw [abs_sub_comm]; exact abs_of_pos hyx
            rw [habs_eq]
            have hstep : (y - x) / x ≤ (y - x) / (y / 2) :=
              div_le_div_of_nonneg_left hyx.le (half_pos hy_pos) hx_ge_half_y
            have hrw : (y - x) / (y / 2) = 2 * (y - x) / y := by field_simp [hy_pos.ne']
            linarith
        linarith
    have hm_step := mul_le_mul_of_nonneg_left habs_log_le hy_pos.le
    have hsimp : y * (2 * |x - y| / y) = 2 * |x - y| := by field_simp [hy_pos.ne']
    linarith

/- ### Section 3: Linear-recurrence obstruction and unconditional `2 × 2` Hankel oscillation -/

/-- **Unconditional linear-recurrence obstruction**: `round (Real.exp n)` satisfies *no*
non-trivial integer linear recurrence eventually. -/
theorem not_eventually_linear_recurrence_round_exp (d : ℕ) (c : ℕ → ℤ)
    (hc_ne : ∃ k ∈ Finset.range (d + 1), c k ≠ 0) :
    ¬ ∀ᶠ n : ℕ in atTop, ∑ k ∈ Finset.range (d + 1), c k * round (Real.exp (n + k : ℕ)) = 0 := by
  intro hrec
  let S : ℝ := ∑ k ∈ Finset.range (d + 1), (c k : ℝ) * (Real.exp 1) ^ k
  let Cabs : ℝ := ∑ k ∈ Finset.range (d + 1), |(c k : ℝ)|
  have hexp_top : Tendsto (fun n : ℕ => Real.exp (n : ℝ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  have herr_zero : Tendsto (fun n : ℕ => (Cabs / 2) / Real.exp (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hexp_top
  have hS_zero : S = 0 := by
    by_contra hSne
    have hpos : 0 < |S| := abs_pos.mpr hSne
    have hev_small := herr_zero.eventually (gt_mem_nhds hpos)
    obtain ⟨N, hN_rec, hN_small⟩ := (hrec.and hev_small).exists
    have hrec_real :
        (∑ k ∈ Finset.range (d + 1), (c k : ℝ) * (round (Real.exp (N + k : ℕ)) : ℝ)) = 0 := by
      exact_mod_cast hN_rec
    have hid : Real.exp (N : ℝ) * S =
        ∑ k ∈ Finset.range (d + 1),
          (c k : ℝ) * (Real.exp (N + k : ℕ) - (round (Real.exp (N + k : ℕ)) : ℝ)) := by
      calc
        Real.exp (N : ℝ) * S
            = ∑ k ∈ Finset.range (d + 1), (c k : ℝ) * Real.exp (N + k : ℕ) := by
                dsimp only [S]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [← Real.exp_nat_mul, mul_one, ← mul_assoc, mul_comm (Real.exp (N : ℝ)),
                  mul_assoc, ← Real.exp_add]
                push_cast
                rfl
        _ = (∑ k ∈ Finset.range (d + 1), (c k : ℝ) * Real.exp (N + k : ℕ)) -
              (∑ k ∈ Finset.range (d + 1), (c k : ℝ) * (round (Real.exp (N + k : ℕ)) : ℝ)) := by
                rw [hrec_real, sub_zero]
        _ = ∑ k ∈ Finset.range (d + 1),
              (c k : ℝ) * (Real.exp (N + k : ℕ) - (round (Real.exp (N + k : ℕ)) : ℝ)) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun k _ => (mul_sub _ _ _).symm
    have habs_bound : |Real.exp (N : ℝ) * S| ≤ Cabs / 2 := by
      rw [hid]
      calc
        |∑ k ∈ Finset.range (d + 1),
            (c k : ℝ) * (Real.exp (N + k : ℕ) - (round (Real.exp (N + k : ℕ)) : ℝ))|
            ≤ ∑ k ∈ Finset.range (d + 1),
                |(c k : ℝ) * (Real.exp (N + k : ℕ) - (round (Real.exp (N + k : ℕ)) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (d + 1), |(c k : ℝ)| * (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (abs_sub_round _) (abs_nonneg _)
        _ = Cabs / 2 := by rw [← Finset.sum_mul]; ring
    rw [abs_mul, abs_of_pos (Real.exp_pos (N : ℝ))] at habs_bound
    have hle : |S| ≤ (Cabs / 2) / Real.exp (N : ℝ) :=
      (le_div_iff₀' (Real.exp_pos (N : ℝ))).mpr habs_bound
    linarith
  obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ := hc_ne
  let p : ℚ[X] := ∑ k ∈ Finset.range (d + 1), C (c k : ℚ) * X ^ k
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hc_coeff := congrArg (fun f : ℚ[X] => f.coeff k₀) hp0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hc_coeff
    rw [Finset.sum_eq_single k₀
      (fun b _ hbk => by simp [hbk.symm])
      (fun hnot => absurd hk₀_mem hnot)] at hc_coeff
    simp only [↓reduceIte, mul_one, Int.cast_eq_zero] at hc_coeff
    exact hk₀_ne hc_coeff
  have hp_root : Polynomial.aeval (Real.exp 1) p = 0 := by
    dsimp only [p]
    rw [map_sum]
    convert hS_zero with k
    simp
  exact transcendental_exp_one ⟨p, hp_ne, hp_root⟩

/-- **Unconditional `2 × 2` Hankel non-vanishing**: for infinitely many `n`,
`round (Real.exp n) * round (Real.exp (n + 2)) ≠ round (Real.exp (n + 1)) ^ 2`. -/
theorem hankel_two_infinitely_often_nonzero :
    ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧
      round (Real.exp n) * round (Real.exp (n + 2 : ℕ)) ≠ round (Real.exp (n + 1 : ℕ)) ^ 2 := by
  intro M
  by_contra! hall
  let M₁ : ℕ := max M 1
  let c : ℕ → ℤ := fun k =>
    if k = 0 then round (Real.exp (M₁ + 1 : ℕ))
    else if k = 1 then -round (Real.exp M₁)
    else 0
  have hc0_pos : (3 : ℤ) ≤ round (Real.exp (M₁ + 1 : ℕ)) :=
    round_exp_ge_three (Nat.le_add_left 1 M₁)
  have hc_ne : ∃ k ∈ Finset.range (1 + 1), c k ≠ 0 :=
    ⟨0, by simp, by dsimp only [c]; omega⟩
  have hrec : ∀ n : ℕ, M₁ ≤ n →
      round (Real.exp (M₁ + 1 : ℕ)) * round (Real.exp n) -
        round (Real.exp M₁) * round (Real.exp (n + 1 : ℕ)) = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => ring
    | succ m hm ih =>
      have hm_ge_M : M ≤ m := le_trans (le_max_left _ _) hm
      have hdet := hall m hm_ge_M
      have hum_pos : (0 : ℤ) < round (Real.exp m) := by
        have := round_exp_ge_three (le_trans (le_max_right _ _) hm)
        omega
      have hmul :
          round (Real.exp m) *
            (round (Real.exp (M₁ + 1 : ℕ)) * round (Real.exp (m + 1 : ℕ)) -
              round (Real.exp M₁) * round (Real.exp (m + 2 : ℕ))) =
            round (Real.exp (m + 1 : ℕ)) *
              (round (Real.exp (M₁ + 1 : ℕ)) * round (Real.exp m) -
                round (Real.exp M₁) * round (Real.exp (m + 1 : ℕ))) := by
        linear_combination -(round (Real.exp M₁)) * hdet
      rw [ih, mul_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hum_pos.ne'
  refine not_eventually_linear_recurrence_round_exp 1 c hc_ne ?_
  filter_upwards [eventually_ge_atTop M₁] with n hn
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, add_zero]
  dsimp only [c]
  simp only [↓reduceIte, one_ne_zero, neg_mul]
  linarith [hrec n hn]

/- ### Section 4: Pisot's bidiagonal Hankel determinant bound & exponential-decay exclusion -/

/-- **Pisot's bidiagonal Hankel determinant bound**: for any `d ≥ 1`, `n : ℕ`, and `δ ≥ 0`, if
`distToNearestInt (Real.exp (n + k)) ≤ δ` for all `k ≤ 2 * d`, then the `(d + 1) × (d + 1)` integer
Hankel determinant `det (round (Real.exp (n + i + j)))` is bounded in absolute value by
`(d + 1)! * (Real.exp (n + d) + 1) * ((Real.exp 1 + 1) * δ) ^ d`. -/
theorem hankel_det_bound {d n : ℕ} (_hd : 1 ≤ d) {δ : ℝ} (_hδ : 0 ≤ δ)
    (hbound : ∀ k : ℕ, k ≤ 2 * d → distToNearestInt (Real.exp (n + k : ℕ)) ≤ δ) :
    |((Matrix.det (fun i j : Fin (d + 1) =>
        round (Real.exp (n + i.val + j.val : ℕ))) : ℤ) : ℝ)| ≤
      (((d + 1).factorial : ℝ) * (Real.exp (n + d : ℕ) + 1)) *
        ((Real.exp 1 + 1) * δ) ^ d := by
  let U_int : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
    fun i j => round (Real.exp (n + i.val + j.val : ℕ))
  let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := U_int.map Int.cast
  let L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun i j =>
    if i = j then 1 else if i.val = j.val + 1 then -Real.exp 1 else 0
  have hL_low : L.IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := hij
    have hne : i ≠ j := Fin.ne_of_lt hij
    dsimp only [L]
    rw [if_neg hne, if_neg (by omega)]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_low]
    refine Finset.prod_eq_one fun i _ => ?_
    dsimp only [L]
    simp
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := U * L.transpose
  have hU_apply : ∀ i j : Fin (d + 1),
      U i j = (round (Real.exp (n + i.val + j.val : ℕ)) : ℝ) := fun _ _ => rfl
  have hLt_apply : ∀ i j : Fin (d + 1),
      L.transpose i j = if j = i then 1 else if j.val = i.val + 1 then -Real.exp 1 else 0 :=
    fun _ _ => rfl
  have hU_det : ((U_int.det : ℤ) : ℝ) = B.det := by
    have hcast : ((U_int.det : ℤ) : ℝ) = U.det := by
      simpa [U] using (RingHom.map_det (Int.castRingHom ℝ) U_int)
    rw [hcast]
    dsimp only [B]
    rw [Matrix.det_mul, Matrix.det_transpose, hL_det, mul_one]
  have hB_col0 : ∀ r : Fin (d + 1), |B r 0| ≤ Real.exp (n + d : ℕ) + 1 := by
    intro r
    have hval : B r 0 = (round (Real.exp (n + r.val + 0 : ℕ)) : ℝ) := by
      simp only [B, Matrix.mul_apply, hU_apply, hLt_apply]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb0
        have hb_ne : (0 : Fin (d + 1)) ≠ b := hb0.symm
        have hb_val : (0 : Fin (d + 1)).val ≠ b.val + 1 := by simp
        rw [if_neg hb_ne, if_neg hb_val, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval]
    have hsub := abs_sub_round (Real.exp (n + r.val + 0 : ℕ))
    have hexp_le : Real.exp (n + r.val + 0 : ℕ) ≤ Real.exp (n + d : ℕ) := by
      apply Real.exp_le_exp.mpr
      exact_mod_cast (show n + r.val + 0 ≤ n + d by omega)
    have htri : |(round (Real.exp (n + r.val + 0 : ℕ)) : ℝ)| ≤
        Real.exp (n + r.val + 0 : ℕ) +
          |Real.exp (n + r.val + 0 : ℕ) - (round (Real.exp (n + r.val + 0 : ℕ)) : ℝ)| := by
      have := abs_sub_abs_le_abs_sub
        (round (Real.exp (n + r.val + 0 : ℕ)) : ℝ) (Real.exp (n + r.val + 0 : ℕ))
      rw [abs_of_pos (Real.exp_pos _), abs_sub_comm] at this
      linarith
    linarith
  have hB_succ : ∀ (r : Fin (d + 1)) (k : Fin d),
      |B r k.succ| ≤ (Real.exp 1 + 1) * δ := by
    intro r k
    have hval : B r k.succ =
        (round (Real.exp (n + r.val + (k.val + 1) : ℕ)) : ℝ) -
          Real.exp 1 * (round (Real.exp (n + r.val + k.val : ℕ)) : ℝ) := by
      simp only [B, Matrix.mul_apply, hU_apply, hLt_apply]
      have hne_pair : k.succ ≠ k.castSucc := by
        intro h
        have := congrArg Fin.val h
        simp at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.succ),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_pair.symm, Finset.mem_univ k.castSucc⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase k.succ).erase k.castSucc,
          (round (Real.exp (n + r.val + x.val : ℕ)) : ℝ) *
            (if k.succ = x then 1 else if (k.succ).val = x.val + 1 then -Real.exp 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx1 : x ≠ k.succ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hx2 : x ≠ k.castSucc := (Finset.mem_erase.mp hx).1
        have hx_val : (k.succ).val ≠ x.val + 1 := by
          simp only [Fin.val_succ]
          intro heq
          apply hx2
          ext
          simp only [Fin.val_castSucc]
          omega
        rw [if_neg hx1.symm, if_neg hx_val, mul_zero]
      rw [hrest, add_zero, if_pos rfl, if_neg hne_pair]
      have hcs_val : (k.succ).val = (k.castSucc).val + 1 := by simp
      rw [if_pos hcs_val]
      simp only [Fin.val_succ, Fin.val_castSucc]
      ring
    rw [hval]
    set m₀ : ℕ := r.val + k.val
    have hm₀_le : m₀ ≤ 2 * d := by dsimp only [m₀]; omega
    have hm₁_le : m₀ + 1 ≤ 2 * d := by dsimp only [m₀]; omega
    have h_ident :
        (round (Real.exp (n + r.val + (k.val + 1) : ℕ)) : ℝ) -
          Real.exp 1 * (round (Real.exp (n + r.val + k.val : ℕ)) : ℝ) =
        Real.exp 1 * (Real.exp (n + m₀ : ℕ) - (round (Real.exp (n + m₀ : ℕ)) : ℝ)) -
          (Real.exp (n + (m₀ + 1) : ℕ) - (round (Real.exp (n + (m₀ + 1) : ℕ)) : ℝ)) := by
      have hn0 : n + r.val + k.val = n + m₀ := by dsimp only [m₀]; omega
      have hn1 : n + r.val + (k.val + 1) = n + (m₀ + 1) := by dsimp only [m₀]; omega
      rw [hn0, hn1]
      have hexp_step : Real.exp (n + (m₀ + 1) : ℕ) = Real.exp 1 * Real.exp (n + m₀ : ℕ) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp_step]
      ring
    rw [h_ident]
    have hd0 : |Real.exp (n + m₀ : ℕ) - (round (Real.exp (n + m₀ : ℕ)) : ℝ)| ≤ δ :=
      hbound m₀ hm₀_le
    have hd1 : |Real.exp (n + (m₀ + 1) : ℕ) - (round (Real.exp (n + (m₀ + 1) : ℕ)) : ℝ)| ≤ δ :=
      hbound (m₀ + 1) hm₁_le
    have tri := abs_sub
      (Real.exp 1 * (Real.exp (n + m₀ : ℕ) - (round (Real.exp (n + m₀ : ℕ)) : ℝ)))
      (Real.exp (n + (m₀ + 1) : ℕ) - (round (Real.exp (n + (m₀ + 1) : ℕ)) : ℝ))
    rw [abs_mul, abs_of_pos (Real.exp_pos 1)] at tri
    nlinarith [Real.exp_pos 1]
  rw [hU_det, Matrix.det_apply]
  have hprod_bound : ∀ σ : Equiv.Perm (Fin (d + 1)),
      |Equiv.Perm.sign σ • ∏ i : Fin (d + 1), B (σ i) i| ≤
        (Real.exp (n + d : ℕ) + 1) * ((Real.exp 1 + 1) * δ) ^ d := by
    intro σ
    have hsign_abs : |Equiv.Perm.sign σ • ∏ i : Fin (d + 1), B (σ i) i| =
        |∏ i : Fin (d + 1), B (σ i) i| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simp [hs]
    rw [hsign_abs, Fin.prod_univ_succ, abs_mul, Finset.abs_prod]
    refine mul_le_mul (hB_col0 (σ 0)) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      (by positivity)
    calc
      (∏ k : Fin d, |B (σ k.succ) k.succ|)
          ≤ ∏ _k : Fin d, ((Real.exp 1 + 1) * δ) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun k _ => hB_succ (σ k.succ) k)
      _ = ((Real.exp 1 + 1) * δ) ^ d := by simp
  calc
    |∑ σ : Equiv.Perm (Fin (d + 1)), Equiv.Perm.sign σ • ∏ i : Fin (d + 1), B (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin (d + 1)),
            |Equiv.Perm.sign σ • ∏ i : Fin (d + 1), B (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin (d + 1)),
          (Real.exp (n + d : ℕ) + 1) * ((Real.exp 1 + 1) * δ) ^ d :=
        Finset.sum_le_sum fun σ _ => hprod_bound σ
    _ = (((d + 1).factorial : ℝ) * (Real.exp (n + d : ℕ) + 1)) *
          ((Real.exp 1 + 1) * δ) ^ d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

/-- **Pisot's exponential-decay exclusion for `e^n`**: given Kronecker's Hankel-determinant theorem,
there is *no* `η > 0` for which `distToNearestInt (Real.exp n) ≤ Real.exp (-η * n)` eventually. -/
theorem pisot_no_exp_decay_of_kronecker
    (hKron : ∀ (u : ℕ → ℤ) (d : ℕ), 1 ≤ d →
      (∀ᶠ n : ℕ in atTop,
        Matrix.det (fun i j : Fin (d + 1) => u (n + i.val + j.val)) = 0) →
      ∃ c : ℕ → ℤ, (∃ k ∈ Finset.range (d + 1), c k ≠ 0) ∧
        ∀ᶠ n : ℕ in atTop, ∑ k ∈ Finset.range (d + 1), c k * u (n + k) = 0) :
    ¬ ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      distToNearestInt (Real.exp n) ≤ Real.exp (-η * (n : ℝ)) := by
  rintro ⟨η, hη, hev⟩
  let d : ℕ := max 1 (Nat.ceil (2 / η))
  have hd1 : 1 ≤ d := le_max_left _ _
  have hdη : 2 ≤ (d : ℝ) * η := by
    have hceil : 2 / η ≤ (Nat.ceil (2 / η) : ℝ) := Nat.le_ceil (2 / η)
    have hd_ge : (Nat.ceil (2 / η) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_max_right 1 _)
    have := (div_le_iff₀ hη).mp (hceil.trans hd_ge)
    linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let Kconst : ℝ := ((d + 1).factorial : ℝ) * (Real.exp d + 1) * (Real.exp 1 + 1) ^ d
  have hexp_zero : Tendsto (fun n : ℕ => Kconst * Real.exp (-((n : ℝ)))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ => -((n : ℝ))) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul Kconst
  have hev_lt1 := hexp_zero.eventually (gt_mem_nhds zero_lt_one)
  have hdet_zero : ∀ᶠ n : ℕ in atTop,
      Matrix.det (fun i j : Fin (d + 1) =>
        round (Real.exp (n + i.val + j.val : ℕ))) = 0 := by
    filter_upwards [eventually_ge_atTop (max N₀ 1), hev_lt1] with n hn hlt1
    have hn_N0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hbound_k : ∀ k : ℕ, k ≤ 2 * d →
        distToNearestInt (Real.exp (n + k : ℕ)) ≤ Real.exp (-η * (n : ℝ)) := by
      intro k _
      have hnk : distToNearestInt (Real.exp (n + k : ℕ)) ≤ Real.exp (-η * ((n + k : ℕ) : ℝ)) :=
        hN₀ (n + k) (by omega)
      refine hnk.trans (Real.exp_le_exp.mpr ?_)
      have hcast : (n : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right n k)
      nlinarith
    have hdet_le := hankel_det_bound hd1 (Real.exp_pos _).le hbound_k
    have hrhs_le :
        (((d + 1).factorial : ℝ) * (Real.exp (n + d : ℕ) + 1)) *
            ((Real.exp 1 + 1) * Real.exp (-η * (n : ℝ))) ^ d ≤
          Kconst * Real.exp (-((n : ℝ))) := by
      have hexp_nd : Real.exp (n + d : ℕ) + 1 ≤ (Real.exp d + 1) * Real.exp (n : ℝ) := by
        have h1 : Real.exp (n + d : ℕ) = Real.exp d * Real.exp (n : ℝ) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        have h2 : (1 : ℝ) ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg n)
        nlinarith [Real.exp_pos d]
      have hpow_exp : ((Real.exp 1 + 1) * Real.exp (-η * (n : ℝ))) ^ d =
          (Real.exp 1 + 1) ^ d * Real.exp (-((d : ℝ) * η * (n : ℝ))) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
      rw [hpow_exp]
      have hexp_prod : Real.exp (n : ℝ) * Real.exp (-((d : ℝ) * η * (n : ℝ))) ≤
          Real.exp (-((n : ℝ))) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      calc
        (((d + 1).factorial : ℝ) * (Real.exp (n + d : ℕ) + 1)) *
            ((Real.exp 1 + 1) ^ d * Real.exp (-((d : ℝ) * η * (n : ℝ))))
            ≤ (((d + 1).factorial : ℝ) * ((Real.exp d + 1) * Real.exp (n : ℝ))) *
                ((Real.exp 1 + 1) ^ d * Real.exp (-((d : ℝ) * η * (n : ℝ)))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left hexp_nd (by positivity)
        _ = Kconst * (Real.exp (n : ℝ) * Real.exp (-((d : ℝ) * η * (n : ℝ)))) := by
              dsimp only [Kconst]; ring
        _ ≤ Kconst * Real.exp (-((n : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp_prod (by dsimp only [Kconst]; positivity)
    have hlt : |((Matrix.det (fun i j : Fin (d + 1) =>
        round (Real.exp (n + i.val + j.val : ℕ))) : ℤ) : ℝ)| < 1 :=
      (hdet_le.trans hrhs_le).trans_lt hlt1
    have hint_lt : |Matrix.det (fun i j : Fin (d + 1) =>
        round (Real.exp (n + i.val + j.val : ℕ)))| < 1 := by exact_mod_cast hlt
    exact Int.abs_lt_one_iff.mp hint_lt
  obtain ⟨c, hc_ne, hrec⟩ := hKron (fun m => round (Real.exp m)) d hd1 hdet_zero
  exact not_eventually_linear_recurrence_round_exp d c hc_ne hrec

/- ### Section 5: Dyadic block-maximum transfer, `H1`, `H2`, and `main` -/

lemma dyadic_sup_tendsto_zero_of_tendsto_zero {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (ha_zero : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      (Finset.Icc n (2 * n)).sup' ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ a)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp ha_zero) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn => ?_⟩
  let B := (Finset.Icc n (2 * n)).sup' ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ a
  have hB_nn : 0 ≤ B :=
    le_trans (ha_nn n) (Finset.le_sup' a (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hB_le : B ≤ ε / 2 := by
    refine Finset.sup'_le _ _ fun k hk => ?_
    have hnk : N₀ ≤ k := le_trans hn (Finset.mem_Icc.mp hk).1
    have hd := hN₀ k hnk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn k)] at hd
    exact hd.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hB_nn]
  linarith

/-- **Kronecker's Hankel-determinant theorem (`H1`, 1881 — known unconditionally, Bugeaud 2012
Lemma 1.3)**:
any integer sequence `u : ℕ → ℤ` whose `(d + 1) × (d + 1)` Hankel determinants eventually vanish
satisfies a non-trivial eventual integer linear recurrence of order `≤ d`. -/
def H1 : Prop :=
  ∀ (u : ℕ → ℤ) (d : ℕ), 1 ≤ d →
    (∀ᶠ n : ℕ in atTop,
      Matrix.det (fun i j : Fin (d + 1) => u (n + i.val + j.val)) = 0) →
    ∃ c : ℕ → ℤ, (∃ k ∈ Finset.range (d + 1), c k ≠ 0) ∧
      ∀ᶠ n : ℕ in atTop, ∑ k ∈ Finset.range (d + 1), c k * u (n + k) = 0

/-- **Dyadic Vijayaraghavan–Pisot block-maximum dichotomy (`H2`, open research core)**:
letting `B(n) := max_{n ≤ k ≤ 2n} distToNearestInt (Real.exp k)`, there exists `δ > 0` such that
eventually `δ ≤ B(n) + (-Real.log (B(n))) / n`. (Satisfied both by equidistributed sequences and
by Pisot geometric-decay sequences `‖ξ α^n‖ ≈ e^{-c n}`, so `H2` alone does not imply
`problem_10_2` without Hermite's transcendence theorem, Pisot's Hankel bound, and `H1`.) -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    let B : ℝ :=
      (Finset.Icc n (2 * n)).sup' ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun k => distToNearestInt (Real.exp k))
    δ ≤ B + (-Real.log B) / (n : ℝ)

theorem main : H1 → H2 → type_of% @Bugeaud01.problem_10_2 := by
  intro hKron hDich hTend
  obtain ⟨δ, hδ_pos, hDich_ev⟩ := hDich
  have hB_zero : Tendsto (fun n : ℕ =>
      (Finset.Icc n (2 * n)).sup' ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun k => distToNearestInt (Real.exp k))) atTop (𝓝 0) :=
    dyadic_sup_tendsto_zero_of_tendsto_zero (fun k => distToNearestInt_nonneg (Real.exp k)) hTend
  have hB_small := hB_zero.eventually (gt_mem_nhds (half_pos hδ_pos))
  have hexp_decay : ∀ᶠ n : ℕ in atTop,
      distToNearestInt (Real.exp n) ≤ Real.exp (-(δ / 2) * (n : ℝ)) := by
    filter_upwards [hDich_ev, hB_small, eventually_ge_atTop 1] with n hDn hBs hn1
    let B : ℝ := (Finset.Icc n (2 * n)).sup' ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      (fun k => distToNearestInt (Real.exp k))
    change δ ≤ B + (-Real.log B) / (n : ℝ) at hDn
    change B < δ / 2 at hBs
    have hn_mem : n ∈ Finset.Icc n (2 * n) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have han_le_B : distToNearestInt (Real.exp n) ≤ B :=
      Finset.le_sup' (fun k : ℕ => distToNearestInt (Real.exp k)) hn_mem
    have hB_pos : 0 < B := lt_of_lt_of_le (distToNearestInt_exp_pos hn1) han_le_B
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlog_div : δ / 2 ≤ (-Real.log B) / (n : ℝ) := by linarith
    have hlog_le : Real.log B ≤ -(δ / 2) * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hlog_div hn_pos.le
      rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul
      linarith
    have hB_exp : B ≤ Real.exp (-(δ / 2) * (n : ℝ)) := by
      rw [← Real.exp_log hB_pos]
      exact Real.exp_le_exp.mpr hlog_le
    exact han_le_B.trans hB_exp
  exact pisot_no_exp_decay_of_kronecker hKron ⟨δ / 2, half_pos hδ_pos, hexp_decay⟩

end OMA.R_Bugeaud01_problem_10_2_R1
