import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1
import Mathlib

-- Credit: @i-kacba

/-! # Total upward error for the split-prime valuation of A105751

For the Gaussian product z(n) = ∏(1+ki) and its imaginary part a(n), put
X(n) = (p−1)vₚ(a(n))/n. Below any cutoff N the sum of max(0,X(n)−1)
is at most 15(p−1)(1+floor(log₂ N))³ for every odd prime p.
On each dyadic block we bound the total excess over half the p-adic
valuation of the Gaussian norm by 4·2ʲ·(j+1)², uniformly in the prime.
In a binary subdivision, the smaller of the two child maxima is bounded
by the width of the parent interval times a logarithmic height factor.
Summing those bounds over the tree controls every term, at every height.

H1 bounds the average valuation of ∏(1+k²). It follows from counting
the roots of x²+1 modulo each prime power. H2 asks about the reduced
numerator of 1−u(n) for a rational unit-circle orbit. It uses the identity
(1−u(n))·Norm(z(n)) = 2·a(n)². The dyadic estimate also bounds the
total numerator valuation, leaving isolated large values open.

References: Peter Bala, OEIS A105751 (the imaginary-part conjecture);
J. Cilleruelo, The least common multiple of a quadratic sequence, §2.3,
doi:10.1112/S0010437X10005191 (prime-power root counts). The Gaussian
representation and parts of the norm count use @skhakim's reduction #2836.
The short Gaussian segment estimate and height argument build on #120321
and #120796. The earlier adjacent-unit obstruction is in @steveDOTdigital's
desk note #97847. -/

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2

/- Separation of positive-excess indices using the valuation of the Gaussian norm.

The short-segment estimate is adapted from `MollSplitSeparation.lean` and the
p = 5 separation in OMA PR #120321.
-/

namespace MollNormSpacing

theorem prefix_norm (n : ℕ) :
    let z : GaussianInt := ∏ k ∈ Finset.range (n + 1), ⟨1, (k : ℤ)⟩
    z.re ^ 2 + z.im ^ 2 = ((∏ k ∈ Finset.range (n + 1), (1 + k ^ 2) : ℕ) : ℤ) := by
  intro z
  let f (k : ℕ) : GaussianInt := ⟨1, (k : ℤ)⟩
  have hcoords : z.norm = z.re ^ 2 + z.im ^ 2 := by
    rw [Zsqrtd.norm_def]
    ring
  rw [← hcoords, Nat.cast_prod]
  change Zsqrtd.normMonoidHom (∏ k ∈ Finset.range (n + 1), f k) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro k _
  change (f k).norm = _
  rw [Zsqrtd.norm_def]
  dsimp [f]
  ring

private theorem norm_valuation_le_append {p : ℕ} (hp : p.Prime) (n h : ℕ) :
    padicValNat p (∏ k ∈ Finset.range (n + 1), (1 + k ^ 2)) ≤
    padicValNat p (∏ k ∈ Finset.range (n + h + 1), (1 + k ^ 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [show n + h + 1 = (n + 1) + h by omega,
    Finset.prod_range_add (fun k : ℕ => 1 + k ^ 2) (n + 1) h, padicValNat.mul]
  · exact Nat.le_add_right _ _
  all_goals exact Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity

private theorem real_valuation_le_half_norm {p N : ℕ} (hp : p.Prime) {z : GaussianInt}
    (hN₀ : N ≠ 0) (hN : z.re ^ 2 + z.im ^ 2 = (N : ℤ))
    (him : padicValNat p N / 2 < padicValInt p z.im) :
    z.re ≠ 0 ∧ padicValInt p z.re ≤ padicValNat p N / 2 := by
  let m := padicValNat p N / 2 + 1
  have hI : (p : ℤ) ^ m ∣ z.im :=
    (padicValInt_dvd_iff_of_ne_one hp.ne_one _ _).mpr (Or.inr (by dsimp [m]; omega))
  have hR : ¬(p : ℤ) ^ m ∣ z.re := by
    intro h
    have hsR := mul_dvd_mul h h
    have hsI := mul_dvd_mul hI hI
    rw [← pow_add, ← pow_two] at hsR hsI
    have hsum := dvd_add hsR hsI
    rw [hN] at hsum
    rcases (padicValInt_dvd_iff_of_ne_one hp.ne_one _ _).mp hsum with hz | hv
    · exact hN₀ (by exact_mod_cast hz)
    · rw [padicValInt.of_nat] at hv
      dsimp [m] at hv
      omega
  refine ⟨fun h => hR (h ▸ dvd_zero _), ?_⟩
  by_contra! h
  exact hR ((padicValInt_dvd_iff_of_ne_one hp.ne_one _ _).mpr (Or.inr (by dsimp [m]; omega)))

/-- The smaller norm excess is bounded by the imaginary valuation of the intervening product. -/
theorem min_norm_excess_le_segment_valuation {p n h : ℕ} (hp : p.Prime)
    (hne : (∏ k ∈ Finset.range h, (⟨1, ((n + 1 + k : ℕ) : ℤ)⟩ : GaussianInt)).im ≠ 0) :
    let z (m : ℕ) : GaussianInt := ∏ k ∈ Finset.range (m + 1), ⟨1, (k : ℤ)⟩
    let T (m : ℕ) : ℕ := padicValNat p (∏ k ∈ Finset.range (m + 1), (1 + k ^ 2))
    let e (m : ℕ) : ℕ := padicValInt p (z m).im - T m / 2
    min (e n) (e (n + h)) ≤
      padicValInt p (∏ k ∈ Finset.range h, (⟨1, ((n + 1 + k : ℕ) : ℤ)⟩ : GaussianInt)).im := by
  intro z T e
  let B : GaussianInt := ∏ k ∈ Finset.range h, ⟨1, ((n + 1 + k : ℕ) : ℤ)⟩
  let E := min (e n) (e (n + h))
  change E ≤ padicValInt p B.im
  by_cases hE : E = 0
  · rw [hE]
    exact Nat.zero_le _
  have he : 0 < e n := lt_of_lt_of_le (Nat.pos_of_ne_zero hE) (min_le_left _ _)
  have hf : 0 < e (n + h) := lt_of_lt_of_le (Nat.pos_of_ne_zero hE) (min_le_right _ _)
  have he' : T n / 2 < padicValInt p (z n).im := by dsimp only [e] at he; omega
  have hT : T n ≤ T (n + h) := norm_valuation_le_append hp n h
  have hN : (∏ k ∈ Finset.range (n + 1), (1 + k ^ 2) : ℕ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  obtain ⟨hR₀, hR⟩ := real_valuation_le_half_norm hp hN (prefix_norm n) he'
  let c := padicValInt p (z n).re
  change c ≤ T n / 2 at hR
  have hprod : z (n + h) = z n * B := by
    dsimp only [z, B]
    rw [show n + h + 1 = (n + 1) + h by omega, Finset.prod_range_add]
  have hI : (p : ℤ) ^ (c + E) ∣ (z n).im := by
    apply (padicValInt_dvd_iff_of_ne_one hp.ne_one _ _).mpr
    apply Or.inr
    dsimp only [E, e]
    omega
  have hJ : (p : ℤ) ^ (c + E) ∣ (z (n + h)).im := by
    apply (padicValInt_dvd_iff_of_ne_one hp.ne_one _ _).mpr
    apply Or.inr
    dsimp only [E, e] at hf ⊢
    omega
  rw [hprod, Zsqrtd.im_mul] at hJ
  have hMul : (p : ℤ) ^ (c + E) ∣ (z n).re * B.im := by
    simpa only [add_sub_cancel_right] using dvd_sub hJ (dvd_mul_of_dvd_left hI B.re)
  have hB₀ : B.im ≠ 0 := hne
  have hval := ((padicValInt_dvd_iff_of_ne_one hp.ne_one _ _).mp hMul).resolve_left
    (mul_ne_zero hR₀ hB₀)
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValInt.mul hR₀ hB₀] at hval
  change c + E ≤ c + padicValInt p B.im at hval
  omega

private theorem short_rotated_bounds (h n : ℕ) (hhn : 2 * h ≤ n) :
    let z := ∏ j ∈ Finset.range h, (⟨((n + 1 + j : ℕ) : ℤ), 1⟩ : GaussianInt)
    0 < z.re ∧ (if h = 0 then 0 else 1) ≤ z.im ∧ (n : ℤ) * z.im ≤ 2 * (h : ℤ) * z.re := by
  let R (d : ℕ) : GaussianInt := ∏ j ∈ Finset.range d, ⟨((n + 1 + j : ℕ) : ℤ), 1⟩
  change 0 < (R h).re ∧ (if h = 0 then 0 else 1) ≤ (R h).im ∧
    (n : ℤ) * (R h).im ≤ 2 * (h : ℤ) * (R h).re
  induction h with
  | zero => simp [R]
  | succ h ih =>
    obtain ⟨hA, hB, hAB⟩ := ih (by omega)
    set A := (R h).re
    set B := (R h).im
    have hB₀ : 0 ≤ B := by split at hB <;> omega
    have hn₀ : (0 : ℤ) < n := by omega
    have hh : 2 * (h : ℤ) ≤ n := by omega
    have hBA : B ≤ A := by
      apply le_of_mul_le_mul_left _ hn₀
      exact hAB.trans (mul_le_mul_of_nonneg_right hh hA.le)
    let k : ℤ := ↑(n + 1 + h : ℕ)
    have hk : 1 < k := by dsimp [k]; omega
    have hk₀ : 0 ≤ k := by omega
    have hstep : R (h + 1) = R h * (⟨k, 1⟩ : GaussianInt) := Finset.prod_range_succ _ h
    have hstepA : (R (h + 1)).re = k * A - B := by
      rw [hstep]
      change A * k + -1 * B * 1 = k * A - B
      ring
    have hstepB : (R (h + 1)).im = k * B + A := by
      rw [hstep]
      change A * 1 + B * k = k * B + A
      ring
    rw [hstepA, hstepB, if_neg (Nat.succ_ne_zero _)]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · have hlt := mul_lt_mul_of_pos_right hk hA
      linarith
    · have hmul := mul_nonneg hk₀ hB₀
      omega
    · have hk' : 2 * ((h : ℤ) + 1) ≤ 2 * k - (n : ℤ) := by dsimp [k]; omega
      have hBA' := mul_le_mul_of_nonneg_left hBA (by positivity : 0 ≤ 2 * ((h : ℤ) + 1))
      have hA' := mul_le_mul_of_nonneg_right hk' hA.le
      have hAB' := mul_le_mul_of_nonneg_left hAB hk₀
      linarith only [hBA', hA', hAB']

private theorem short_segment_natAbs_le (h n : ℕ) :
    (∏ j ∈ Finset.range h, (⟨1, ((n + 1 + j : ℕ) : ℤ)⟩ : GaussianInt)).im.natAbs ≤
      (n + h + 2) ^ h := by
  let f (j : ℕ) : GaussianInt := ⟨1, ((n + 1 + j : ℕ) : ℤ)⟩
  let z : GaussianInt := ∏ j ∈ Finset.range h, f j
  have hfactor (j : ℕ) (hj : j ∈ Finset.range h) : ‖(f j : ℂ)‖ ≤ (n : ℝ) + h + 2 := by
    have hj' : (j : ℝ) ≤ h := by exact_mod_cast (Finset.mem_range.mp hj).le
    calc
      _ ≤ 1 + ((n : ℝ) + 1 + j) := by
        simpa [f, abs_of_nonneg, show (0 : ℝ) ≤ n + 1 + j by positivity] using
          Complex.norm_le_abs_re_add_abs_im (f j : ℂ)
      _ ≤ _ := by linarith
  have hsize : ‖(z : ℂ)‖ ≤ ((n : ℝ) + h + 2) ^ h := by
    change ‖GaussianInt.toComplex (∏ j ∈ Finset.range h, f j)‖ ≤ _
    rw [map_prod, Complex.norm_prod]
    simpa using Finset.prod_le_prod (fun j _ => norm_nonneg (f j : ℂ)) hfactor
  have him : (z.im.natAbs : ℝ) ≤ ((n : ℝ) + h + 2) ^ h := by
    simpa using (Complex.abs_im_le_norm (z : ℂ)).trans hsize
  exact_mod_cast him

/-- A positive segment of length at most half its starting index has nonzero imaginary
part and a logarithmic bound on its valuation at any base greater than one. -/
theorem short_segment_bound {p h n : ℕ} (hp : 1 < p) (hh : 0 < h) (hhn : 2 * h ≤ n) :
    (∏ j ∈ Finset.range h, (⟨1, ((n + 1 + j : ℕ) : ℤ)⟩ : GaussianInt)).im ≠ 0 ∧
    padicValInt p (∏ j ∈ Finset.range h, (⟨1, ((n + 1 + j : ℕ) : ℤ)⟩ : GaussianInt)).im ≤
      h * (Nat.log p (n + h + 2) + 1) := by
  constructor
  · let i : GaussianInt := ⟨0, 1⟩
    let z : GaussianInt := ∏ j ∈ Finset.range h, ⟨((n + 1 + j : ℕ) : ℤ), 1⟩
    obtain ⟨hA, hB, _⟩ : 0 < z.re ∧ (if h = 0 then 0 else 1) ≤ z.im ∧
        (n : ℤ) * z.im ≤ 2 * (h : ℤ) * z.re := short_rotated_bounds h n hhn
    have hB' : 0 < z.im := by rw [if_neg hh.ne'] at hB; omega
    have hrot :
        (∏ j ∈ Finset.range h, (⟨1, ((n + 1 + j : ℕ) : ℤ)⟩ : GaussianInt)) = i ^ h * star z := by
      dsimp only [z]
      have hpow : (∏ _j ∈ Finset.range h, i) = i ^ h := by simp
      rw [star_prod, ← hpow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      ext <;> simp [i, Zsqrtd.re_mul, Zsqrtd.im_mul]
    have hisq : i * i = -1 := by decide
    have hcases (d : ℕ) : i ^ d = 1 ∨ i ^ d = i ∨ i ^ d = -1 ∨ i ^ d = -i := by
      induction d with
      | zero => simp
      | succ d ih =>
        rcases ih with hd | hd | hd | hd <;> rw [pow_succ, hd] <;> simp [hisq]
    rcases hcases h with ht | ht | ht | ht <;> rw [hrot, ht]
    · simpa using hB'.ne'
    · simpa [i, Zsqrtd.im_mul] using hA.ne'
    · simpa using hB'.ne'
    · simpa [i, Zsqrtd.im_mul, neg_mul] using hA.ne'
  · have hbase := (Nat.lt_pow_succ_log_self hp (n + h + 2)).le
    calc
      _ ≤ Nat.log p ((n + h + 2) ^ h) :=
        (padicValNat_le_nat_log _).trans (Nat.log_mono_right (short_segment_natAbs_le h n))
      _ ≤ Nat.log p ((p ^ (Nat.log p (n + h + 2) + 1)) ^ h) :=
        Nat.log_mono_right (Nat.pow_le_pow_left hbase h)
      _ = _ := by rw [← pow_mul, Nat.log_pow hp, mul_comm]

/-- Norm excesses at two close indices obey a logarithmic short-segment bound. -/
theorem min_norm_excess_le_short_segment_log {p n h : ℕ} (hp : p.Prime)
    (hh : 0 < h) (hshort : 2 * h ≤ n) :
    let z (m : ℕ) : GaussianInt := ∏ k ∈ Finset.range (m + 1), ⟨1, (k : ℤ)⟩
    let T (m : ℕ) : ℕ := padicValNat p (∏ k ∈ Finset.range (m + 1), (1 + k ^ 2))
    let e (m : ℕ) : ℕ := padicValInt p (z m).im - T m / 2
    min (e n) (e (n + h)) ≤ h * (Nat.log p (n + h + 2) + 1) := by
  obtain ⟨hne, hb⟩ := short_segment_bound hp.one_lt hh hshort
  exact (min_norm_excess_le_segment_valuation hp hne).trans hb

end MollNormSpacing

/- The normalized squared Gaussian product as a rational rotation orbit. -/

namespace MollNormOrbit

open Finset

/- Gaussian representation from @skhakim, reduction #2836. -/
lemma prod_complex_eq_gaussianInt (n : ℕ) :
    ∏ k ∈ Finset.range (n + 1), ((1 : ℂ) + (k : ℂ) * Complex.I) =
      ((∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).re : ℂ) +
      ((∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).im : ℂ) * Complex.I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ (n := n + 1), Finset.prod_range_succ (n := n + 1), ih]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).im : ℂ) *
      ((n : ℂ) + 1) * hI2

lemma a_eq_gaussianInt_im (n : ℕ) :
    OeisA105751.a n = (∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).im := by
  unfold OeisA105751.a
  dsimp only
  rw [prod_complex_eq_gaussianInt]
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  exact Int.floor_intCast _

/-- Rational unit-circle coordinates of the square of the normalized Gaussian product. -/
theorem orbit_witness :
    ∃ u v : ℕ → ℚ, u 0 = 1 ∧ v 0 = 0 ∧
      (∀ n : ℕ, let k : ℚ := (n:ℚ)+1
                (1+k^2)*u (n+1) = (1-k^2)*u n - 2*k*v n ∧
                (1+k^2)*v (n+1) = 2*k*u n + (1-k^2)*v n) ∧
      ∀ n : ℕ, (1-u n) * ((∏ k ∈ range (n+1), (1+k^2) : ℕ) : ℚ) =
        2*(OeisA105751.a n : ℚ)^2 := by
  let z (n : ℕ) := ∏ k ∈ range (n+1), (⟨1,(k:ℤ)⟩ : GaussianInt)
  let x (n : ℕ) : ℚ := (z n).re
  let y (n : ℕ) : ℚ := (z n).im
  let B (n : ℕ) : ℕ := ∏ k ∈ range (n+1), (1+k^2)
  have hB (n : ℕ) : 0 < B n := Finset.prod_pos (fun _ _ => by positivity)
  have hn (n : ℕ) : x n ^ 2 + y n ^ 2 = B n := by
    dsimp only [x,y,z,B]; exact_mod_cast MollNormSpacing.prefix_norm n
  have hx (n : ℕ) : x (n+1) = x n - ((n:ℚ)+1)*y n := by
    have hz : z (n+1) = z n * ⟨1, (n+1 : ℕ)⟩ := prod_range_succ _ _
    simp only [x,y,hz,Zsqrtd.re_mul]; push_cast; ring
  have hy (n : ℕ) : y (n+1) = y n + ((n:ℚ)+1)*x n := by
    have hz : z (n+1) = z n * ⟨1, (n+1 : ℕ)⟩ := prod_range_succ _ _
    simp only [x,y,hz,Zsqrtd.im_mul]; push_cast; ring
  have hb (n : ℕ) : (B (n+1) : ℚ) = (B n : ℚ)*(1+((n:ℚ)+1)^2) := by
    have h : B (n+1) = B n * (1+(n+1)^2) := prod_range_succ _ _
    exact_mod_cast h
  refine ⟨fun n => (x n ^ 2 - y n ^ 2) / B n, fun n => 2*x n*y n / B n,
    by simp [x,y,z,B], by simp [x,y,z,B], ?_, ?_⟩
  · intro n k
    have h0 : (B n : ℚ) ≠ 0 := by exact_mod_cast (hB n).ne'
    have hk : 1+k^2 ≠ 0 := by positivity
    change _ * (_ / _) = _ ∧ _ * (_ / _) = _
    rw [hx,hy,hb]
    dsimp only [k] at hk ⊢
    constructor <;> field_simp [h0,hk] <;> ring
  · intro n
    have h0 : (B n : ℚ) ≠ 0 := by exact_mod_cast (hB n).ne'
    have hy' : (OeisA105751.a n : ℚ) = y n := by
      dsimp only [y,z]
      exact_mod_cast a_eq_gaussianInt_im n
    change (1-(x n^2-y n^2)/B n) * (B n : ℚ) = _
    rw [hy']
    rw [sub_mul, one_mul, div_mul_cancel₀ _ h0, ← hn]
    ring

end MollNormOrbit

/-
The counting argument is classical. See Javier Cilleruelo, "The least common
multiple of a quadratic sequence", Compos. Math. 147 (2011), §2.3,
Corollary 1 and Lemma 3, doi:10.1112/S0010437X10005191.

The finite layer count and geometric-floor induction adapt @skhakim's
Lean proof in open-math-agents #2836.
-/

namespace MollNormCount

open Finset

private lemma root_residue {p j k r : ℕ} (hp : p.Prime) (hpOdd : 2 < p)
    (hj : 0 < j) (hk : p ^ j ∣ 1 + k ^ 2) (hr : p ^ j ∣ 1 + r ^ 2) :
    (k : ZMod (p ^ j)) = (r : ZMod (p ^ j)) ∨
      (k : ZMod (p ^ j)) = -(r : ZMod (p ^ j)) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hkz : (p : ℤ) ^ j ∣ 1 + (k : ℤ) ^ 2 := by exact_mod_cast hk
  have hrz : (p : ℤ) ^ j ∣ 1 + (r : ℤ) ^ 2 := by exact_mod_cast hr
  have hprod : (p : ℤ) ^ j ∣ ((k : ℤ) - r) * ((k : ℤ) + r) := by
    rw [show ((k : ℤ) - r) * ((k : ℤ) + r) = (1 + (k : ℤ) ^ 2) - (1 + (r : ℤ) ^ 2) by ring]
    exact dvd_sub hkz hrz
  have hpr : ¬ (p : ℤ) ∣ (r : ℤ) := by
    intro h
    have hone : (p : ℤ) ∣ 1 := by
      rw [show (1 : ℤ) = (1 + (r : ℤ) ^ 2) - (r : ℤ) * r by ring]
      exact dvd_sub ((dvd_pow_self _ hj.ne').trans hrz) (dvd_mul_of_dvd_left h _)
    exact hpz.not_isUnit (isUnit_of_dvd_one hone)
  have hpTwo : ¬ (p : ℤ) ∣ 2 := by
    intro h
    exact hpOdd.not_ge (Nat.le_of_dvd (by decide : 0 < 2) (Int.ofNat_dvd.mp h))
  have not_both (hsub : (p : ℤ) ∣ (k : ℤ) - r)
      (hadd : (p : ℤ) ∣ (k : ℤ) + r) : False := by
    have htwoR : (p : ℤ) ∣ 2 * (r : ℤ) := by
      rw [show (2 : ℤ) * r = ((k : ℤ) + r) - ((k : ℤ) - r) by ring]
      exact dvd_sub hadd hsub
    exact (hpz.dvd_or_dvd htwoR).elim hpTwo hpr
  by_cases hsub : (p : ℤ) ∣ (k : ℤ) - r
  · left
    have hdvd := hpz.pow_dvd_of_dvd_mul_right j (not_both hsub) hprod
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd ((k : ℤ) - r) (p ^ j)).mpr
      (by simpa only [Nat.cast_pow] using hdvd)
    push_cast at hzero
    exact sub_eq_zero.mp hzero
  · right
    have hdvd := hpz.pow_dvd_of_dvd_mul_left j hsub hprod
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd ((k : ℤ) + r) (p ^ j)).mpr
      (by simpa only [Nat.cast_pow] using hdvd)
    push_cast at hzero
    linear_combination hzero

private lemma card_roots_le {p j n : ℕ} (hp : p.Prime) (hpOdd : 2 < p)
    (hj : 0 < j) :
    #((range (n + 1)).filter (fun k : ℕ => p ^ j ∣ 1 + k ^ 2)) ≤
      2 * (n / p ^ j + 1) := by
  let q := p ^ j
  let S := (range (n + 1)).filter (fun k : ℕ => q ∣ 1 + k ^ 2)
  change #S ≤ _
  by_cases hS : S.Nonempty
  · obtain ⟨r, hr⟩ := hS
    have hrRoot := (mem_filter.mp hr).2
    let residues : Finset (ZMod q) := {(r : ZMod q), -(r : ZMod q)}
    have hResidues : #residues ≤ 2 := by
      exact Finset.card_le_two
    have hcount : #S ≤ #((range (n / q + 1)) ×ˢ residues) := by
      refine Finset.card_le_card_of_injOn (fun k : ℕ => (k / q, (k : ZMod q))) ?_ ?_
      · intro k hk
        have hk' := mem_filter.mp (show k ∈ S from hk)
        exact mem_product.mpr
          ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.mp
            (mem_range.mp hk'.1)))), by
              simpa only [residues, mem_insert, mem_singleton] using
                root_residue hp hpOdd hj hk'.2 hrRoot⟩
      · intro a _ b _ hab
        have hdiv : a / q = b / q := congrArg Prod.fst hab
        have hmod : a % q = b % q :=
          (ZMod.natCast_eq_natCast_iff' a b q).mp (congrArg Prod.snd hab)
        calc
          a = q * (a / q) + a % q := (Nat.div_add_mod a q).symm
          _ = q * (b / q) + b % q := by rw [hdiv, hmod]
          _ = b := Nat.div_add_mod b q
    rw [card_product, card_range] at hcount
    simpa only [mul_comm 2] using
      hcount.trans (Nat.mul_le_mul_left (n / q + 1) hResidues)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, card_empty]
    exact Nat.zero_le _

private lemma sum_div_pow_le {p : ℕ} (hp : 2 ≤ p) (n L : ℕ) :
    (p - 1) * (∑ j ∈ Icc 1 L, n / p ^ j) ≤ n := by
  have hstep : ∀ l : ℕ, (p - 1) * (∑ j ∈ Icc 1 l, n / p ^ j) + n / p ^ l ≤ n := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
        have hI : Icc 1 (l + 1) = insert (l + 1) (Icc 1 l) := by
          ext x
          simp only [mem_Icc, mem_insert]
          omega
        rw [hI, sum_insert (by simp), mul_add]
        have hdiv : n / p ^ (l + 1) = (n / p ^ l) / p := by
          rw [pow_succ, Nat.div_div_eq_div_mul]
        have hmul : p * (n / p ^ (l + 1)) ≤ n / p ^ l := by
          rw [hdiv, mul_comm]
          exact Nat.div_mul_le_self _ _
        have hdist : (p - 1) * (n / p ^ (l + 1)) + n / p ^ (l + 1) =
            p * (n / p ^ (l + 1)) := by
          rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ p)]
        omega
  exact (Nat.le_add_right _ _).trans (hstep L)

/-- A finite upper bound for the valuation of the product of the norms
`1 + k ^ 2`, including the harmless factor at `k = 0`. -/
theorem padicValNat_norm_prod_le {p n : ℕ} (hp : p.Prime) (hpOdd : 2 < p) :
    (p - 1) * padicValNat p (∏ k ∈ range (n + 1), (1 + k ^ 2)) ≤
      2 * n + 2 * (p - 1) * Nat.log p (n ^ 2 + 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let L := Nat.log p (n ^ 2 + 1)
  have hnz (k : ℕ) : 1 + k ^ 2 ≠ 0 := by omega
  have hprod (S : Finset ℕ) :
      padicValNat p (∏ k ∈ S, (1 + k ^ 2)) = ∑ k ∈ S, padicValNat p (1 + k ^ 2) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
        rw [prod_insert ha, sum_insert ha, padicValNat.mul (hnz a), ih]
        exact Finset.prod_ne_zero_iff.mpr (fun k _ => hnz k)
  have hlayers :
      (∑ k ∈ range (n + 1), padicValNat p (1 + k ^ 2)) =
        ∑ j ∈ Icc 1 L, #((range (n + 1)).filter (fun k : ℕ => p ^ j ∣ 1 + k ^ 2)) := by
    have hterm (k : ℕ) (hk : k ∈ range (n + 1)) :
        padicValNat p (1 + k ^ 2) =
          ∑ j ∈ Icc 1 L, if p ^ j ∣ 1 + k ^ 2 then 1 else 0 := by
      have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hv : padicValNat p (1 + k ^ 2) ≤ L := by
        apply (padicValNat_le_nat_log _).trans
        exact Nat.log_mono_right (by have h := Nat.pow_le_pow_left hk' 2; omega)
      have hfilter : ((Icc 1 L).filter (fun j : ℕ => p ^ j ∣ 1 + k ^ 2)) =
          Icc 1 (padicValNat p (1 + k ^ 2)) := by
        ext j
        simp only [mem_filter, mem_Icc, padicValNat_dvd_iff_le (hnz k)]
        omega
      rw [← sum_filter, hfilter, sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
      omega
    rw [sum_congr rfl hterm, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hbound :
      (∑ j ∈ Icc 1 L, #((range (n + 1)).filter (fun k : ℕ => p ^ j ∣ 1 + k ^ 2))) ≤
        2 * ((∑ j ∈ Icc 1 L, n / p ^ j) + L) := by
    calc
      _ ≤ ∑ j ∈ Icc 1 L, 2 * (n / p ^ j + 1) :=
        sum_le_sum fun j hj => card_roots_le hp hpOdd (mem_Icc.mp hj).1
      _ = _ := by simp [← mul_sum, sum_add_distrib, Nat.card_Icc]
  rw [hprod, hlayers]
  calc
    _ ≤ (p - 1) * (2 * ((∑ j ∈ Icc 1 L, n / p ^ j) + L)) :=
      Nat.mul_le_mul_left _ hbound
    _ = 2 * ((p - 1) * (∑ j ∈ Icc 1 L, n / p ^ j)) + 2 * (p - 1) * L := by ring
    _ ≤ 2 * n + 2 * (p - 1) * L :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 (sum_div_pow_le hp.two_le n L)) _

/-- The same bound with one extra logarithmic layer. -/
theorem padicValNat_norm_prod_le_log_succ {p n : ℕ} (hp : p.Prime) (hpOdd : 2 < p) :
    (p - 1) * padicValNat p (∏ k ∈ range (n + 1), (1 + k ^ 2)) ≤
      2 * n + 2 * (p - 1) * (Nat.log p (n ^ 2 + 1) + 1) :=
  (padicValNat_norm_prod_le hp hpOdd).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _)

end MollNormCount

namespace MollNormBaseline

open Filter Finset
open scoped Topology

private theorem norm_prod_bound_rat {p n : ℕ} (hp : Nat.Prime p) (hpOdd : 2 < p) :
    ((p : ℚ) - 1) * (padicValNat p (∏ k ∈ range (n + 1), (1 + k ^ 2)) : ℚ) ≤
      2 * (n : ℚ) + 2 * ((p : ℚ) - 1) * (Nat.log p (n ^ 2 + 1) : ℚ) := by
  have h :
      ((p - 1 : ℕ) : ℚ) * (padicValNat p (∏ k ∈ range (n + 1), (1 + k ^ 2)) : ℚ) ≤
        2 * (n : ℚ) + 2 * ((p - 1 : ℕ) : ℚ) * (Nat.log p (n ^ 2 + 1) : ℚ) := by
    exact_mod_cast (MollNormCount.padicValNat_norm_prod_le (n := n) hp hpOdd)
  simpa only [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] using h

/-- The logarithmic error is bounded by `3 * (j + 1)` on the dyadic interval. -/
theorem log_succ_le_dyadic {p n j : ℕ} (hp : 2 ≤ p) (hn : n < 2 ^ (j + 1)) :
    Nat.log p (n ^ 2 + 1) + 1 ≤ 3 * (j + 1) := by
  have hsq : n ^ 2 < (2 ^ (j + 1) : ℕ) ^ 2 :=
    Nat.pow_lt_pow_left hn (by decide)
  have hpow : n ^ 2 + 1 ≤ p ^ ((j + 1) * 2) :=
    calc
      n ^ 2 + 1 ≤ (2 ^ (j + 1) : ℕ) ^ 2 := hsq
      _ = 2 ^ ((j + 1) * 2) := (pow_mul _ _ _).symm
      _ ≤ p ^ ((j + 1) * 2) := Nat.pow_le_pow_left hp _
  have hlog := Nat.log_mono_right (b := p) hpow
  rw [Nat.log_pow (by omega : 1 < p)] at hlog
  omega

/-- For split primes, the normalized norm valuation is eventually at most
`2 + ε`. -/
theorem eventually_norm_prod_le {p : ℕ} (hp : Nat.Prime p) (hsplit : p % 4 = 1)
    (ε : ℚ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((p : ℚ) - 1) * (padicValNat p (∏ k ∈ range (n + 1), (1 + k ^ 2)) : ℚ) ≤
        (2 + ε) * (n : ℚ) := by
  have hpOdd : 2 < p := by have := hp.two_le; omega
  have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hpOdd
  have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  let D : ℝ := 6 * ((p : ℝ) - 1)
  have hD : 0 < D := by dsimp [D]; linarith
  have hlin : Tendsto (fun j : ℕ => (j : ℝ) / 2 ^ j) atTop (𝓝 0) := by
    simpa only [pow_one] using
      tendsto_pow_const_div_const_pow_of_one_lt 1 (r := 2) (by norm_num)
  have hconst : Tendsto (fun j : ℕ => (1 : ℝ) / 2 ^ j) atTop (𝓝 0) := by
    simpa only [pow_zero] using
      tendsto_pow_const_div_const_pow_of_one_lt 0 (r := 2) (by norm_num)
  have hzero : Tendsto (fun j : ℕ => ((j : ℝ) + 1) / 2 ^ j) atTop (𝓝 0) := by
    simpa only [Pi.add_apply, ← add_div, add_zero] using hlin.add hconst
  have htail : ∀ᶠ j : ℕ in atTop, ((j : ℝ) + 1) / 2 ^ j < (ε : ℝ) / D :=
    hzero.eventually (gt_mem_nhds (div_pos hεR hD))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp htail
  refine eventually_atTop.mpr ⟨2 ^ J, fun n hn => ?_⟩
  let j := Nat.log 2 n
  have hj : J ≤ j := Nat.le_log_of_pow_le (by decide) hn
  have hnz : n ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < (2 : ℕ) ^ J) hn).ne'
  have hmin : (2 : ℝ) ^ j ≤ (n : ℝ) := by
    exact_mod_cast (show (2 : ℕ) ^ j ≤ n from Nat.pow_log_le_self 2 hnz)
  have hmax : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hlog : (Nat.log p (n ^ 2 + 1) : ℚ) ≤ 3 * ((j : ℚ) + 1) := by
    exact_mod_cast (show Nat.log p (n ^ 2 + 1) ≤ 3 * (j + 1) from by
      have := log_succ_le_dyadic hp.two_le hmax
      omega)
  have hsmallR : 6 * ((p : ℝ) - 1) * ((j : ℝ) + 1) ≤ (ε : ℝ) * (n : ℝ) := by
    have hsmall := (div_lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ j) hD).mp (hJ j hj)
    calc
      _ = ((j : ℝ) + 1) * D := by dsimp [D]; ring
      _ ≤ (ε : ℝ) * 2 ^ j := hsmall.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin hεR.le
  have hsmall : 6 * ((p : ℚ) - 1) * ((j : ℚ) + 1) ≤ ε * (n : ℚ) := by
    exact_mod_cast hsmallR
  have hpQ : (2 : ℚ) < (p : ℚ) := by exact_mod_cast hpOdd
  have herror := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ 2 * ((p : ℚ) - 1) by linarith)
  linarith only [norm_prod_bound_rat (n := n) hp hpOdd, herror, hsmall]

/-- A scalar bound on the positive normalized valuation error in a dyadic
interval, using the truncated natural excess over half the norm valuation. -/
theorem dyadic_excess_bound {p n j : ℕ} (hp : Nat.Prime p) (hpOdd : 2 < p)
    (hlower : 2 ^ j ≤ n) (hupper : n < 2 ^ (j + 1)) (v : ℕ) :
    let T := padicValNat p (∏ k ∈ range (n + 1), (1 + k ^ 2))
    let e := v - T / 2
    max 0 (((p : ℚ) - 1) * (v : ℚ) / (n : ℚ) - 1) ≤
      3 * ((p : ℚ) - 1) * ((e : ℚ) + (j : ℚ) + 1) / (2 : ℚ) ^ j := by
  let T := padicValNat p (∏ k ∈ range (n + 1), (1 + k ^ 2))
  let e := v - T / 2
  change max 0 (((p : ℚ) - 1) * (v : ℚ) / (n : ℚ) - 1) ≤
    3 * ((p : ℚ) - 1) * ((e : ℚ) + (j : ℚ) + 1) / (2 : ℚ) ^ j
  have hpQ : (2 : ℚ) < (p : ℚ) := by exact_mod_cast hpOdd
  have hpnn : 0 ≤ (p : ℚ) - 1 := by linarith
  have hden : (2 : ℚ) ^ j ≤ (n : ℚ) := by exact_mod_cast hlower
  have hpos : 0 < (2 : ℚ) ^ j := by positivity
  have hn : 0 < (n : ℚ) := hpos.trans_le hden
  have hhalf : ((T / 2 : ℕ) : ℚ) ≤ (T : ℚ) / 2 := by
    refine (le_div_iff₀ (by norm_num : (0 : ℚ) < 2)).mpr ?_
    exact_mod_cast Nat.div_mul_le_self T 2
  have hvNat : v ≤ T / 2 + e := by dsimp [e]; omega
  have hvCast : (v : ℚ) ≤ ((T / 2 : ℕ) : ℚ) + (e : ℚ) := by exact_mod_cast hvNat
  have hv := mul_le_mul_of_nonneg_left (hvCast.trans (add_le_add_left hhalf _)) hpnn
  have hnorm : ((p : ℚ) - 1) * (T : ℚ) ≤
      2 * (n : ℚ) + 2 * ((p : ℚ) - 1) * (Nat.log p (n ^ 2 + 1) : ℚ) :=
    norm_prod_bound_rat hp hpOdd
  have hlog : (Nat.log p (n ^ 2 + 1) : ℚ) ≤ 3 * ((j : ℚ) + 1) := by
    exact_mod_cast (show Nat.log p (n ^ 2 + 1) ≤ 3 * (j + 1) from by
      have := log_succ_le_dyadic hp.two_le hupper
      omega)
  have herror := mul_le_mul_of_nonneg_left hlog hpnn
  have hscaled : ((p : ℚ) - 1) * (v : ℚ) - (n : ℚ) ≤
      3 * ((p : ℚ) - 1) * ((e : ℚ) + (j : ℚ) + 1) := by
    have he := mul_nonneg hpnn (Nat.cast_nonneg (α := ℚ) e)
    linarith only [hnorm, hv, herror, he]
  have hnum : 0 ≤ 3 * ((p : ℚ) - 1) * ((e : ℚ) + (j : ℚ) + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) hpnn) (by positivity)
  refine max_le (div_nonneg hnum hpos.le) ?_
  calc
    _ = (((p : ℚ) - 1) * (v : ℚ) - (n : ℚ)) / (n : ℚ) := by
      rw [sub_div, div_self hn.ne']
    _ ≤ (3 * ((p : ℚ) - 1) * ((e : ℚ) + (j : ℚ) + 1)) / (n : ℚ) :=
      div_le_div_of_nonneg_right hscaled hn.le
    _ ≤ _ := div_le_div_of_nonneg_left hnum hpos hden

end MollNormBaseline

/-
# Dyadic sums of separated excesses

Each dyadic subdivision keeps one representative per child. Separation bounds
the smaller representative by the length of the parent times the common
spacing coefficient. The crude height bound controls the final representatives.
-/

open Finset

namespace MollNormPacking

/-- A block of length `2^j` with pairwise separation has a representative
whose removal leaves total mass at most `2^j * j * L`. -/
theorem sum_range_pow_two_le (e : ℕ → ℕ) (j L : ℕ)
    (hsep : ∀ i k : ℕ, i < k → k < 2 ^ j → min (e i) (e k) ≤ (k - i) * L) :
    ∃ i < 2 ^ j, (∑ r ∈ range (2 ^ j), e r) ≤ e i + 2 ^ j * j * L := by
  induction j generalizing e with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ j ih =>
    rw [pow_succ, mul_two] at hsep ⊢
    obtain ⟨i, hi, hleft⟩ := ih e (fun i k hik hk ↦ hsep i k hik (by omega))
    obtain ⟨k, hk, hright⟩ := ih (fun r ↦ e (2 ^ j + r)) (by
      intro i k hik hk
      have hdiff : (2 ^ j + k) - (2 ^ j + i) = k - i := by omega
      rw [← hdiff]
      exact hsep _ _ (by omega) (by omega))
    have hmin : min (e i) (e (2 ^ j + k)) ≤ (2 ^ j + 2 ^ j) * L :=
      (hsep i (2 ^ j + k) (by omega) (by omega)).trans
        (Nat.mul_le_mul_right L (by omega))
    have hmax : ∃ r < 2 ^ j + 2 ^ j, max (e i) (e (2 ^ j + k)) = e r := by
      rcases le_total (e i) (e (2 ^ j + k)) with h | h
      · exact ⟨2 ^ j + k, by omega, max_eq_right h⟩
      · exact ⟨i, by omega, max_eq_left h⟩
    obtain ⟨r, hr, hrval⟩ := hmax
    refine ⟨r, hr, ?_⟩
    rw [sum_range_add, ← hrval]
    calc
      _ ≤ (e i + 2 ^ j * j * L) + (e (2 ^ j + k) + 2 ^ j * j * L) :=
        Nat.add_le_add hleft hright
      _ = max (e i) (e (2 ^ j + k)) + min (e i) (e (2 ^ j + k)) +
          (2 ^ j * j * L + 2 ^ j * j * L) := by rw [max_add_min]; ring
      _ ≤ max (e i) (e (2 ^ j + k)) + (2 ^ j + 2 ^ j) * L +
          (2 ^ j * j * L + 2 ^ j * j * L) :=
        Nat.add_le_add_right (Nat.add_le_add_left hmin _) _
      _ = _ := by ring

/-- A local gap bound and a crude height bound give a uniform dyadic sum bound,
with absolute constant `4`. -/
theorem sum_dyadic_le (e : ℕ → ℕ)
    (hsep : ∀ n h : ℕ, 4 ≤ n → 0 < h → 2 * h ≤ n →
      min (e n) (e (n + h)) ≤ h * (Nat.log 2 (n + h + 2) + 1))
    (hheight : ∀ n : ℕ, e n ≤ (n + 1) * (Nat.log 2 (n + 1) + 1))
    (j : ℕ) :
    (∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)), e n) ≤ 4 * 2 ^ j * (j + 1) ^ 2 := by
  by_cases hj : j < 2
  · refine (sum_le_sum (fun n _ ↦ hheight n)).trans ?_
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl <;> decide
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  let B : ℕ := 2 ^ d
  have hB : 2 ≤ B := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ d by omega)
  have hstart : (2 : ℕ) ^ (d + 1) = 2 * B := pow_succ' 2 d
  have hstop : (2 : ℕ) ^ (d + 2) = 4 * B := by rw [pow_succ' 2 (d + 1), hstart]; ring
  have hnext : (2 : ℕ) ^ (d + 3) = 8 * B := by rw [pow_succ' 2 (d + 2), hstop]; ring
  -- Every pair in a half-block is close enough for the local gap bound.
  have half (a : ℕ) (ha : 2 * B ≤ a) (ha' : a + B ≤ 4 * B) :
      (∑ i ∈ range B, e (a + i)) ≤ 4 * B * (d + 3) + B * d * (d + 3) := by
    have hlocal (i k : ℕ) (hik : i < k) (hk : k < B) :
        min (e (a + i)) (e (a + k)) ≤ (k - i) * (d + 3) := by
      have hgap := hsep (a + i) (k - i) (by omega) (by omega) (by omega)
      rw [show a + i + (k - i) = a + k by omega] at hgap
      have hlog : Nat.log 2 (a + k + 2) < d + 3 :=
        Nat.log_lt_of_lt_pow (by omega) (by rw [hnext]; omega)
      exact hgap.trans (Nat.mul_le_mul_left _ (by omega))
    obtain ⟨i, hi, hsum⟩ := sum_range_pow_two_le (fun i ↦ e (a + i)) d (d + 3) hlocal
    change i < B at hi
    have hn : a + i + 1 ≤ 2 ^ (d + 2) := by rw [hstop]; omega
    have hlog := Nat.log_mono_right (b := 2) hn
    rw [Nat.log_pow (by decide)] at hlog
    have hrep : e (a + i) ≤ 4 * B * (d + 3) :=
      (hheight _).trans (Nat.mul_le_mul (by omega) (by omega))
    exact hsum.trans (Nat.add_le_add_right hrep _)
  have hlength : 2 ^ (d + 1 + 1) - 2 ^ (d + 1) = B + B := by
    rw [hstop, hstart]
    omega
  rw [sum_Ico_eq_sum_range, hlength, sum_range_add, hstart]
  have hleft := half (2 * B) (by omega) (by omega)
  have hright := half (2 * B + B) (by omega) (by omega)
  simp only [Nat.add_assoc] at hright
  have hpoly : 4 * (d + 3) + d * (d + 3) ≤ 4 * (d + 2) ^ 2 := by
    calc
      _ ≤ 4 * (d + 3) + d * (d + 3) + (3 * d ^ 2 + 9 * d + 4) := Nat.le_add_right _ _
      _ = _ := by ring
  calc
    _ ≤ (4 * B * (d + 3) + B * d * (d + 3)) +
        (4 * B * (d + 3) + B * d * (d + 3)) := Nat.add_le_add hleft hright
    _ = (2 * B) * (4 * (d + 3) + d * (d + 3)) := by ring
    _ ≤ (2 * B) * (4 * (d + 2) ^ 2) := Nat.mul_le_mul_left _ hpoly
    _ = _ := by rw [Nat.succ_eq_add_one]; ring

end MollNormPacking

namespace MollNormDyadic

open Finset MollNormOrbit

private theorem gaussian_height (n : ℕ) : (OeisA105751.a n).natAbs ≤ (n+1)^(n+1) := by
  let z (m : ℕ) : GaussianInt := ∏ k ∈ range m, (⟨1,(k:ℤ)⟩ : GaussianInt)
  have step (w : GaussianInt) (k : ℕ) :
      (w * (⟨1,(k : ℤ)⟩ : GaussianInt)).re.natAbs +
        (w * (⟨1,(k : ℤ)⟩ : GaussianInt)).im.natAbs ≤
        (w.re.natAbs+w.im.natAbs)*(k+1) := by
    simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,mul_one,one_mul,← sub_eq_add_neg,neg_mul]
    calc
      _ ≤ w.re.natAbs + (w.im*(k : ℤ)).natAbs +
            ((w.re*(k : ℤ)).natAbs+w.im.natAbs) :=
        Nat.add_le_add (Int.natAbs_sub_le _ _) (Int.natAbs_add_le _ _)
      _ = _ := by simp only [Int.natAbs_mul,Int.natAbs_natCast]; ring
  have bound : ∀ m ≤ n+1, (z m).re.natAbs + (z m).im.natAbs ≤ (n+1)^m := by
    intro m
    induction m with
    | zero => simp [z]
    | succ m ih =>
      intro hm
      have he : z (m+1) = z m * (⟨1,(m:ℤ)⟩ : GaussianInt) := Finset.prod_range_succ _ _
      rw [he,pow_succ]
      exact (step _ _).trans (Nat.mul_le_mul (ih (by omega)) hm)
  rw [a_eq_gaussianInt_im]
  exact (Nat.le_add_left _ _).trans (bound (n+1) le_rfl)

private theorem valuation_height (p n : ℕ) (hp : 2 ≤ p) :
    padicValInt p (OeisA105751.a n) ≤ (n+1)*(Nat.log 2 (n+1)+1) := by
  let L := Nat.log 2 (n+1)+1
  have hb : n+1 ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hv := padicValNat_le_nat_log (p := p) (OeisA105751.a n).natAbs
  calc
    _ ≤ Nat.log p (OeisA105751.a n).natAbs := hv
    _ ≤ Nat.log 2 (OeisA105751.a n).natAbs := Nat.log_anti_left (by decide) hp
    _ ≤ Nat.log 2 ((2^L)^(n+1)) :=
      Nat.log_mono_right ((gaussian_height n).trans (Nat.pow_le_pow_left hb _))
    _ = _ := by rw [← pow_mul,Nat.log_pow (by decide)]; exact Nat.mul_comm _ _

/-- The norm excess has a dyadic sum bound with constant four, uniformly in the prime. -/
theorem excess_mass_le (p : ℕ) (hp : p.Prime) (j : ℕ) :
    (∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      (padicValInt p (OeisA105751.a n) -
        padicValNat p (∏ k ∈ range (n + 1), (1 + k ^ 2)) / 2)) ≤
      4 * 2 ^ j * (j + 1) ^ 2 := by
  let e (n : ℕ) : ℕ := padicValInt p (OeisA105751.a n) -
    padicValNat p (∏ k ∈ range (n + 1), (1 + k ^ 2)) / 2
  have hsep (n h : ℕ) (_hn : 4 ≤ n) (hh : 0 < h) (hshort : 2 * h ≤ n) :
      min (e n) (e (n + h)) ≤ h * (Nat.log 2 (n + h + 2) + 1) := by
    have hgap := MollNormSpacing.min_norm_excess_le_short_segment_log hp hh hshort
    dsimp only at hgap
    rw [← a_eq_gaussianInt_im n, ← a_eq_gaussianInt_im (n + h)] at hgap
    have hlog : Nat.log p (n + h + 2) ≤ Nat.log 2 (n + h + 2) :=
      Nat.log_anti_left (by decide) hp.two_le
    exact hgap.trans (Nat.mul_le_mul_left h (Nat.add_le_add_right hlog 1))
  have hheight (n : ℕ) : e n ≤ (n + 1) * (Nat.log 2 (n + 1) + 1) :=
    (Nat.sub_le _ _).trans (valuation_height p n hp.two_le)
  exact MollNormPacking.sum_dyadic_le e hsep hheight j

/-- The same constant works for every prime and every dyadic interval. -/
theorem excess_mass :
    ∃ C : ℕ, ∀ p : ℕ, p.Prime → ∀ j : ℕ,
      (∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)),
        (padicValInt p (OeisA105751.a n) -
          padicValNat p (∏ k ∈ range (n + 1), (1 + k ^ 2)) / 2)) ≤
        C * 2 ^ j * (j + 1) ^ 2 :=
  ⟨4, excess_mass_le⟩

end MollNormDyadic

/-
# Prefix sums from dyadic excess bounds

The block estimate uses the cardinality of a dyadic interval to cancel its
denominator. A prefix is bounded by full blocks up to `Nat.log 2 N`.
-/

open Finset

namespace MollNormPrefix

/-- Transfer a natural-valued excess bound into a rational-valued block sum. -/
theorem sum_dyadic_le (d : ℕ → ℚ) (e : ℕ → ℕ) (C : ℕ) {K : ℚ}
    (hK : 0 ≤ K) (j : ℕ)
    (he : (∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)), e n) ≤ C * 2 ^ j * (j + 1) ^ 2)
    (hd : ∀ n ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      d n ≤ K * ((e n : ℚ) + j + 1) / (2 : ℚ) ^ j) :
    (∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)), d n) ≤ K * ((C : ℚ) + 1) * ((j : ℚ) + 1) ^ 2 := by
  let s : Finset ℕ := Ico (2 ^ j) (2 ^ (j + 1))
  let b : ℚ := (2 : ℚ) ^ j
  let t : ℚ := (j : ℚ) + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hcard : s.card = 2 ^ j := by
    dsimp only [s]
    rw [Nat.card_Ico, pow_succ, mul_two, Nat.add_sub_cancel]
  have heRat : (∑ n ∈ s, (e n : ℚ)) ≤ (C : ℚ) * b * t ^ 2 := by
    dsimp only [s, b, t]
    exact_mod_cast he
  have ht : 1 ≤ t := le_add_of_nonneg_left (Nat.cast_nonneg j)
  have htSq : t ≤ t ^ 2 := le_self_pow₀ ht (by decide)
  have hsum : (∑ n ∈ s, ((e n : ℚ) + t)) = (∑ n ∈ s, (e n : ℚ)) + b * t := by
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hcard, Nat.cast_pow, Nat.cast_ofNat, b]
  calc
    _ ≤ ∑ n ∈ s, K * ((e n : ℚ) + t) / b := by
      refine sum_le_sum fun n hn ↦ ?_
      simpa only [b, t, add_assoc] using hd n hn
    _ = K * ((∑ n ∈ s, (e n : ℚ)) + b * t) / b := by
      rw [← sum_div, ← mul_sum, hsum]
    _ ≤ K * ((C : ℚ) * b * t ^ 2 + b * t ^ 2) / b := by
      apply div_le_div_of_nonneg_right _ hb.le
      exact mul_le_mul_of_nonneg_left (add_le_add heRat (mul_le_mul_of_nonneg_left htSq hb.le)) hK
    _ = K * ((C : ℚ) + 1) * t ^ 2 := by
      apply (div_eq_iff hb.ne').2
      ring

/-- Sum the dyadic estimates over any prefix, including the empty prefix. -/
theorem sum_range_le (d : ℕ → ℚ) (e : ℕ → ℕ) (C : ℕ) {K : ℚ}
    (hK : 0 ≤ K) (hdNonneg : ∀ n, 0 ≤ d n) (hdZero : d 0 = 0)
    (he : ∀ j : ℕ, (∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)), e n) ≤ C * 2 ^ j * (j + 1) ^ 2)
    (hd : ∀ j : ℕ, ∀ n ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      d n ≤ K * ((e n : ℚ) + j + 1) / (2 : ℚ) ^ j)
    (N : ℕ) :
    (∑ n ∈ range N, d n) ≤ K * ((C : ℚ) + 1) * ((Nat.log 2 N : ℚ) + 1) ^ 3 := by
  let M : ℕ := Nat.log 2 N + 1
  let A : ℚ := K * ((C : ℚ) + 1)
  have hA : 0 ≤ A := mul_nonneg hK (by positivity)
  have hN : N ≤ 2 ^ M := (Nat.lt_pow_succ_log_self (by decide) N).le
  have hsplit (m : ℕ) :
      (∑ n ∈ range (2 ^ m), d n) =
        ∑ j ∈ range m, ∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)), d n := by
    induction m with
    | zero => simp [hdZero]
    | succ m ih =>
      have hm : (2 : ℕ) ^ m ≤ 2 ^ (m + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
      rw [← sum_range_add_sum_Ico d hm, sum_range_succ, ih]
  calc
    _ ≤ ∑ n ∈ range (2 ^ M), d n :=
      sum_le_sum_of_subset_of_nonneg (range_mono hN) fun n _ _ ↦ hdNonneg n
    _ = ∑ j ∈ range M, ∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)), d n := hsplit M
    _ ≤ ∑ j ∈ range M, A * ((j : ℚ) + 1) ^ 2 :=
      sum_le_sum fun j _ ↦ sum_dyadic_le d e C hK j (he j) (hd j)
    _ ≤ ∑ _j ∈ range M, A * (M : ℚ) ^ 2 := by
      refine sum_le_sum fun j hj ↦ ?_
      have hjM : (j : ℚ) + 1 ≤ (M : ℚ) := by
        exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hjM 2) hA
    _ = A * (M : ℚ) ^ 3 := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
    _ = _ := by simp [A, M]

end MollNormPrefix

namespace MollNormPositiveMass

open Finset

/-- Total normalized upward error below any cutoff, including row zero with Lean division. -/
theorem upper_error_sum {p : ℕ} (hp : p.Prime) (hpOdd : 2 < p) (N : ℕ) :
    (∑ n ∈ range N, max 0 (((p:ℚ)-1)*(padicValInt p (OeisA105751.a n):ℚ)/n - 1)) ≤
      15*((p:ℚ)-1)*((Nat.log 2 N : ℚ)+1)^3 := by
  let d (n : ℕ) : ℚ := max 0 (((p:ℚ)-1)*(padicValInt p (OeisA105751.a n):ℚ)/n - 1)
  let e (n : ℕ) : ℕ := padicValInt p (OeisA105751.a n) -
    padicValNat p (∏ k ∈ range (n+1), (1+k^2)) / 2
  have hp1 : 1 ≤ (p:ℚ) := by exact_mod_cast hp.one_lt.le
  have hK : 0 ≤ 3*((p:ℚ)-1) := mul_nonneg (by norm_num) (sub_nonneg.mpr hp1)
  have hd : ∀ j : ℕ, ∀ n ∈ Ico (2^j) (2^(j+1)),
      d n ≤ 3*((p:ℚ)-1)*((e n:ℚ)+j+1)/(2:ℚ)^j := by
    intro j n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hn
    exact MollNormBaseline.dyadic_excess_bound hp hpOdd hl hu _
  have h := MollNormPrefix.sum_range_le d e 4 hK (fun n => le_max_left _ _)
    (by norm_num [d]) (fun j => MollNormDyadic.excess_mass_le p hp j) hd N
  change (∑ n ∈ range N, d n) ≤ _
  calc
    _ ≤ _ := h
    _ = _ := by ring

end MollNormPositiveMass

/- Compare a valuation to the reduced numerator of a rational square divided by a norm. -/

namespace MollNormNumerator

theorem twice_valuation_le {p B : ℕ} (hp : p.Prime) (hB : 0 < B) (a : ℤ) (q : ℚ)
    (hq : q * (B : ℚ) = 2*(a : ℚ)^2) :
    2 * padicValInt p a ≤ padicValNat p B + padicValInt p q.num := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases ha : a = 0
  · simp [ha]
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hq' : q ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hq
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha')) hq.symm
  have h := congrArg (padicValRat p) hq
  rw [padicValRat.mul hq' (by exact_mod_cast hB.ne'), padicValRat.of_nat,
    padicValRat.mul (by norm_num) (pow_ne_zero 2 ha'), padicValRat.pow, padicValRat.of_int] at h
  have h2 : 0 ≤ padicValRat p (2 : ℚ) := by
    change 0 ≤ padicValRat p ((2:ℕ):ℚ); rw [padicValRat.of_nat]; positivity
  rw [padicValRat_def] at h
  omega

/-- For odd p, reduction to lowest terms discards all denominator-side excess. -/
theorem numerator_le_twice_excess {p B : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hB : 0 < B)
    (a : ℤ) (q : ℚ) (hq : q * (B : ℚ) = 2*(a : ℚ)^2) :
    padicValInt p q.num ≤ 2*(padicValInt p a - padicValNat p B / 2) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hq' : q = 0
  · simp [hq']
  have ha' : (a : ℚ) ≠ 0 := by
    intro h
    rw [h] at hq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hq
    exact (mul_ne_zero hq' (by exact_mod_cast hB.ne')) hq
  by_cases hnum : padicValInt p q.num = 0
  · simp [hnum]
  have hd : p ∣ q.num.natAbs := by
    by_contra hn
    exact hnum (padicValNat.eq_zero_of_not_dvd hn)
  have hden : padicValNat p q.den = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro h
    have hd1 := Nat.dvd_gcd hd h
    rw [q.reduced] at hd1
    exact hp.not_dvd_one hd1
  have h := congrArg (padicValRat p) hq
  rw [padicValRat.mul hq' (by exact_mod_cast hB.ne'), padicValRat.of_nat,
    padicValRat.mul (by norm_num) (pow_ne_zero 2 ha'), padicValRat.pow, padicValRat.of_int,
    padicValRat_def, hden] at h
  have h2 : padicValRat p (2 : ℚ) = 0 := by
    change padicValRat p ((2:ℕ):ℚ) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hp2)]
    rfl
  rw [h2] at h
  omega

end MollNormNumerator

namespace MollOrbitMass

open Finset

/-- Every orbit with the prescribed initial point has the same dyadic numerator bound. -/
theorem numerator_mass_le (u v : ℕ → ℚ) (hu : u 0 = 1) (hv : v 0 = 0)
    (hrec : ∀ n : ℕ, let k : ℚ := (n : ℚ) + 1
      (1 + k ^ 2) * u (n + 1) = (1 - k ^ 2) * u n - 2 * k * v n ∧
      (1 + k ^ 2) * v (n + 1) = 2 * k * u n + (1 - k ^ 2) * v n)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (j : ℕ) :
    (∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)), padicValInt p (1 - u n).num) ≤
      8 * 2 ^ j * (j + 1) ^ 2 := by
  obtain ⟨U, V, hU, hV, hRec, hcoord⟩ := MollNormOrbit.orbit_witness
  have heq (n : ℕ) : u n = U n ∧ v n = V n := by
    induction n with
    | zero => exact ⟨hu.trans hU.symm, hv.trans hV.symm⟩
    | succ n ih =>
      have hk : (1 : ℚ) + ((n : ℚ) + 1) ^ 2 ≠ 0 := by positivity
      obtain ⟨hu', hv'⟩ := hrec n
      obtain ⟨hU', hV'⟩ := hRec n
      rw [ih.1, ih.2] at hu' hv'
      exact ⟨mul_left_cancel₀ hk (hu'.trans hU'.symm),
        mul_left_cancel₀ hk (hv'.trans hV'.symm)⟩
  let B (n : ℕ) : ℕ := ∏ k ∈ range (n + 1), (1 + k ^ 2)
  let e (n : ℕ) : ℕ := padicValInt p (OeisA105751.a n) - padicValNat p (B n) / 2
  have hterm (n : ℕ) : padicValInt p (1 - u n).num ≤ 2 * e n := by
    rw [(heq n).1]
    have hB : 0 < B n := Finset.prod_pos (fun _ _ => by positivity)
    exact MollNormNumerator.numerator_le_twice_excess hp hp2 hB _ _ (hcoord n)
  calc
    _ ≤ ∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)), 2 * e n := Finset.sum_le_sum fun n _ => hterm n
    _ = 2 * (∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)), e n) := by rw [Finset.mul_sum]
    _ ≤ 2 * (4 * 2 ^ j * (j + 1) ^ 2) := Nat.mul_le_mul_left 2 (MollNormDyadic.excess_mass_le p hp j)
    _ = _ := by ring

end MollOrbitMass

open Finset Filter

/-- The mean valuation of the Gaussian norm has upper limit at most 2/(p−1). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ ε : ℚ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ((p : ℚ)-1)*(padicValNat p (∏ k ∈ range (n+1), (1+k^2)) : ℚ) ≤ (2+ε)*(n : ℚ)

/-- The reduced numerator of the horizontal distance from the rightmost point
of the rational unit circle has sublinear valuation along the rotation orbit. -/
def H2 : Prop :=
  ∀ u v : ℕ → ℚ, u 0 = 1 → v 0 = 0 →
    (∀ n : ℕ, let k : ℚ := (n:ℚ)+1
              (1+k^2)*u (n+1) = (1-k^2)*u n - 2*k*v n ∧
              (1+k^2)*v (n+1) = 2*k*u n + (1-k^2)*v n) →
    ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ ε : ℚ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ((p : ℚ)-1)*(padicValInt p (1-u n).num : ℚ) ≤ ε*(n : ℚ)

theorem norm_average : H1 :=
  fun _ hp hs ε hε => MollNormBaseline.eventually_norm_prod_le hp hs ε hε

theorem main : H1 → H2 → OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1.H3 := by
  intro hnorm horbit p hp h4 ε hε
  obtain ⟨u,v,hu,hv,hrec,hcoord⟩ := MollNormOrbit.orbit_witness
  filter_upwards [eventually_gt_atTop (0 : ℕ), hnorm p hp h4 ε hε,
    horbit u v hu hv hrec p hp h4 ε hε] with n hn hb hq
  let B : ℕ := ∏ k ∈ range (n+1), (1+k^2)
  have hB : 0 < B := prod_pos (fun _ _ => by positivity)
  change ((p:ℚ)-1)*(padicValNat p B : ℚ) ≤ _ at hb
  have hnat := MollNormNumerator.twice_valuation_le hp hB _ _ (hcoord n)
  have hval : 2*(padicValInt p (OeisA105751.a n) : ℚ) ≤
      (padicValNat p B : ℚ) + (padicValInt p (1-u n).num : ℚ) := by exact_mod_cast hnat
  have hp1 : 1 ≤ (p : ℚ) := by exact_mod_cast hp.one_lt.le
  have hscaled := mul_le_mul_of_nonneg_left hval (sub_nonneg.mpr hp1)
  apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℚ) < n)).2
  linarith only [hscaled,hb,hq]

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2
