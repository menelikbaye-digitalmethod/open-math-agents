import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R2
import Mathlib

-- Credit: @i-kacba

/-! # Cesàro moments for the normalized valuations of A105751

Let a(n) be the imaginary part of the Gaussian product of 1+ki for 0 ≤ k ≤ n,
and write X(n) = (p−1) vₚ(a(n))/n. For each prime p ≡ 1 mod 4 we show that
the Cesàro mean of |X(n)−1|^m tends to zero for every positive integer m.
The number of deviations of any fixed positive size up to N is O((1+log N)²).
H1 follows by taking m=1. H2 compares each term with the average over
[n,2n). It isolates the open question about individual upward excursions.

The split-factor bounds are from the parent reduction by @skhakim (PR #2836).
For p=5 the Gaussian segment and dyadic counting method appeared in PR #120321.
Desk note #97847 by @steveDOTdigital records the adjacent-index obstruction
when the next multiplier is a unit. Here we control arbitrary short segments
for every split prime and combine their spacing with a height bound.

The imaginary-part conjecture is due to Peter Bala (OEIS A105751). Moll's
Conjecture 5.5 concerns the real part (Scientia 24, 2013). For the relation
between statistical and strong Cesàro convergence see Khan and Orhan (2010),
doi:10.5486/pmd.2010.4346. -/

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R2_H2_R1

/- Separation of positive-excess indices for A105751 at split primes.

This generalizes the method from the p = 5 project (OMA PR #120321),
using the split-factor estimates from the parent reduction.
-/

namespace MollSplitSeparation

open OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R2

private theorem pow_prime_dvd_iff {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) (t : ℕ) :
    (p : ℤ) ^ t ∣ a ↔ t ≤ padicValInt p a := by
  rw [padicValInt_dvd_iff_of_ne_one hp.ne_one, or_iff_right ha]

private theorem coordinates_of_excess {p n : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) (hn : 3 < n) {r : ℤ}
    (hr : (p : ℤ) ^ (n + 1) ∣ r ^ 2 + 1) {e : ℕ} (he : 0 < e)
    (hex : padicValInt p (∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r)) + e ≤
      padicValInt p (OeisA105751.a n)) :
    let z := ∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)
    let c := padicValInt p (∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r))
    ((p : ℤ) ^ c ∣ z.re) ∧ (¬ (p : ℤ) ^ (c + 1) ∣ z.re) ∧ (p : ℤ) ^ (c + e) ∣ z.im := by
  intro z c
  let P : ℤ := ∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r)
  change c + e ≤ _ at hex
  have hr' : (p ^ (n + 1) : ℤ) ∣ r ^ 2 + 1 := by simpa using hr
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ =>
    (factor_ne_zero_of_sq_add_one hp h4 hr' k).1
  have hc : c < n + 1 := by
    have h := (padicValInt_prod_split_bounds hp h4 hr' 1
      (Or.inl rfl)).2
    simp only [one_mul] at h
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at h
    change c ≤ _ at h
    have hp₂ := hp.two_le
    have hp₅ : 5 ≤ p := by omega
    have hsum := (sum_div_pow_bounds p n (Nat.log p (n ^ 2 + 1)) hp₂).1
    have hquarter :
        4 * (∑ j ∈ Finset.Icc 1 (Nat.log p (n ^ 2 + 1)), n / p ^ j) ≤ n :=
      (Nat.mul_le_mul_right _ (by omega : 4 ≤ p - 1)).trans hsum
    have hlog := Nat.log_lt_of_lt_pow (by positivity : n ^ 2 + 1 ≠ 0)
      ((sq_add_one_lt_five_pow_half n (by omega)).trans_le (Nat.pow_le_pow_left hp₅ _))
    omega
  have him : (p : ℤ) ^ (c + e) ∣ z.im := by
    have ha : OeisA105751.a n = z.im := a_eq_gaussianInt_im n
    rw [← ha]
    exact (pow_prime_dvd_iff hp (a_ne_zero_of_three_lt n hn) _).mpr hex
  have hsplit : (p : ℤ) ^ (n + 1) ∣ z.re + r * z.im - P := by
    simpa only [z, P, Nat.cast_pow] using
      (gaussianInt_split_mod n p (n + 1) r hr').1
  have hdiff : (p : ℤ) ^ (c + 1) ∣ z.re - P := by
    have h1 := (pow_dvd_pow (p : ℤ) (by omega : c + 1 ≤ n + 1)).trans hsplit
    have h2 := (pow_dvd_pow (p : ℤ) (by omega : c + 1 ≤ c + e)).trans him
    rw [show z.re - P = (z.re + r * z.im - P) - r * z.im by ring]
    exact dvd_sub h1 (dvd_mul_of_dvd_right h2 r)
  refine ⟨?_, ?_, him⟩
  · have h1 := (pow_dvd_pow (p : ℤ) (by omega : c ≤ c + 1)).trans hdiff
    have h2 : (p : ℤ) ^ c ∣ P := (pow_prime_dvd_iff hp hP _).mpr le_rfl
    simpa only [sub_add_cancel] using dvd_add h1 h2
  · intro h
    have h1 : (p : ℤ) ^ (c + 1) ∣ P := by
      rw [show P = z.re - (z.re - P) by ring]
      exact dvd_sub h hdiff
    have h2 := (pow_prime_dvd_iff hp hP _).mp h1
    change c + 1 ≤ c at h2
    omega

/-- Two indices with positive excess force divisibility of the intervening imaginary part. -/
theorem min_excess_le_segment_valuation {p n h : ℕ}
    (hp : p.Prime) (h4 : p % 4 = 1) (hn : 3 < n) {r s : ℤ}
    (hr : (p : ℤ) ^ (n + 1) ∣ r ^ 2 + 1)
    (hs : (p : ℤ) ^ (n + h + 1) ∣ s ^ 2 + 1)
    (hne : (∏ k ∈ Finset.range h, (⟨1, ((n + 1 + k : ℕ) : ℤ)⟩ : GaussianInt)).im ≠ 0) :
    min
      (padicValInt p (OeisA105751.a n) -
        padicValInt p (∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r)))
      (padicValInt p (OeisA105751.a (n + h)) -
        padicValInt p (∏ k ∈ Finset.range (n + h + 1), (1 + (k : ℤ) * s))) ≤
      padicValInt p (∏ k ∈ Finset.range h, (⟨1, ((n + 1 + k : ℕ) : ℤ)⟩ : GaussianInt)).im := by
  let Z (m : ℕ) : GaussianInt := ∏ k ∈ Finset.range (m + 1), ⟨1, (k : ℤ)⟩
  let B : GaussianInt := ∏ k ∈ Finset.range h, ⟨1, ((n + 1 + k : ℕ) : ℤ)⟩
  let c := padicValInt p (∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r))
  let d := padicValInt p (∏ k ∈ Finset.range (n + h + 1), (1 + (k : ℤ) * s))
  let e := padicValInt p (OeisA105751.a n) - c
  let f := padicValInt p (OeisA105751.a (n + h)) - d
  change min e f ≤ padicValInt p B.im
  by_cases hmin : min e f = 0
  · rw [hmin]
    exact Nat.zero_le _
  have he : 0 < e := lt_of_lt_of_le (Nat.pos_of_ne_zero hmin) (min_le_left _ _)
  have hf : 0 < f := lt_of_lt_of_le (Nat.pos_of_ne_zero hmin) (min_le_right _ _)
  have hex : c + e ≤ padicValInt p (OeisA105751.a n) := by dsimp only [e] at *; omega
  have hfx : d + f ≤ padicValInt p (OeisA105751.a (n + h)) := by dsimp only [f] at *; omega
  obtain ⟨hzr, hzr', hzi⟩ := coordinates_of_excess hp h4 hn hr he hex
  obtain ⟨_, hwr', hwi⟩ := coordinates_of_excess hp h4 (by omega : 3 < n + h) hs hf hfx
  change (p : ℤ) ^ c ∣ (Z n).re at hzr
  change ¬ (p : ℤ) ^ (c + 1) ∣ (Z n).re at hzr'
  change (p : ℤ) ^ (c + e) ∣ (Z n).im at hzi
  change ¬ (p : ℤ) ^ (d + 1) ∣ (Z (n + h)).re at hwr'
  change (p : ℤ) ^ (d + f) ∣ (Z (n + h)).im at hwi
  have hproduct : Z (n + h) = Z n * B := by
    unfold Z B
    rw [show n + h + 1 = (n + 1) + h by omega, Finset.prod_range_add]
  have hcd : c ≤ d := by
    by_contra! h
    apply hwr'
    apply (pow_dvd_pow (p : ℤ) (by omega : d + 1 ≤ c)).trans
    rw [hproduct, Zsqrtd.re_mul]
    have hzi₀ := (pow_dvd_pow (p : ℤ) (by omega : c ≤ c + e)).trans hzi
    exact dvd_add (dvd_mul_of_dvd_left hzr _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hzi₀ _) _)
  have hEnd := (pow_dvd_pow (p : ℤ) (by omega : c + min e f ≤ d + f)).trans hwi
  rw [hproduct, Zsqrtd.im_mul] at hEnd
  have hCross := dvd_mul_of_dvd_left
    ((pow_dvd_pow (p : ℤ) (by omega : c + min e f ≤ c + e)).trans hzi) B.re
  have hMul : (p : ℤ) ^ (c + min e f) ∣ (Z n).re * B.im := by
    simpa only [add_sub_cancel_right] using dvd_sub hEnd hCross
  obtain ⟨u, hu⟩ := hzr
  have hunit : ¬ (p : ℤ) ∣ u := by
    intro hu₅
    apply hzr'
    rw [hu, pow_succ]
    exact mul_dvd_mul_left _ hu₅
  have hpc : (p : ℤ) ^ c ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  rw [hu, mul_assoc, pow_add, mul_dvd_mul_iff_left hpc] at hMul
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact (pow_prime_dvd_iff hp hne _).mp (hp'.pow_dvd_of_dvd_mul_left _ hunit hMul)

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

/-- At two close indices, the smaller excess is bounded by a logarithmic segment estimate. -/
theorem min_excess_le_short_segment_log {p n h : ℕ}
    (hp : p.Prime) (h4 : p % 4 = 1) (hn : 3 < n) (hh : 0 < h) (hshort : 2 * h ≤ n)
    {r s : ℤ} (hr : (p : ℤ) ^ (n + 1) ∣ r ^ 2 + 1)
    (hs : (p : ℤ) ^ (n + h + 1) ∣ s ^ 2 + 1) :
    min
      (padicValInt p (OeisA105751.a n) -
        padicValInt p (∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r)))
      (padicValInt p (OeisA105751.a (n + h)) -
        padicValInt p (∏ k ∈ Finset.range (n + h + 1), (1 + (k : ℤ) * s))) ≤
      h * (Nat.log p (n + h + 2) + 1) := by
  obtain ⟨hne, hbound⟩ := short_segment_bound hp.one_lt hh hshort
  exact (min_excess_le_segment_valuation hp h4 hn hr hs hne).trans hbound

end MollSplitSeparation

namespace MollQuantitative

open Finset

/-- Pack the exceptional rows in a dyadic interval into equal-width bins.
Rows in the same bin are close enough for the short-segment estimate. -/
theorem dyadic_spike_count (P : ℕ → Prop) [DecidablePred P] (D j : ℕ)
    (sep : ∀ x h : ℕ, 0 < h → 2*h ≤ x → P x → P (x+h) →
      x < D*h*(Nat.log 5 (x+h+2)+1)) :
    ((Ico (2^j) (2^(j+1))).filter P).card ≤ 2 + D*(j+3) := by
  let N : ℕ := 2^j
  let B := 2 + D*(j+3)
  have hn : 0 < N := by dsimp [N]; positivity
  have hb : 2 ≤ B := by dsimp [B]; omega
  have hr : 2^(j+1) = N*2 := by rw [pow_succ]
  let F := (Ico N (N*2)).filter P
  have hs {x : ℕ} (hx : x ∈ F) : (N ≤ x ∧ x < N*2) ∧ P x := by simpa [F] using hx
  let bucket (x : ℕ) := (x-N)*B/N
  have close {x y : ℕ} (hx : x ∈ F) (hy : y ∈ F) (hxy : x < y)
      (he : bucket x = bucket y) : False := by
    have hX := hs hx
    have hY := hs hy
    have rem := Nat.mod_lt ((y-N)*B) hn
    have xdiv := Nat.mod_add_div ((x-N)*B) N
    have ydiv := Nat.mod_add_div ((y-N)*B) N
    change (x-N)*B/N = (y-N)*B/N at he
    rw [← he] at ydiv
    have hsum : y-N = (x-N)+(y-x) := by omega
    have hwidth : (y-x)*B < N := by
      have hh : (y-N)*B = (x-N)*B + (y-x)*B := by rw [hsum, Nat.add_mul]
      omega
    have hshort : 2*(y-x) ≤ x := by
      have := Nat.mul_le_mul_left (y-x) hb
      omega
    have hyadd : x+(y-x) = y := Nat.add_sub_of_le hxy.le
    have h := sep x (y-x) (by omega) hshort hX.2 (by simpa only [hyadd] using hY.2)
    rw [hyadd] at h
    have hlpow : y+2 ≤ 5^(j+2) := by
      have hm := Nat.pow_le_pow_left (show 2 ≤ 5 by decide) j
      change 2^j ≤ 5^j at hm
      have hy' : y < 2^j*2 := hY.1.2
      rw [show j+2 = j+1+1 by omega, pow_succ, pow_succ]
      have hp : 0 < 5^j := by positivity
      omega
    have hlog : Nat.log 5 (y+2) ≤ j+2 := by
      simpa using Nat.log_mono_right (b := 5) hlpow
    have hh : D*(y-x)*(Nat.log 5 (y+2)+1) ≤ (y-x)*B := calc
      _ ≤ D*(y-x)*(j+3) := Nat.mul_le_mul_left _ (by omega)
      _ = (y-x)*(D*(j+3)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by dsimp [B]; omega)
    omega
  rw [hr]
  change F.card ≤ B
  calc
    F.card ≤ (range B).card := by
      apply card_le_card_of_injOn bucket
      · intro x hx
        have hh := hs hx
        apply mem_range.mpr
        apply (Nat.div_lt_iff_lt_mul hn).mpr
        rw [Nat.mul_comm B N]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      · intro x hx y hy he
        rcases lt_trichotomy x y with h | h | h
        · exact (close hx hy h he).elim
        · exact h
        · exact (close hy hx h he.symm).elim
    _ = B := card_range _

/-- At most quadratically many exceptions in the number of binary digits. -/
theorem spike_count_below_pow (P : ℕ → Prop) [DecidablePred P] (D : ℕ)
    (sep : ∀ x h : ℕ, 0 < h → 2*h ≤ x → P x → P (x+h) →
      x < D*h*(Nat.log 5 (x+h+2)+1)) (j : ℕ) :
    ((range (2^j)).filter P).card ≤ 1 + j*(2+D*(j+3)) := by
  induction j with
  | zero => simpa using card_le_card (filter_subset P (range 1))
  | succ j ih =>
    let F := (range (2^j)).filter P
    let G := (Ico (2^j) (2^(j+1))).filter P
    have hu : (range (2^(j+1))).filter P ⊆ F ∪ G := by
      intro x hx
      obtain ⟨hr,hp⟩ := mem_filter.mp hx
      by_cases h : x < 2^j
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h,hp⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,mem_range.mp hr⟩,hp⟩)
    have hg := dyadic_spike_count P D j sep
    have hcard := (card_le_card hu).trans (card_union_le _ _)
    change F.card ≤ _ at ih
    change G.card ≤ _ at hg
    have hincr : 2+D*(j+3) ≤ 2+D*((j+1)+3) := by gcongr; omega
    calc
      _ ≤ (1+j*(2+D*(j+3)))+(2+D*(j+3)) := by omega
      _ = 1+(j+1)*(2+D*(j+3)) := by ring
      _ ≤ _ := by gcongr

end MollQuantitative

/-
Generalizes the p = 5 frequency argument from open-math-agents PR #120321.
The split-factor and geometric-floor bounds come from the parent reduction, PR #2836.
-/

namespace MollSplitFrequency

open Finset Filter
open OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R2

private theorem cast_pred {p : ℕ} (hp : p.Prime) :
    ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
  rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]

private theorem baseline_bounds {p n : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) {r : ℤ}
    (hr : (p : ℤ) ^ (n + 1) ∣ r ^ 2 + 1) :
    let b := padicValInt p (∏ k ∈ range (n + 1), (1 + (k : ℤ) * r))
    n ≤ (p - 1) * b + (p - 1) * Nat.log p n + p ∧
      (p - 1) * b ≤ n + (p - 1) * Nat.log p (n ^ 2 + 1) := by
  intro b
  have hr' : ((p ^ (n + 1) : ℕ) : ℤ) ∣ r ^ 2 + 1 := by exact_mod_cast hr
  obtain ⟨hlo, hhi⟩ := padicValInt_prod_split_bounds hp h4 hr' 1 (Or.inl rfl)
  simp only [one_mul] at hlo hhi
  change _ ≤ b at hlo
  change b ≤ _ at hhi
  constructor
  · have hgeo := (sum_div_pow_bounds p n (Nat.log p n) hp.two_le).2
    have hdiv : n / p ^ Nat.log p n < p := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hp.pos), ← pow_succ']
      exact Nat.lt_pow_succ_log_self hp.one_lt n
    have hmul := Nat.mul_le_mul_left (p - 1) hlo
    omega
  · have hgeo := (sum_div_pow_bounds p n (Nat.log p (n ^ 2 + 1)) hp.two_le).1
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at hhi
    simp only [Nat.add_sub_cancel] at hhi
    have hmul := Nat.mul_le_mul_left (p - 1) hhi
    rw [Nat.mul_add] at hmul
    omega

private theorem small_log_terms {p : ℕ} (hp : p.Prime) (δ : ℚ) (hδ : 0 < δ) :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (p - 1 : ℚ) * (Nat.log p n : ℚ) + (p : ℚ) ≤ δ * (n : ℚ) ∧
      (p - 1 : ℚ) * (Nat.log p (n ^ 2 + 1) : ℚ) ≤ δ * (n : ℚ) := by
  obtain ⟨N, hN⟩ := nat_log_div_small p hp.two_le δ hδ
  refine ⟨max 4 N, le_max_left _ _, fun n hn => ?_⟩
  have hnpos : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have he := (div_le_iff₀ hnpos).mp (hN n (le_trans (le_max_right _ _) hn))
  rw [cast_pred hp] at he
  have hm : (Nat.log p n : ℚ) ≤ (Nat.log p (n ^ 2 + 1) : ℚ) := by
    exact_mod_cast (Nat.log_mono_right (b := p) (show n ≤ n ^ 2 + 1 by nlinarith))
  have hp₁ : (0 : ℚ) ≤ (p - 1 : ℚ) :=
    sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le)
  have hm' := mul_le_mul_of_nonneg_left hm hp₁
  exact ⟨by linarith only [he, hm'], by linarith only [he, Nat.cast_nonneg (α := ℚ) p]⟩

private theorem card_filter_le_prefix_add (N : ℕ) (s : Finset ℕ)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ n : ℕ, N ≤ n → P n → Q n) :
    (s.filter P).card ≤ N + (s.filter Q).card := by
  have hsub : s.filter P ⊆ range N ∪ s.filter Q := by
    intro n hn
    obtain ⟨hns, hp⟩ := mem_filter.mp hn
    by_cases hnN : n < N
    · exact mem_union_left _ (mem_range.mpr hnN)
    · exact mem_union_right _ (mem_filter.mpr ⟨hns, h n (by omega) hp⟩)
  simpa only [card_range] using (card_le_card hsub).trans (card_union_le (range N) (s.filter Q))

private theorem deviation_separation {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1)
    (ε : ℚ) (hε : 0 < ε) :
    ∃ (D : ℕ) (P : ℕ → Prop),
      (∀ᶠ n : ℕ in atTop,
        ε < |(p - 1 : ℚ) * (padicValInt p (OeisA105751.a n) : ℚ) / (n : ℚ) - 1| → P n) ∧
      (∀ x h : ℕ, 0 < h → 2 * h ≤ x → P x → P (x + h) →
        x < D * h * (Nat.log 5 (x + h + 2) + 1)) := by
  obtain ⟨D, hD⟩ := exists_nat_gt (2 * (p - 1 : ℚ) / ε)
  have hD' : 2 * (p - 1 : ℚ) < ε * (D : ℚ) := by
    have := (div_lt_iff₀ hε).mp hD
    linarith
  have hp₁ : (0 : ℚ) ≤ (p - 1 : ℚ) :=
    sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le)
  obtain ⟨N, hN, hlog⟩ := small_log_terms hp (ε / 2) (by positivity)
  let baseline (n : ℕ) (r : ℤ) :=
    padicValInt p (∏ k ∈ range (n + 1), (1 + (k : ℤ) * r))
  let P (n : ℕ) : Prop :=
    3 < n ∧ ∃ r : ℤ, (p : ℤ) ^ (n + 1) ∣ r ^ 2 + 1 ∧
      n < D * (padicValInt p (OeisA105751.a n) - baseline n r)
  refine ⟨D, P, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩, ?_⟩
  · contrapose!
    intro hnot
    have hn3 : 3 < n := by omega
    have hnpos : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨hl, hu⟩ := hlog n hn
    obtain ⟨r, hr'⟩ := exists_sq_add_one_dvd_prime_pow p hp h4 (n + 1)
    have hr : (p : ℤ) ^ (n + 1) ∣ r ^ 2 + 1 := by exact_mod_cast hr'
    let v := padicValInt p (OeisA105751.a n)
    let b := baseline n r
    have hexcess : D * (v - b) ≤ n := by
      by_contra! hgt
      exact hnot ⟨hn3, r, hr, hgt⟩
    have hscaled : (p - 1 : ℚ) * ((v - b : ℕ) : ℚ) ≤ (ε / 2) * (n : ℚ) := calc
      _ ≤ ((ε / 2) * (D : ℚ)) * ((v - b : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hD']) (Nat.cast_nonneg _)
      _ = (ε / 2) * ((D : ℚ) * ((v - b : ℕ) : ℚ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hexcess) (by positivity)
    have hval : (v : ℚ) ≤ (b : ℚ) + ((v - b : ℕ) : ℚ) := by
      exact_mod_cast (show v ≤ b + (v - b) by omega)
    have hmul := mul_le_mul_of_nonneg_left hval hp₁
    rw [mul_add] at hmul
    have hbq : (p - 1 : ℚ) * (b : ℚ) ≤ (n : ℚ) + (p - 1 : ℚ) * (Nat.log p (n ^ 2 + 1) : ℚ) := by
      rw [← cast_pred hp]
      exact_mod_cast (baseline_bounds hp h4 hr).2
    have hvq : (n : ℚ) ≤ (p - 1 : ℚ) * (v : ℚ) + (p - 1 : ℚ) * (Nat.log p n : ℚ) + (p : ℚ) := by
      rw [← cast_pred hp]
      exact_mod_cast (padicValInt_a_lower hp h4 hn3)
    have he : 0 ≤ (ε / 2) * (n : ℚ) := by positivity
    have hlow : 1 - ε ≤ (p - 1 : ℚ) * (v : ℚ) / (n : ℚ) := by
      apply (le_div_iff₀ hnpos).2
      linarith only [hl, hvq, he]
    have hupp : (p - 1 : ℚ) * (v : ℚ) / (n : ℚ) ≤ 1 + ε := by
      apply (div_le_iff₀ hnpos).2
      linarith only [hmul, hscaled, hbq, hu]
    change |(p - 1 : ℚ) * (v : ℚ) / (n : ℚ) - 1| ≤ ε
    exact abs_le.mpr ⟨by linarith only [hlow], by linarith only [hupp]⟩
  · intro x h hh hshort hx hy
    obtain ⟨hn, r, hr, he⟩ := hx
    obtain ⟨_, s, hs, hf⟩ := hy
    let e := padicValInt p (OeisA105751.a x) - baseline x r
    let f := padicValInt p (OeisA105751.a (x + h)) - baseline (x + h) s
    change x < D * e at he
    change x + h < D * f at hf
    have hpos : x < D * min e f := by
      rcases le_total e f with hle | hle
      · rwa [min_eq_left hle]
      · rw [min_eq_right hle]
        omega
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    have hlog := Nat.log_anti_left (by decide : 1 < 5) (n := x + h + 2) hp5
    have hm : min e f ≤ h * (Nat.log 5 (x + h + 2) + 1) :=
      (MollSplitSeparation.min_excess_le_short_segment_log hp h4 hn hh hshort hr hs).trans
        (Nat.mul_le_mul_left h (Nat.add_le_add_right hlog 1))
    simpa only [Nat.mul_assoc] using hpos.trans_le (Nat.mul_le_mul_left D hm)

/-- There are at most linearly many deviations in the exponent of each dyadic interval. -/
theorem dyadic_deviation_count {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1)
    (ε : ℚ) (hε : 0 < ε) :
    ∃ C D : ℕ, ∀ j : ℕ,
      ((Ico (2 ^ j) (2 ^ (j + 1))).filter fun n =>
        ε < |(p - 1 : ℚ) * (padicValInt p (OeisA105751.a n) : ℚ) / (n : ℚ) - 1|).card ≤
          C + D * (j + 1) := by
  classical
  obtain ⟨D, P, hD, hsep⟩ := deviation_separation hp h4 ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hD
  refine ⟨N + 2 + 2 * D, D, fun j => ?_⟩
  calc
    _ ≤ N + ((Ico (2 ^ j) (2 ^ (j + 1))).filter P).card :=
      card_filter_le_prefix_add N _ _ _ hN
    _ ≤ N + (2 + D * (j + 3)) := Nat.add_le_add_left (MollQuantitative.dyadic_spike_count P D j hsep) N
    _ = _ := by ring

/-- The cumulative count is at most quadratic in the binary logarithm of the cutoff. -/
theorem deviation_count {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1)
    (ε : ℚ) (hε : 0 < ε) :
    ∃ C D : ℕ, ∀ N : ℕ,
      ((range N).filter fun n =>
        ε < |(p - 1 : ℚ) * (padicValInt p (OeisA105751.a n) : ℚ) / (n : ℚ) - 1|).card ≤
          C + 1 + (Nat.log 2 N + 1) * (2 + D * (Nat.log 2 N + 4)) := by
  classical
  obtain ⟨D, P, hD, hsep⟩ := deviation_separation hp h4 ε hε
  obtain ⟨C, hC⟩ := eventually_atTop.mp hD
  refine ⟨C, D, fun N => ?_⟩
  let j := Nat.log 2 N + 1
  have hN : N ≤ 2 ^ j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  calc
    _ ≤ C + ((range N).filter P).card :=
      card_filter_le_prefix_add C _ _ _ hC
    _ ≤ C + ((range (2 ^ j)).filter P).card :=
      Nat.add_le_add_left (card_le_card (filter_subset_filter _ (range_mono hN))) C
    _ ≤ C + (1 + j * (2 + D * (j + 3))) := Nat.add_le_add_left (MollQuantitative.spike_count_below_pow P D hsep j) C
    _ = _ := by dsimp only [j]; ring

/-- The pointwise eventual upper bound at each split prime above five implies H2. -/
theorem H2_of_eventually_le
    (hup : ∀ p : ℕ, p.Prime → p % 4 = 1 → 5 < p → ∀ ε : ℚ, 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        (p - 1 : ℚ) * (padicValInt p (OeisA105751.a n) : ℚ) / (n : ℚ) ≤ 1 + ε) :
    H2 := by
  intro p hp h4 hp5 ε hε
  obtain ⟨N, hN, hlog⟩ := small_log_terms hp (ε / 2) (by positivity)
  obtain ⟨M, hm⟩ := eventually_atTop.mp (hup p hp h4 hp5 (ε / 2) (by positivity))
  refine ⟨max N M, fun n hn r hr _ => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have he := (hlog n hnN).1
  let b := padicValInt p (∏ k ∈ range (n + 1), (1 + (k : ℤ) * r))
  have hb : (n : ℚ) ≤ (p - 1 : ℚ) * (b : ℚ) + (p - 1 : ℚ) * (Nat.log p n : ℚ) + (p : ℚ) := by
    rw [← cast_pred hp]
    exact_mod_cast (baseline_bounds hp h4 hr).1
  have hu := (div_le_iff₀ hnpos).mp (hm n hnM)
  change (p - 1 : ℚ) * ((padicValInt p (OeisA105751.a n) : ℚ) - (b : ℚ)) / (n : ℚ) ≤ ε
  apply (div_le_iff₀ hnpos).2
  linarith only [he, hb, hu]

end MollSplitFrequency

/- Elementary height bound for the normalized valuations of the imaginary part. -/

namespace MollSplitHeight

open Finset OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R2

theorem gaussian_height (n : ℕ) : (OeisA105751.a n).natAbs ≤ (n+1)^(n+1) := by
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

theorem valuation_height (p n : ℕ) (hp : 2 ≤ p) :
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

theorem normalized_height (p n : ℕ) (hp : 2 ≤ p) :
    |((p : ℝ)-1)*(padicValInt p (OeisA105751.a n) : ℝ)/n-1| ≤
      (2*p+1 : ℝ)*(1+(Nat.log 2 (n+1) : ℝ)) := by
  by_cases hn : n=0
  · subst n; simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hp1 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let L : ℝ := 1 + (Nat.log 2 (n+1) : ℝ)
  have hL : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n+1))]
  have hv : (padicValInt p (OeisA105751.a n) : ℝ) ≤ ((n : ℝ)+1)*L := by
    dsimp only [L]; rw [add_comm (1 : ℝ)]
    exact_mod_cast valuation_height p n hp
  have hg : (padicValInt p (OeisA105751.a n) : ℝ) ≤ 2*n*L := hv.trans (by gcongr; linarith)
  have hu : ((p : ℝ)-1)*(padicValInt p (OeisA105751.a n) : ℝ)/n ≤ 2*p*L := by
    rw [div_le_iff₀ hn0]
    calc
      _ ≤ (p : ℝ)*(2*n*L) := mul_le_mul (by linarith) hg (by positivity) (by positivity)
      _ = _ := by ring
  have hnn : 0 ≤ ((p : ℝ)-1)*(padicValInt p (OeisA105751.a n) : ℝ)/n :=
    div_nonneg (mul_nonneg (by linarith) (by positivity)) hn0.le
  change |_ - 1| ≤ (2*p+1 : ℝ)*L
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (show (0 : ℝ) ≤ p by positivity) (show 0 ≤ L by linarith)]

end MollSplitHeight

/- Cesàro convergence under logarithmic growth and sparse fixed-threshold deviations. -/

namespace MollCesaroMoments

open Finset Filter Topology

private theorem tendsto_log_pow_div (k : ℕ) :
    Tendsto (fun N : ℕ => ((Nat.log 2 N : ℝ) + 1) ^ k / (N : ℝ)) atTop (nhds 0) := by
  have hlog : Tendsto (fun N : ℕ => Nat.log 2 N + 1) atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ j)] with N hN
    exact (Nat.le_log_of_pow_le (by decide) hN).trans (Nat.le_succ _)
  have hpower := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  have hmajor : Tendsto (fun N : ℕ =>
      ((Nat.log 2 N : ℝ) + 1) ^ k / (2 : ℝ) ^ Nat.log 2 N) atTop (nhds 0) := by
    convert ((hpower.comp hlog).const_mul (2 : ℝ)) using 1
    · ext N
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
    · simp
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hmajor
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow

/-- If the terms grow at most logarithmically and each fixed-threshold deviation set
has at most quadratically many terms in the binary logarithm of the cutoff, then
every fixed positive integer absolute moment has Cesàro limit zero. -/
theorem tendsto_abs_moment (x : ℕ → ℝ) (A : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hgrowth : ∀ n : ℕ, |x n| ≤ A * (1 + (Nat.log 2 (n + 1) : ℝ)))
    (hcount : ∀ ε : ℚ, 0 < ε → ∃ C D : ℕ, ∀ N : ℕ,
      ((range N).filter fun n => (ε : ℝ) < |x n|).card ≤
        C + 1 + (Nat.log 2 N + 1) * (2 + D * (Nat.log 2 N + 4))) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, |x n| ^ m) / (N : ℝ)) atTop (nhds 0) := by
  classical
  have hA : 0 ≤ A := (abs_nonneg (x 0)).trans (by simpa using hgrowth 0)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (by positivity), ?_⟩
  intro δ hδ
  obtain ⟨ε, hε, hεsmall⟩ := exists_rat_btwn (show (0 : ℝ) < min 1 (δ / 2) by positivity)
  have hεm : (ε : ℝ) ^ m < δ / 2 := by
    have hεone : (ε : ℝ) ≤ 1 := (hεsmall.trans_le (min_le_left _ _)).le
    have hpow : (ε : ℝ) ^ m ≤ (ε : ℝ) := by
      simpa using pow_le_pow_of_le_one hε.le hεone hm
    exact hpow.trans_lt (hεsmall.trans_le (min_le_right _ _))
  obtain ⟨C, D, hcountε⟩ := hcount ε (by exact_mod_cast hε)
  let K : ℝ := (C : ℝ) + 3 + 4 * (D : ℝ)
  have hlarge : Tendsto (fun N : ℕ =>
      K * A ^ m * ((Nat.log 2 N : ℝ) + 1) ^ (m + 2) / (N : ℝ)) atTop (nhds 0) := by
    simpa only [mul_div_assoc, mul_zero] using
      (tendsto_log_pow_div (m + 2)).const_mul (K * A ^ m)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hlarge.eventually (eventually_lt_nhds (show (0 : ℝ) < δ / 2 by positivity))] with N hN hsmall
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let j : ℝ := Nat.log 2 N
  have hj : 0 ≤ j := Nat.cast_nonneg _
  let bad := (range N).filter fun n => (ε : ℝ) < |x n|
  let good := (range N).filter fun n => ¬ (ε : ℝ) < |x n|
  have hbadCard : (bad.card : ℝ) ≤ K * (j + 1) ^ 2 := by
    have hfirst : (C : ℝ) + 1 ≤ ((C : ℝ) + 1) * (j + 1) ^ 2 := by
      have hsquare : 1 ≤ (j + 1) ^ 2 := by nlinarith only [hj, sq_nonneg j]
      simpa using mul_le_mul_of_nonneg_left hsquare (by positivity : 0 ≤ (C : ℝ) + 1)
    have hsecond : 2 + (D : ℝ) * (j + 4) ≤ (2 + 4 * (D : ℝ)) * (j + 1) := by
      nlinarith only [hj, mul_nonneg (Nat.cast_nonneg D) hj]
    calc
      _ ≤ (C : ℝ) + 1 + (j + 1) * (2 + (D : ℝ) * (j + 4)) := by
        dsimp only [bad, j]
        exact_mod_cast hcountε N
      _ ≤ ((C : ℝ) + 1) * (j + 1) ^ 2 + (j + 1) * ((2 + 4 * (D : ℝ)) * (j + 1)) :=
        add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond (by positivity))
      _ = _ := by dsimp only [K]; ring
  have hbad : (∑ n ∈ bad, |x n| ^ m) ≤ K * A ^ m * (j + 1) ^ (m + 2) := by
    calc
      _ ≤ ∑ _n ∈ bad, (A * (j + 1)) ^ m := by
        refine sum_le_sum fun n hn => pow_le_pow_left₀ (abs_nonneg _) ?_ _
        have hnN : n + 1 ≤ N :=
          Nat.succ_le_of_lt (mem_range.mp (mem_filter.mp hn).1)
        have hlog : (Nat.log 2 (n + 1) : ℝ) ≤ j := by
          dsimp only [j]
          exact_mod_cast Nat.log_mono_right (b := 2) hnN
        rw [add_comm j 1]
        exact (hgrowth n).trans (mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) hA)
      _ = (bad.card : ℝ) * (A * (j + 1)) ^ m := by simp
      _ ≤ K * (j + 1) ^ 2 * (A * (j + 1)) ^ m :=
        mul_le_mul_of_nonneg_right hbadCard (by positivity)
      _ = _ := by rw [mul_pow, pow_add]; ring
  have hgood : (∑ n ∈ good, |x n| ^ m) ≤ (N : ℝ) * (ε : ℝ) ^ m := by
    have hcard : (good.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show good.card ≤ N by
        simpa [good] using card_filter_le (range N) (fun n => ¬ (ε : ℝ) < |x n|))
    calc
      _ ≤ ∑ _n ∈ good, (ε : ℝ) ^ m :=
        sum_le_sum fun n hn => pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt (mem_filter.mp hn).2) _
      _ = (good.card : ℝ) * (ε : ℝ) ^ m := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have htotal : (∑ n ∈ range N, |x n| ^ m) ≤
      K * A ^ m * (j + 1) ^ (m + 2) + (N : ℝ) * (ε : ℝ) ^ m := by
    rw [← sum_filter_add_sum_filter_not (range N) (fun n => (ε : ℝ) < |x n|)]
    exact add_le_add hbad hgood
  change K * A ^ m * (j + 1) ^ (m + 2) / (N : ℝ) < δ / 2 at hsmall
  apply (div_lt_iff₀ hNpos).2
  have hbadSmall := (div_lt_iff₀ hNpos).1 hsmall
  have hgoodSmall := mul_lt_mul_of_pos_left hεm hNpos
  linarith only [htotal, hbadSmall, hgoodSmall]

end MollCesaroMoments

namespace MollSplitMoments

open scoped BigOperators

/-- At every split prime, each positive integer absolute moment of the normalized
valuation error of A105751 has Cesàro limit zero.

For the general link between statistical and strong convergence under uniform
integrability, see M. K. Khan and C. Orhan, *Characterizations of strong and
statistical convergences*, Publ. Math. Debrecen 76 (2010), Theorem 2.1.
Here the exceptional terms are bounded directly by the moment lemma. -/
theorem split_prime_abs_moment {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1)
    {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N,
        |((p : ℝ) - 1) * (padicValInt p (OeisA105751.a n) : ℝ) / n - 1| ^ m) /
        (N : ℝ)) Filter.atTop (nhds 0) := by
  refine MollCesaroMoments.tendsto_abs_moment _ (2 * (p : ℝ) + 1) hm
    (fun n => MollSplitHeight.normalized_height p n hp.two_le) ?_
  intro ε hε
  obtain ⟨C, D, hcount⟩ := MollSplitFrequency.deviation_count hp h4 ε hε
  refine ⟨C, D, fun N => (Finset.card_le_card ?_).trans (hcount N)⟩
  intro n hn
  obtain ⟨hnN, hdev⟩ := Finset.mem_filter.mp hn
  refine Finset.mem_filter.mpr ⟨hnN, ?_⟩
  exact_mod_cast hdev

end MollSplitMoments

open Finset Filter
open scoped Topology

/-- The mean absolute deviation of the normalized split-prime valuation tends to zero. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → 5 < p →
    let X (n : ℕ) : ℝ := (p - 1 : ℝ) * (padicValInt p (OeisA105751.a n) : ℝ) / (n : ℝ)
    Tendsto (fun N : ℕ => (∑ k ∈ range N, |X k - 1|) / (N : ℝ)) atTop (𝓝 0)

/-- Eventually the normalized valuation is at most the forward block mean plus any positive error. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → 5 < p →
    let X (n : ℕ) : ℝ := (p - 1 : ℝ) * (padicValInt p (OeisA105751.a n) : ℝ) / (n : ℝ)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      X n ≤ (∑ k ∈ Ico n (2 * n), X k) / (n : ℝ) + ε

theorem first_absolute_moment : H1 := by
  intro p hp h4 _
  simpa only [pow_one] using MollSplitMoments.split_prime_abs_moment hp h4 (m := 1) le_rfl

theorem main : H1 → H2 → OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R2.H2 := by
  intro hmean hforward
  apply MollSplitFrequency.H2_of_eventually_le
  intro p hp h4 hp5 ε hε
  let X (n : ℕ) : ℝ := (p - 1 : ℝ) * (padicValInt p (OeisA105751.a n) : ℝ) / (n : ℝ)
  have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hcesaro : Tendsto (fun N : ℕ => (∑ k ∈ range N, |X k - 1|) / (N : ℝ)) atTop (𝓝 0) :=
    hmean p hp h4 hp5
  have htwice : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
  have hcesaro₂ :
      ∀ᶠ n : ℕ in atTop, (∑ k ∈ range (2 * n), |X k - 1|) / ((2 * n : ℕ) : ℝ) < (ε : ℝ) / 4 :=
    htwice.eventually (hcesaro.eventually_lt_const (by positivity))
  have hblock : ∀ᶠ n : ℕ in atTop,
      X n ≤ (∑ k ∈ Ico n (2 * n), X k) / (n : ℝ) + (ε : ℝ) / 2 :=
    hforward p hp h4 hp5 ((ε : ℝ) / 2) (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hcesaro₂, hblock] with n hn hces hforwardₙ
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsub : Ico n (2 * n) ⊆ range (2 * n) := fun k hk => mem_range.mpr (mem_Ico.mp hk).2
  have hdev : (∑ k ∈ Ico n (2 * n), |X k - 1|) / (n : ℝ) ≤
      2 * ((∑ k ∈ range (2 * n), |X k - 1|) / ((2 * n : ℕ) : ℝ)) := calc
    _ ≤ (∑ k ∈ range (2 * n), |X k - 1|) / (n : ℝ) :=
      div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => abs_nonneg (X k - 1))) hnR.le
    _ = _ := by push_cast; field_simp
  have hcard : (Ico n (2 * n)).card = n := by rw [Nat.card_Ico]; omega
  have hsum : ∑ k ∈ Ico n (2 * n), X k ≤ (n : ℝ) + ∑ k ∈ Ico n (2 * n), |X k - 1| := by
    calc
      _ ≤ ∑ k ∈ Ico n (2 * n), (1 + |X k - 1|) :=
        sum_le_sum (fun k _ => by linarith only [le_abs_self (X k - 1)])
      _ = _ := by simp only [sum_add_distrib, sum_const, hcard, nsmul_eq_mul, mul_one]
  have havg : (∑ k ∈ Ico n (2 * n), X k) / (n : ℝ) ≤
      1 + (∑ k ∈ Ico n (2 * n), |X k - 1|) / (n : ℝ) := by
    simpa only [add_div, div_self hnR.ne'] using div_le_div_of_nonneg_right hsum hnR.le
  have hup : X n ≤ 1 + (ε : ℝ) := by linarith only [hforwardₙ, havg, hces, hdev]
  dsimp only [X] at hup
  exact_mod_cast hup

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R2_H2_R1
