import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R2
import Mathlib

-- Credit: @i-kacba

/-! # The 5-adic valuation of A105751 outside a sparse set

For a(n) = Im ∏(1+ki), Peter Bala's extension of Moll's conjecture predicts
4 v₅(a(n))/n → 1. For each fixed positive tolerance we bound the number of
deviations among the first N rows by O((log N)²). The bound is unconditional.
It uses the split-factor estimates from @skhakim's parent reduction.

Two large excesses at indices n and n+h force divisibility of the imaginary
part of the intervening Gaussian product. At 0 < 2h ≤ n, rotation places this
product, up to units and conjugation, strictly inside the first quadrant.
Its size gives quantitative separation of the exceptional rows.

For the pointwise assertion, the smaller of two consecutive valuations has
an explicit bound. The remaining estimate concerns powers of five in the
reduced denominators of the rational orbit q(k)=a(k+5)/a(k+4).

References: OEIS A105751 (P. Bala's comment); Victor H. Moll,
An arithmetic conjecture on an arctangent sum (Scientia, 2013), Conjecture
5.5 for the related real part. See also Cerdá Bennassar,
doi:10.5281/zenodo.24016972, §9(1). -/

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R2_H1_R1

/- Pairwise and consecutive-index bounds for the 5-adic excess of A105751. -/

namespace MollSeparation

open OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R2

private theorem pow_five_dvd_iff {a : ℤ} (ha : a ≠ 0) (t : ℕ) :
    (5 : ℤ) ^ t ∣ a ↔ t ≤ padicValInt 5 a := by
  change ((5 : ℕ) : ℤ) ^ t ∣ a ↔ _
  rw [padicValInt_dvd_iff_of_ne_one (p := 5) (by decide), or_iff_right ha]

private theorem coordinates_of_excess {n : ℕ} (hn : 3 < n) {r : ℤ}
    (hr : (5 : ℤ) ^ (n + 1) ∣ r ^ 2 + 1) {e : ℕ} (he : 0 < e)
    (hex : padicValInt 5 (∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r)) + e ≤
      padicValInt 5 (OeisA105751.a n)) :
    let z := ∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)
    let c := padicValInt 5 (∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r))
    ((5 : ℤ) ^ c ∣ z.re) ∧ (¬ (5 : ℤ) ^ (c + 1) ∣ z.re) ∧ (5 : ℤ) ^ (c + e) ∣ z.im := by
  intro z c
  let P : ℤ := ∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r)
  change c + e ≤ _ at hex
  have hr' : ((5 : ℕ) ^ (n + 1) : ℤ) ∣ r ^ 2 + 1 := by simpa using hr
  have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ =>
    (factor_ne_zero_of_sq_add_one (p := 5) (by decide) (by decide) hr' k).1
  have hc : c < n + 1 := by
    have h := (padicValInt_prod_split_bounds (p := 5) (by decide) (by decide) hr' 1
      (Or.inl rfl)).2
    simp only [one_mul] at h
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at h
    change c ≤ _ at h
    have hsum := (sum_div_pow_bounds 5 n (Nat.log 5 (n ^ 2 + 1)) (by decide)).1
    have hlog := Nat.log_lt_of_lt_pow (by positivity : n ^ 2 + 1 ≠ 0)
      (sq_add_one_lt_five_pow_half n (by omega))
    norm_num at hsum
    omega
  have him : (5 : ℤ) ^ (c + e) ∣ z.im := by
    have ha : OeisA105751.a n = z.im := a_eq_gaussianInt_im n
    rw [← ha]
    exact (pow_five_dvd_iff (a_ne_zero_of_three_lt n hn) _).mpr hex
  have hsplit : (5 : ℤ) ^ (n + 1) ∣ z.re + r * z.im - P := by
    simpa only [z, P, Nat.cast_pow, Nat.cast_ofNat] using
      (gaussianInt_split_mod n 5 (n + 1) r hr').1
  have hdiff : (5 : ℤ) ^ (c + 1) ∣ z.re - P := by
    have h1 := (pow_dvd_pow (5 : ℤ) (by omega : c + 1 ≤ n + 1)).trans hsplit
    have h2 := (pow_dvd_pow (5 : ℤ) (by omega : c + 1 ≤ c + e)).trans him
    rw [show z.re - P = (z.re + r * z.im - P) - r * z.im by ring]
    exact dvd_sub h1 (dvd_mul_of_dvd_right h2 r)
  refine ⟨?_, ?_, him⟩
  · have h1 := (pow_dvd_pow (5 : ℤ) (by omega : c ≤ c + 1)).trans hdiff
    have h2 : (5 : ℤ) ^ c ∣ P := (pow_five_dvd_iff hp _).mpr le_rfl
    simpa only [sub_add_cancel] using dvd_add h1 h2
  · intro h
    have h1 : (5 : ℤ) ^ (c + 1) ∣ P := by
      rw [show P = z.re - (z.re - P) by ring]
      exact dvd_sub h hdiff
    have h2 := (pow_five_dvd_iff hp _).mp h1
    change c + 1 ≤ c at h2
    omega

/-- Two indices with positive excess force divisibility of the intervening imaginary part. -/
theorem min_excess_le_segment_valuation {n h : ℕ} (hn : 3 < n) {r s : ℤ}
    (hr : (5 : ℤ) ^ (n + 1) ∣ r ^ 2 + 1)
    (hs : (5 : ℤ) ^ (n + h + 1) ∣ s ^ 2 + 1)
    (hne : (∏ k ∈ Finset.range h, (⟨1, ((n + 1 + k : ℕ) : ℤ)⟩ : GaussianInt)).im ≠ 0) :
    min
      (padicValInt 5 (OeisA105751.a n) -
        padicValInt 5 (∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r)))
      (padicValInt 5 (OeisA105751.a (n + h)) -
        padicValInt 5 (∏ k ∈ Finset.range (n + h + 1), (1 + (k : ℤ) * s))) ≤
      padicValInt 5 (∏ k ∈ Finset.range h, (⟨1, ((n + 1 + k : ℕ) : ℤ)⟩ : GaussianInt)).im := by
  let Z (m : ℕ) : GaussianInt := ∏ k ∈ Finset.range (m + 1), ⟨1, (k : ℤ)⟩
  let B : GaussianInt := ∏ k ∈ Finset.range h, ⟨1, ((n + 1 + k : ℕ) : ℤ)⟩
  let c := padicValInt 5 (∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r))
  let d := padicValInt 5 (∏ k ∈ Finset.range (n + h + 1), (1 + (k : ℤ) * s))
  let e := padicValInt 5 (OeisA105751.a n) - c
  let f := padicValInt 5 (OeisA105751.a (n + h)) - d
  change min e f ≤ padicValInt 5 B.im
  by_cases hmin : min e f = 0
  · rw [hmin]
    exact Nat.zero_le _
  have he : 0 < e := lt_of_lt_of_le (Nat.pos_of_ne_zero hmin) (min_le_left _ _)
  have hf : 0 < f := lt_of_lt_of_le (Nat.pos_of_ne_zero hmin) (min_le_right _ _)
  have hex : c + e ≤ padicValInt 5 (OeisA105751.a n) := by dsimp only [e] at *; omega
  have hfx : d + f ≤ padicValInt 5 (OeisA105751.a (n + h)) := by dsimp only [f] at *; omega
  obtain ⟨hzr, hzr', hzi⟩ := coordinates_of_excess hn hr he hex
  obtain ⟨_, hwr', hwi⟩ := coordinates_of_excess (by omega : 3 < n + h) hs hf hfx
  change (5 : ℤ) ^ c ∣ (Z n).re at hzr
  change ¬ (5 : ℤ) ^ (c + 1) ∣ (Z n).re at hzr'
  change (5 : ℤ) ^ (c + e) ∣ (Z n).im at hzi
  change ¬ (5 : ℤ) ^ (d + 1) ∣ (Z (n + h)).re at hwr'
  change (5 : ℤ) ^ (d + f) ∣ (Z (n + h)).im at hwi
  have hproduct : Z (n + h) = Z n * B := by
    unfold Z B
    rw [show n + h + 1 = (n + 1) + h by omega, Finset.prod_range_add]
  have hcd : c ≤ d := by
    by_contra! h
    apply hwr'
    apply (pow_dvd_pow (5 : ℤ) (by omega : d + 1 ≤ c)).trans
    rw [hproduct, Zsqrtd.re_mul]
    have hzi₀ := (pow_dvd_pow (5 : ℤ) (by omega : c ≤ c + e)).trans hzi
    exact dvd_add (dvd_mul_of_dvd_left hzr _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hzi₀ _) _)
  have hEnd := (pow_dvd_pow (5 : ℤ) (by omega : c + min e f ≤ d + f)).trans hwi
  rw [hproduct, Zsqrtd.im_mul] at hEnd
  have hCross := dvd_mul_of_dvd_left
    ((pow_dvd_pow (5 : ℤ) (by omega : c + min e f ≤ c + e)).trans hzi) B.re
  have hMul : (5 : ℤ) ^ (c + min e f) ∣ (Z n).re * B.im := by
    simpa only [add_sub_cancel_right] using dvd_sub hEnd hCross
  obtain ⟨u, hu⟩ := hzr
  have hunit : ¬ (5 : ℤ) ∣ u := by
    intro hu₅
    apply hzr'
    rw [hu, pow_succ]
    exact mul_dvd_mul_left _ hu₅
  rw [hu, mul_assoc, pow_add, mul_dvd_mul_iff_left (by positivity : (5 : ℤ) ^ c ≠ 0)] at hMul
  have hp : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (show Nat.Prime 5 by decide)
  exact (pow_five_dvd_iff hne _).mp (hp.pow_dvd_of_dvd_mul_left _ hunit hMul)

/-- An adjacent pair needs a lift at the first index only. -/
theorem min_consecutive_valuation_le {n : ℕ} (hn : 3 < n) {r : ℤ}
    (hr : (5 : ℤ) ^ (n + 1) ∣ r ^ 2 + 1) :
    min (padicValInt 5 (OeisA105751.a n)) (padicValInt 5 (OeisA105751.a (n + 1))) ≤
      padicValInt 5 (∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r)) +
        padicValNat 5 (n + 1) := by
  let c := padicValInt 5 (∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r))
  let v := padicValInt 5 (OeisA105751.a n)
  let w := padicValInt 5 (OeisA105751.a (n + 1))
  change min v w ≤ c + padicValNat 5 (n + 1)
  by_cases hlow : v ≤ c
  · exact (min_le_left _ _).trans (hlow.trans (Nat.le_add_right _ _))
  have hhigh : c + 1 ≤ v := by omega
  obtain ⟨hre, hre', _⟩ := coordinates_of_excess hn hr (e := 1) (by decide) hhigh
  let z : GaussianInt := ∏ k ∈ Finset.range (n + 1), ⟨1, (k : ℤ)⟩
  change (5 : ℤ) ^ c ∣ z.re at hre
  change ¬ (5 : ℤ) ^ (c + 1) ∣ z.re at hre'
  have hre_ne : z.re ≠ 0 := fun h => hre' (h ▸ dvd_zero _)
  have hre_val : padicValInt 5 z.re = c := by
    have hc := (pow_five_dvd_iff hre_ne _).mp hre
    rw [pow_five_dvd_iff hre_ne] at hre'
    omega
  have hdiff : OeisA105751.a (n + 1) - OeisA105751.a n = z.re * ((n + 1 : ℕ) : ℤ) := by
    rw [a_eq_gaussianInt_im (n + 1), a_eq_gaussianInt_im n, Finset.prod_range_succ, Zsqrtd.im_mul]
    change z.re * ((n + 1 : ℕ) : ℤ) + z.im * 1 - z.im = _
    ring
  have hk : ((n + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  have hne : OeisA105751.a (n + 1) - OeisA105751.a n ≠ 0 := by
    rw [hdiff]
    exact mul_ne_zero hre_ne hk
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hval : padicValInt 5 (OeisA105751.a (n + 1) - OeisA105751.a n) =
      c + padicValNat 5 (n + 1) := by
    rw [hdiff, padicValInt.mul hre_ne hk, hre_val, padicValInt.of_nat]
  rw [← hval]
  apply (pow_five_dvd_iff hne _).mp
  apply dvd_sub
  · exact (pow_dvd_pow (5 : ℤ) (min_le_right v w)).trans (padicValInt_dvd (p := 5) _)
  · exact (pow_dvd_pow (5 : ℤ) (min_le_left v w)).trans (padicValInt_dvd (p := 5) _)

end MollSeparation

namespace MollSegment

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
part and a logarithmic bound on its 5-adic valuation. -/
theorem short_segment_bound {h n : ℕ} (hh : 0 < h) (hhn : 2 * h ≤ n) :
    (∏ j ∈ Finset.range h, (⟨1, ((n + 1 + j : ℕ) : ℤ)⟩ : GaussianInt)).im ≠ 0 ∧
    padicValInt 5 (∏ j ∈ Finset.range h, (⟨1, ((n + 1 + j : ℕ) : ℤ)⟩ : GaussianInt)).im ≤
      h * (Nat.log 5 (n + h + 2) + 1) := by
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
  · have hbase := (Nat.lt_pow_succ_log_self (by decide : 1 < 5) (n + h + 2)).le
    calc
      _ ≤ Nat.log 5 ((n + h + 2) ^ h) :=
        (padicValNat_le_nat_log _).trans (Nat.log_mono_right (short_segment_natAbs_le h n))
      _ ≤ Nat.log 5 ((5 ^ (Nat.log 5 (n + h + 2) + 1)) ^ h) :=
        Nat.log_mono_right (Nat.pow_le_pow_left hbase h)
      _ = _ := by rw [← pow_mul, Nat.log_pow (by decide : 1 < 5), mul_comm]

end MollSegment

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

/- Deviation counts for the normalized 5-adic valuation of OEIS A105751. -/

namespace MollFrequency

open Finset Filter
open OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R2

private theorem baseline_le {n : ℕ} {r : ℤ}
    (hr : (5 : ℤ) ^ (n + 1) ∣ r ^ 2 + 1) :
    4 * padicValInt 5 (∏ k ∈ range (n + 1), (1 + (k : ℤ) * r)) ≤
      n + 4 * Nat.log 5 (n ^ 2 + 1) := by
  have hr' : ((5 ^ (n + 1) : ℕ) : ℤ) ∣ r ^ 2 + 1 := by exact_mod_cast hr
  have hhi := (padicValInt_prod_split_bounds (p := 5) (by decide) (by decide)
    hr' 1 (Or.inl rfl)).2
  simp only [one_mul] at hhi
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at hhi
  have hgeo := (sum_div_pow_bounds 5 n (Nat.log 5 (n ^ 2 + 1)) (by decide)).1
  omega

private theorem small_log_terms (δ : ℚ) (hδ : 0 < δ) :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      4 * (Nat.log 5 n : ℚ) + 5 ≤ δ * (n : ℚ) ∧
      4 * (Nat.log 5 (n ^ 2 + 1) : ℚ) ≤ δ * (n : ℚ) := by
  obtain ⟨N, hN⟩ := nat_log_div_small 5 (by decide) δ hδ
  refine ⟨max 4 N, le_max_left _ _, fun n hn => ?_⟩
  have hnpos : (0 : ℚ) < n := by
    exact_mod_cast (show 0 < n by omega)
  have h := hN n (le_trans (le_max_right _ _) hn)
  have he : 4 * (Nat.log 5 (n ^ 2 + 1) : ℚ) + 5 ≤ δ * (n : ℚ) := by
    have h' := (div_le_iff₀ hnpos).mp h
    norm_num at h'
    exact h'
  have hm : (Nat.log 5 n : ℚ) ≤ (Nat.log 5 (n ^ 2 + 1) : ℚ) := by
    exact_mod_cast (Nat.log_mono_right (b := 5) (show n ≤ n ^ 2 + 1 by nlinarith))
  constructor <;> linarith

private theorem deviation_separation (ε : ℚ) (hε : 0 < ε) :
    ∃ (D : ℕ) (P : ℕ → Prop),
      (∀ᶠ n : ℕ in atTop,
        ε < |(4 : ℚ) * (padicValInt 5 (OeisA105751.a n) : ℚ) / (n : ℚ) - 1| → P n) ∧
      (∀ x h : ℕ, 0 < h → 2 * h ≤ x → P x → P (x + h) →
        x < D * h * (Nat.log 5 (x + h + 2) + 1)) := by
  obtain ⟨D, hD⟩ := exists_nat_gt (8 / ε)
  have hD' : 8 < ε * (D : ℚ) := by
    have := (div_lt_iff₀ hε).mp hD
    linarith
  obtain ⟨N, hN, hlog⟩ := small_log_terms (ε / 2) (by positivity)
  let baseline (n : ℕ) (r : ℤ) :=
    padicValInt 5 (∏ k ∈ range (n + 1), (1 + (k : ℤ) * r))
  let P (n : ℕ) : Prop :=
    3 < n ∧ ∃ r : ℤ, (5 : ℤ) ^ (n + 1) ∣ r ^ 2 + 1 ∧
      n < D * (padicValInt 5 (OeisA105751.a n) - baseline n r)
  refine ⟨D, P, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩, ?_⟩
  · contrapose!
    intro hnot
    have hn3 : 3 < n := by omega
    have hnpos : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨hl, hu⟩ := hlog n hn
    obtain ⟨r, hr'⟩ := exists_sq_add_one_dvd_prime_pow 5 (by decide) (by decide) (n + 1)
    have hr : (5 : ℤ) ^ (n + 1) ∣ r ^ 2 + 1 := by exact_mod_cast hr'
    let v := padicValInt 5 (OeisA105751.a n)
    let b := baseline n r
    have hexcess : D * (v - b) ≤ n := by
      by_contra! hgt
      exact hnot ⟨hn3, r, hr, hgt⟩
    have hscaled : (4 : ℚ) * ((v - b : ℕ) : ℚ) ≤ (ε / 2) * (n : ℚ) := calc
      _ ≤ ((ε / 2) * (D : ℚ)) * ((v - b : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hD']) (Nat.cast_nonneg _)
      _ = (ε / 2) * ((D : ℚ) * ((v - b : ℕ) : ℚ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hexcess) (by positivity)
    have hval : (v : ℚ) ≤ (b : ℚ) + ((v - b : ℕ) : ℚ) := by
      exact_mod_cast (show v ≤ b + (v - b) by omega)
    have hbq : 4 * (b : ℚ) ≤ (n : ℚ) + 4 * (Nat.log 5 (n ^ 2 + 1) : ℚ) := by
      exact_mod_cast (baseline_le hr)
    have hvq : (n : ℚ) ≤ 4 * (v : ℚ) + 4 * (Nat.log 5 n : ℚ) + 5 := by
      exact_mod_cast (padicValInt_a_lower (p := 5) (by decide) (by decide) hn3)
    have he : 0 ≤ (ε / 2) * (n : ℚ) := by positivity
    have hlow : 1 - ε ≤ (4 : ℚ) * (v : ℚ) / (n : ℚ) := by
      apply (le_div_iff₀ hnpos).2
      linarith only [hl, hvq, he]
    have hupp : (4 : ℚ) * (v : ℚ) / (n : ℚ) ≤ 1 + ε := by
      apply (div_le_iff₀ hnpos).2
      linarith only [hval, hscaled, hbq, hu]
    change |(4 : ℚ) * (v : ℚ) / (n : ℚ) - 1| ≤ ε
    exact abs_le.mpr ⟨by linarith only [hlow], by linarith only [hupp]⟩
  · intro x h hh hshort hx hy
    obtain ⟨hn, r, hr, he⟩ := hx
    obtain ⟨_, s, hs, hf⟩ := hy
    let e := padicValInt 5 (OeisA105751.a x) - baseline x r
    let f := padicValInt 5 (OeisA105751.a (x + h)) - baseline (x + h) s
    change x < D * e at he
    change x + h < D * f at hf
    have hpos : x < D * min e f := by
      rcases le_total e f with hle | hle
      · rwa [min_eq_left hle]
      · rw [min_eq_right hle]
        omega
    obtain ⟨hne, hb⟩ := MollSegment.short_segment_bound hh hshort
    have hm := (MollSeparation.min_excess_le_segment_valuation hn hr hs hne).trans hb
    change min e f ≤ h * (Nat.log 5 (x + h + 2) + 1) at hm
    simpa only [Nat.mul_assoc] using hpos.trans_le (Nat.mul_le_mul_left D hm)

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

/-- There are at most linearly many deviations in the exponent of each dyadic interval. -/
theorem dyadic_deviation_count (ε : ℚ) (hε : 0 < ε) :
    ∃ C D : ℕ, ∀ j : ℕ,
      ((Ico (2 ^ j) (2 ^ (j + 1))).filter fun n =>
        ε < |(4 : ℚ) * (padicValInt 5 (OeisA105751.a n) : ℚ) / (n : ℚ) - 1|).card ≤
          C + D * (j + 1) := by
  classical
  obtain ⟨D, P, hD, hsep⟩ := deviation_separation ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hD
  refine ⟨N + 2 + 2 * D, D, fun j => ?_⟩
  calc
    _ ≤ N + ((Ico (2 ^ j) (2 ^ (j + 1))).filter P).card :=
      card_filter_le_prefix_add N _ _ _ hN
    _ ≤ N + (2 + D * (j + 3)) := Nat.add_le_add_left (MollQuantitative.dyadic_spike_count P D j hsep) N
    _ = _ := by ring

/-- The cumulative count is at most quadratic in the binary logarithm of the cutoff. -/
theorem deviation_count (ε : ℚ) (hε : 0 < ε) :
    ∃ C D : ℕ, ∀ N : ℕ,
      ((range N).filter fun n =>
        ε < |(4 : ℚ) * (padicValInt 5 (OeisA105751.a n) : ℚ) / (n : ℚ) - 1|).card ≤
          C + 1 + (Nat.log 2 N + 1) * (2 + D * (Nat.log 2 N + 4)) := by
  classical
  obtain ⟨D, P, hD, hsep⟩ := deviation_separation ε hε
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

end MollFrequency

namespace MollDensity

open Finset Filter Topology

/-- The normalized 5-adic valuation of A105751 converges statistically to 1. -/
theorem tendsto_deviation_density (ε : ℚ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ =>
      (((range N).filter fun n =>
        ε < |(4 : ℚ) * (padicValInt 5 (OeisA105751.a n) : ℚ) / (n : ℚ) - 1|).card : ℝ) /
        (N : ℝ)) atTop (nhds (0 : ℝ)) := by
  obtain ⟨C, D, hcount⟩ := MollFrequency.deviation_count ε hε
  have hlog : Tendsto (Nat.log 2) atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ j)] with N hN
    exact Nat.le_log_of_pow_le (by decide) hN
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hquadratic := tendsto_pow_const_div_const_pow_of_one_lt 2 hbase
  have hlinear := tendsto_pow_const_div_const_pow_of_one_lt 1 hbase
  have hconstant := tendsto_pow_const_div_const_pow_of_one_lt 0 hbase
  have hmajor : Tendsto (fun j : ℕ =>
      ((C : ℝ) + 1 + ((j : ℝ) + 1) * (2 + (D : ℝ) * ((j : ℝ) + 4))) / (2 : ℝ) ^ j)
      atTop (nhds 0) := by
    convert (((hquadratic.const_mul (D : ℝ)).add
      (hlinear.const_mul (5 * (D : ℝ) + 2))).add
      (hconstant.const_mul ((C : ℝ) + 4 * (D : ℝ) + 3))) using 1
    · ext j
      simp only [pow_one, pow_zero]
      ring
    · simp
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (hmajor.comp hlog)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hcast :
      (((range N).filter fun n =>
        ε < |(4 : ℚ) * (padicValInt 5 (OeisA105751.a n) : ℚ) / (n : ℚ) - 1|).card : ℝ) ≤
        (C : ℝ) + 1 + ((Nat.log 2 N : ℝ) + 1) *
          (2 + (D : ℝ) * ((Nat.log 2 N : ℝ) + 4)) := by
    exact_mod_cast hcount N
  calc
    _ ≤ _ / ((2 : ℝ) ^ Nat.log 2 N) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ ≤ _ := div_le_div_of_nonneg_right hcast (by positivity)

end MollDensity

/- The consecutive quotients of the imaginary parts follow a rational Riccati recurrence. -/

namespace MollRiccati

open Finset OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R2

theorem adjacent_rec (n : ℕ) :
    ((n : ℤ)+1)*OeisA105751.a (n+2) =
      (2*n+3 : ℤ)*OeisA105751.a (n+1) -
      ((n : ℤ)+2)*(1+((n : ℤ)+1)^2)*OeisA105751.a n := by
  simp only [a_eq_gaussianInt_im]
  let z : GaussianInt := ∏ k ∈ range (n+1), (⟨1,(k:ℤ)⟩ : GaussianInt)
  rw [prod_range_succ (n := n+2), prod_range_succ (n := n+1)]
  change _ * ((z * ⟨1, ↑(n+1 : ℕ)⟩) * ⟨1, ↑(n+2 : ℕ)⟩).im =
    _ * (z * ⟨1, ↑(n+1 : ℕ)⟩).im - _ * z.im
  simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

theorem quotient_orbit :
    let q (k : ℕ) := (OeisA105751.a (k+5) : ℚ) / OeisA105751.a (k+4)
    q 0 = 9/4 ∧ ∀ k : ℕ,
      q (k+1) = (2*k+11 - (k+6)*(1+(k+5)^2)/q k) / (k+5 : ℚ) := by
  intro q
  constructor
  · change (OeisA105751.a 5 : ℚ) / OeisA105751.a 4 = 9/4
    rw [a_eq_gaussianInt_im, a_eq_gaussianInt_im]
    norm_num [Finset.prod_range_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
  · intro k
    have h5 : (OeisA105751.a (k+5) : ℚ) ≠ 0 := by
      exact_mod_cast a_ne_zero_of_three_lt _ (by omega : 3 < k+5)
    have h4 : (OeisA105751.a (k+4) : ℚ) ≠ 0 := by
      exact_mod_cast a_ne_zero_of_three_lt _ (by omega : 3 < k+4)
    have hk : (k : ℚ)+5 ≠ 0 := by positivity
    have h := adjacent_rec (k+4)
    push_cast at h
    have hh : ((k : ℚ)+5) * OeisA105751.a (k+6) =
        (2*k+11 : ℚ) * OeisA105751.a (k+5) -
        ((k : ℚ)+6)*(1+(k+5)^2)*OeisA105751.a (k+4) := by
      exact_mod_cast (show ((k : ℤ)+5)*OeisA105751.a (k+6) =
        (2*k+11 : ℤ)*OeisA105751.a (k+5) -
        ((k : ℤ)+6)*(1+(k+5)^2)*OeisA105751.a (k+4) by
          convert h using 1 <;> ring)
    change (OeisA105751.a (k+6) : ℚ)/OeisA105751.a (k+5) =
      (2*k+11 - (k+6)*(1+(k+5)^2)/
        ((OeisA105751.a (k+5) : ℚ)/OeisA105751.a (k+4))) / ((k : ℚ)+5)
    field_simp [h4,h5,hk]
    nlinarith only [hh]

theorem valuation_drop_le_den {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValInt 5 a ≤ padicValInt 5 b + padicValNat 5 ((b : ℚ)/a).den := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := @padicValRat.div 5 _ (b : ℚ) (a : ℚ) (by exact_mod_cast hb) (by exact_mod_cast ha)
  rw [padicValRat_def, padicValRat.of_int,padicValRat.of_int] at h
  omega

end MollRiccati

open Finset OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R2

/-- An exact bound for the smaller of two consecutive valuations. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → ∀ r : ℤ, (5 : ℤ) ^ (n+1) ∣ r^2+1 →
    min (padicValInt 5 (OeisA105751.a n)) (padicValInt 5 (OeisA105751.a (n+1))) ≤
      padicValInt 5 (∏ k ∈ range (n+1), (1+(k : ℤ)*r)) + padicValNat 5 (n+1)

/-- The powers of five in the reduced denominators of a rational Riccati
orbit have sublinear exponents. -/
def H2 : Prop :=
  ∀ q : ℕ → ℚ, q 0 = 9/4 →
    (∀ k : ℕ, q (k+1) = (2*k+11 - (k+6)*(1+(k+5)^2)/q k) / (k+5 : ℚ)) →
    ∀ δ : ℚ, 0 < δ → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (padicValNat 5 (q k).den : ℚ) ≤ δ * (k+4 : ℚ)

theorem consecutive_minimum : H1 :=
  fun _ hn _ hr => MollSeparation.min_consecutive_valuation_le hn hr

theorem main : H1 → H2 → OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R2.H1 := by
  intro hpair horbit ε hε
  let q (k : ℕ) := (OeisA105751.a (k+5) : ℚ) / OeisA105751.a (k+4)
  obtain ⟨K,hK⟩ := horbit q MollRiccati.quotient_orbit.1 MollRiccati.quotient_orbit.2
    (ε/8) (by positivity)
  obtain ⟨M,hM⟩ := nat_log_div_small 5 (by decide) (ε/2) (by positivity)
  refine ⟨max (K+4) (M+4), fun n hn r hr _ => ?_⟩
  have hK' : K+4 ≤ n := (le_max_left _ _).trans hn
  have hM' : M+4 ≤ n := (le_max_right _ _).trans hn
  have hn4 : 3 < n := by omega
  have hnq : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  let t := padicValInt 5 (∏ k ∈ range (n+1), (1+(k : ℤ)*r))
  let v (i : ℕ) := padicValInt 5 (OeisA105751.a i)
  have hp : min (v n) (v (n+1)) ≤ t + padicValNat 5 (n+1) := hpair n hn4 r hr
  have he : n-4+4 = n := by omega
  have he' : n-4+5 = n+1 := by omega
  have hd : v n ≤ v (n+1)+padicValNat 5 (q (n-4)).den := by
    dsimp only [q]; rw [he,he']
    exact MollRiccati.valuation_drop_le_den (a_ne_zero_of_three_lt n hn4)
      (a_ne_zero_of_three_lt (n+1) (by omega))
  have hc : v n ≤ t + padicValNat 5 (n+1) + padicValNat 5 (q (n-4)).den := by omega
  have hv := hK (n-4) (by omega)
  have hkcast : ((n-4 : ℕ) : ℚ) + 4 = (n : ℚ) := by exact_mod_cast he
  rw [hkcast] at hv
  have hlog := hM n (by omega)
  norm_num at hlog
  rw [div_le_iff₀ hnq] at hlog
  have hl : padicValNat 5 (n+1) ≤ Nat.log 5 (n^2+1) :=
    (padicValNat_le_nat_log _).trans (Nat.log_mono_right (by nlinarith))
  have hlq : (padicValNat 5 (n+1) : ℚ) ≤ Nat.log 5 (n^2+1) := by exact_mod_cast hl
  have hcq : (v n : ℚ) ≤ t + (padicValNat 5 (n+1) : ℚ) +
      (padicValNat 5 (q (n-4)).den : ℚ) := by exact_mod_cast hc
  change 4*((v n : ℚ)-t)/n ≤ ε
  rw [div_le_iff₀ hnq]
  linarith

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R2_H1_R1
