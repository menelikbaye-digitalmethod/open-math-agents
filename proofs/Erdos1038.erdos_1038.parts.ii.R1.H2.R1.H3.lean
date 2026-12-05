import OMAReductions.R_Erdos1038_erdos_1038_parts_ii_R1_H2_R1
import Mathlib

/-! Tao's interval-density trial from Shouqiao Wang's proof of Erdős 1038.
Port of plby/lean-proofs @8822f7ddef30fadbd92e1c6ab4ed897af356af5e,
from ShouqiaoW/erdos @dc20752268ede5a3548e3d63ae74e45c3cfcf78c.
The bridge applies the source measure directly on the pinned support and root interval.

MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
-- Credit: @marcusbuffett

section
open scoped ENNReal Real

open MeasureTheory Set Polynomial

namespace WangTrial

noncomputable section

def H (q : ℝ) : ℝ := 2 * q / (1 + q) ^ 2

def s (q : ℝ) : ℝ := (1 - q) / (1 + q)

def A (q : ℝ) : ℝ := Real.log (H q) / Real.log q

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

theorem b0 : (Real.sqrt 2) ^ 2 = 2 := by
  norm_num

theorem bQ : Real.sqrt 2 < 3 / 2 := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [b0]

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

def taoUpperEdge : ℝ := 2 * Real.sqrt 2

lemma aW : (7 / 5 : ℝ) < Real.sqrt 2 := by
  have hsqrtNonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [b0]

end

end WangTrial

end

section
open Set

open scoped Interval

namespace WangTrial

noncomputable section

def al (x : ℝ) : ℝ :=
  x - x * Real.log |x|

theorem bC : al 0 = 0 := by
  simp [al]

theorem a9 : Continuous al := by
  have hmul : Continuous (fun x : ℝ ↦ x * Real.log x) :=
    Real.continuous_mul_log
  change Continuous (fun x : ℝ ↦ x - x * Real.log |x|)
  simpa only [Real.log_abs] using! continuous_id.sub hmul

theorem bL {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt al (-Real.log |x|) x := by
  have hmul : HasDerivAt (fun y : ℝ ↦ y * Real.log y)
      (Real.log x + 1) x := Real.hasDerivAt_mul_log hx
  have hderiv := (hasDerivAt_id x).sub hmul
  have hderiv' : HasDerivAt (fun y : ℝ ↦ y - y * Real.log y)
      (-Real.log x) x := by
    convert! hderiv using 1
    ring
  unfold al
  simpa only [Real.log_abs] using! hderiv'

theorem bH (a b : ℝ) :
    (∫ x in a..b, -Real.log |x|) =
      al b - al a := by
  rw [intervalIntegral.integral_neg]
  rw [show (fun x : ℝ ↦ Real.log |x|) = Real.log by
    funext x
    exact Real.log_abs x]
  rw [integral_log]
  simp only [al, Real.log_abs]
  ring

theorem aM (a b t : ℝ) :
    (∫ s in a..b, -Real.log |t - s|) =
      al (b - t) - al (a - t) := by
  calc
    (∫ s in a..b, -Real.log |t - s|) =
        ∫ s in a..b, -Real.log |s - t| := by
      apply intervalIntegral.integral_congr
      intro s _
      change -Real.log |t - s| = -Real.log |s - t|
      rw [abs_sub_comm]
    _ = ∫ x in a - t..b - t, -Real.log |x| := by
      simpa only using!
        (intervalIntegral.integral_comp_sub_right
          (fun x : ℝ ↦ -Real.log |x|) t (a := a) (b := b))
    _ = al (b - t) - al (a - t) :=
      bH (a - t) (b - t)

def aD (A a b t : ℝ) : ℝ :=
  -Real.log |t| + A * (∫ s in a..b, -Real.log |t - s|)

theorem bn
    (A a b t : ℝ) :
    aD A a b t =
      -Real.log |t| +
        A * (al (b - t) - al (a - t)) := by
  rw [aD, aM]

def au : ℝ := 7987 / 10000

def aK : ℝ := 17987 / 10000

def an : ℝ := 7233 / 10000

def ab : ℝ := 1134371 / 500000

def ac (t : ℝ) : ℝ :=
  -Real.log t +
    an *
      (al (taoUpperEdge - t) -
        al (ab - t))

theorem bz {t : ℝ} (ht : 0 < t) :
    aD an
        ab taoUpperEdge t =
      ac t := by
  rw [bn]
  simp only [abs_of_pos ht]
  rfl

theorem ba
    {t0 t : ℝ} (ht0 : aK ≤ t0)
    (ht : t ∈ Icc (t0 - 1) (t0 + 1)) :
    au ≤ t := by
  unfold aK au at *
  linarith [ht.1]

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

def ae (t : ℝ) : ℝ :=
  -1 / t + an *
    (Real.log |taoUpperEdge - t| -
      Real.log |ab - t|)

def af (t : ℝ) : ℝ :=
  1 / t ^ 2 + an *
    (-1 / (taoUpperEdge - t) +
      1 / (ab - t))

theorem aN
    {c t : ℝ} (hct : c - t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ al (c - x))
      (Real.log |c - t|) t := by
  have hinner : HasDerivAt (fun x : ℝ ↦ c - x) (-1) t := by
    convert! (hasDerivAt_const t c).sub (hasDerivAt_id t) using 1
    ring
  have hcomp := (bL hct).comp t hinner
  convert! hcomp using 1
  ring

theorem a4
    {c t : ℝ} (hct : c - t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log |c - x|)
      (-1 / (c - t)) t := by
  have hinner : HasDerivAt (fun x : ℝ ↦ c - x) (-1) t := by
    convert! (hasDerivAt_const t c).sub (hasDerivAt_id t) using 1
    ring
  have hcomp := (Real.hasDerivAt_log hct).comp t hinner
  rw [show (fun x : ℝ ↦ Real.log |c - x|) =
      fun x : ℝ ↦ Real.log (c - x) by
    funext x
    exact Real.log_abs (c - x)]
  convert! hcomp using 1
  ring

theorem aB {t : ℝ}
    (ht : t ≠ 0)
    (hM : taoUpperEdge - t ≠ 0)
    (ha : ab - t ≠ 0) :
    HasDerivAt ac
      (ae t) t := by
  have hzero : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-1 / t) t := by
    convert! (Real.hasDerivAt_log ht).neg using 1
    ring
  have hinterval :=
    (aN hM).sub
      (aN ha)
  have hscaled := hinterval.const_mul an
  convert! hzero.add hscaled using 1

theorem a7 {t : ℝ}
    (ht : t ≠ 0)
    (hM : taoUpperEdge - t ≠ 0)
    (ha : ab - t ≠ 0) :
    HasDerivAt ae
      (af t) t := by
  have hrecip : HasDerivAt (fun x : ℝ ↦ -1 / x) (1 / t ^ 2) t := by
    convert! (hasDerivAt_const t (-1 : ℝ)).div (hasDerivAt_id t) ht using 1
    simp only [id_eq]
    field_simp [ht]
    ring
  have hlogs := (a4 hM).sub
    (a4 ha)
  have hscaled := hlogs.const_mul an
  convert! hrecip.add hscaled using 1
  unfold af
  ring

theorem az {t : ℝ}
    (ht : t ≠ 0)
    (hM : taoUpperEdge - t ≠ 0)
    (ha : ab - t ≠ 0) :
    HasDerivAt (deriv ac)
      (af t) t := by
  have htM : t ≠ taoUpperEdge := (sub_ne_zero.mp hM).symm
  have hta : t ≠ ab := (sub_ne_zero.mp ha).symm
  have heq : Filter.EventuallyEq (nhds t)
      (deriv ac) ae := by
    filter_upwards [eventually_ne_nhds ht, eventually_ne_nhds htM,
      eventually_ne_nhds hta] with y hy0 hyM hya
    exact (aB hy0
      (sub_ne_zero.mpr hyM.symm) (sub_ne_zero.mpr hya.symm)).deriv
  exact (a7 ht hM ha).congr_of_eventuallyEq
    heq

theorem aQ {t : ℝ}
    (ht : t ≠ 0)
    (hM : taoUpperEdge - t ≠ 0)
    (ha : ab - t ≠ 0) :
    deriv^[2] ac t =
      af t := by
  rw [show deriv^[2] ac t =
      deriv (deriv ac) t by rfl]
  exact (az ht hM ha).deriv

theorem aF :
    ContinuousOn ac (Ioi (0 : ℝ)) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have ht0 : t ≠ 0 := ht.ne'
  have hzero : ContinuousAt (fun x : ℝ ↦ -Real.log x) t :=
    (Real.continuousAt_log ht0).neg
  have hM : ContinuousAt
      (fun x : ℝ ↦ al (taoUpperEdge - x)) t :=
    a9.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  have ha : ContinuousAt
      (fun x : ℝ ↦ al (ab - x)) t :=
    a9.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  exact hzero.add ((hM.sub ha).const_mul an)

theorem ax :
    ab ≤ taoUpperEdge := by
  unfold ab taoUpperEdge
  nlinarith [aW]

theorem bU : 0 ≤ an := by
  norm_num [an]

theorem bI : 0 < an := by
  norm_num [an]

theorem aI : 0 < au := by
  norm_num [au]

theorem aR :
    au < ab := by
  norm_num [au, ab]

theorem ad :
    ab < taoUpperEdge := by
  unfold ab taoUpperEdge
  nlinarith [aW]

theorem ay :
    taoUpperEdge - ab < 1 := by
  unfold taoUpperEdge ab
  nlinarith [bQ]

theorem aU
    {t : ℝ} (ht : t ∈ Ioo au ab) :
    0 < af t := by
  have htPos : 0 < t := aI.trans ht.1
  have haPos : 0 < ab - t := sub_pos.mpr ht.2
  have hMPos : 0 < taoUpperEdge - t :=
    sub_pos.mpr (ht.2.trans ad)
  have hInv :
      0 < -1 / (taoUpperEdge - t) +
        1 / (ab - t) := by
    have hden : ab - t < taoUpperEdge - t := by
      linarith [ad]
    have hlt : 1 / (taoUpperEdge - t) <
        1 / (ab - t) :=
      one_div_lt_one_div_of_lt haPos hden
    rw [neg_div]
    linarith
  have hfirst : 0 < 1 / t ^ 2 :=
    div_pos zero_lt_one (sq_pos_of_pos htPos)
  have hsecond : 0 < an *
      (-1 / (taoUpperEdge - t) +
        1 / (ab - t)) :=
    mul_pos bI hInv
  unfold af
  linarith

theorem aS
    {t : ℝ} (ht : t ∈ Ioo ab taoUpperEdge) :
    af t < 0 := by
  have haTwo : 2 < ab := by
    norm_num [ab]
  have htTwo : 2 < t := haTwo.trans ht.1
  have htSq : 4 < t ^ 2 := by nlinarith
  have hfirst : 1 / t ^ 2 < (1 / 4 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) htSq
  have huPos : 0 < t - ab := sub_pos.mpr ht.1
  have hvPos : 0 < taoUpperEdge - t := sub_pos.mpr ht.2
  have huOne : t - ab < 1 := by
    linarith [ay]
  have hvOne : taoUpperEdge - t < 1 := by
    linarith [ay]
  have hInvU : 1 < 1 / (t - ab) :=
    one_lt_one_div huPos huOne
  have hInvV : 1 < 1 / (taoUpperEdge - t) :=
    one_lt_one_div hvPos hvOne
  have hbracket :
      -1 / (taoUpperEdge - t) +
          1 / (ab - t) < -2 := by
    rw [show ab - t =
      -(t - ab) by ring,
      one_div_neg_eq_neg_one_div]
    rw [neg_div]
    linarith
  have hscaled := mul_lt_mul_of_pos_left hbracket bI
  have hASevenTenths : (7 / 10 : ℝ) < an := by
    norm_num [an]
  have hscaledBound : an *
      (-1 / (taoUpperEdge - t) +
        1 / (ab - t)) < -(7 / 5 : ℝ) := by
    calc
      an *
          (-1 / (taoUpperEdge - t) +
            1 / (ab - t)) <
          an * (-2) := hscaled
      _ < -(7 / 5 : ℝ) := by nlinarith
  unfold af
  linarith

theorem aT
    {t : ℝ} (ht : taoUpperEdge < t) :
    0 < af t := by
  have huPos : 0 < t - taoUpperEdge := sub_pos.mpr ht
  have hvPos : 0 < t - ab :=
    sub_pos.mpr (ad.trans ht)
  have huv : t - taoUpperEdge < t - ab := by
    linarith [ad]
  have hInv := one_div_lt_one_div_of_lt huPos huv
  have hbracket :
      0 < -1 / (taoUpperEdge - t) +
        1 / (ab - t) := by
    rw [show taoUpperEdge - t = -(t - taoUpperEdge) by ring,
      show ab - t =
        -(t - ab) by ring,
      neg_div_neg_eq, one_div_neg_eq_neg_one_div]
    linarith
  have htPos : 0 < t := by
    have hMPos : 0 < taoUpperEdge := by
      unfold taoUpperEdge
      positivity
    exact hMPos.trans ht
  have hfirst : 0 < 1 / t ^ 2 :=
    div_pos zero_lt_one (sq_pos_of_pos htPos)
  have hsecond := mul_pos bI hbracket
  unfold af
  linarith

theorem bo :
    ConvexOn ℝ (Icc au ab)
      ac := by
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact aF.mono fun _ ht ↦
      aI.trans_le ht.1
  · rw [interior_Icc]
    intro t ht
    exact (aB
      (aI.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans ad)).ne'
      (sub_pos.mpr ht.2).ne').differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (az
      (aI.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans ad)).ne'
      (sub_pos.mpr ht.2).ne').differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [aQ
      (aI.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans ad)).ne'
      (sub_pos.mpr ht.2).ne']
    exact (aU ht).le

theorem bc :
    ConcaveOn ℝ (Icc ab taoUpperEdge)
      ac := by
  have haPos : 0 < ab := by
    norm_num [ab]
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
  · exact aF.mono fun _ ht ↦
      (by
        exact haPos.trans_le ht.1)
  · rw [interior_Icc]
    intro t ht
    exact (aB
      (haPos.trans ht.1).ne'
      (sub_pos.mpr ht.2).ne'
      (sub_neg.mpr ht.1).ne).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (az
      (haPos.trans ht.1).ne'
      (sub_pos.mpr ht.2).ne'
      (sub_neg.mpr ht.1).ne).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [aQ (haPos.trans ht.1).ne'
      (sub_pos.mpr ht.2).ne' (sub_neg.mpr ht.1).ne]
    exact (aS ht).le

theorem bk :
    ConvexOn ℝ (Icc taoUpperEdge (taoUpperEdge + 1))
      ac := by
  have hMPos : 0 < taoUpperEdge := by
    unfold taoUpperEdge
    positivity
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact aF.mono fun _ ht ↦ by
      exact hMPos.trans_le ht.1
  · rw [interior_Icc]
    intro t ht
    exact (aB
      (hMPos.trans ht.1).ne'
      (sub_neg.mpr ht.1).ne
      (sub_neg.mpr (ad.trans ht.1)).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (az
      (hMPos.trans ht.1).ne'
      (sub_neg.mpr ht.1).ne
      (sub_neg.mpr (ad.trans ht.1)).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [aQ (hMPos.trans ht.1).ne'
      (sub_neg.mpr ht.1).ne
      (sub_neg.mpr (ad.trans ht.1)).ne]
    exact (aT ht.1).le

theorem aG
    {t : ℝ} (ht : taoUpperEdge + 1 ≤ t) :
    ac t < 0 := by
  have htOne : 1 < t := by
    have hMPos : 0 < taoUpperEdge := by
      unfold taoUpperEdge
      positivity
    linarith
  have hlogt : -Real.log t < 0 := neg_lt_zero.mpr (Real.log_pos htOne)
  have hkernelNonneg :
      0 ≤ ∫ s in ab..taoUpperEdge,
        Real.log |t - s| := by
    apply intervalIntegral.integral_nonneg ax
    intro s hs
    have hdist : 1 ≤ t - s := by
      linarith [hs.2]
    rw [abs_of_nonneg (le_trans (by norm_num) hdist)]
    exact Real.log_nonneg hdist
  have hkernel :
      (∫ s in ab..taoUpperEdge,
          -Real.log |t - s|) ≤ 0 := by
    rw [intervalIntegral.integral_neg]
    linarith
  have hscaled :
      an *
          (∫ s in ab..taoUpperEdge,
            -Real.log |t - s|) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos bU hkernel
  rw [← bz (lt_trans zero_lt_one htOne)]
  unfold aD
  rw [abs_of_pos (lt_trans zero_lt_one htOne)]
  linarith

theorem be
    (hcompact : ∀ t ∈ Icc au (taoUpperEdge + 1),
      ac t < 0) :
    ∀ t, au ≤ t → ac t < 0 := by
  intro t ht
  by_cases hupper : t ≤ taoUpperEdge + 1
  · exact hcompact t ⟨ht, hupper⟩
  · exact aG
      (le_of_not_ge hupper)

end

end WangTrial

end

section
open Finset

namespace WangTrial

noncomputable section

def aP : Nat → Rat → Rat
  | 0, _ => 0
  | n + 1, t =>
      aP n t + 2 * t ^ (2 * n + 1) / (2 * n + 1)

def bf (n : Nat) (t : Rat) : Rat :=
  aP n t + 2 * t ^ (2 * n + 1) / (1 - t ^ 2)

def aZ (n : Nat) (t : ℝ) : ℝ :=
  2 * (∑ i ∈ Finset.range n,
    t ^ (2 * i + 1) / (2 * (i : ℝ) + 1))

def bM (n : Nat) (t : ℝ) : ℝ :=
  aZ n t + 2 * t ^ (2 * n + 1) / (1 - t ^ 2)

theorem bN (n : Nat) (t : Rat) :
    ((aP n t : Rat) : ℝ) = aZ n (t : ℝ) := by
  induction n with
  | zero =>
      simp [aP, aZ]
  | succ n ih =>
      rw [aP]
      simp only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_pow]
      rw [ih]
      simp [aZ, Finset.sum_range_succ]
      ring

theorem bV (n : Nat) (t : Rat) :
    ((bf n t : Rat) : ℝ) = bM n (t : ℝ) := by
  simp [bf, bM, bN]

theorem bs (r t : Rat) (n : Nat)
    (ht0 : 0 ≤ (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (hr : (r : ℝ) = (1 + (t : ℝ)) / (1 - (t : ℝ))) :
    ((aP n t : Rat) : ℝ) ≤ Real.log (r : ℝ) := by
  have h := Real.sum_range_le_log_div ht0 ht1 n
  rw [bN]
  unfold aZ
  rw [hr]
  nlinarith

theorem bt (r t : Rat) (n : Nat)
    (ht0 : 0 ≤ (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (hr : (r : ℝ) = (1 + (t : ℝ)) / (1 - (t : ℝ))) :
    Real.log (r : ℝ) ≤ ((bf n t : Rat) : ℝ) := by
  have h := Real.log_div_le_sum_range_add ht0 ht1 n
  rw [bV]
  unfold bM aZ
  rw [hr]
  have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  calc
    Real.log ((1 + (t : ℝ)) / (1 - (t : ℝ))) =
        2 * (1 / 2 * Real.log
          ((1 + (t : ℝ)) / (1 - (t : ℝ)))) := by ring
    _ ≤ 2 * (∑ i ∈ Finset.range n,
          (t : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) +
          (t : ℝ) ^ (2 * n + 1) / (1 - (t : ℝ) ^ 2)) := h2
    _ = 2 * ∑ i ∈ Finset.range n,
          (t : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) +
          2 * (t : ℝ) ^ (2 * n + 1) / (1 - (t : ℝ) ^ 2) := by ring

end

end WangTrial

end

section
namespace WangTrial

noncomputable section

def ao (r : Rat) : Rat := (r - 1) / (r + 1)

def bD (n : Nat) (r : Rat) : Rat :=
  if 1 ≤ r then
    aP n (ao r)
  else
    -bf n (ao (1 / r))

def bE (n : Nat) (r : Rat) : Rat :=
  if 1 ≤ r then
    bf n (ao r)
  else
    -aP n (ao (1 / r))

private theorem aj
    {r : Rat} (hr : (1 : Rat) ≤ r) :
    (0 : ℝ) ≤ (ao r : Rat) ∧
      ((ao r : Rat) : ℝ) < 1 := by
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  constructor
  · rw [ao]
    norm_num only [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
    exact div_nonneg (by linarith) hden.le
  · rw [ao]
    norm_num only [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
    rw [div_lt_one hden]
    linarith

private theorem aE
    {r : Rat} (hr : (1 : Rat) ≤ r) :
    (r : ℝ) =
      (1 + ((ao r : Rat) : ℝ)) /
        (1 - ((ao r : Rat) : ℝ)) := by
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden : (r : ℝ) + 1 ≠ 0 := by linarith
  rw [ao]
  norm_num only [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
  field_simp [hden]
  ring

theorem bW {n : Nat} {r : Rat} (hr : (0 : Rat) < r) :
    ((bD n r : Rat) : ℝ) ≤ Real.log (r : ℝ) := by
  by_cases h1 : (1 : Rat) ≤ r
  · rw [bD, if_pos h1]
    exact bs r (ao r) n
      (aj h1).1
      (aj h1).2
      (aE h1)
  · rw [bD, if_neg h1]
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hinv : (1 : Rat) ≤ 1 / r := by
      rw [le_div_iff₀ hr]
      simpa using! (le_of_not_ge h1)
    have hupper := bt (1 / r)
      (ao (1 / r)) n
      (aj hinv).1
      (aj hinv).2
      (aE hinv)
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_one] at hupper ⊢
    have hlog : Real.log (1 / (r : ℝ)) = -Real.log (r : ℝ) := by
      rw [one_div, Real.log_inv]
    rw [hlog] at hupper
    linarith

theorem bX {n : Nat} {r : Rat} (hr : (0 : Rat) < r) :
    Real.log (r : ℝ) ≤ ((bE n r : Rat) : ℝ) := by
  by_cases h1 : (1 : Rat) ≤ r
  · rw [bE, if_pos h1]
    exact bt r (ao r) n
      (aj h1).1
      (aj h1).2
      (aE h1)
  · rw [bE, if_neg h1]
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hinv : (1 : Rat) ≤ 1 / r := by
      rw [le_div_iff₀ hr]
      simpa using! (le_of_not_ge h1)
    have hlower := bs (1 / r)
      (ao (1 / r)) n
      (aj hinv).1
      (aj hinv).2
      (aE hinv)
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_one] at hlower ⊢
    have hlog : Real.log (1 / (r : ℝ)) = -Real.log (r : ℝ) := by
      rw [one_div, Real.log_inv]
    rw [hlog] at hlower
    linarith

def aC : Nat → Rat → Rat × Rat
  | 0, r => (0, max 1 r)
  | n + 1, r =>
      let B := aC n r
      let m := (B.1 + B.2) / 2
      if m * m ≤ r then (m, B.2) else (B.1, m)

def bb (n : Nat) (r : Rat) : Rat := (aC n r).1

def bu (n : Nat) (r : Rat) : Rat := (aC n r).2

theorem bm (n : Nat) {r : Rat} (hr : 0 ≤ r) :
    0 ≤ (aC n r).1 ∧
      (aC n r).1 ≤ (aC n r).2 ∧
      (aC n r).1 * (aC n r).1 ≤ r ∧
      r ≤ (aC n r).2 * (aC n r).2 := by
  induction n with
  | zero =>
      simp only [aC, zero_mul]
      constructor
      · exact le_rfl
      constructor
      · exact (show (0 : Rat) ≤ 1 by norm_num).trans (le_max_left 1 r)
      constructor
      · exact hr
      · by_cases hr1 : r ≤ 1
        · rw [max_eq_left hr1]
          norm_num
          exact hr1
        · have h1r : 1 ≤ r := le_of_not_ge hr1
          rw [max_eq_right h1r]
          nlinarith
  | succ n ih =>
      let B := aC n r
      let m := (B.1 + B.2) / 2
      have hB : 0 ≤ B.1 ∧ B.1 ≤ B.2 ∧ B.1 * B.1 ≤ r ∧
          r ≤ B.2 * B.2 := by
        simpa only [B] using! ih
      have hm0 : 0 ≤ m := by
        dsimp only [m]
        nlinarith [hB.1, hB.2.1]
      have hlm : B.1 ≤ m := by
        dsimp only [m]
        nlinarith [hB.2.1]
      have hmh : m ≤ B.2 := by
        dsimp only [m]
        nlinarith [hB.2.1]
      by_cases hsq : m * m ≤ r
      · change 0 ≤ (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ∧
          (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ≤
            (if m * m ≤ r then (m, B.2) else (B.1, m)).2 ∧
          (if m * m ≤ r then (m, B.2) else (B.1, m)).1 *
              (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ≤ r ∧
          r ≤ (if m * m ≤ r then (m, B.2) else (B.1, m)).2 *
            (if m * m ≤ r then (m, B.2) else (B.1, m)).2
        rw [if_pos hsq]
        exact ⟨hm0, hmh, hsq, hB.2.2.2⟩
      · change 0 ≤ (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ∧
          (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ≤
            (if m * m ≤ r then (m, B.2) else (B.1, m)).2 ∧
          (if m * m ≤ r then (m, B.2) else (B.1, m)).1 *
              (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ≤ r ∧
          r ≤ (if m * m ≤ r then (m, B.2) else (B.1, m)).2 *
            (if m * m ≤ r then (m, B.2) else (B.1, m)).2
        rw [if_neg hsq]
        exact ⟨hB.1, hlm, hB.2.2.1, le_of_not_ge hsq⟩

theorem bS {n : Nat} {r : Rat} (hr : 0 ≤ r) :
    ((bb n r : Rat) : ℝ) ≤ Real.sqrt (r : ℝ) := by
  have hB := bm n hr
  have hlo : (0 : ℝ) ≤ ((bb n r : Rat) : ℝ) := by
    exact_mod_cast hB.1
  have hr' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  apply (Real.le_sqrt hlo hr').2
  have hsq : ((bb n r : Rat) : ℝ) * ((bb n r : Rat) : ℝ) ≤
      (r : ℝ) := by
    exact_mod_cast hB.2.2.1
  simpa only [pow_two] using! hsq

theorem bT {n : Nat} {r : Rat} (hr : 0 ≤ r) :
    Real.sqrt (r : ℝ) ≤ ((bu n r : Rat) : ℝ) := by
  have hB := bm n hr
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact_mod_cast hB.1.trans hB.2.1
  · have hsq : (r : ℝ) ≤
        ((bu n r : Rat) : ℝ) * ((bu n r : Rat) : ℝ) := by
      exact_mod_cast hB.2.2.2
    simpa only [pow_two] using! hsq

structure aa where
  lo : Rat
  hi : Rat
deriving DecidableEq, Repr

namespace aa

def Contains (I : aa) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def point (r : Rat) : aa := ⟨r, r⟩

def add (I J : aa) : aa :=
  ⟨I.lo + J.lo, I.hi + J.hi⟩

def neg (I : aa) : aa := ⟨-I.hi, -I.lo⟩

def sub (I J : aa) : aa := add I (neg J)

def mul (I J : aa) : aa :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi))
      (min (I.hi * J.lo) (I.hi * J.hi)),
    max (max (I.lo * J.lo) (I.lo * J.hi))
      (max (I.hi * J.lo) (I.hi * J.hi))⟩

def inv? (I : aa) : Option aa :=
  if 0 < I.lo ∨ I.hi < 0 then some ⟨1 / I.hi, 1 / I.lo⟩ else none

def div? (I J : aa) : Option aa := do
  let Jinv ← inv? J
  pure (mul I Jinv)

def log? (n : Nat) (I : aa) : Option aa :=
  if 0 < I.lo then some ⟨bD n I.lo, bE n I.hi⟩ else none

def sqrt? (n : Nat) (I : aa) : Option aa :=
  if 0 ≤ I.lo then some ⟨bb n I.lo, bu n I.hi⟩ else none

theorem point_contains (r : Rat) : (point r).Contains (r : ℝ) := ⟨le_rfl, le_rfl⟩

theorem add_contains {I J : aa} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (add I J).Contains (x + y) := by
  constructor <;> norm_num only [add, Rat.cast_add] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem neg_contains {I : aa} {x : ℝ} (hx : I.Contains x) :
    (neg I).Contains (-x) := by
  constructor <;> norm_num only [neg, Rat.cast_neg] <;> linarith [hx.1, hx.2]

theorem sub_contains {I J : aa} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (sub I J).Contains (x - y) := by
  simpa only [sub, sub_eq_add_neg] using! add_contains hx (neg_contains hy)

private theorem bY {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hcd : c ≤ d := hy.1.trans hy.2
  rcases le_total 0 x with hx0 | hx0 <;>
    rcases le_total 0 y with hy0 | hy0
  · have hb0 : 0 ≤ b := hx0.trans hx.2
    have hd0 : 0 ≤ d := hy0.trans hy.2
    constructor
    · by_cases ha0 : 0 ≤ a
      · apply min_le_of_left_le
        apply min_le_of_left_le
        calc
          a * c ≤ a * y := mul_le_mul_of_nonneg_left hy.1 ha0
          _ ≤ x * y := mul_le_mul_of_nonneg_right hx.1 hy0
      · apply min_le_of_left_le
        apply min_le_of_right_le
        exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha0) hd0).trans
          (mul_nonneg hx0 hy0)
    · apply le_max_of_le_right
      apply le_max_of_le_right
      exact mul_le_mul hx.2 hy.2 hy0 hb0
  · have hb0 : 0 ≤ b := hx0.trans hx.2
    have hc0 : c ≤ 0 := hy.1.trans hy0
    constructor
    · apply min_le_of_right_le
      apply min_le_of_left_le
      calc
        b * c ≤ b * y := mul_le_mul_of_nonneg_left hy.1 hb0
        _ ≤ x * y := mul_le_mul_of_nonpos_right hx.2 hy0
    · by_cases ha0 : 0 ≤ a
      · apply le_max_of_le_left
        apply le_max_of_le_right
        calc
          x * y ≤ a * y := mul_le_mul_of_nonpos_right hx.1 hy0
          _ ≤ a * d := mul_le_mul_of_nonneg_left hy.2 ha0
      · apply le_max_of_le_left
        apply le_max_of_le_left
        calc
          x * y ≤ a * y := mul_le_mul_of_nonpos_right hx.1 hy0
          _ ≤ a * c := mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge ha0)
  · have ha0 : a ≤ 0 := hx.1.trans hx0
    have hd0 : 0 ≤ d := hy0.trans hy.2
    constructor
    · apply min_le_of_left_le
      apply min_le_of_right_le
      calc
        a * d ≤ a * y := mul_le_mul_of_nonpos_left hy.2 ha0
        _ ≤ x * y := mul_le_mul_of_nonneg_right hx.1 hy0
    · by_cases hb0 : 0 ≤ b
      · apply le_max_of_le_right
        apply le_max_of_le_right
        exact (mul_nonpos_of_nonpos_of_nonneg hx0 hy0).trans
          (mul_nonneg hb0 hd0)
      · apply le_max_of_le_right
        apply le_max_of_le_left
        calc
          x * y ≤ b * y := mul_le_mul_of_nonneg_right hx.2 hy0
          _ ≤ b * c := mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hb0)
  · have ha0 : a ≤ 0 := hx.1.trans hx0
    have hc0 : c ≤ 0 := hy.1.trans hy0
    constructor
    · by_cases hb0 : 0 ≤ b
      · apply min_le_of_right_le
        apply min_le_of_left_le
        exact (mul_nonpos_of_nonneg_of_nonpos hb0 hc0).trans (mul_nonneg_of_nonpos_of_nonpos hx0 hy0)
      · by_cases hd0 : 0 ≤ d
        · apply min_le_of_left_le
          apply min_le_of_right_le
          exact (mul_nonpos_of_nonpos_of_nonneg ha0 hd0).trans
            (mul_nonneg_of_nonpos_of_nonpos hx0 hy0)
        · apply min_le_of_right_le
          apply min_le_of_right_le
          calc
            b * d ≤ x * d := mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hd0)
            _ ≤ x * y := mul_le_mul_of_nonpos_left hy.2 hx0
    · apply le_max_of_le_left
      apply le_max_of_le_left
      calc
        x * y ≤ a * y := mul_le_mul_of_nonpos_right hx.1 hy0
        _ ≤ a * c := mul_le_mul_of_nonpos_left hy.1 ha0

theorem mul_contains {I J : aa} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (mul I J).Contains (x * y) := by
  simpa only [mul, Contains, Rat.cast_min, Rat.cast_max, Rat.cast_mul] using!
    bY hx hy

theorem inv_contains {I J : aa} {x : ℝ} (hx : I.Contains x)
    (h : inv? I = some J) : J.Contains x⁻¹ := by
  by_cases hsign : 0 < I.lo ∨ I.hi < 0
  · rw [inv?, if_pos hsign] at h
    cases h
    simp only [Contains]
    norm_num
    rcases hsign with hlo | hhi
    · have hlo' : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
      have hx' : 0 < x := hlo'.trans_le hx.1
      constructor
      · simpa only [one_div] using! one_div_le_one_div_of_le hx' hx.2
      · simpa only [one_div] using! one_div_le_one_div_of_le hlo' hx.1
    · have hhi' : (I.hi : ℝ) < 0 := by exact_mod_cast hhi
      have hx' : x < 0 := hx.2.trans_lt hhi'
      constructor
      · simpa only [one_div] using! one_div_le_one_div_of_neg_of_le hhi' hx.2
      · simpa only [one_div] using! one_div_le_one_div_of_neg_of_le hx' hx.1
  · simp only [inv?, if_neg hsign, reduceCtorEq] at h

theorem log_contains {n : Nat} {I J : aa} {x : ℝ}
    (hx : I.Contains x) (h : log? n I = some J) : J.Contains (Real.log x) := by
  by_cases hlo : 0 < I.lo
  · rw [log?, if_pos hlo] at h
    cases h
    change ((bD n I.lo : Rat) : ℝ) ≤ Real.log x ∧
      Real.log x ≤ ((bE n I.hi : Rat) : ℝ)
    have hlo' : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
    have hx' : 0 < x := hlo'.trans_le hx.1
    have hhi : (0 : Rat) < I.hi := by
      have hhi' : (0 : ℝ) < (I.hi : ℝ) := hx'.trans_le hx.2
      exact_mod_cast hhi'
    constructor
    · exact (bW (n := n) hlo).trans (Real.log_le_log hlo' hx.1)
    · exact (Real.log_le_log hx' hx.2).trans (bX (n := n) hhi)
  · simp only [log?, if_neg hlo, reduceCtorEq] at h

theorem sqrt_contains {n : Nat} {I J : aa} {x : ℝ}
    (hx : I.Contains x) (h : sqrt? n I = some J) : J.Contains (Real.sqrt x) := by
  by_cases hlo : 0 ≤ I.lo
  · rw [sqrt?, if_pos hlo] at h
    cases h
    change ((bb n I.lo : Rat) : ℝ) ≤ Real.sqrt x ∧
      Real.sqrt x ≤ ((bu n I.hi : Rat) : ℝ)
    have hlo' : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hlo
    have hx0 : 0 ≤ x := hlo'.trans hx.1
    have hhi : (0 : Rat) ≤ I.hi := by
      have hhi' : (0 : ℝ) ≤ (I.hi : ℝ) := hx0.trans hx.2
      exact_mod_cast hhi'
    constructor
    · exact (bS (n := n) hlo).trans (Real.sqrt_le_sqrt hx.1)
    · exact (Real.sqrt_le_sqrt hx.2).trans (bT (n := n) hhi)
  · simp only [sqrt?, if_neg hlo, reduceCtorEq] at h

end aa

end

end WangTrial

end

section
namespace WangTrial

noncomputable section

namespace aa

def abs? (I : aa) : Option aa :=
  if 0 ≤ I.lo then some I
  else if I.hi ≤ 0 then some (neg I)
  else none

theorem abs_contains {I J : aa} {x : ℝ}
    (hx : I.Contains x) (h : abs? I = some J) :
    J.Contains |x| := by
  by_cases hlo : 0 ≤ I.lo
  · rw [abs?, if_pos hlo] at h
    cases h
    have hloReal : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hlo
    rw [abs_of_nonneg (hloReal.trans hx.1)]
    exact hx
  · rw [abs?, if_neg hlo] at h
    by_cases hhi : I.hi ≤ 0
    · rw [if_pos hhi] at h
      cases h
      have hhiReal : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hhi
      rw [abs_of_nonpos (hx.2.trans hhiReal)]
      exact neg_contains hx
    · simp only [if_neg hhi, reduceCtorEq] at h

end aa

def ai
    (precision : Nat) (X : aa) : Option aa := do
  let AX ← aa.abs? X
  let LX ← aa.log? precision AX
  pure (aa.sub X (aa.mul X LX))

theorem aA
    {precision : Nat} {X R : aa} {x : ℝ}
    (hX : X.Contains x)
    (hEval : ai precision X = some R) :
    R.Contains (al x) := by
  cases hAX : aa.abs? X with
  | none => simp [ai, hAX] at hEval
  | some AX =>
      cases hLX : aa.log? precision AX with
      | none => simp [ai, hAX, hLX] at hEval
      | some LX =>
          simp [ai, hAX, hLX] at hEval
          subst R
          have hAbs := aa.abs_contains hX hAX
          have hLog := aa.log_contains hAbs hLX
          have hMul := aa.mul_contains hX hLog
          simpa only [al] using!
            aa.sub_contains hX hMul

def ak
    (precision : Nat) (T : aa) : Option aa := do
  let S ← aa.sqrt? precision (aa.point 2)
  let M := aa.mul (aa.point 2) S
  let logT ← aa.log? precision T
  let FM ← ai precision (aa.sub M T)
  let Fa ← ai precision
    (aa.sub (aa.point (1134371 / 500000)) T)
  pure (aa.add (aa.neg logT)
    (aa.mul (aa.point (7233 / 10000))
      (aa.sub FM Fa)))

theorem aL
    {precision : Nat} {T R : aa} {t : ℝ}
    (hT : T.Contains t)
    (hEval : ak precision T = some R) :
    R.Contains (ac t) := by
  cases hS : aa.sqrt? precision (aa.point 2) with
  | none => simp [ak, hS] at hEval
  | some S =>
      let M := aa.mul (aa.point 2) S
      cases hlogT : aa.log? precision T with
      | none =>
          simp [ak, hS, hlogT] at hEval
      | some logT =>
          cases hFM : ai precision
              (aa.sub M T) with
          | none =>
              simp [ak, hS, hlogT,
                M, hFM] at hEval
          | some FM =>
              let XA := aa.sub
                (aa.point (1134371 / 500000)) T
              cases hFa : ai precision XA with
              | none =>
                  simp [ak, hS, hlogT,
                    XA, hFa] at hEval
              | some Fa =>
                  simp [ak, hS, hlogT,
                    M, hFM, XA, hFa] at hEval
                  subst R
                  have hTwo := aa.point_contains (2 : Rat)
                  have hSContains := aa.sqrt_contains
                    (aa.point_contains (2 : Rat)) hS
                  have hM : M.Contains taoUpperEdge := by
                    simpa only [M, taoUpperEdge, Rat.cast_ofNat] using!
                      aa.mul_contains hTwo hSContains
                  have hMT := aa.sub_contains hM hT
                  have hFMContains := aA
                    hMT hFM
                  have hARat := aa.point_contains
                    (1134371 / 500000 : Rat)
                  have hAReal :
                      (aa.point (1134371 / 500000)).Contains
                        ab := by
                    simpa only [ab, Rat.cast_div,
                      Rat.cast_ofNat] using! hARat
                  have hXA := aa.sub_contains hAReal hT
                  have hFaContains := aA
                    hXA hFa
                  have hlogContains := aa.log_contains hT hlogT
                  have hWeightRat := aa.point_contains
                    (7233 / 10000 : Rat)
                  have hWeight :
                      (aa.point (7233 / 10000)).Contains
                        an := by
                    simpa only [an, Rat.cast_div,
                      Rat.cast_ofNat] using! hWeightRat
                  have hValue := aa.add_contains
                    (aa.neg_contains hlogContains)
                    (aa.mul_contains hWeight
                      (aa.sub_contains hFMContains hFaContains))
                  simpa only [ac] using! hValue

def ag
    (precision : Nat) (T : aa) : Option aa := do
  let S ← aa.sqrt? precision (aa.point 2)
  let M := aa.mul (aa.point 2) S
  let invT ← aa.inv? T
  let absM ← aa.abs? (aa.sub M T)
  let logM ← aa.log? precision absM
  let absA ← aa.abs?
    (aa.sub (aa.point (1134371 / 500000)) T)
  let logA ← aa.log? precision absA
  pure (aa.add (aa.neg invT)
    (aa.mul (aa.point (7233 / 10000))
      (aa.sub logM logA)))

theorem aJ
    {precision : Nat} {T R : aa} {t : ℝ}
    (hT : T.Contains t)
    (hEval : ag precision T = some R) :
    R.Contains (ae t) := by
  cases hS : aa.sqrt? precision (aa.point 2) with
  | none => simp [ag, hS] at hEval
  | some S =>
      let M := aa.mul (aa.point 2) S
      cases hInvT : aa.inv? T with
      | none =>
          simp [ag, hS, hInvT] at hEval
      | some invT =>
          cases hAbsM : aa.abs? (aa.sub M T) with
          | none =>
              simp [ag, hS, hInvT,
                M, hAbsM] at hEval
          | some absM =>
              cases hLogM : aa.log? precision absM with
              | none =>
                  simp [ag, hS, hInvT,
                    M, hAbsM, hLogM] at hEval
              | some logM =>
                  let XA := aa.sub
                    (aa.point (1134371 / 500000)) T
                  cases hAbsA : aa.abs? XA with
                  | none =>
                      simp [ag, hS, hInvT,
                        XA, hAbsA] at hEval
                  | some absA =>
                      cases hLogA : aa.log? precision absA with
                      | none =>
                          simp [ag, hS,
                            hInvT, XA, hAbsA,
                            hLogA] at hEval
                      | some logA =>
                          simp [ag, hS,
                            hInvT, M, hAbsM, hLogM, XA, hAbsA,
                            hLogA] at hEval
                          subst R
                          have hTwo := aa.point_contains (2 : Rat)
                          have hSContains := aa.sqrt_contains
                            (aa.point_contains (2 : Rat)) hS
                          have hM : M.Contains taoUpperEdge := by
                            simpa only [M, taoUpperEdge, Rat.cast_ofNat] using!
                              aa.mul_contains hTwo hSContains
                          have hMT := aa.sub_contains hM hT
                          have hAbsMContains :=
                            aa.abs_contains hMT hAbsM
                          have hLogMContains := aa.log_contains
                            hAbsMContains hLogM
                          have hARat := aa.point_contains
                            (1134371 / 500000 : Rat)
                          have hAReal :
                              (aa.point (1134371 / 500000)).Contains
                                ab := by
                            simpa only [ab, Rat.cast_div,
                              Rat.cast_ofNat] using! hARat
                          have hXA := aa.sub_contains hAReal hT
                          have hAbsAContains :=
                            aa.abs_contains hXA hAbsA
                          have hLogAContains := aa.log_contains
                            hAbsAContains hLogA
                          have hInvContains :=
                            aa.inv_contains hT hInvT
                          have hWeightRat := aa.point_contains
                            (7233 / 10000 : Rat)
                          have hWeight :
                              (aa.point (7233 / 10000)).Contains
                                an := by
                            simpa only [an, Rat.cast_div,
                              Rat.cast_ofNat] using! hWeightRat
                          have hValue := aa.add_contains
                            (aa.neg_contains hInvContains)
                            (aa.mul_contains hWeight
                              (aa.sub_contains hLogMContains
                                hLogAContains))
                          simpa only [ae,
                            neg_div, one_div, one_mul] using! hValue

theorem aV
    {precision : Nat} {T : aa} {t : ℝ}
    (hT : T.Contains t)
    (hcert : ∃ R, ak precision T = some R ∧
      R.hi < 0) :
    ac t < 0 := by
  obtain ⟨R, hEval, hhi⟩ := hcert
  have hContains := aL hT hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal

def aw
    (precision : Nat) (q : Rat) : Option aa := do
  let P ← ak precision (aa.point q)
  let D ← ag precision (aa.point q)
  pure (aa.add P
    (aa.mul D
      (aa.point ((1134371 / 500000) - q))))

theorem a2
    {precision : Nat} {q : Rat} {R : aa}
    (hEval : aw precision q = some R) :
    R.Contains
      (ac (q : ℝ) +
        ae (q : ℝ) *
          (ab - (q : ℝ))) := by
  cases hP : ak precision
      (aa.point q) with
  | none => simp [aw, hP] at hEval
  | some P =>
      cases hD : ag precision
          (aa.point q) with
      | none =>
          simp [aw, hP, hD] at hEval
      | some D =>
          simp [aw, hP, hD] at hEval
          subst R
          have hQ := aa.point_contains q
          have hPContains := aL hQ hP
          have hDContains := aJ hQ hD
          have hDeltaRat := aa.point_contains
            ((1134371 / 500000 : Rat) - q)
          have hDelta :
              (aa.point ((1134371 / 500000) - q)).Contains
                (ab - (q : ℝ)) := by
            simpa only [ab, Rat.cast_sub,
              Rat.cast_div, Rat.cast_ofNat] using! hDeltaRat
          exact aa.add_contains hPContains
            (aa.mul_contains hDContains hDelta)

def aq
    (precision : Nat) : Option aa := do
  let S ← aa.sqrt? precision (aa.point 2)
  let M := aa.mul (aa.point 2) S
  let A0 := aa.point (1134371 / 500000)
  let logA ← aa.log? precision A0
  let FM ← ai precision (aa.sub M A0)
  pure (aa.add (aa.neg logA)
    (aa.mul (aa.point (7233 / 10000)) FM))

theorem aX
    {precision : Nat} {R : aa}
    (hEval : aq precision = some R) :
    R.Contains (ac ab) := by
  cases hS : aa.sqrt? precision (aa.point 2) with
  | none => simp [aq, hS] at hEval
  | some S =>
      let M := aa.mul (aa.point 2) S
      let A0 := aa.point (1134371 / 500000)
      cases hlogA : aa.log? precision A0 with
      | none =>
          simp [aq, hS, A0,
            hlogA] at hEval
      | some logA =>
          cases hFM : ai precision
              (aa.sub M A0) with
          | none =>
              simp [aq, hS, M,
                A0, hlogA, hFM] at hEval
          | some FM =>
              simp [aq, hS, M,
                A0, hlogA, hFM] at hEval
              subst R
              have hSContains := aa.sqrt_contains
                (aa.point_contains (2 : Rat)) hS
              have hM : M.Contains taoUpperEdge := by
                simpa only [M, taoUpperEdge, Rat.cast_ofNat] using!
                  aa.mul_contains
                    (aa.point_contains (2 : Rat)) hSContains
              have hARat := aa.point_contains
                (1134371 / 500000 : Rat)
              have hA : A0.Contains ab := by
                simpa only [A0, ab, Rat.cast_div,
                  Rat.cast_ofNat] using! hARat
              have hlogContains := aa.log_contains hA hlogA
              have hFMContains := aA
                (aa.sub_contains hM hA) hFM
              have hWeightRat := aa.point_contains
                (7233 / 10000 : Rat)
              have hWeight :
                  (aa.point (7233 / 10000)).Contains
                    an := by
                simpa only [an, Rat.cast_div,
                  Rat.cast_ofNat] using! hWeightRat
              have hValue := aa.add_contains
                (aa.neg_contains hlogContains)
                (aa.mul_contains hWeight hFMContains)
              have hzero :
                  al
                    (ab - ab) = 0 := by
                rw [sub_self, bC]
              simpa only [ac, hzero, sub_zero] using! hValue

def as
    (precision : Nat) : Option aa := do
  let S ← aa.sqrt? precision (aa.point 2)
  let M := aa.mul (aa.point 2) S
  let logM ← aa.log? precision M
  let Fa ← ai precision
    (aa.sub (aa.point (1134371 / 500000)) M)
  pure (aa.sub (aa.neg logM)
    (aa.mul (aa.point (7233 / 10000)) Fa))

theorem a0
    {precision : Nat} {R : aa}
    (hEval : as precision = some R) :
    R.Contains (ac taoUpperEdge) := by
  cases hS : aa.sqrt? precision (aa.point 2) with
  | none => simp [as, hS] at hEval
  | some S =>
      let M := aa.mul (aa.point 2) S
      cases hlogM : aa.log? precision M with
      | none =>
          simp [as, hS, M,
            hlogM] at hEval
      | some logM =>
          let XA := aa.sub
            (aa.point (1134371 / 500000)) M
          cases hFa : ai precision XA with
          | none =>
              simp [as, hS, M,
                hlogM, XA, hFa] at hEval
          | some Fa =>
              simp [as, hS, M,
                hlogM, XA, hFa] at hEval
              subst R
              have hSContains := aa.sqrt_contains
                (aa.point_contains (2 : Rat)) hS
              have hM : M.Contains taoUpperEdge := by
                simpa only [M, taoUpperEdge, Rat.cast_ofNat] using!
                  aa.mul_contains
                    (aa.point_contains (2 : Rat)) hSContains
              have hlogContains := aa.log_contains hM hlogM
              have hARat := aa.point_contains
                (1134371 / 500000 : Rat)
              have hA :
                  (aa.point (1134371 / 500000)).Contains
                    ab := by
                simpa only [ab, Rat.cast_div,
                  Rat.cast_ofNat] using! hARat
              have hFaContains := aA
                (aa.sub_contains hA hM) hFa
              have hWeightRat := aa.point_contains
                (7233 / 10000 : Rat)
              have hWeight :
                  (aa.point (7233 / 10000)).Contains
                    an := by
                simpa only [an, Rat.cast_div,
                  Rat.cast_ofNat] using! hWeightRat
              have hValue := aa.sub_contains
                (aa.neg_contains hlogContains)
                (aa.mul_contains hWeight hFaContains)
              have hzero : al (taoUpperEdge - taoUpperEdge) = 0 := by
                rw [sub_self, bC]
              convert! hValue using 1
              unfold ac
              rw [hzero]
              ring

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

def am : Rat := 618079 / 250000

theorem bP :
    (am : ℝ) = (2472316 / 1000000 : ℝ) := by
  norm_num [am]

set_option maxRecDepth 100000 in
theorem bJ :
    ∃ R, ak 50
        (aa.point (7987 / 10000)) = some R ∧ R.hi < 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem bg :
    ∃ R, aq 50 = some R ∧
      R.hi < 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem bv :
    ∃ R, as 50 = some R ∧
      R.hi < 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem a5 :
    ∃ R, ag 50
        (aa.point am) = some R ∧
      R.hi < 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem bh :
    ∃ R, aw 50
        am = some R ∧ R.hi < 0 := by
  decide +kernel

theorem bF :
    ac au < 0 := by
  have hPoint := aa.point_contains (7987 / 10000 : Rat)
  have hContains :
      (aa.point (7987 / 10000)).Contains au := by
    simpa only [au, Rat.cast_div, Rat.cast_ofNat] using! hPoint
  exact aV
    hContains bJ

theorem bd :
    ac ab < 0 := by
  obtain ⟨R, hEval, hhi⟩ := bg
  have hContains := aX hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal

theorem bp :
    ac taoUpperEdge < 0 := by
  obtain ⟨R, hEval, hhi⟩ := bv
  have hContains := a0 hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal

theorem aY :
    ae (am : ℝ) < 0 := by
  obtain ⟨R, hEval, hhi⟩ := a5
  have hContains := aJ
    (aa.point_contains am) hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal

theorem bi :
    ac (am : ℝ) +
        ae (am : ℝ) *
          (ab - (am : ℝ)) < 0 := by
  obtain ⟨R, hEval, hhi⟩ := bh
  have hContains := a2 hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal

theorem ConcaveOn.le_tangent_of_hasDerivAt
    {S : Set ℝ} {f : ℝ → ℝ} {q x d : ℝ}
    (hconc : ConcaveOn ℝ S f) (hq : q ∈ S) (hx : x ∈ S)
    (hderiv : HasDerivAt f d q) :
    f x ≤ f q + d * (x - q) := by
  rcases lt_trichotomy x q with hxq | rfl | hqx
  · have hs := hconc.deriv_le_slope hx hq hxq hderiv.differentiableAt
    rw [hderiv.deriv] at hs
    have hqsub : 0 < q - x := sub_pos.mpr hxq
    have hne : q - x ≠ 0 := hqsub.ne'
    have hslope : (q - x) * slope f x q = f q - f x := by
      rw [slope, vsub_eq_sub, smul_eq_mul]
      field_simp [hne]
    have hmul := mul_le_mul_of_nonneg_left hs hqsub.le
    rw [hslope] at hmul
    nlinarith
  · simp
  · have hs := hconc.slope_le_deriv hq hx hqx hderiv.differentiableAt
    rw [hderiv.deriv] at hs
    have hxsub : 0 < x - q := sub_pos.mpr hqx
    have hne : x - q ≠ 0 := hxsub.ne'
    have hslope : (x - q) * slope f q x = f x - f q := by
      rw [slope, vsub_eq_sub, smul_eq_mul]
      field_simp [hne]
    have hmul := mul_le_mul_of_nonneg_left hs hxsub.le
    rw [hslope] at hmul
    nlinarith

theorem ar :
    (am : ℝ) ∈
      Ioo ab taoUpperEdge := by
  constructor
  · norm_num [am, ab]
  · rw [bP]
    unfold taoUpperEdge
    nlinarith [aW]

theorem bq :
    ∀ t ∈ Icc ab taoUpperEdge,
      ac t < 0 := by
  intro t ht
  let q : ℝ := am
  have hq : q ∈ Icc ab taoUpperEdge :=
    ⟨ar.1.le,
      ar.2.le⟩
  have hqPos : 0 < q := by
    exact (show 0 < ab by
      norm_num [ab]).trans
        ar.1
  have hMne : taoUpperEdge - q ≠ 0 :=
    (sub_pos.mpr ar.2).ne'
  have hane : ab - q ≠ 0 :=
    (sub_neg.mpr ar.1).ne
  have hderiv : HasDerivAt ac
      (ae q) q :=
    aB hqPos.ne' hMne hane
  have htangent := ConcaveOn.le_tangent_of_hasDerivAt
    bc hq ht hderiv
  have hDneg : ae q < 0 := by
    simpa only [q] using! aY
  have hleftTangent :
      ac q + ae q *
          (ab - q) < 0 := by
    simpa only [q] using! bi
  by_cases htq : t ≤ q
  · have hdelta : ab - q ≤ t - q := by
      linarith [ht.1]
    have hmul := mul_le_mul_of_nonpos_left hdelta hDneg.le
    exact htangent.trans_lt (by linarith)
  · have hqt : q < t := lt_of_not_ge htq
    have hmul : ae q * (t - q) < 0 :=
      mul_neg_of_neg_of_pos hDneg (sub_pos.mpr hqt)
    have hqNeg : ac q < 0 := by
      have hleftDelta : ab - q < 0 :=
        sub_neg.mpr ar.1
      have hleftProduct :
          0 < ae q *
            (ab - q) :=
        mul_pos_of_neg_of_neg hDneg hleftDelta
      linarith
    exact htangent.trans_lt (by linarith)

theorem bl :
    ∀ t ∈ Icc au (taoUpperEdge + 1),
      ac t < 0 := by
  intro t ht
  by_cases hta : t ≤ ab
  · have hle := bo.le_max_of_mem_Icc
      ⟨le_rfl, aR.le⟩
      ⟨aR.le, le_rfl⟩
      ⟨ht.1, hta⟩
    exact hle.trans_lt (max_lt bF
      bd)
  · have hat : ab < t := lt_of_not_ge hta
    by_cases htM : t ≤ taoUpperEdge
    · exact bq t ⟨hat.le, htM⟩
    · have hMt : taoUpperEdge < t := lt_of_not_ge htM
      have hle := bk.le_max_of_mem_Icc
        ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
        ⟨hMt.le, ht.2⟩
      have hrightNeg : ac (taoUpperEdge + 1) < 0 :=
        aG le_rfl
      exact hle.trans_lt (max_lt bp hrightNeg)

theorem bj :
    ∀ t, au ≤ t → ac t < 0 :=
  be bl

end

end WangTrial

end

section
open scoped BigOperators

open MeasureTheory Set Polynomial

namespace WangTrial

noncomputable section

def ap (ν : Measure ℝ) (t : ℝ) : ℝ :=
  -∫ x, Real.log |t - x| ∂ν

end

end WangTrial

end

section
open scoped ENNReal Real BoundedContinuousFunction

open MeasureTheory Set Filter

namespace WangTrial

noncomputable section

def bZ (t x : ℝ) : ℝ := Real.log |x - t|

theorem bO {a b t : ℝ} (hab : a ≤ b) :
    IntegrableOn (bZ t) (Icc a b) volume := by
  have hlog : IntervalIntegrable Real.log volume (a - t) (b - t) :=
    intervalIntegral.intervalIntegrable_log'
  have htranslate := hlog.comp_sub_right t
  have hinterval : IntervalIntegrable (bZ t) volume a b := by
    change IntervalIntegrable (fun x ↦ Real.log |x - t|) volume a b
    simpa only [Real.log_abs, sub_add_cancel] using! htranslate
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hinterval

section FiniteRank

variable {X E ι κ : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

end FiniteRank

section CompactFiniteRank

variable {Y F : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end CompactFiniteRank

end

end WangTrial

end

section
open scoped ENNReal

open MeasureTheory Set

namespace WangTrial

noncomputable section

def av (A a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal A • volume.restrict (Icc a b)

def ah : Measure ℝ :=
  Measure.dirac 0 +
    av an ab taoUpperEdge

instance instIsFiniteMeasureTaoIntervalTrialMeasure (A a b : ℝ) :
    IsFiniteMeasure (av A a b) :=
  (volume.restrict (Icc a b)).smul_finite (by simp)

instance instIsFiniteMeasureTaoCaseTwoTrialMeasure :
    IsFiniteMeasure ah := by
  unfold ah
  infer_instance

theorem bw {s : ℝ} (hs : s ≠ 0) :
    ah {s} = 0 := by
  simp [ah, hs, av]

theorem bA (A a b : ℝ) :
    ∀ᵐ s ∂av A a b, s ∈ Icc a b := by
  exact Measure.ae_smul_measure
    (ae_restrict_mem measurableSet_Icc) _

theorem bG :
    ∀ᵐ s ∂ah,
      s = 0 ∨ s ∈ Icc ab taoUpperEdge := by
  rw [ah, ae_add_measure_iff]
  constructor
  · simp
  · exact (bA an
      ab taoUpperEdge).mono
        (fun s hs ↦ Or.inr hs)

theorem a3
    {A a b r : ℝ} (hab : a ≤ b) :
    Integrable (fun x : ℝ ↦ Real.log |x - r|)
      (av A a b) := by
  have hbase : Integrable (fun x : ℝ ↦ Real.log |x - r|)
      (volume.restrict (Icc a b)) := by
    simpa only [bZ] using!
      (bO (t := r) hab)
  exact hbase.smul_measure (by simp)

theorem aH
    {A a b t : ℝ} (hab : a ≤ b) :
    Integrable (fun x : ℝ ↦ Real.log |t - x|)
      (av A a b) := by
  refine (a3
    (A := A) (r := t) hab).congr ?_
  filter_upwards [] with x
  rw [abs_sub_comm]

theorem bB (a t : ℝ) :
    ap (Measure.dirac a) t =
      -Real.log |t - a| := by
  simp [ap]

theorem br
    {A a b t : ℝ} (hA : 0 ≤ A) (hab : a ≤ b) :
    ap (av A a b) t =
      A * (∫ s in a..b, -Real.log |t - s|) := by
  unfold ap av
  rw [integral_smul_measure, ENNReal.toReal_ofReal hA]
  have hset :
      (∫ s, Real.log |t - s| ∂volume.restrict (Icc a b)) =
        ∫ s in a..b, Real.log |t - s| := by
    rw [intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc]
  rw [hset, intervalIntegral.integral_neg]
  simp only [smul_eq_mul]
  ring

theorem bK
    {nu mu : Measure ℝ} {t : ℝ}
    (hnu : Integrable (fun x : ℝ ↦ Real.log |t - x|) nu)
    (hmu : Integrable (fun x : ℝ ↦ Real.log |t - x|) mu) :
    ap (nu + mu) t =
      ap nu t + ap mu t := by
  unfold ap
  rw [integral_add_measure hnu hmu]
  ring

theorem bR : 0 ≤ an := by
  norm_num [an]

theorem a1 (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.log |t - x|)
      ah := by
  unfold ah
  apply Integrable.add_measure
  · apply integrable_dirac
    finiteness
  · exact aH
      ax

theorem a6 (r : ℝ) :
    Integrable (fun x : ℝ ↦ Real.log |x - r|)
      ah := by
  refine (a1 r).congr ?_
  filter_upwards [] with x
  rw [abs_sub_comm]

theorem bx {t : ℝ} (ht : 0 < t) :
    ap ah t =
      ac t := by
  have hdirac : Integrable (fun x : ℝ ↦ Real.log |t - x|)
      (Measure.dirac 0) := integrable_dirac (by finiteness)
  have hinterval := aH
    (A := an) (t := t) ax
  rw [ah,
    bK hdirac hinterval,
    bB,
    br bR
      ax]
  rw [sub_zero, abs_of_pos ht]
  rw [aM]
  rfl

end

end WangTrial

end

section
open MeasureTheory Set

namespace WangTrial

noncomputable section

theorem aO
    {t0 : ℝ} (ht0 : aK ≤ t0) :
    ∀ t ∈ Icc (t0 - 1) (t0 + 1),
      ap ah t < 0 := by
  intro t ht
  have hfloor := ba ht0 ht
  have htPos : 0 < t := by
    unfold au at hfloor
    norm_num at hfloor ⊢
    linarith
  rw [bx htPos]
  exact bj t hfloor

theorem a8
    {t0 : ℝ} (ht0Upper : t0 ≤ taoUpperEdge) :
    ∀ᵐ s ∂ah,
      s = 0 ∨ s ∈ Ioc (t0 - 1) taoUpperEdge := by
  filter_upwards [bG] with s hs
  rcases hs with rfl | hs
  · exact Or.inl rfl
  · refine Or.inr ⟨?_, hs.2⟩
    have hgap : taoUpperEdge < ab + 1 := by
      linarith [ay]
    linarith [hs.1, ht0Upper, hgap]

end

end WangTrial

end

open MeasureTheory Set WangTrial

theorem OMA.solution : OMA.R_Erdos1038_erdos_1038_parts_ii_R1_H2_R1.H3 := by
  intro a ha ha₁
  let ν := ah
  have hc : aK ≤ a + 1 := by
    unfold aK
    linarith
  have hM : a + 1 ≤ taoUpperEdge := by
    unfold taoUpperEdge
    have := Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ 2 by norm_num)
    linarith
  refine ⟨ν, inferInstanceAs (IsFiniteMeasure ah), ?_, ?_, ?_⟩
  · intro he
    have hpos := aO hc (a + 1)
      (show a + 1 ∈ Icc (a + 1 - 1) (a + 1 + 1) by constructor <;> linarith)
    change ah = 0 at he
    simp [ap, he] at hpos
  · apply MeasureTheory.ae_iff.mp
    filter_upwards [a8 hM] with s hs
    change s ∈ ({0} ∪ Icc a (2 * Real.sqrt 2) : Set ℝ)
    rcases hs with rfl | hs
    · exact Or.inl rfl
    · exact Or.inr ⟨by linarith [hs.1], hs.2⟩
  · intro t ht
    have ht0 : t ≠ 0 := by have := ht.1; linarith
    refine ⟨bw ht0, a6 t, ?_⟩
    have hneg := aO hc t
      (show t ∈ Icc (a + 1 - 1) (a + 1 + 1) by constructor <;> linarith [ht.1, ht.2])
    change -(∫ s, Real.log |t - s| ∂ν) < 0 at hneg
    simp_rw [abs_sub_comm t] at hneg
    linarith
