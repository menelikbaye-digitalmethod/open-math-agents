import OMAReductions.R_Erdos99_erdos_99_R3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Triangle-free contact graphs of 1-separated planar point sets.
The proof counts ordered edges by cyclic angular gaps and supporting directions.
Credit: @wesleyfei1.
-/

section

open scoped BigOperators

namespace Penny

open Real Finset

/-- Two contacts on the same side of a unit segment must be less than one unit apart
if their positive angles at the ends add to less than a straight angle. -/
theorem sameSide_contact_dist_sq_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b < π) :
    (1 - cos a - cos b)^2 + (sin a - sin b)^2 < 1 := by
  have hs : 0 < (a+b)/2 := by linarith
  have ht : (a+b)/2 < π/2 := by linarith
  have hc : 0 < cos ((a+b)/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht⟩
  have hdiff : |(a-b)/2| < (a+b)/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hlt : cos ((a+b)/2) < cos ((a-b)/2) := by
    rw [← cos_abs ((a-b)/2)]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hdiff
  have hu : sin a ^ 2 + cos a ^ 2 = 1 := sin_sq_add_cos_sq a
  have hv : sin b ^ 2 + cos b ^ 2 = 1 := sin_sq_add_cos_sq b
  have hcs := cos_add ((a+b)/2) ((a-b)/2)
  have hct := cos_sub ((a+b)/2) ((a-b)/2)
  rw [show (a+b)/2 + (a-b)/2 = a by ring] at hcs
  rw [show (a+b)/2 - (a-b)/2 = b by ring] at hct
  have hcd : cos (a+b) = cos ((a+b)/2)^2 - sin ((a+b)/2)^2 := by
    rw [show a+b = (a+b)/2 + (a+b)/2 by ring, cos_add]
    ring_nf
  have hcsum : cos a + cos b = 2 * cos ((a+b)/2) * cos ((a-b)/2) := by
    linarith only [hcs,hct]
  have hsum := cos_add a b
  have hp := mul_pos hc (sub_pos.mpr hlt)
  nlinarith only [hu,hv,hcd,hcsum,hsum,hp,sin_sq_add_cos_sq ((a+b)/2)]

noncomputable def excess (g : ℝ) : ℝ := max 0 (g - π)
noncomputable def supportWeight (g : ℝ) : ℝ := if π < g then g - 2 * π / 3 else 0

theorem gap_surplus {g h : ℝ} (hg : π/3 < g) (hh : π/3 < h) (hgh : π ≤ g+h) :
    supportWeight g + supportWeight h ≤ g+h-π := by
  unfold supportWeight
  split_ifs <;> linarith [pi_pos]

theorem weight_of_support_cover {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (cap : ∀ i ∈ s, g i < 5*π/3) (cover : 2*π ≤ ∑ i ∈ s, excess (g i)) :
    3*π < ∑ i ∈ s, supportWeight (g i) := by
  classical
  let big := s.filter fun i => π < g i
  have hb : ∀ i ∈ big, π < g i := fun i hi => (mem_filter.mp hi).2
  have esum : (∑ i ∈ s, excess (g i)) = ∑ i ∈ big, (g i - π) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : π < g i
    · simp [excess, h, max_eq_right (show 0 ≤ g i - π by linarith)]
    · simp [excess, h, max_eq_left (show g i - π ≤ 0 by linarith)]
  have wsum : (∑ i ∈ s, supportWeight (g i)) =
      (∑ i ∈ big, (g i - π)) + (big.card : ℝ) * (π/3) := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : π < g i <;> simp [supportWeight, h] <;> ring
  have hne : big.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at esum
    linarith [pi_pos]
  have hcsum : ∑ i ∈ big, (g i - π) < (big.card : ℝ) * (2*π/3) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_lt_sum_of_nonempty hne (fun i hi => by
      have h := cap i (mem_filter.mp hi).1
      linarith)
  have hc : (3 : ℝ) < big.card := by
    by_contra! hc
    have := mul_le_mul_of_nonneg_right hc (show 0 ≤ 2*π/3 by positivity)
    linarith [pi_pos]
  have hw := mul_lt_mul_of_pos_right hc (show 0 < π/3 by positivity)
  rw [wsum]
  linarith

/-- Counting directed edges from the sum of their two adjacent angular gaps. -/
theorem ordered_bound_from_gaps {ι : Type*} (darts : Finset ι) (n : ℕ)
    (p q : ι → ℝ) (cardEven : Even darts.card)
    (hg : ∀ i ∈ darts, π/3 < p i ∧ π/3 < q i ∧ π ≤ p i + q i)
    (hcap : ∀ i ∈ darts, p i < 5*π/3)
    (hcover : 2*π ≤ ∑ i ∈ darts, excess (p i))
    (hsum : (∑ i ∈ darts, (p i + q i)) = 4 * (n : ℝ) * π)
    (hweight : (∑ i ∈ darts, supportWeight (q i)) = ∑ i ∈ darts, supportWeight (p i)) :
    darts.card ≤ 4*n-8 := by
  have hw := weight_of_support_cover darts p hcap hcover
  have h := sum_le_sum (s := darts) fun i hi => gap_surplus (hg i hi).1 (hg i hi).2.1 (hg i hi).2.2
  rw [sum_add_distrib, hweight, sum_sub_distrib, hsum, sum_const, nsmul_eq_mul] at h
  have hd : (darts.card : ℝ) < 4*(n : ℝ)-6 := by
    by_contra! hh
    have hp := mul_le_mul_of_nonneg_right hh pi_pos.le
    nlinarith only [hp, h, hw]
  have hd' : darts.card + 6 < 4*n := by exact_mod_cast (show (darts.card : ℝ) + 6 < 4*(n : ℝ) by linarith)
  obtain ⟨k,hk⟩ := cardEven
  omega


end Penny

end

section

open scoped BigOperators

namespace Penny

open Finset

variable {m : ℕ} (L : ℝ) (φ : Fin (m+1) → ℝ)

noncomputable def circleGap (i : Fin (m+1)) : ℝ :=
  φ (finRotate (m+1) i) - φ i + if i = Fin.last m then L else 0

theorem circleGap_sum : (∑ i, circleGap L φ i) = L := by
  classical
  have he : (∑ i, φ (finRotate (m+1) i)) = ∑ i, φ i :=
    Equiv.sum_comp (finRotate (m+1)) φ
  rw [show (fun i => circleGap L φ i) = fun i =>
      φ (finRotate (m+1) i) - φ i + (if i = Fin.last m then L else 0) by rfl,
    sum_add_distrib, sum_sub_distrib, he, sub_self, zero_add]
  simp

theorem circleGap_rotated_sum {β : Type*} [AddCommMonoid β] (f : ℝ → β) :
    (∑ i, f (circleGap L φ ((finRotate (m+1)).symm i))) = ∑ i, f (circleGap L φ i) :=
  Equiv.sum_comp (finRotate (m+1)).symm (f ∘ circleGap L φ)

theorem circleGap_pos (hmn : StrictMono φ)
    (hrange : φ (Fin.last m) - φ 0 < L) (i : Fin (m+1)) :
    0 < circleGap L φ i := by
  by_cases hi : i = Fin.last m
  · subst i
    unfold circleGap
    rw [finRotate_last, if_pos rfl]
    linarith
  · have h := hmn ((lt_finRotate_iff_ne_last i).2 hi)
    simp only [circleGap, if_neg hi, add_zero]
    linarith

/-- Every direction between the two endpoints of a period is either one of the directions
in the finite list or is bracketed by two consecutive lifted directions. -/
theorem exists_circleGap_cover (hmn : StrictMono φ) {a t : ℝ}
    (hl : a < φ 0) (hu : φ (Fin.last m) ≤ a+L)
    (ht : t ∈ Set.Ioc a (a+L)) (hne : ∀ i, t ≠ φ i) :
    ∃ i : Fin (m+1), ∃ t' : ℝ, (t' = t ∨ t' = t+L) ∧
      φ i < t' ∧ t' < φ i + circleGap L φ i := by
  classical
  by_cases hlow : t < φ 0
  · refine ⟨Fin.last m, t+L, Or.inr rfl, ?_, ?_⟩
    · linarith [ht.1]
    · simp only [circleGap, finRotate_last, if_true]
      linarith
  · by_cases hhigh : φ (Fin.last m) < t
    · refine ⟨Fin.last m, t, Or.inl rfl, hhigh, ?_⟩
      simp only [circleGap, finRotate_last, if_true]
      linarith [ht.2, hl]
    · let S := (univ : Finset (Fin (m+1))).filter fun i => φ i < t
      have h0 : (0 : Fin (m+1)) ∈ S := mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (le_of_not_gt hlow) (hne 0).symm⟩
      let i := S.max' ⟨0,h0⟩
      have hiS : i ∈ S := S.max'_mem _
      have hi : φ i < t := (mem_filter.mp hiS).2
      have hlast : i ≠ Fin.last m := by rintro e; rw [e] at hi; exact hhigh hi
      have hir : i < finRotate _ i := (lt_finRotate_iff_ne_last i).2 hlast
      have hnext : t < φ (finRotate _ i) := by
        by_contra! hc
        have hrS : finRotate _ i ∈ S := mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne hc (hne _).symm⟩
        exact (not_le_of_gt hir) (S.le_max' _ hrS)
      exact ⟨i,t,Or.inl rfl,hi,by simp only [circleGap, if_neg hlast, add_zero]; linarith⟩

end Penny

end

section

open Real Finset

namespace Penny

noncomputable def cis (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

@[simp] theorem cis_norm (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
@[simp] theorem cis_re (t : ℝ) : (cis t).re = cos t := Complex.exp_ofReal_mul_I_re t
@[simp] theorem cis_im (t : ℝ) : (cis t).im = sin t := Complex.exp_ofReal_mul_I_im t
@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]
@[simp] theorem cis_pi : cis π = -1 := Complex.exp_pi_mul_I

theorem cis_add (a b : ℝ) : cis (a+b) = cis a * cis b := by
  unfold cis
  push_cast
  rw [add_mul, Complex.exp_add]

theorem cis_period (a : ℝ) : cis (a+2*π) = cis a := by
  rw [show a+2*π = a+(2*π) by ring, cis_add]
  change cis a * Complex.exp (((2*π : ℝ) : ℂ) * Complex.I) = cis a
  push_cast
  rw [Complex.exp_two_pi_mul_I, mul_one]

theorem unit_phase {z : ℂ} (hz : ‖z‖ = 1) : cis z.arg = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  simpa [cis, hz] using h

theorem normsq_cis_sub_one (a : ℝ) : ‖cis a - 1‖^2 = 2 - 2*cos a := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero, cis_re, cis_im]
  nlinarith [sin_sq_add_cos_sq a]

theorem crescent_angle_gt {a b : ℝ} (hpos : 0 < a) (h : ‖cis (b+a) - cis b‖ > 1) :
    π/3 < a := by
  by_contra! hle
  rw [cis_add, ← mul_sub_one, norm_mul, cis_norm, one_mul] at h
  have hcos := cos_le_cos_of_nonneg_of_le_pi hpos.le (by linarith [pi_pos] : π/3 ≤ π) hle
  rw [cos_pi_div_three] at hcos
  have hnorm := normsq_cis_sub_one a
  nlinarith

/-- A pair of unit contacts on a chosen side of a unit edge must subtend a total angle at
least pi, because their endpoints are separated by at least one unit. -/
theorem opposed_angles {a b t : ℝ} {v w u x : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hvw : w-v = cis t)
    (hvu : u-v = cis (t-a)) (hwx : x-w = cis (t+π+b)) (hux : 1 ≤ ‖x-u‖) :
    π ≤ a+b := by
  by_contra! hab
  have hw : w = v + cis t := by linear_combination hvw
  have hu : u = v + cis (t-a) := by linear_combination hvu
  have hx : x = w + cis (t+π+b) := by linear_combination hwx
  have heq : x-u = cis t * (1 - cis b - cis (-a)) := by
    rw [hx, hw, hu, cis_add (t+π), cis_add t π, cis_pi,
      show t-a = t+(-a) by ring, cis_add t (-a)]
    ring
  rw [heq, norm_mul, cis_norm, one_mul] at hux
  let z : ℂ := 1 - cis b - cis (-a)
  have hnorm := Complex.normSq_eq_norm_sq z
  have hz : Complex.normSq z = (1-cos a-cos b)^2 + (sin a-sin b)^2 := by
    simp only [z, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, cis_re, cis_im, cos_neg, sin_neg]
    ring
  have hlocal := sameSide_contact_dist_sq_lt_one ha hb hab
  nlinarith [norm_nonneg z]

/-- A normalized outward direction is supported by a real-part maximizer, so every unit
contact at that maximizer lies in its closed inward semicircle. -/
theorem exists_support (A : Finset ℂ) (hA : A.Nonempty) (t : ℝ) :
    ∃ v ∈ A, ∀ w ∈ A, ‖w-v‖ = 1 → cos ((w-v).arg-t) ≤ 0 := by
  obtain ⟨v,hv,hmax⟩ := exists_max_image A (fun z => (cis (-t) * z).re) hA
  refine ⟨v,hv,fun w hw hdist => ?_⟩
  have hm := hmax w hw
  have he : cis ((w-v).arg-t) = cis (-t) * (w-v) := by
    rw [show (w-v).arg-t = -t+(w-v).arg by ring, cis_add, unit_phase hdist]
  rw [← cis_re, he, mul_sub, Complex.sub_re]
  linarith


end Penny

end

section

open scoped BigOperators ENNReal
open Finset MeasureTheory Set Real

namespace Penny

private lemma split_interval_length (a b c : ℝ) :
    max 0 (min c a-b) + max 0 (c-max b a) = max 0 (c-b) := by
  rcases le_total c a with hc | hc <;> rcases le_total b a with hb | hb
  · rw [min_eq_left hc, max_eq_right hb, max_eq_left (sub_nonpos.mpr hc), add_zero]
  · rw [min_eq_left hc, max_eq_left hb, max_eq_left (sub_nonpos.mpr (hc.trans hb)), zero_add]
  · rw [min_eq_right hc, max_eq_right hb, max_eq_right (sub_nonneg.mpr hb),
      max_eq_right (sub_nonneg.mpr hc), max_eq_right (sub_nonneg.mpr (hb.trans hc))]
    ring
  · rw [min_eq_right hc, max_eq_left hb, max_eq_left (sub_nonpos.mpr hb), zero_add]

/-- If a list of intervals covers every phase modulo one period, its sum of lengths
is at least one period. The stated two lifts suffice for intervals crossing the cut. -/
theorem periodic_interval_cover {ι : Type*} (S : Finset ι) (a L : ℝ) (b c : ι → ℝ)
    (covered : ∀ t ∈ Ioc a (a+L), ∃ i ∈ S, t ∈ Icc (b i) (c i) ∨ t+L ∈ Icc (b i) (c i)) :
    L ≤ ∑ i ∈ S, max 0 (c i-b i) := by
  classical
  let U (i : ι) := Icc (b i) (min (c i) (a+L))
  let V (i : ι) := Icc (max (b i) (a+L)-L) (c i-L)
  have hsub : Ioc a (a+L) ⊆ ⋃ i ∈ S, U i ∪ V i := by
    intro t ht
    obtain ⟨i,hi,h | h⟩ := covered t ht
    · exact mem_iUnion₂.mpr ⟨i,hi,Or.inl ⟨h.1, le_min h.2 ht.2⟩⟩
    · exact mem_iUnion₂.mpr ⟨i,hi,Or.inr
        ⟨by have h' := max_le h.1 (by linarith [ht.1] : a+L ≤ t+L); linarith,
          by linarith [h.2]⟩⟩
  have h := (measure_mono (μ := volume) hsub).trans (measure_biUnion_finset_le S (fun i => U i ∪ V i))
  rw [Real.volume_Ioc, add_sub_cancel_left] at h
  have hnon i (_ : i ∈ S) : 0 ≤ max 0 (c i-b i) := le_max_left _ _
  apply (ENNReal.ofReal_le_ofReal_iff (sum_nonneg hnon)).mp
  rw [ENNReal.ofReal_sum_of_nonneg hnon]
  refine h.trans (sum_le_sum fun i _ => (measure_union_le (U i) (V i)).trans ?_)
  dsimp only [U,V]
  rw [Real.volume_Icc, Real.volume_Icc]
  have hv : c i - L - (max (b i) (a+L)-L) = c i-max (b i) (a+L) := by ring
  rw [hv]
  have hm (x : ℝ) : ENNReal.ofReal (max 0 x) = ENNReal.ofReal x := by simp
  rw [← hm (min (c i) (a+L)-b i), ← hm (c i-max (b i) (a+L)),
    ← ENNReal.ofReal_add (le_max_left (0 : ℝ) _) (le_max_left (0 : ℝ) _),
    split_interval_length]

private lemma support_shift {x t : ℝ} (h : cos (x-t) ≤ 0) : cos (x-(t+2*π)) ≤ 0 := by
  rwa [show x-(t+2*π) = (x-t)-2*π by ring, cos_sub_two_pi]

private lemma half_pi_le_of_cos_nonpos {x : ℝ} (h₀ : 0 < x) (hc : cos x ≤ 0) : π/2 ≤ x := by
  by_contra! h
  exact (not_lt_of_ge hc) (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h⟩)

/-- A supporting direction lies in the middle part of a gap, at least a right angle
away from either endpoint. -/
theorem support_between_angles {m : ℕ} (φ : Fin (m+1) → ℝ)
    (hmono : StrictMono φ) (hlo : -π < φ 0) (hhi : φ (Fin.last m) ≤ π)
    {t : ℝ} (ht : t ∈ Ioc (-π) π) (hsupport : ∀ i, cos (φ i-t) ≤ 0) :
    ∃ i, t ∈ Icc (φ i+π/2) (φ i+circleGap (2*π) φ i-π/2) ∨
      t+2*π ∈ Icc (φ i+π/2) (φ i+circleGap (2*π) φ i-π/2) := by
  have ht' : t ∈ Ioc (-π) (-π+2*π) := by convert ht using 1 <;> ring
  have hhi' : φ (Fin.last m) ≤ -π+2*π := by linarith
  obtain ⟨i,t',ht'eq,hlt,hgt⟩ := exists_circleGap_cover (2*π) φ hmono hlo hhi' ht'
    (fun i hi => by have h := hsupport i; rw [hi, sub_self, cos_zero] at h; norm_num at h)
  have he' (j : Fin (m+1)) : cos (φ j-t') ≤ 0 := by
    rcases ht'eq with hh | hh
    · rw [hh]; exact hsupport j
    · rw [hh]; exact support_shift (hsupport j)
  have hstart : cos (t'-φ i) ≤ 0 := by rw [show t'-φ i = -(φ i-t') by ring, cos_neg]; exact he' i
  have hend : cos (φ i + circleGap (2*π) φ i - t') ≤ 0 := by
    by_cases hi : i = Fin.last m
    · rw [circleGap, if_pos hi, show φ i + (φ (finRotate (m+1) i)-φ i+2*π)-t' =
        (φ (finRotate (m+1) i)-t')+2*π by ring, cos_add_two_pi]
      exact he' _
    · rw [circleGap, if_neg hi, add_zero, add_sub_cancel]
      exact he' _
  have hm₁ := half_pi_le_of_cos_nonpos (sub_pos.mpr hlt) hstart
  have hm₂ := half_pi_le_of_cos_nonpos (sub_pos.mpr hgt) hend
  have hm : t' ∈ Icc (φ i+π/2) (φ i+circleGap (2*π) φ i-π/2) :=
    ⟨by linarith, by linarith⟩
  refine ⟨i, ?_⟩
  rcases ht'eq with rfl | rfl
  · exact Or.inl hm
  · exact Or.inr hm

end Penny

end

section

open scoped BigOperators
open Real Finset

namespace Penny

noncomputable def neighbors (A : Finset ℂ) (v : ℂ) : Finset ℂ :=
  open Classical in A.filter (fun w => ‖w-v‖ = 1)

@[simp] theorem mem_neighbors {A : Finset ℂ} {v w : ℂ} :
    w ∈ neighbors A v ↔ w ∈ A ∧ ‖w-v‖ = 1 :=
  mem_filter

def separated (A : Finset ℂ) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → 1 ≤ ‖u-v‖

def noEquilateral (A : Finset ℂ) : Prop :=
  ¬ ∃ u ∈ A, ∃ v ∈ A, ∃ w ∈ A, ‖v-u‖ = 1 ∧ ‖w-v‖ = 1 ∧ ‖w-u‖ = 1

theorem contact_separated {A : Finset ℂ} (hsep : separated A) (htri : noEquilateral A)
    {v u w : ℂ} (hv : v ∈ A) (hu : u ∈ neighbors A v) (hw : w ∈ neighbors A v)
    (hne : u ≠ w) : 1 < ‖w-u‖ :=
  lt_of_le_of_ne (hsep w (mem_neighbors.mp hw).1 u (mem_neighbors.mp hu).1 hne.symm)
    (fun he => htri ⟨v,hv,u,(mem_neighbors.mp hu).1,w,(mem_neighbors.mp hw).1,
      (mem_neighbors.mp hu).2,he.symm,(mem_neighbors.mp hw).2⟩)

structure AngleProfile (A : Finset ℂ) (v : ℂ) where
  m : ℕ
  m_pos : 0 < m
  enum : Fin (m+1) ≃ ↥(neighbors A v)
  mono : StrictMono fun i => (((enum i : ℂ)-v).arg)

noncomputable def AngleProfile.angles {A : Finset ℂ} {v : ℂ} (P : AngleProfile A v)
    (i : Fin (P.m+1)) : ℝ := ((P.enum i : ℂ)-v).arg

private theorem phase_inj {A : Finset ℂ} {v : ℂ} :
    Set.InjOn (fun w : ℂ => (w-v).arg) (↑(neighbors A v) : Set ℂ) := by
  intro u hu w hw h
  change (u-v).arg = (w-v).arg at h
  have hnu : ‖u-v‖ = 1 := (mem_neighbors.mp hu).2
  have hnw : ‖w-v‖ = 1 := (mem_neighbors.mp hw).2
  have he : u-v = w-v := by rw [← unit_phase hnu, ← unit_phase hnw, h]
  exact sub_left_inj.mp he

noncomputable def makeProfile {A : Finset ℂ} {v : ℂ} (hdeg : 2 ≤ (neighbors A v).card) :
    AngleProfile A v := by
  classical
  let N := neighbors A v
  let phase (w : ℂ) := (w-v).arg
  let M := N.image phase
  let m := N.card - 1
  have hm : M.card = m+1 := by
    rw [card_image_of_injOn phase_inj]
    dsimp [m,N] at hdeg ⊢
    omega
  let p : ↥N → ↥M := fun w => ⟨phase w, mem_image_of_mem _ w.property⟩
  have hp : Function.Bijective p := by
    constructor
    · intro x y he
      apply Subtype.ext
      apply phase_inj x.property y.property
      exact congrArg Subtype.val he
    · rintro ⟨q,hq⟩
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
      exact ⟨⟨w,hw⟩,rfl⟩
  let R := M.orderIsoOfFin hm
  let E := Equiv.ofBijective p hp
  refine ⟨m,by dsimp [m,N]; omega,R.toEquiv.trans E.symm,?_⟩
  intro i j hij
  have heq (k : Fin (m+1)) : phase (E.symm (R k)) = (R k : ℝ) :=
    congrArg Subtype.val (E.apply_symm_apply (R k))
  change phase (E.symm (R i)) < phase (E.symm (R j))
  rw [heq i,heq j]
  exact R.strictMono hij

variable {A : Finset ℂ} {v : ℂ} (P : AngleProfile A v)

theorem AngleProfile.angleRange (i : Fin (P.m+1)) : P.angles i ∈ Set.Ioc (-π) π :=
  ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩

theorem AngleProfile.angleCis (i : Fin (P.m+1)) : cis (P.angles i) = (P.enum i : ℂ)-v :=
  unit_phase (mem_neighbors.mp (P.enum i).property).2

theorem rotate_ne_self {m : ℕ} (i : Fin (m+1)) (hm : 0 < m) : finRotate _ i ≠ i := by
  by_cases hi : i = Fin.last m
  · subst i
    rw [finRotate_last]
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  · exact ne_of_gt ((lt_finRotate_iff_ne_last _).2 hi)

theorem AngleProfile.gapCis (i : Fin (P.m+1)) :
    cis (P.angles i + circleGap (2*π) P.angles i) = ((P.enum (finRotate _ i) : ℂ)-v) := by
  rw [← P.angleCis]
  by_cases hi : i = Fin.last P.m
  · rw [circleGap, if_pos hi, show P.angles i + (P.angles (finRotate _ i)-P.angles i + 2*π) =
      P.angles (finRotate _ i)+2*π by ring, cis_period]
  · rw [circleGap, if_neg hi, add_zero, add_sub_cancel]

theorem AngleProfile.gap_gt (hsep : separated A) (htri : noEquilateral A) (hv : v ∈ A)
    (i : Fin (P.m+1)) : π/3 < circleGap (2*π) P.angles i := by
  apply crescent_angle_gt (b := P.angles i)
  · apply circleGap_pos (2*π) P.angles P.mono
    linarith [(P.angleRange (Fin.last P.m)).2, (P.angleRange 0).1]
  · rw [P.gapCis, P.angleCis, sub_sub_sub_cancel_right]
    apply contact_separated hsep htri hv (P.enum i).property (P.enum (finRotate _ i)).property
    intro h
    exact rotate_ne_self i P.m_pos (P.enum.injective (Subtype.ext h.symm))

theorem AngleProfile.gapCap (hsep : separated A) (htri : noEquilateral A) (hv : v ∈ A)
    (i : Fin (P.m+1)) : circleGap (2*π) P.angles i < 5*π/3 := by
  classical
  let f := circleGap (2*π) P.angles
  let j := finRotate (P.m+1) i
  have hj : j ∈ (univ : Finset (Fin (P.m+1))).erase i :=
    mem_erase.mpr ⟨rotate_ne_self i P.m_pos, mem_univ _⟩
  have hsum := sum_erase_add (s := univ) f (mem_univ i)
  rw [circleGap_sum] at hsum
  have hother : f j ≤ ∑ k ∈ (univ : Finset (Fin (P.m+1))).erase i, f k :=
    single_le_sum (fun k _ => (lt_trans (by positivity : 0 < π/3) (P.gap_gt hsep htri hv k)).le) hj
  have hgt : π/3 < f j := P.gap_gt hsep htri hv j
  change f i < _
  linarith

end Penny

end

section

open scoped BigOperators
open Finset Real Set

namespace Penny

abbrev Dart (A : Finset ℂ) := Σ v : ↥A, ↥(neighbors A (v : ℂ))

noncomputable def flipDart (A : Finset ℂ) : Equiv.Perm (Dart A) :=
  let f : Dart A → Dart A := fun d =>
    let hd := mem_neighbors.mp d.2.property
    ⟨⟨d.2,hd.1⟩,⟨d.1,mem_neighbors.mpr ⟨d.1.property,by
      change ‖(d.1 : ℂ)-(d.2 : ℂ)‖ = 1
      rw [norm_sub_rev]; exact hd.2⟩⟩⟩
  ⟨f,f,fun ⟨⟨_,_⟩,⟨_,_⟩⟩ => rfl,fun ⟨⟨_,_⟩,⟨_,_⟩⟩ => rfl⟩

noncomputable def unitPairs (A : Finset ℂ) : Finset (ℂ × ℂ) :=
  open Classical in (A ×ˢ A).filter (fun z => ‖z.2-z.1‖ = 1)

@[simp] lemma mem_unitPairs {A : Finset ℂ} {u w : ℂ} :
    (u,w) ∈ unitPairs A ↔ u ∈ A ∧ w ∈ A ∧ ‖w-u‖ = 1 := by
  rw [unitPairs, mem_filter, mem_product, and_assoc]

theorem dart_card (A : Finset ℂ) : Fintype.card (Dart A) = (unitPairs A).card := by
  classical
  let e : Dart A ≃ ↥(unitPairs A) := {
    toFun d := ⟨(d.1,d.2),mem_unitPairs.mpr ⟨d.1.property,mem_neighbors.mp d.2.property⟩⟩
    invFun := fun ⟨(v,w),h⟩ =>
      let h' := mem_unitPairs.mp h
      ⟨⟨v,h'.1⟩,⟨w,mem_neighbors.mpr h'.2⟩⟩
    left_inv := fun ⟨⟨_,_⟩,⟨_,_⟩⟩ => rfl
    right_inv := fun ⟨(_, _),_⟩ => rfl
  }
  rw [Fintype.card_congr e, Fintype.card_coe]

theorem dart_even (A : Finset ℂ) : Even (Fintype.card (Dart A)) := by
  classical
  let G : SimpleGraph ↥A := {
    Adj v w := ‖(w : ℂ)-(v : ℂ)‖ = 1
    symm := ⟨by intro v w h; rwa [norm_sub_rev]⟩
    loopless := ⟨by intro v; simp⟩
  }
  letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  let e : Dart A ≃ G.Dart := {
    toFun d := ⟨(d.1,⟨d.2,(mem_neighbors.mp d.2.property).1⟩),(mem_neighbors.mp d.2.property).2⟩
    invFun d := ⟨d.fst,⟨d.snd,mem_neighbors.mpr ⟨d.snd.property,d.adj⟩⟩⟩
    left_inv := fun ⟨⟨_,_⟩,⟨_,_⟩⟩ => rfl
    right_inv := fun ⟨(⟨_,_⟩,⟨_,_⟩),_⟩ => rfl
  }
  rw [Fintype.card_congr e, G.dart_card_eq_twice_card_edges]
  exact ⟨G.edgeFinset.card,by omega⟩

variable {A : Finset ℂ} (P : ∀ v : ↥A, AngleProfile A (v : ℂ))

abbrev idx (d : Dart A) := (P d.1).enum.symm d.2

noncomputable def ccw (d : Dart A) : ℝ :=
  circleGap (2*π) (P d.1).angles (idx P d)

noncomputable def cw (d : Dart A) : ℝ :=
  circleGap (2*π) (P d.1).angles ((finRotate _).symm (idx P d))

theorem sum_angleDart {β : Type*} [AddCommMonoid β] (f : ℝ → β) :
    (∑ d, f (cw P d)) = ∑ d, f (ccw P d) := by
  simp only [Fintype.sum_sigma]
  apply sum_congr rfl
  intro v _
  change (∑ w, f (circleGap (2*π) (P v).angles ((finRotate _).symm ((P v).enum.symm w)))) =
    ∑ w, f (circleGap (2*π) (P v).angles ((P v).enum.symm w))
  rw [Equiv.sum_comp (P v).enum.symm (fun i =>
    f (circleGap (2*π) (P v).angles ((finRotate _).symm i))),
    Equiv.sum_comp (P v).enum.symm (fun i => f (circleGap (2*π) (P v).angles i))]
  exact circleGap_rotated_sum (2*π) (P v).angles f

theorem sum_ccw : (∑ d, ccw P d) = 2 * (A.card : ℝ) * π := by
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ _ : ↥A, 2*π := by
      apply sum_congr rfl
      intro v _
      change (∑ w, circleGap (2*π) (P v).angles ((P v).enum.symm w)) = _
      rw [Equiv.sum_comp (P v).enum.symm (circleGap (2*π) (P v).angles), circleGap_sum]
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]; ring

theorem cover_ccw (hA : A.Nonempty) :
    2*π ≤ ∑ d, excess (ccw P d) := by
  classical
  let s (d : Dart A) := (P d.1).angles (idx P d)
  have h := periodic_interval_cover (univ : Finset (Dart A)) (-π) (2*π)
    (fun d => s d + π/2) (fun d => s d + ccw P d - π/2) ?_
  · convert h using 2
    unfold excess
    congr 1
    ring
  · intro t ht
    have ht' : t ∈ Ioc (-π) π := by convert ht using 1 <;> ring
    obtain ⟨v,hv,hs⟩ := exists_support A hA t
    let v' : ↥A := ⟨v,hv⟩
    let Q := P v'
    obtain ⟨i,hi⟩ := support_between_angles Q.angles Q.mono (Q.angleRange 0).1
      (Q.angleRange (Fin.last Q.m)).2 ht' (fun j =>
        hs (Q.enum j) (mem_neighbors.mp (Q.enum j).property).1 (mem_neighbors.mp (Q.enum j).property).2)
    refine ⟨⟨v',Q.enum i⟩, mem_univ _, ?_⟩
    simpa [s,ccw,idx,Q] using hi

theorem gap_pair (hsep : separated A) (htri : noEquilateral A) (d : Dart A) :
    π ≤ ccw P d + cw P (flipDart A d) := by
  let e := flipDart A d
  let Q := P d.1
  let R := P e.1
  let j := idx P d
  let k := idx P e
  let i := (finRotate (R.m+1)).symm k
  let a := circleGap (2*π) R.angles i
  let b := circleGap (2*π) Q.angles j
  let t := R.angles k
  have ht : cis t = (d.1 : ℂ)-(d.2 : ℂ) := by
    have h := R.angleCis k
    have hidx : R.enum k = e.2 := R.enum.apply_symm_apply e.2
    rw [hidx] at h
    exact h
  have hc : cis (t-a) = (R.enum i : ℂ)-(d.2 : ℂ) := by
    have hr : finRotate (R.m+1) i = k := Equiv.apply_symm_apply _ _
    have hi := R.angleCis i
    by_cases hlast : i = Fin.last R.m
    · have hh : t-a+2*π = R.angles i := by
        simp only [t,a,circleGap,if_pos hlast,hr]
        ring
      rw [← cis_period (t-a),hh]
      exact hi
    · have hh : t-a = R.angles i := by
        simp only [t,a,circleGap,if_neg hlast,hr,add_zero]
        ring
      rw [hh]
      exact hi
  have hdt : cis (t+π) = (d.2 : ℂ)-(d.1 : ℂ) := by
    rw [cis_add,cis_pi,ht]
    ring
  have hother : cis (t+π+b) = (Q.enum (finRotate _ j) : ℂ)-(d.1 : ℂ) := by
    have hq : cis (Q.angles j) = (d.2 : ℂ)-(d.1 : ℂ) := by simpa [j,idx,Q] using Q.angleCis j
    rw [cis_add,hdt,← hq,← cis_add]
    exact Q.gapCis j
  have hRd := mem_neighbors.mp (R.enum i).property
  have hQd := mem_neighbors.mp (Q.enum (finRotate _ j)).property
  have hD := mem_neighbors.mp d.2.property
  have hne : (Q.enum (finRotate _ j) : ℂ) ≠ R.enum i := by
    intro hh
    apply htri
    refine ⟨d.1,d.1.property,d.2,hD.1,Q.enum (finRotate _ j),hQd.1,hD.2,?_,hQd.2⟩
    rw [hh]
    exact hRd.2
  have ha : 0 < a := lt_trans (by positivity : 0 < π/3) (R.gap_gt hsep htri hD.1 i)
  have hb : 0 < b := lt_trans (by positivity : 0 < π/3) (Q.gap_gt hsep htri d.1.property j)
  have hab := opposed_angles ha hb ht.symm hc.symm hother.symm
    (hsep _ hQd.1 _ hRd.1 hne)
  change π ≤ b+a
  linarith

theorem unit_pair_count_minTwo (hA : A.Nonempty) (hsep : separated A) (htri : noEquilateral A)
    (hd : ∀ v ∈ A, 2 ≤ (neighbors A v).card) : (unitPairs A).card ≤ 4*A.card-8 := by
  classical
  let P : ∀ v : ↥A, AngleProfile A (v : ℂ) := fun v => makeProfile (hd v v.property)
  have hdart := dart_even A
  have aux (f : ℝ → ℝ) :
      (∑ d, f (cw P (flipDart A d))) = ∑ d, f (ccw P d) :=
    (Equiv.sum_comp (flipDart A) (f ∘ cw P)).trans (sum_angleDart P f)
  have hs := ordered_bound_from_gaps (univ : Finset (Dart A)) A.card
    (ccw P) (cw P ∘ flipDart A) (by simpa using hdart)
    (fun d _ => ⟨(P d.1).gap_gt hsep htri d.1.property _,
      (P (flipDart A d).1).gap_gt hsep htri (flipDart A d).1.property _,
      gap_pair P hsep htri d⟩)
    (fun d _ => (P d.1).gapCap hsep htri d.1.property _)
    (cover_ccw P hA)
    (by rw [sum_add_distrib]; change (∑ d, ccw P d) + (∑ d, (id : ℝ → ℝ) (cw P (flipDart A d))) = _;
        rw [aux id]; simp only [id_eq, sum_ccw]; ring)
    (aux supportWeight)
  rwa [card_univ,dart_card] at hs


end Penny

end

section

open scoped BigOperators
open Real Finset

namespace Penny

private theorem unitPairs_sum (A : Finset ℂ) :
    (unitPairs A).card = ∑ v ∈ A, (neighbors A v).card := by
  classical
  rw [unitPairs, card_filter, sum_product]
  apply sum_congr rfl
  intro v _
  rw [neighbors, card_filter]

private theorem neighbor_bound (A : Finset ℂ) {v : ℂ} (hv : v ∈ A) :
    (neighbors A v).card ≤ A.card-1 := by
  classical
  have hsub : neighbors A v ⊆ A.erase v := by
    intro w hw
    obtain ⟨hm,h⟩ := mem_neighbors.mp hw
    refine mem_erase.mpr ⟨?_,hm⟩
    rintro rfl
    simp at h
  exact (card_le_card hsub).trans_eq (card_erase_of_mem hv)

private theorem edge_erase_bound (A : Finset ℂ) (v : ℂ) :
    (unitPairs A).card ≤ (unitPairs (A.erase v)).card + 2*(neighbors A v).card := by
  classical
  let U := (neighbors A v).image fun w => (v,w)
  let V := (neighbors A v).image fun w => (w,v)
  have hsub : unitPairs A ⊆ (unitPairs (A.erase v) ∪ U) ∪ V := by
    rintro ⟨u,w⟩ h
    obtain ⟨hu,hw,hd⟩ := mem_unitPairs.mp h
    by_cases huv : u = v
    · subst u
      exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_neighbors.mpr ⟨hw,hd⟩)))
    · by_cases hwv : w = v
      · subst w
        have h' : ‖u-v‖ = 1 := by rwa [norm_sub_rev]
        exact mem_union_right _ (mem_image_of_mem _ (mem_neighbors.mpr ⟨hu,h'⟩))
      · exact mem_union_left _ (mem_union_left _
          (mem_unitPairs.mpr ⟨mem_erase.mpr ⟨huv,hu⟩,mem_erase.mpr ⟨hwv,hw⟩,hd⟩))
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have hcard₂ := card_union_le (unitPairs (A.erase v)) U
  have hU : U.card ≤ (neighbors A v).card := card_image_le
  have hV : V.card ≤ (neighbors A v).card := card_image_le
  omega

theorem unit_pair_count (A : Finset ℂ) (hn : 3 ≤ A.card)
    (hsep : separated A) (htri : noEquilateral A) : (unitPairs A).card ≤ 4*A.card-8 := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases hd : ∀ v ∈ A, 2 ≤ (neighbors A v).card
    · exact unit_pair_count_minTwo (card_pos.mp (by omega)) hsep htri hd
    · push Not at hd
      obtain ⟨v,hv,hdv⟩ := hd
      let B := A.erase v
      have hb : B.card = A.card-1 := card_erase_of_mem hv
      have hbA : B ⊂ A := erase_ssubset hv
      have hs : B ⊆ A := erase_subset _ _
      have hcount := edge_erase_bound A v
      by_cases h3 : 3 ≤ B.card
      · have hsepB : separated B := fun u hu w hw h => hsep u (hs hu) w (hs hw) h
        have htriB : noEquilateral B := by
          rintro ⟨u,hu,w,hw,z,hz,huv,hwz,huz⟩
          exact htri ⟨u,hs hu,w,hs hw,z,hs hz,huv,hwz,huz⟩
        have hi := ih B hbA h3 hsepB htriB
        change _ ≤ (unitPairs B).card + _ at hcount
        omega
      · have h2 : B.card = 2 := by omega
        have hsmall : (unitPairs B).card ≤ 2 := by
          rw [unitPairs_sum]
          calc
            _ ≤ ∑ _ ∈ B, (1 : ℕ) := sum_le_sum fun u hu => by simpa [h2] using neighbor_bound B hu
            _ = 2 := by simp [h2]
        change _ ≤ (unitPairs B).card + _ at hcount
        omega


end Penny

end

section

open scoped BigOperators
open Finset

namespace Penny

private def toComplex (p : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨p 0,p 1⟩

private theorem toComplex_injective : Function.Injective toComplex := by
  intro p q h
  apply PiLp.ext
  intro i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private theorem toComplex_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖toComplex q-toComplex p‖ = dist p q := by
  rw [dist_comm, dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq]
  simp [toComplex, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem packing_bound (A : Finset (EuclideanSpace ℝ (Fin 2))) (hn : 3 ≤ A.card)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htri : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) :
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card ≤ 4*A.card-8 := by
  classical
  let B := A.image toComplex
  have hcard : B.card = A.card := card_image_of_injective _ toComplex_injective
  have hbsep : separated B := by
    intro u hu v hv hne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    rw [toComplex_dist, dist_comm]
    exact hsep p hp q hq (fun e => hne (congrArg toComplex e))
  have hbtri : noEquilateral B := by
    rintro ⟨u,hu,v,hv,w,hw,h₁,h₂,h₃⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hw
    exact htri ⟨p,hp,q,hq,r,hr,(toComplex_dist p q).symm.trans h₁,
      (toComplex_dist q r).symm.trans h₂,(toComplex_dist p r).symm.trans h₃⟩
  have heq : unitPairs B = ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).image
      (fun z => (toComplex z.1,toComplex z.2)) := by
    apply Finset.ext
    rintro ⟨u,v⟩
    simp only [mem_unitPairs,B,mem_image]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,⟨q,hq,rfl⟩,h⟩
      exact ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,(toComplex_dist p q).symm.trans h⟩,rfl⟩
    · rintro ⟨⟨p,q⟩,h,he⟩
      obtain ⟨hpq,hd⟩ := mem_filter.mp h
      obtain ⟨hp,hq⟩ := mem_product.mp hpq
      cases he
      exact ⟨⟨p,hp,rfl⟩,⟨q,hq,rfl⟩,(toComplex_dist p q).trans hd⟩
  have he := unit_pair_count B (hcard.symm ▸ hn) hbsep hbtri
  rwa [heq, card_image_of_injective _ (fun p q e =>
      Prod.ext (toComplex_injective (congrArg Prod.fst e)) (toComplex_injective (congrArg Prod.snd e))),
    hcard] at he


end Penny

end
/-- Source for the local geometric observation: David Eppstein,
`Triangle-Free Penny Graphs: Degeneracy, Choosability, and Edge Count`,
arXiv:1708.05152. The global angular estimate here counts all contact gaps,
using supporting directions in place of planar faces. -/
theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3.H1 := by
  intro n hn A hc hs ht
  rw [← hc] at hn ⊢
  exact Penny.packing_bound A hn hs ht
