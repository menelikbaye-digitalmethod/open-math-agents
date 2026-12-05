import FormalConjectures.ErdosProblems.«509»

/-!
# Cubic lemniscate covers

The degree-three case is proved here. Put the root farthest from the centroid
opposite the shortest side. If all roots are within distance 5/3 of the
centroid, a real-projection product bound gives a single disk of radius 2.
Otherwise the distance from the farthest root to the midpoint of the shortest
side exceeds 5/2. If that side has length at most 2, cover the pair and the
remaining root by disks of radii 7/5 and 3/5. If the side is longer, use three
disks of radius 2/3.

The real-projection method in the compact case is also used in yhay81's proof
of the earlier centroid reduction. Here its three-factor bound is elementary.
The two-disk case uses the reverse triangle inequality for the quadratic
factor about the pair midpoint. No connectedness hypothesis is used.

The remaining subgoals are quartics and an induction step in degrees at least
five where the bound is available for all smaller positive degrees.
-/

-- Credit: @jangsa

namespace OMA.R_Erdos509_erdos_509_R2

open Polynomial Complex

lemma close_centroid_real (R x y z : ℝ) (hR : 2 < R)
    (hx : |x| ≤ 5 / 3) (hy : |y| ≤ 5 / 3) (hz : |z| ≤ 5 / 3)
    (hs : x + y + z = 0) : 1 < (R - x) * (R - y) * (R - z) := by
  have hpair (p q t : ℝ) (ht : |t| ≤ 5 / 3) (hsum : p + q + t = 0) (hpq : 0 ≤ p * q) :
      1 < (R - p) * (R - q) * (R - t) := by
    have hRt : 0 ≤ R - t := by linarith [le_abs_self t]
    have ht2 : t ^ 2 ≤ (5 / 3 : ℝ) ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hR2 : 4 < R ^ 2 := by
      nlinarith only [mul_pos (show 0 < R - 2 by linarith) (show 0 < R + 2 by linarith)]
    have hlow : 1 < R * (R ^ 2 - t ^ 2) := by
      have hmul := mul_lt_mul_of_pos_left (show 1 < R ^ 2 - t ^ 2 by linarith) (by linarith : 0 < R)
      linarith
    have he : (R - p) * (R - q) = R * (R + t) + p * q := by
      have : p + q = -t := by linarith
      linear_combination -R * this
    calc
      1 < R * (R ^ 2 - t ^ 2) := hlow
      _ = (R * (R + t)) * (R - t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [he]; linarith) hRt
  by_cases hxy : 0 ≤ x * y
  · exact hpair x y z hz hs hxy
  by_cases hxz : 0 ≤ x * z
  · simpa only [mul_right_comm] using hpair x z y hy (by linarith) hxz
  have hyz : 0 ≤ y * z := by
    rcases le_or_gt 0 x with hx0 | hx0
    · have hy0 : y ≤ 0 := le_of_not_gt fun hy0 => hxy (mul_nonneg hx0 hy0.le)
      have hz0 : z ≤ 0 := le_of_not_gt fun hz0 => hxz (mul_nonneg hx0 hz0.le)
      exact mul_nonneg_of_nonpos_of_nonpos hy0 hz0
    · have hy0 : 0 ≤ y := le_of_not_gt fun hy0 => hxy (mul_nonneg_of_nonpos_of_nonpos hx0.le hy0.le)
      have hz0 : 0 ≤ z := le_of_not_gt fun hz0 => hxz (mul_nonneg_of_nonpos_of_nonpos hx0.le hz0.le)
      exact mul_nonneg hy0 hz0
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hpair y z x hx (by linarith) hyz

lemma close_centroid {a b c w : ℂ}
    (ha : ‖a - (a + b + c) / 3‖ ≤ 5 / 3)
    (hb : ‖b - (a + b + c) / 3‖ ≤ 5 / 3)
    (hc : ‖c - (a + b + c) / 3‖ ≤ 5 / 3)
    (hw : ‖w - a‖ * ‖w - b‖ * ‖w - c‖ ≤ 1) :
    ‖w - (a + b + c) / 3‖ ≤ 2 := by
  set g : ℂ := (a + b + c) / 3
  set R : ℝ := ‖w - g‖
  by_contra! hR
  have hRp : 0 < R := by linarith
  let v : ℂ := (w - g) / (R : ℂ)
  have hv : ‖v‖ = 1 := by
    rw [show ‖v‖ = ‖(w - g) / (R : ℂ)‖ by rfl, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hRp.le, ← show R = ‖w - g‖ by rfl, div_self hRp.ne']
  have hv0 : v ≠ 0 := by
    intro hv0
    rw [hv0, norm_zero] at hv
    norm_num at hv
  have hwg : w - g = (R : ℂ) * v := by
    dsimp [v]
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hRp.ne')).symm
  let x (p : ℂ) := ((p - g) / v).re
  have hx (p : ℂ) : |x p| ≤ ‖p - g‖ := calc
    _ ≤ ‖(p - g) / v‖ := Complex.abs_re_le_norm _
    _ = _ := by rw [norm_div, hv, div_one]
  have hpoint (p : ℂ) : R - x p ≤ ‖w - p‖ := by
    have he : w - p = v * ((R : ℂ) - (p - g) / v) := by
      rw [mul_sub, mul_comm v (R : ℂ), ← hwg, mul_div_cancel₀ _ hv0]
      ring
    rw [he, norm_mul, hv, one_mul]
    simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.re_le_norm ((R : ℂ) - (p - g) / v)
  have hsum : x a + x b + x c = 0 := by
    have he : (a - g) / v + (b - g) / v + (c - g) / v = 0 := by
      rw [← add_div, ← add_div]
      have hzero : (a - g) + (b - g) + (c - g) = 0 := by dsimp [g]; ring
      rw [hzero, zero_div]
    simpa only [Complex.add_re, Complex.zero_re] using congrArg Complex.re he
  have hain := (hx a).trans ha
  have hbin := (hx b).trans hb
  have hcin := (hx c).trans hc
  have hp := close_centroid_real R (x a) (x b) (x c) hR hain hbin hcin hsum
  apply (not_lt_of_ge hw) (hp.trans_le ?_)
  have hna : 0 ≤ R - x a := by linarith [le_abs_self (x a)]
  have hnb : 0 ≤ R - x b := by linarith [le_abs_self (x b)]
  have hnc : 0 ≤ R - x c := by linarith [le_abs_self (x c)]
  exact mul_le_mul (mul_le_mul (hpoint a) (hpoint b) hnb (norm_nonneg _))
    (hpoint c) hnc (by positivity)

lemma pair_cluster_real (u v : ℝ) (hu : 7 / 5 < u) (hv : 3 / 5 < v)
    (hs : 5 / 2 < u + v) : 1 < (u ^ 2 - 1) * v := by
  have step (p q : ℝ) (hp : 0 ≤ p) (hpu : p ≤ u) (hq : 0 ≤ p ^ 2 - 1)
      (hq0 : 0 ≤ q) (hqv : q ≤ v) (hnum : 1 < (p ^ 2 - 1) * q) : 1 < (u ^ 2 - 1) * v := by
    have hpu2 := sub_le_sub_right (pow_le_pow_left₀ hp hpu 2) (1 : ℝ)
    exact hnum.trans_le (mul_le_mul hpu2 hqv hq0 (hq.trans hpu2))
  by_cases h₁ : u ≤ 29 / 20
  · exact step (7 / 5) (21 / 20) (by norm_num) hu.le (by norm_num) (by norm_num) (by linarith) (by norm_num)
  by_cases h₂ : u ≤ 31 / 20
  · exact step (29 / 20) (19 / 20) (by norm_num) (le_of_not_ge h₁) (by norm_num) (by norm_num)
      (by linarith) (by norm_num)
  by_cases h₃ : u ≤ 17 / 10
  · exact step (31 / 20) (4 / 5) (by norm_num) (le_of_not_ge h₂) (by norm_num) (by norm_num)
      (by linarith) (by norm_num)
  · exact step (17 / 10) (3 / 5) (by norm_num) (le_of_not_ge h₃) (by norm_num) (by norm_num) hv.le (by norm_num)

lemma separated_real (x y z : ℝ) (hx : 2 / 3 < x) (hy : 2 / 3 < y) (hz : 2 / 3 < z)
    (hxy : 2 < x + y) (hxz : 2 < x + z) (hyz : 2 < y + z) :
    1 < x * y * z := by
  have step (p q t : ℝ) (hp : 2 / 3 < p) (hp1 : p ≤ 1)
      (hpq : 2 < p + q) (hpt : 2 < p + t) : 1 < p * q * t := by
    have hn : 0 < 2 - p := by linarith
    have hq : 2 - p < q := by linarith
    have ht : 2 - p < t := by linarith
    have hpoly : 1 ≤ p * (2 - p) * (2 - p) := by
      have hfac : 0 ≤ (1 - p) * (3 * p - p ^ 2 - 1) := by
        apply mul_nonneg (by linarith)
        nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (show 0 ≤ p by linarith)]
      nlinarith only [hfac]
    have hm := mul_lt_mul_of_pos_left (mul_lt_mul'' hq ht hn.le hn.le) (show 0 < p by linarith)
    exact hpoly.trans_lt (by simpa only [mul_assoc] using hm)
  by_cases hx1 : x ≤ 1
  · exact step x y z hx hx1 hxy hxz
  by_cases hy1 : y ≤ 1
  · simpa only [mul_comm y x] using step y x z hy hy1 (by linarith) hyz
  by_cases hz1 : z ≤ 1
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using step z x y hz hz1 (by linarith) (by linarith)
  have hxx : 1 < x := lt_of_not_ge hx1
  have hyy : 1 < y := lt_of_not_ge hy1
  have hzz : 1 < z := lt_of_not_ge hz1
  simpa using mul_lt_mul'' (mul_lt_mul'' hxx hyy (by norm_num) (by norm_num)) hzz
    (by norm_num) (by norm_num)

lemma farthest_side (a b c : ℂ)
    (h : ‖b - (a + b + c) / 3‖ ≤ ‖c - (a + b + c) / 3‖) :
    ‖a - b‖ ≤ ‖a - c‖ := by
  have he : ‖a - c‖ ^ 2 - ‖a - b‖ ^ 2 =
      3 * (‖c - (a + b + c) / 3‖ ^ 2 - ‖b - (a + b + c) / 3‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [show (a + b + c) / (3 : ℂ) = ((1 / 3 : ℝ) : ℂ) * (a + b + c) by push_cast; ring]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, zero_mul, sub_zero, add_zero]
    ring
  have hb2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  by_contra! hlt
  have hlt2 : ‖a - c‖ ^ 2 < ‖a - b‖ ^ 2 :=
    pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide)
  linarith

lemma midpoint_pair_estimate (a b w : ℂ) (h : ‖a - b‖ ≤ 2) :
    ‖w - (a + b) / 2‖ ^ 2 - 1 ≤ ‖w - a‖ * ‖w - b‖ := by
  have he : (w - (a + b) / 2) ^ 2 - ((a - b) / 2) ^ 2 = (w - a) * (w - b) := by ring
  have hh : ‖(a - b) / 2‖ ≤ 1 := by rw [norm_div]; norm_num; linarith
  have hh2 : ‖(a - b) / 2‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) hh 2
  calc
    _ ≤ ‖(w - (a + b) / 2) ^ 2‖ - ‖((a - b) / 2) ^ 2‖ := by rw [norm_pow, norm_pow]; linarith
    _ ≤ ‖(w - (a + b) / 2) ^ 2 - ((a - b) / 2) ^ 2‖ := norm_sub_norm_le _ _
    _ = _ := by rw [he, norm_mul]

lemma finite_cover (S : Set ℂ) (ι : Type) [Fintype ι] (c : ι → ℂ) (r : ι → ℝ)
    (hpos : ∀ i, 0 < r i) (hsum : ∑ i, r i ≤ 2)
    (hcover : ∀ z ∈ S, ∃ i, ‖z - c i‖ ≤ r i) :
    ∃ κ : Type, Nonempty (Erdos509.BoundedDiscCover S 2 κ) := by
  refine ⟨ι, ⟨⟨c, r, ?_, (hasSum_fintype r).summable, ?_, hpos⟩⟩⟩
  · intro z hz
    obtain ⟨i, hi⟩ := hcover z hz
    exact Set.mem_iUnion.mpr ⟨i, by simpa [Metric.mem_closedBall, dist_eq_norm] using hi⟩
  · simpa [tsum_fintype] using hsum

lemma ordered_cubic_cover (a b c : ℂ)
    (ha : ‖a - (a + b + c) / 3‖ ≤ ‖c - (a + b + c) / 3‖)
    (hb : ‖b - (a + b + c) / 3‖ ≤ ‖c - (a + b + c) / 3‖) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
      {w : ℂ | ‖w - a‖ * ‖w - b‖ * ‖w - c‖ ≤ 1} 2 ι) := by
  let S : Set ℂ := {w : ℂ | ‖w - a‖ * ‖w - b‖ * ‖w - c‖ ≤ 1}
  let g := (a + b + c) / 3
  by_cases hc : ‖c - g‖ ≤ 5 / 3
  · apply finite_cover S (Fin 1) (fun _ => g) (fun _ => 2)
    · intro i
      norm_num
    · norm_num
    · intro w hw
      exact ⟨0, close_centroid (ha.trans hc) (hb.trans hc) hc hw⟩
  by_cases hab : ‖a - b‖ ≤ 2
  · let p := (a + b) / 2
    have hscale : ‖c - g‖ = (2 / 3 : ℝ) * ‖c - p‖ := by
      rw [show c - g = ((2 / 3 : ℝ) : ℂ) * (c - p) by dsimp [g, p]; push_cast; ring,
        norm_mul, Complex.norm_real]
      norm_num
    have hp : 5 / 2 < ‖c - p‖ := by linarith
    apply finite_cover S (Fin 2) ![p, c] ![7 / 5, 3 / 5]
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
    · intro w hw
      by_cases hwp : ‖w - p‖ ≤ 7 / 5
      · exact ⟨0, hwp⟩
      by_cases hwc : ‖w - c‖ ≤ 3 / 5
      · exact ⟨1, hwc⟩
      have hpc : ‖c - p‖ ≤ ‖w - p‖ + ‖w - c‖ := by
        simpa only [dist_eq_norm, norm_sub_rev c w, add_comm] using dist_triangle c w p
      have hgt := pair_cluster_real ‖w - p‖ ‖w - c‖ (lt_of_not_ge hwp) (lt_of_not_ge hwc)
        (hp.trans_le hpc)
      have he := mul_le_mul_of_nonneg_right (midpoint_pair_estimate a b w hab)
        (norm_nonneg (w - c))
      exact False.elim ((not_lt_of_ge hw) (hgt.trans_le he))
  · have hac : (2 : ℝ) < ‖a - c‖ := (lt_of_not_ge hab).trans_le (farthest_side a b c hb)
    have hbc : (2 : ℝ) < ‖b - c‖ := by
      have hperm : (b + a + c) / (3 : ℂ) = (a + b + c) / 3 := by rw [add_comm b a]
      have hside := farthest_side b a c (by rwa [hperm])
      exact (show (2 : ℝ) < ‖b - a‖ by rw [norm_sub_rev b a]; exact lt_of_not_ge hab).trans_le hside
    apply finite_cover S (Fin 3) ![a, b, c] (fun _ => 2 / 3)
    · intro i
      norm_num
    · norm_num [Fin.sum_univ_three]
    · intro w hw
      by_cases hwa : ‖w - a‖ ≤ 2 / 3
      · exact ⟨0, hwa⟩
      by_cases hwb : ‖w - b‖ ≤ 2 / 3
      · exact ⟨1, hwb⟩
      by_cases hwc : ‖w - c‖ ≤ 2 / 3
      · exact ⟨2, hwc⟩
      have hwab : (2 : ℝ) < ‖w - a‖ + ‖w - b‖ :=
        (lt_of_not_ge hab).trans_le (by simpa only [dist_eq_norm, norm_sub_rev a w] using dist_triangle a w b)
      have hwac : (2 : ℝ) < ‖w - a‖ + ‖w - c‖ :=
        hac.trans_le (by simpa only [dist_eq_norm, norm_sub_rev a w] using dist_triangle a w c)
      have hwbc : (2 : ℝ) < ‖w - b‖ + ‖w - c‖ :=
        hbc.trans_le (by simpa only [dist_eq_norm, norm_sub_rev b w] using dist_triangle b w c)
      exact False.elim ((not_lt_of_ge hw)
        (separated_real _ _ _ (lt_of_not_ge hwa) (lt_of_not_ge hwb) (lt_of_not_ge hwc)
          hwab hwac hwbc))

lemma cubic_cover (a b c : ℂ) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover
      {w : ℂ | ‖w - a‖ * ‖w - b‖ * ‖w - c‖ ≤ 1} 2 ι) := by
  let g := (a + b + c) / 3
  by_cases hac : ‖a - g‖ ≤ ‖c - g‖
  · by_cases hbc : ‖b - g‖ ≤ ‖c - g‖
    · exact ordered_cubic_cover a b c hac hbc
    · have he : (a + c + b) / (3 : ℂ) = g := by dsimp [g]; ring
      have h1 : ‖a - (a + c + b) / 3‖ ≤ ‖b - (a + c + b) / 3‖ :=
        by rw [he]; exact hac.trans (le_of_not_ge hbc)
      have h2 : ‖c - (a + c + b) / 3‖ ≤ ‖b - (a + c + b) / 3‖ :=
        by rw [he]; exact le_of_not_ge hbc
      simpa only [mul_assoc, mul_left_comm, mul_comm] using ordered_cubic_cover a c b h1 h2
  · by_cases hba : ‖b - g‖ ≤ ‖a - g‖
    · have he : (b + c + a) / (3 : ℂ) = g := by dsimp [g]; ring
      have h1 : ‖b - (b + c + a) / 3‖ ≤ ‖a - (b + c + a) / 3‖ := by simpa [he] using hba
      have h2 : ‖c - (b + c + a) / 3‖ ≤ ‖a - (b + c + a) / 3‖ := by rw [he]; exact le_of_not_ge hac
      simpa only [mul_assoc, mul_left_comm, mul_comm] using ordered_cubic_cover b c a h1 h2
    · have he : (a + c + b) / (3 : ℂ) = g := by dsimp [g]; ring
      have h1 : ‖a - (a + c + b) / 3‖ ≤ ‖b - (a + c + b) / 3‖ :=
        by rw [he]; exact le_of_not_ge hba
      have h2 : ‖c - (a + c + b) / 3‖ ≤ ‖b - (a + c + b) / 3‖ :=
        by rw [he]; exact (le_of_not_ge hac).trans (le_of_not_ge hba)
      simpa only [mul_assoc, mul_left_comm, mul_comm] using ordered_cubic_cover a c b h1 h2

lemma degree_le_three (f : ℂ[X]) (hf : f.Monic) (hn : f.natDegree ≠ 0) (h3 : f.natDegree ≤ 3) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι) := by
  have hcard : f.roots.card = f.natDegree := (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
  have he : (f.roots.map fun a => X - C a).prod = f :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf hcard
  have hcases : f.roots.card = 1 ∨ f.roots.card = 2 ∨ f.roots.card = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1
    rw [ha] at he
    have hf' : f = X - C a := by simpa using he.symm
    rw [hf']
    apply finite_cover _ (Fin 1) (fun _ => a) (fun _ => 2)
    · intro i
      norm_num
    · norm_num
    · intro w hw
      have hv : ‖w - a‖ ≤ 1 := by simpa using hw
      exact ⟨0, hv.trans (by norm_num)⟩
  · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp h2
    rw [hab] at he
    have hf' : f = (X - C a) * (X - C b) := by simpa using he.symm
    rw [hf']
    apply finite_cover _ (Fin 2) ![a, b] (fun _ => 1)
    · intro i
      norm_num
    · norm_num
    · intro w hw
      have hv : ‖w - a‖ * ‖w - b‖ ≤ 1 := by simpa [norm_mul] using hw
      by_cases ha : ‖w - a‖ ≤ 1
      · exact ⟨0, ha⟩
      have hb : ‖w - b‖ ≤ 1 := by
        by_contra! hb
        have hh := mul_lt_mul'' (lt_of_not_ge ha) hb (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
        linarith
      exact ⟨1, hb⟩
  · obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp h3
    rw [habc] at he
    have hf' : f = (X - C a) * (X - C b) * (X - C c) := by simpa [mul_assoc] using he.symm
    rw [hf']
    simpa only [eval_mul, eval_sub, eval_X, eval_C, norm_mul] using cubic_cover a b c

/-- The lowest unsolved degree after the cubic case. -/
def H1 : Prop :=
  ∀ f : ℂ[X], f.Monic → f.natDegree = 4 →
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι)

/-- The cover in degree at least five, with all smaller-degree covers available. -/
def H2 : Prop :=
  ∀ f : ℂ[X], f.Monic → 5 ≤ f.natDegree →
    (∀ q : ℂ[X], q.Monic → q.natDegree ≠ 0 → q.natDegree < f.natDegree →
      ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z | ‖q.eval z‖ ≤ 1} 2 ι)) →
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι)

theorem main : H1 → H2 → type_of% @Erdos509.erdos_509 := by
  intro h₁ h₂ f
  generalize hn : f.natDegree = n
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    intro hf hp
    by_cases hsmall : f.natDegree ≤ 3
    · exact degree_le_three f hf (by omega) hsmall
    by_cases hfour : f.natDegree = 4
    · exact h₁ f hf hfour
    refine h₂ f hf (by omega) ?_
    intro q hq hq0 hqlt
    exact ih q.natDegree (by omega) q rfl hq hq0

end OMA.R_Erdos509_erdos_509_R2
