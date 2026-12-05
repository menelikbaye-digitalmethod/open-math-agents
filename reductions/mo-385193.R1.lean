import OMAStatements.S_mo_385193
import Mathlib

/-! Complementary level masses fix the centered second moment. Jensen gives a sharp two-level extremizer through exponent two. An explicit pointwise majorant extends sharpness through exponent 2+1/64. The remaining dual inequalities involve only real levels, a potential and three explicit one-variable candidate curves. -/

namespace RearrangementEstimate
open OMA.S_mo_385193

private theorem weight_outside (w : Law) (hw : Admissible w) {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) : w x = 0 := by
  by_contra hn
  exact hx (hw.2.1 x (Finsupp.mem_support_iff.mpr hn))

private theorem balance (w : Law) (hw : Admissible w) (x : ℝ) :
    (1-x) * w x = x * w (1-x) := by
  rcases lt_trichotomy x (1/2 : ℝ) with low | eq | high
  · by_cases hx : x < 0
    · rw [weight_outside w hw (x := x) (by intro h; linarith [h.1]),
          weight_outside w hw (x := 1-x) (by intro h; linarith [h.2])]
      ring
    have h := (hw.2.2.2 (1-x) ⟨by linarith, by linarith⟩).1
    rw [show 1-(1-x) = x by ring] at h
    linarith only [h]
  · subst x
    norm_num
  · by_cases hx : 1 < x
    · rw [weight_outside w hw (x := x) (by intro h; linarith [h.2]),
          weight_outside w hw (x := 1-x) (by intro h; linarith [h.1])]
      ring
    have h := (hw.2.2.2 x ⟨high,le_of_not_gt hx⟩).1
    linarith only [h]

theorem centered_second (w : Law) (hw : Admissible w) :
    (∑ x ∈ w.support, w x * (x - 3 / 4)^2) = 1 / 16 := by
  classical
  let r : ℝ → ℝ := fun x => 1-x
  have inv (x : ℝ) : r (r x) = x := by dsimp [r]; ring
  have inj : Function.Injective r := (show Function.LeftInverse r r from inv).injective
  let T := w.support ∪ w.support.image r
  have mem_r {x : ℝ} (hx : x ∈ T) : r x ∈ T := by
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem r h)
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      rw [inv]
      exact Finset.mem_union_left _ hz
  have t_image : T.image r = T := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact mem_r hy
    · intro hx
      exact Finset.mem_image.mpr ⟨r x,mem_r hx,inv x⟩
  let g : ℝ → ℝ := fun x => w x * (x - 1/2) * (x - 1)
  have anti (x : ℝ) : g (r x) = -g x := by
    dsimp [g,r]
    linear_combination (x-1/2) * (balance w hw x).symm
  have hs : ∑ x ∈ T, g x = 0 := by
    have e : ∑ x ∈ T, g x = ∑ x ∈ T, g (r x) := by
      conv_lhs => rw [← t_image]
      rw [Finset.sum_image (fun a _ b _ h => inj h)]
    simp_rw [anti] at e
    rw [Finset.sum_neg_distrib] at e
    linarith
  have hsupport : w.support ⊆ T := Finset.subset_union_left
  have hz : ∑ x ∈ w.support, g x = 0 := by
    rw [← hs]
    apply Finset.sum_subset hsupport
    intro x _ hx
    have e : w x = 0 := not_not.mp (Finsupp.mem_support_iff.not.mp hx)
    simp [g,e]
  have e (x : ℝ) : w x * (x - 3/4)^2 = g x + w x * (1/16) := by dsimp [g]; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib,hz,← Finset.sum_mul,hw.2.2.1]
  ring

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

theorem overlap_nonneg (w : Law) (x y : ℝ) : 0 ≤ overlap w x y :=
  le_max_left _ _

theorem overlap_comm (w : Law) (x y : ℝ) : overlap w x y = overlap w y x := by
  unfold overlap
  congr 1
  simp only [min_def, max_def]
  split_ifs <;> linarith

private noncomputable def lowerMass (s : Finset ℝ) (m : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ y ∈ s.filter (· < x), m y

private theorem sum_cumulative_differences (s : Finset ℝ) (m F : ℝ → ℝ) :
    (∑ y ∈ s, (F (lowerMass s m y) - F (lowerMass s m y + m y))) =
      F 0 - F (∑ y ∈ s, m y) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have ha : a ∉ s := fun hmem => (lt_irrefl a) (h a hmem)
    have hbelow : ∀ y ∈ s, lowerMass (insert a s) m y = lowerMass s m y := by
      intro y hy
      simp [lowerMass, Finset.filter_insert, not_lt_of_gt (h y hy)]
    have habove : lowerMass (insert a s) m a = ∑ z ∈ s, m z := by
      simp [lowerMass, Finset.filter_insert, Finset.filter_true_of_mem h]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, habove]
    have heq : (∑ y ∈ s, (F (lowerMass (insert a s) m y) -
        F (lowerMass (insert a s) m y + m y))) =
        ∑ y ∈ s, (F (lowerMass s m y) - F (lowerMass s m y + m y)) := by
      exact Finset.sum_congr rfl fun y hy => by rw [hbelow y hy]
    rw [heq, ih, add_comm (m a)]
    ring

private theorem overlap_interval (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    max 0 (min b d - max a c) = (max a (min b d)) - (max a (min b c)) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem sum_overlap_row (w : Law) (hw : Admissible w) (x : ℝ) (hx : x ∈ w.support) :
    (∑ y ∈ w.support, overlap w x y) = w x := by
  classical
  have h0 : 0 ≤ below w x := Finset.sum_nonneg fun y _ => hw.1 y
  have hsum : (∑ z ∈ w.support, w z) = 1 := hw.2.2.1
  have hadd : below w x + w x ≤ 1 := by
    have hxnot : x ∉ w.support.filter (· < x) := by simp
    have hsub : insert x (w.support.filter (· < x)) ⊆ w.support := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact (Finset.mem_filter.mp hy).1
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hw.1 y)
    rw [Finset.sum_insert hxnot, hsum] at hle
    simpa [below, add_comm] using hle
  let F : ℝ → ℝ := fun t => max (below w x) (min (below w x + w x) (1 - t))
  calc
    (∑ y ∈ w.support, overlap w x y) =
        ∑ y ∈ w.support, (F (lowerMass w.support w y) -
          F (lowerMass w.support w y + w y)) := by
      apply Finset.sum_congr rfl
      intro y _
      exact overlap_interval _ _ _ _ (by linarith [hw.1 x]) (by linarith [hw.1 y])
    _ = F 0 - F (∑ y ∈ w.support, w y) := sum_cumulative_differences _ _ _
    _ = w x := by
      rw [hsum]
      simp [F, min_eq_left hadd, max_eq_right (show below w x ≤ below w x + w x by
        linarith [hw.1 x]), min_eq_right (show 0 ≤ below w x + w x by linarith [hw.1 x]),
        max_eq_left h0]

theorem sum_overlap_col (w : Law) (hw : Admissible w) (y : ℝ) (hy : y ∈ w.support) :
    (∑ x ∈ w.support, overlap w x y) = w y := by
  simpa only [overlap_comm w _ y] using sum_overlap_row w hw y hy

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

theorem spread_le_half_rpow (p : ℝ) (hp : 0 ≤ p) (hp₂ : p ≤ 2)
    (w : Law) (hw : Admissible w)
    (hcentered : (∑ x ∈ w.support, w x * (x - 3 / 4)^2) = 1 / 16) :
    spread p w ≤ (1 / 2 : ℝ) ^ p := by
  classical
  let s := w.support
  let m : ℝ × ℝ → ℝ := fun z => overlap w z.1 z.2
  let d : ℝ × ℝ → ℝ := fun z => (z.1 - z.2)^2
  have hm : (∑ z ∈ s ×ˢ s, m z) = 1 := by
    rw [Finset.sum_product]
    exact (Finset.sum_congr rfl fun x hx => sum_overlap_row w hw x hx).trans hw.2.2.1
  have hmarg (f : ℝ → ℝ) :
      (∑ z ∈ s ×ˢ s, m z * f z.1) = ∑ x ∈ s, w x * f x := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [m, ← Finset.sum_mul]
    rw [sum_overlap_row w hw x hx]
  have hmarg' (f : ℝ → ℝ) :
      (∑ z ∈ s ×ˢ s, m z * f z.2) = ∑ y ∈ s, w y * f y := by
    rw [Finset.sum_product, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    simp only [m, ← Finset.sum_mul]
    rw [sum_overlap_col w hw y hy]
  have hbound : (∑ z ∈ s ×ˢ s, m z * d z) ≤ 1 / 4 := by
    calc
      _ ≤ ∑ z ∈ s ×ˢ s, m z * (2 * (z.1 - 3 / 4)^2 + 2 * (z.2 - 3 / 4)^2) := by
        apply Finset.sum_le_sum
        intro z _
        apply mul_le_mul_of_nonneg_left _ (overlap_nonneg _ _ _)
        dsimp [d]
        nlinarith [sq_nonneg (z.1 + z.2 - 3 / 2)]
      _ = (∑ z ∈ s ×ˢ s, (2 * (m z * (z.1 - 3 / 4)^2) +
          2 * (m z * (z.2 - 3 / 4)^2))) := by
        exact Finset.sum_congr rfl fun z _ => by ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hmarg (fun t => (t - 3 / 4)^2), hmarg' (fun t => (t - 3 / 4)^2)]
        change 2 * (∑ x ∈ w.support, w x * (x - 3 / 4)^2) +
          2 * (∑ x ∈ w.support, w x * (x - 3 / 4)^2) = _
        norm_num [hcentered]
  have hrpow (t : ℝ) : (t^2) ^ (p / 2) = |t| ^ p := by
    rw [← sq_abs t, ← Real.rpow_natCast_mul (abs_nonneg t)]
    congr 1
    push_cast
    ring
  have hnonneg : 0 ≤ ∑ z ∈ s ×ˢ s, m z * d z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (overlap_nonneg _ _ _) (sq_nonneg _)
  have hJ := (Real.concaveOn_rpow (p := p / 2) (by linarith) (by linarith)).le_map_sum
    (t := s ×ˢ s) (w := m) (p := d)
    (fun z _ => overlap_nonneg _ _ _) hm (fun z _ => Set.mem_Ici.mpr (sq_nonneg _))
  simp only [smul_eq_mul, d, hrpow] at hJ
  have hleft : spread p w = ∑ z ∈ s ×ˢ s, m z * |z.1 - z.2| ^ p := by
    rw [Finset.sum_product]
    rfl
  rw [hleft]
  have heq : (1 / 4 : ℝ) ^ (p / 2) = (1 / 2 : ℝ) ^ p := by
    have h := hrpow (1 / 2)
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    convert h using 1
    norm_num
  rw [← heq]
  exact hJ.trans (Real.rpow_le_rpow hnonneg hbound (by linarith))

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

private noncomputable def halfLaw : Law := threeLevels (1 / 2) (1 / 2)

private theorem halfLaw_apply (t : ℝ) :
    halfLaw t = if t = 1 ∨ t = 1 / 2 then 1 / 2 else 0 := by
  classical
  by_cases h1 : t = 1
  · subst t
    norm_num [halfLaw, threeLevels, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hh : t = 1 / 2
  · subst t
    norm_num [halfLaw, threeLevels, Finsupp.add_apply, Finsupp.single_apply]
  have h1' : (1 : ℝ) ≠ t := Ne.symm h1
  have hh' : (1 / 2 : ℝ) ≠ t := Ne.symm hh
  norm_num [halfLaw, threeLevels, Finsupp.add_apply, Finsupp.single_apply,
    h1, hh, h1', hh', show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

private theorem halfLaw_support : halfLaw.support = {1, 1 / 2} := by
  classical
  ext t
  rw [Finsupp.mem_support_iff, halfLaw_apply]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h : t = 1 ∨ t = 1 / 2
  · rw [if_pos h]
    exact iff_of_true (by norm_num) h
  · rw [if_neg h]
    exact iff_of_false (not_not_intro rfl) h

theorem threeLevels_half_admissible : Admissible (threeLevels (1 / 2) (1 / 2)) := by
  change Admissible halfLaw
  classical
  refine ⟨fun t => ?_, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · rw [halfLaw_apply]
    split <;> norm_num
  · rw [halfLaw_support] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> norm_num
  · rw [halfLaw_support, Finset.sum_insert (by norm_num), Finset.sum_singleton]
    norm_num [halfLaw_apply]
  · have hbelow : (1 : ℝ) - t < 1 / 2 := by linarith [ht.1]
    have hzero : halfLaw (1 - t) = 0 := by
      rw [halfLaw_apply]
      exact if_neg (fun h => h.elim (by intro he; linarith) (by intro he; linarith))
    rw [hzero]
    have hne : t ≠ (1 / 2 : ℝ) := ne_of_gt ht.1
    simp only [halfLaw_apply, or_iff_left hne]
    by_cases h1 : t = 1
    · subst t; norm_num
    · simp [h1]

private theorem halfLaw_below_one : below halfLaw 1 = 1 / 2 := by
  classical
  have hf : halfLaw.support.filter (· < (1 : ℝ)) = {1 / 2} := by
    ext t
    rw [halfLaw_support]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, ht⟩
      · exact (lt_irrefl _ ht).elim
      · rfl
    · intro ht
      subst t
      norm_num
  simp [below, hf, halfLaw_apply]

private theorem halfLaw_below_half : below halfLaw (1 / 2) = 0 := by
  classical
  have hf : halfLaw.support.filter (· < (1 / 2 : ℝ)) = ∅ := by
    ext t
    rw [halfLaw_support]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false]
    rintro ⟨rfl | rfl, ht⟩ <;> norm_num at ht
  rw [below, hf, Finset.sum_empty]

theorem spread_threeLevels_half (p : ℝ) :
    spread p (threeLevels (1 / 2) (1 / 2)) = (1 / 2 : ℝ) ^ p := by
  change (∑ x ∈ halfLaw.support, ∑ y ∈ halfLaw.support, overlap halfLaw x y * |x-y| ^ p) = _
  classical
  rw [halfLaw_support]
  simp only [Finset.sum_insert (show (1 : ℝ) ∉ ({1 / 2} : Finset ℝ) by norm_num),
    Finset.sum_singleton]
  norm_num [overlap, halfLaw_below_one, halfLaw_below_half, halfLaw_apply]
  ring

theorem half_attains_spread (p : ℝ) (hp : 0 ≤ p) (hp₂ : p ≤ 2)
    (hcentered : ∀ w : Law, Admissible w →
      (∑ x ∈ w.support, w x * (x - 3 / 4)^2) = 1 / 16) :
    Admissible (threeLevels (1 / 2) (1 / 2)) ∧
      ∀ w : Law, Admissible w → spread p w ≤ spread p (threeLevels (1 / 2) (1 / 2)) := by
  refine ⟨threeLevels_half_admissible, fun w hw => ?_⟩
  rw [spread_threeLevels_half]
  exact spread_le_half_rpow p hp hp₂ w hw (hcentered w hw)

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

theorem spread_threeLevels_balanced_interior (p x : ℝ) (hp : 0 < p)
    (hx : 1 / 2 < x) (hx1 : x < 1) :
    spread p (threeLevels x ((1 - x) / (2 - x))) =
      2 * ((1 - x) / (2 - x)) * x ^ p := by
  classical
  let q : ℝ := (1 - x) / (2 - x)
  let z : ℝ := 1 - x
  let w := threeLevels x q
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hq2 : q < 1 / 2 := by
    change (1 - x) / (2 - x) < 1 / 2
    apply (div_lt_iff₀ (by linarith : 0 < 2 - x)).2
    nlinarith
  have hz : z < x := by dsimp [z]; linarith
  have hz1 : z < 1 := hz.trans hx1
  have hmassz : (1 - q) * (1 - x) = q := by
    dsimp [q]
    field_simp [show 2 - x ≠ 0 by linarith]
    ring
  have hmassx : (1 - q) * x = 1 - 2*q := by nlinarith only [hmassz]
  have hbase : w = Finsupp.single 1 q + Finsupp.single x (1 - 2*q) + Finsupp.single z q := by
    simp only [w, threeLevels, hmassz, hmassx, z]
  have hwone : w 1 = q := by
    simp [hbase, Finsupp.add_apply, hx1.ne, hz1.ne]
  have hwx : w x = 1 - 2*q := by
    simp [hbase, Finsupp.add_apply, hx1.ne.symm, hz.ne]
  have hwz : w z = q := by
    simp [hbase, Finsupp.add_apply, hz1.ne.symm, hz.ne.symm]
  have hs : w.support = {1, x, z} := by
    ext t
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      by_contra! h
      exact ht (by simp [hbase, Finsupp.add_apply,
        Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2])
    · rintro (rfl | rfl | rfl)
      · exact hwone.trans_ne hq.ne'
      · exact hwx.trans_ne (by linarith)
      · exact hwz.trans_ne hq.ne'
  have hbz : below w z = 0 := by
    unfold below
    have hf : w.support.filter (· < z) = ∅ := by
      ext t
      simp only [hs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl | rfl, ht⟩
      all_goals linarith
    rw [hf, Finset.sum_empty]
  have hbx : below w x = q := by
    unfold below
    have hf : w.support.filter (· < x) = {z} := by
      ext t
      simp [hs]
      constructor
      · rintro ⟨rfl | rfl | rfl, ht⟩
        · linarith
        · linarith
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), hz⟩
    rw [hf, Finset.sum_singleton, hwz]
  have hb1 : below w 1 = 1 - q := by
    unfold below
    have hf : w.support.filter (· < 1) = {x, z} := by
      ext t
      simp [hs]
      constructor
      · rintro ⟨rfl | rfl | rfl, ht⟩
        · linarith
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hx1⟩
        · exact ⟨Or.inr (Or.inr rfl), hz1⟩
    rw [hf, Finset.sum_insert (by simpa using hz.ne.symm), Finset.sum_singleton, hwx, hwz]
    ring
  change spread p w = 2 * q * x ^ p
  unfold spread
  rw [hs]
  simp only [Finset.sum_insert (show (1 : ℝ) ∉ ({x,z} : Finset ℝ) by
      simp [hx1.ne.symm, hz1.ne.symm]),
    Finset.sum_insert (show x ∉ ({z} : Finset ℝ) by simpa using hz.ne.symm), Finset.sum_singleton]
  simp only [overlap, hbz, hbx, hb1, hwone, hwx, hwz]
  have hA : 1 - q + q = 1 := by ring
  have hB : q + (1 - 2*q) = 1-q := by ring
  have hC : 1 - (1-q) = q := by ring
  have hE : 0 ≤ 1-q := by linarith
  have hF : q ≤ 1-q := by linarith
  have hG : 1-q ≤ 1 := by linarith
  have hH : q ≤ 1 := by linarith
  simp only [hA, hB, hC, sub_self, sub_zero, zero_add, min_self, max_self,
    min_eq_left hG, min_eq_left hH, min_eq_left hF, min_eq_right hF,
    min_eq_right hG, min_eq_right hH, max_eq_right hq.le, max_eq_left hq.le,
    max_eq_right hE, max_eq_left hE, max_eq_right hF, max_eq_left hF,
    Real.zero_rpow hp.ne', abs_zero, mul_zero, zero_mul, zero_add, add_zero]
  simp only [show 1-z = x by dsimp [z]; ring, show z-1 = -x by dsimp [z]; ring,
    abs_neg, abs_of_pos (show 0 < x by linarith)]
  ring

private theorem spread_single (p a : ℝ) (hp : 0 < p) :
    spread p (Finsupp.single a 1) = 0 := by
  classical
  unfold spread
  simp [Finsupp.support_single, Real.zero_rpow hp.ne']

private theorem spread_twoLevels (p a b r : ℝ) (hp : 0 < p)
    (hab : a < b) (hr : 0 < r) (hr1 : r < 1) :
    spread p (Finsupp.single a r + Finsupp.single b (1-r)) =
      2 * min r (1-r) * (b-a)^p := by
  classical
  let w : Law := Finsupp.single a r + Finsupp.single b (1-r)
  have ha : w a = r := by simp [w, Finsupp.add_apply, hab.ne.symm]
  have hb : w b = 1-r := by simp [w, Finsupp.add_apply, hab.ne]
  have hs : w.support = {a,b} := by
    ext t
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hn
      by_contra! h
      exact hn (by simp [w, Finsupp.add_apply, Ne.symm h.1, Ne.symm h.2])
    · rintro (rfl | rfl)
      · exact ha.trans_ne hr.ne'
      · exact hb.trans_ne (by linarith)
  have hba : below w a = 0 := by
    have hf : w.support.filter (· < a) = ∅ := by
      ext t
      simp only [hs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl, ht⟩ <;> linarith
    rw [below, hf, Finset.sum_empty]
  have hbb : below w b = r := by
    have hf : w.support.filter (· < b) = {a} := by
      ext t
      simp only [hs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, ht⟩
        · rfl
        · linarith
      · rintro rfl
        exact ⟨Or.inl rfl, hab⟩
    rw [below, hf, Finset.sum_singleton, ha]
  change spread p w = _
  unfold spread
  rw [hs]
  simp only [Finset.sum_insert (show a ∉ ({b} : Finset ℝ) by simpa using hab.ne),
    Finset.sum_singleton, sub_self, abs_zero, Real.zero_rpow hp.ne', mul_zero, add_zero, zero_add]
  have hr' : 0 ≤ 1-r := by linarith
  have hh : r + (1-r) = 1 := by ring
  simp only [overlap, ha, hb, hba, hbb, zero_add, hh, sub_self, sub_zero, max_self,
    min_comm (1 : ℝ), max_eq_right (le_min hr.le hr'),
    abs_of_nonneg (sub_nonneg.mpr hab.le), abs_of_nonpos (sub_nonpos.mpr hab.le), neg_sub,
    min_self]
  have hmin : 1 - max r (1-r) = min r (1-r) := by
    simp only [min_def, max_def]
    split_ifs <;> linarith
  rw [hmin, max_eq_right (le_min hr.le hr')]
  ring

theorem spread_threeLevels_balanced (p x : ℝ) (hp : 0 < p)
    (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    spread p (threeLevels x ((1 - x) / (2 - x))) =
      2 * ((1 - x) / (2 - x)) * x ^ p := by
  rcases hx.eq_or_lt with he | hx
  · subst x
    have h : threeLevels (1 / 2) ((1 - 1 / 2) / (2 - 1 / 2)) =
        Finsupp.single (1 / 2 : ℝ) (2 / 3 : ℝ) + Finsupp.single 1 (1 - 2 / 3 : ℝ) := by
      ext t
      by_cases h1 : (1 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      by_cases h2 : (1 / 2 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      simp only [threeLevels, show (1 : ℝ) - 1/2 = 1/2 by norm_num, Finsupp.add_apply,
        Finsupp.single_apply, if_neg h1, if_neg h2, add_zero]
    rw [h, spread_twoLevels p (1/2) 1 (2/3) hp (by norm_num) (by norm_num) (by norm_num)]
    congr 1 <;> norm_num [min_def]
  rcases hx1.eq_or_lt with he | hx1
  · subst x
    have h : threeLevels 1 ((1 - 1) / (2 - 1)) = Finsupp.single 1 (1 : ℝ) := by
      norm_num [threeLevels]
    rw [h, spread_single _ _ hp]
    norm_num
  exact spread_threeLevels_balanced_interior p x hp hx hx1

theorem spread_threeLevels_zero (p x : ℝ) (hp : 0 < p)
    (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    spread p (threeLevels x 0) = 2 * (1-x) * (2*x-1)^p := by
  rcases hx.eq_or_lt with he | hx
  · subst x
    have h : threeLevels (1 / 2) 0 = Finsupp.single (1 / 2 : ℝ) (1 : ℝ) := by
      ext t
      by_cases ht : (1 / 2 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      simp only [threeLevels, show (1 : ℝ) - 1/2 = 1/2 by norm_num, Finsupp.add_apply,
        Finsupp.single_apply, if_neg ht, ite_self, add_zero]
    rw [h, spread_single _ _ hp]
    norm_num [Real.zero_rpow hp.ne']
  rcases hx1.eq_or_lt with he | hx1
  · subst x
    rw [show threeLevels 1 0 = Finsupp.single 1 (1 : ℝ) by norm_num [threeLevels],
      spread_single _ _ hp]
    norm_num
  have hh : threeLevels x 0 = Finsupp.single (1-x) (1-x) + Finsupp.single x (1-(1-x)) := by
    simp [threeLevels, add_comm]
  rw [hh, spread_twoLevels p _ _ _ hp (by linarith) (by linarith) (by linarith)]
  rw [min_eq_left (by linarith), show x - (1-x) = 2*x-1 by ring]

private theorem spread_threeLevels_mass_half_interior (p x : ℝ) (hp : 0 < p)
    (hx : 1 / 2 < x) (hx1 : x < 1) :
    spread p (threeLevels x (1/2)) = (1-x)*x^p+x*(1-x)^p := by
  classical
  let q : ℝ := (1 - x) / 2
  let z : ℝ := 1 - x
  let w := threeLevels x (1/2)
  have hq : 0 < q := by dsimp [q]; linarith
  have hq2 : q < 1 / 2 := by dsimp [q]; linarith
  have hz : z < x := by dsimp [z]; linarith
  have hz1 : z < 1 := hz.trans hx1
  have hwdef : w = Finsupp.single 1 (1/2) + Finsupp.single x (1/2-q) + Finsupp.single z q := by
    have ht : (1-1/2 : ℝ) * x = 1/2-q := by dsimp [q]; ring
    have ht' : (1-1/2 : ℝ) * (1-x) = q := by dsimp [q]; ring
    simp only [w, threeLevels, ht, ht', z]
  have hwone : w 1 = 1/2 := by
    simp [hwdef, Finsupp.add_apply, hx1.ne, hz1.ne]
  have hwx : w x = 1/2-q := by
    simp [hwdef, Finsupp.add_apply, hx1.ne.symm, hz.ne]
  have hwz : w z = q := by
    simp [hwdef, Finsupp.add_apply, hz1.ne.symm, hz.ne.symm]
  have hs : w.support = {1, x, z} := by
    ext t
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      by_contra! h
      exact ht (by simp [hwdef, Finsupp.add_apply,
        Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2])
    · rintro (rfl | rfl | rfl)
      · exact hwone.trans_ne (by norm_num)
      · exact hwx.trans_ne (by linarith)
      · exact hwz.trans_ne hq.ne'
  have hbz : below w z = 0 := by
    unfold below
    have hf : w.support.filter (· < z) = ∅ := by
      ext t
      simp only [hs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl | rfl, ht⟩
      all_goals linarith
    rw [hf, Finset.sum_empty]
  have hbx : below w x = q := by
    unfold below
    have hf : w.support.filter (· < x) = {z} := by
      ext t
      simp [hs]
      constructor
      · rintro ⟨rfl | rfl | rfl, ht⟩
        · linarith
        · linarith
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), hz⟩
    rw [hf, Finset.sum_singleton, hwz]
  have hb1 : below w 1 = 1 / 2 := by
    unfold below
    have hf : w.support.filter (· < 1) = {x, z} := by
      ext t
      simp [hs]
      constructor
      · rintro ⟨rfl | rfl | rfl, ht⟩
        · linarith
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hx1⟩
        · exact ⟨Or.inr (Or.inr rfl), hz1⟩
    rw [hf, Finset.sum_insert (by simpa using hz.ne.symm), Finset.sum_singleton, hwx, hwz]
    ring

  change spread p w = _
  unfold spread
  rw [hs]
  simp only [Finset.sum_insert (show (1 : ℝ) ∉ ({x,z} : Finset ℝ) by
      simp [hx1.ne.symm, hz1.ne.symm]),
    Finset.sum_insert (show x ∉ ({z} : Finset ℝ) by simpa using hz.ne.symm), Finset.sum_singleton]
  simp only [overlap, hbz, hbx, hb1, hwone, hwx, hwz, sub_self, abs_zero,
    Real.zero_rpow hp.ne', mul_zero, add_zero, zero_add]
  have hhalf : (1 : ℝ)-1/2=1/2 := by norm_num
  have hmax : 0 ≤ 1/2-q := by linarith
  have hmax' : 0 ≤ (1/2 : ℝ) := by norm_num
  simp only [show (1/2 : ℝ)+1/2=1 by norm_num, show q+(1/2-q)=1/2 by ring,
    hhalf, sub_self, sub_zero, min_self, max_self, min_eq_left hq2.le,
    min_eq_right (show 1-q ≤ 1 by linarith), max_eq_right hq.le, max_eq_left hq.le,
    max_eq_right hmax, max_eq_right hmax',
    max_eq_right (show (1/2 : ℝ) ≤ 1-q by linarith),
    show (1 : ℝ) - (1-q) = q by ring,
    min_eq_left (show (1/2 : ℝ) ≤ 1 by norm_num),
    min_eq_left (show q ≤ 1-q by linarith),
    max_eq_right (show q ≤ 1-q by linarith),
    max_eq_left (show (1/2 : ℝ) - (1-q) ≤ 0 by linarith),
    max_eq_left (show q - (1/2 : ℝ) ≤ 0 by linarith),
    show (1 : ℝ)-q-1/2=1/2-q by ring, zero_mul, add_zero]
  simp only [show 1-z = x by dsimp [z]; ring, show z-1 = -x by dsimp [z]; ring,
    show x-1 = -(1-x) by ring, abs_neg, abs_of_pos (show 0 < x by linarith),
    abs_of_pos (show 0 < 1-x by linarith)]
  dsimp [q]
  ring

theorem spread_threeLevels_mass_half (p x : ℝ) (hp : 0 < p)
    (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    spread p (threeLevels x (1/2)) = (1-x)*x^p+x*(1-x)^p := by
  rcases hx.eq_or_lt with he | hx
  · subst x
    have hh : threeLevels (1/2) (1/2) = Finsupp.single (1/2 : ℝ) (1/2 : ℝ) +
        Finsupp.single 1 (1-1/2 : ℝ) := by
      ext t
      by_cases h1 : (1 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      by_cases h2 : (1 / 2 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      simp only [threeLevels, show (1 : ℝ) - 1/2 = 1/2 by norm_num, Finsupp.add_apply,
        Finsupp.single_apply, if_neg h1, if_neg h2, add_zero]
    rw [hh, spread_twoLevels p (1/2) 1 (1/2) hp (by norm_num) (by norm_num) (by norm_num)]
    rw [show (1 : ℝ)-1/2=1/2 by norm_num, min_self]
    ring
  rcases hx1.eq_or_lt with he | hx1
  · subst x
    have hh : threeLevels 1 (1/2) = Finsupp.single 1 (1 : ℝ) := by
      ext t
      by_cases ht : (1 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      simp only [threeLevels, sub_self, mul_zero, Finsupp.single_zero, add_zero,
        Finsupp.add_apply, Finsupp.single_apply, if_neg ht]
    rw [hh, spread_single _ _ hp]
    norm_num [Real.zero_rpow hp.ne']
  exact spread_threeLevels_mass_half_interior p x hp hx hx1

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

theorem threeLevels_admissible (x q : ℝ) (hx : x ∈ Set.Icc (1/2 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : Admissible (threeLevels x q) := by
  classical
  have hx₀ : 0 ≤ x := by linarith [hx.1]
  have hcompl : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  have hpos : ∀ a b t : ℝ, 0 ≤ b → 0 ≤ (Finsupp.single a b : Law) t := by
    intro a b t hb
    rw [Finsupp.single_apply]
    split <;> positivity
  refine ⟨fun t => ?_, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · simp only [threeLevels, Finsupp.add_apply]
    exact add_nonneg (add_nonneg (hpos _ _ _ hq.1) (hpos _ _ _ (mul_nonneg hq' hx₀)))
      (hpos _ _ _ (mul_nonneg hq' hcompl))
  · have hn := Finsupp.mem_support_iff.mp ht
    by_contra! h
    have hn1 : (1 : ℝ) ≠ t := by rintro rfl; exact h (by norm_num)
    have hnx : x ≠ t := by rintro rfl; exact h ⟨hx₀, hx.2⟩
    have hnz : 1-x ≠ t := by rintro rfl; exact h ⟨hcompl, by linarith⟩
    exact hn (by simp [threeLevels, Finsupp.add_apply, hn1, hnx, hnz])
  · change (threeLevels x q).sum (fun _ m => m) = 1
    unfold threeLevels
    simp only [Finsupp.sum_add_index' (h := fun (_ : ℝ) (v : ℝ) => v)
      (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index (h := fun (_ : ℝ) (v : ℝ) => v) rfl]
    ring
  · have hzt : 1-x ≠ t := by linarith [hx.1, ht.1]
    have hxt' : x ≠ 1-t := by linarith [hx.1, ht.1]
    have h1t' : (1 : ℝ) ≠ 1-t := by linarith [ht.1]
    have hval : threeLevels x q t =
        (if (1 : ℝ) = t then q else 0) + (if x = t then (1-q)*x else 0) := by
      simp only [threeLevels, Finsupp.add_apply, Finsupp.single_apply, if_neg hzt, add_zero]
    have hval' : threeLevels x q (1-t) = if x = t then (1-q)*(1-x) else 0 := by
      simp only [threeLevels, Finsupp.add_apply, Finsupp.single_apply, if_neg hxt',
        if_neg h1t', zero_add, show (1-x = 1-t) ↔ x = t by constructor <;> intro h <;> linarith]
    rw [hval, hval']
    by_cases ht1 : (1 : ℝ) = t
    · subst t
      by_cases hx1 : x = 1
      · subst x
        norm_num
      · simp [hx1]
    · by_cases hxt : x = t
      · subst t
        rw [if_neg ht1, if_pos rfl, if_pos rfl]
        constructor <;> ring
      · simp [ht1, hxt]

private noncomputable def threeCurveMaximum (p x : ℝ) : ℝ :=
  max (max (2 * (1-x) * (2*x-1)^p) (2 * ((1-x)/(2-x)) * x^p))
    ((1-x)*x^p+x*(1-x)^p)

theorem exists_threeCurve_maximizer (p : ℝ) (hp : 0 < p) :
    ∃ x ∈ Set.Icc (1/2 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1,
      Admissible (threeLevels x q) ∧
      ∀ y ∈ Set.Icc (1/2 : ℝ) 1, threeCurveMaximum p y ≤ spread p (threeLevels x q) := by
  let K := Set.Icc (1/2 : ℝ) 1
  have hcont : ContinuousOn (threeCurveMaximum p) K := by
    have hr : Continuous (fun z : ℝ => z ^ p) := Real.continuous_rpow_const hp.le
    have hlin : Continuous (fun z : ℝ => 1-z) := continuous_const.sub continuous_id
    have hlin' : Continuous (fun z : ℝ => 2*z-1) :=
      (continuous_const.mul continuous_id).sub continuous_const
    have hdiv : ContinuousOn (fun z : ℝ => (1-z)/(2-z)) K :=
      hlin.continuousOn.div (continuous_const.sub continuous_id).continuousOn
        (fun z hz => by have hz' := hz.2; linarith)
    unfold threeCurveMaximum
    exact (((continuous_const.mul hlin).mul (hr.comp hlin')).continuousOn.sup
      ((continuousOn_const.mul hdiv).mul hr.continuousOn)).sup
      ((hlin.mul hr).add (continuous_id.mul (hr.comp hlin))).continuousOn
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (f := threeCurveMaximum p) (show K.Nonempty from ⟨1, by norm_num [K]⟩) hcont
  have hq : (1-x)/(2-x) ∈ Set.Icc (0 : ℝ) 1 := by
    have hden : 0 < 2-x := by linarith [hx.2]
    refine ⟨div_nonneg (by linarith [hx.2]) hden.le, (div_le_iff₀ hden).2 ?_⟩
    linarith
  have zeroMem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have halfMem : (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have choose : ∃ q ∈ Set.Icc (0 : ℝ) 1, threeCurveMaximum p x = spread p (threeLevels x q) := by
    unfold threeCurveMaximum
    rcases max_choice (max (2*(1-x)*(2*x-1)^p) (2*((1-x)/(2-x))*x^p))
      ((1-x)*x^p+x*(1-x)^p) with h | h
    · rw [h]
      rcases max_choice (2*(1-x)*(2*x-1)^p) (2*((1-x)/(2-x))*x^p) with h' | h'
      · exact ⟨0, zeroMem, h'.trans (spread_threeLevels_zero p x hp hx.1 hx.2).symm⟩
      · exact ⟨_, hq, h'.trans (spread_threeLevels_balanced p x hp hx.1 hx.2).symm⟩
    · exact ⟨_, halfMem, h.trans (spread_threeLevels_mass_half p x hp hx.1 hx.2).symm⟩
  obtain ⟨q, hq, he⟩ := choose
  exact ⟨x, hx, q, hq, threeLevels_admissible x q hx hq, fun y hy => (hmax hy).trans_eq he⟩

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

theorem complementary_average (w : Law) (hw : Admissible w) (φ : ℝ → ℝ) :
    (∑ x ∈ w.support, w x * φ x) =
      ∑ x ∈ w.support, w x * (x * φ x + (1-x) * φ (1-x)) := by
  classical
  let r : ℝ → ℝ := fun x => 1-x
  have inv (x : ℝ) : r (r x) = x := by dsimp [r]; ring
  have inj := (show Function.LeftInverse r r from inv).injective
  let T := w.support ∪ w.support.image r
  have mem_r {x : ℝ} (hx : x ∈ T) : r x ∈ T := by
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem r h)
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      rw [inv]
      exact Finset.mem_union_left _ hz
  have t_image : T.image r = T := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact mem_r hy
    · intro hx
      exact Finset.mem_image.mpr ⟨r x,mem_r hx,inv x⟩
  let g : ℝ → ℝ := fun x => w x * (1-x) * (φ x - φ (1-x))
  have anti (x : ℝ) : g (r x) = -g x := by
    dsimp [g,r]
    rw [show 1-(1-x) = x by ring]
    linear_combination (φ x - φ (1-x)) * balance w hw x
  have hs : ∑ x ∈ T, g x = 0 := by
    have e : ∑ x ∈ T, g x = ∑ x ∈ T, g (r x) := by
      conv_lhs => rw [← t_image]
      rw [Finset.sum_image (fun a _ b _ h => inj h)]
    simp_rw [anti] at e
    rw [Finset.sum_neg_distrib] at e
    linarith
  have hz : ∑ x ∈ w.support, g x = 0 := by
    rw [← hs]
    apply Finset.sum_subset (show w.support ⊆ T from Finset.subset_union_left)
    intro x _ hx
    have e : w x = 0 := not_not.mp (Finsupp.mem_support_iff.not.mp hx)
    simp [g,e]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hz]
  apply Finset.sum_congr rfl
  intro x _
  dsimp [g]
  ring

theorem spread_dual_bound (w : Law) (hw : Admissible w) (p C : ℝ) (φ : ℝ → ℝ)
    (hmajor : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |x-y|^p ≤ φ x + φ y)
    (hbudget : ∀ x ∈ Set.Icc (0 : ℝ) 1, 2*(x*φ x+(1-x)*φ (1-x)) ≤ C) :
    spread p w ≤ C := by
  classical
  unfold spread
  calc
    _ ≤ ∑ x ∈ w.support, ∑ y ∈ w.support, overlap w x y * (φ x + φ y) := by
      exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_left (hmajor x (hw.2.1 x hx) y (hw.2.1 y hy)) (overlap_nonneg _ _ _)
    _ = 2 * ∑ x ∈ w.support, w x * φ x := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := w.support) (t := w.support)
        (f := fun x y => overlap w x y * φ y)]
      simp only [← Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun x hx => congrArg (· * φ x) (sum_overlap_row w hw x hx)),
        Finset.sum_congr rfl (fun y hy => congrArg (· * φ y) (sum_overlap_col w hw y hy))]
      ring
    _ = ∑ x ∈ w.support, w x * (2*(x*φ x+(1-x)*φ (1-x))) := by
      rw [complementary_average w hw φ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x ∈ w.support, w x * C := by
      exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hbudget x (hw.2.1 x hx)) (hw.1 x)
    _ = C := by rw [← Finset.sum_mul,hw.2.2.1, one_mul]

end RearrangementEstimate

namespace RearrangementEstimate
open OMA.S_mo_385193

private lemma two_rpow_le_one_add (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) :
    (2:ℝ)^e ≤ 1+e := by
  have h := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) he he'
  norm_num at h ⊢
  exact h

private lemma affinePowerDeriv (a b r u : ℝ) (h : a+b*u ≠ 0) :
    HasDerivAt (fun v : ℝ => (a+b*v)^r) (r*(a+b*u)^(r-1)*b) u := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    (Real.hasDerivAt_rpow_const (p := r) (Or.inl h)).comp u
    ((hasDerivAt_id u).const_mul b |>.const_add a)

private lemma budget_curvature (e u : ℝ) (he : 0 ≤ e) (he' : e ≤ 1/64)
    (hu : u ∈ Set.Icc (0:ℝ) (1/4)) :
    -4*(1-2*u)*(1-2*u)^e - 4*(1+u)*(1+u)^e
    + 4*(1+e)*(1+u)*(1-2*u)^e + 2*(1+e)*(1-u)*(1+u)^e ≤ 0 := by
  have ha : 0 < 1-2*u := by linarith [hu.2]
  have hb : 1 ≤ 1+u := by linarith [hu.1]
  have ht := two_rpow_le_one_add e he (by linarith)
  have hamin : 1-e ≤ (1-2*u)^e := by
    have ham : (2:ℝ)⁻¹ ≤ 1-2*u := by norm_num; linarith [hu.2]
    have h := Real.rpow_le_rpow (by norm_num) ham he
    rw [Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2)] at h
    have hpos := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) e
    apply le_trans _ h
    rw [← one_div]
    apply (le_div_iff₀ hpos).2
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 1-e by linarith), sq_nonneg e]
  have hamax : (1-2*u)^e ≤ 1 := Real.rpow_le_one ha.le (by linarith [hu.1]) he
  have hbmin : 1 ≤ (1+u)^e := by
    simpa using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hb he
  have hbmax : (1+u)^e ≤ 1+e :=
    (Real.rpow_le_rpow (by linarith [hu.1]) (by linarith [hu.2] : 1+u ≤ 2) he).trans ht
  have h1 := mul_le_mul_of_nonneg_left hamin (show 0 ≤ 4*(1-2*u) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hbmin (show 0 ≤ 4*(1+u) by linarith [hu.1])
  have h3 := mul_le_mul_of_nonneg_left hamax (show 0 ≤ 4*(1+e)*(1+u) by positivity)
  have h4 := mul_le_mul_of_nonneg_left hbmax (show 0 ≤ 2*(1+e)*(1-u) by
    exact mul_nonneg (by positivity) (by linarith [hu.2]))
  have h5 := mul_le_mul_of_nonneg_left (show 1+u ≤ 5/4 by linarith [hu.2])
    (show 0 ≤ 4*e by positivity)
  have h6 := mul_le_mul_of_nonneg_left (show 1-2*u ≤ 1 by linarith [hu.1])
    (show 0 ≤ 4*e by positivity)
  have h7 := mul_le_mul_of_nonneg_left (show 1-u ≤ 1 by linarith [hu.1])
    (show 0 ≤ 4*e+2*e^2 by positivity)
  have h8 := mul_le_mul_of_nonneg_left (show e ≤ 1/2 by linarith) he
  nlinarith [hu.2]

private noncomputable def nearBudget (p u : ℝ) : ℝ :=
  (1+u)*(1-2*u)^p + 2*(1-u)*(1+u)^p - (1-u)

private noncomputable def nearBudgetDeriv (p u : ℝ) : ℝ :=
  (1-2*u)^p - 2*p*(1+u)*(1-2*u)^(p-1)
  - 2*(1+u)^p + 2*p*(1-u)*(1+u)^(p-1) + 1

private lemma nearBudget_hasDeriv (p u : ℝ) (ha : 1-2*u ≠ 0) (hb : 1+u ≠ 0) :
    HasDerivAt (nearBudget p) (nearBudgetDeriv p u) u := by
  have hA : HasDerivAt (fun v : ℝ => (1-2*v)^p) (p*(1-2*u)^(p-1)*(-2)) u := by
    simpa only [neg_mul, sub_eq_add_neg] using affinePowerDeriv 1 (-2) p u
      (by simpa only [neg_mul, sub_eq_add_neg] using ha)
  have hB : HasDerivAt (fun v : ℝ => (1+v)^p) (p*(1+u)^(p-1)) u := by
    simpa using affinePowerDeriv 1 1 p u (by simpa using hb)
  have hf : HasDerivAt (fun v : ℝ => 1+v) 1 u := (hasDerivAt_id u).const_add 1
  have hg : HasDerivAt (fun v : ℝ => 1-v) (-1) u := (hasDerivAt_id u).const_sub 1
  convert! ((hf.mul hA).add ((hg.const_mul 2).mul hB)).sub hg using 1
  simp only [nearBudgetDeriv]
  ring

private lemma nearBudgetDeriv_hasDeriv (p u : ℝ) (ha : 1-2*u ≠ 0) (hb : 1+u ≠ 0) :
    HasDerivAt (nearBudgetDeriv p)
      (p * (-4*(1-2*u)^(p-1)-4*(1+u)^(p-1)
        +4*(p-1)*(1+u)*(1-2*u)^(p-2)+2*(p-1)*(1-u)*(1+u)^(p-2))) u := by
  have hA (r : ℝ) : HasDerivAt (fun v : ℝ => (1-2*v)^r) (r*(1-2*u)^(r-1)*(-2)) u := by
    simpa only [neg_mul, sub_eq_add_neg] using affinePowerDeriv 1 (-2) r u
      (by simpa only [neg_mul, sub_eq_add_neg] using ha)
  have hB (r : ℝ) : HasDerivAt (fun v : ℝ => (1+v)^r) (r*(1+u)^(r-1)) u := by
    simpa using affinePowerDeriv 1 1 r u (by simpa using hb)
  have hf : HasDerivAt (fun v : ℝ => 1+v) 1 u := (hasDerivAt_id u).const_add 1
  have hg : HasDerivAt (fun v : ℝ => 1-v) (-1) u := (hasDerivAt_id u).const_sub 1
  convert! ((((hA p).sub ((hf.const_mul (2*p)).mul (hA (p-1)))).sub
    ((hB p).const_mul 2)).add ((hg.const_mul (2*p)).mul (hB (p-1)))).add_const 1 using 1
  rw [show p-1-1 = p-2 by ring]
  ring

private lemma nearBudget_le (p : ℝ) (hp : 2 ≤ p) (hp' : p ≤ 2+1/64)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) (1/4)) : nearBudget p u ≤ 2 := by
  let K := Set.Icc (0:ℝ) (1/4)
  have hA (z : ℝ) (hz : z ∈ K) : 0 < 1-2*z := by linarith [hz.2]
  have hB (z : ℝ) (hz : z ∈ K) : 0 < 1+z := by linarith [hz.1]
  have h₁ (z : ℝ) (hz : z ∈ K) :=
    nearBudget_hasDeriv p z (hA z hz).ne' (hB z hz).ne'
  have h₂ (z : ℝ) (hz : z ∈ K) :=
    nearBudgetDeriv_hasDeriv p z (hA z hz).ne' (hB z hz).ne'
  have hC (z : ℝ) (hz : z ∈ K) : deriv (nearBudgetDeriv p) z ≤ 0 := by
    rw [(h₂ z hz).deriv]
    have ha := Real.rpow_add_one (hA z hz).ne' (p-2)
    have hb := Real.rpow_add_one (hB z hz).ne' (p-2)
    rw [show p-2+1 = p-1 by ring] at ha hb
    rw [ha,hb]
    apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
    convert! budget_curvature (p-2) z (by linarith) (by linarith) hz using 1
    ring
  have hanti₂ : AntitoneOn (nearBudgetDeriv p) K :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun z hz => (h₂ z hz).continuousAt.continuousWithinAt)
      (fun z hz => (h₂ z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => hC z (interior_subset hz))
  have hzero : (0:ℝ) ∈ K := by norm_num [K]
  have hD (z : ℝ) (hz : z ∈ K) : deriv (nearBudget p) z ≤ 0 := by
    rw [(h₁ z hz).deriv]
    calc
      _ ≤ nearBudgetDeriv p 0 := hanti₂ hzero hz hz.1
      _ = 0 := by simp [nearBudgetDeriv]; ring
  have hanti₁ : AntitoneOn (nearBudget p) K :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun z hz => (h₁ z hz).continuousAt.continuousWithinAt)
      (fun z hz => (h₁ z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => hD z (interior_subset hz))
  exact (hanti₁ hzero hu hu.1).trans_eq (by norm_num [nearBudget])


private theorem normalized_budget (p t : ℝ) (hp : 2 ≤ p) (hp' : p ≤ 2+1/64)
    (ht : t ∈ Set.Icc (1/2:ℝ) 1) :
    t * |4*t-3|^p + (1-t)*(2*(2*t)^p-1) ≤ 1 := by
  by_cases htnear : t ≤ 5/8
  · have hnear := nearBudget_le p hp hp' (2*t-1) ⟨by linarith [ht.1], by linarith⟩
    unfold nearBudget at hnear
    rw [abs_of_nonpos (show 4*t-3 ≤ 0 by linarith)]
    rw [show 1-2*(2*t-1)=-(4*t-3) by ring, show 1+(2*t-1)=2*t by ring] at hnear
    linarith
  let e : ℝ := p-2
  have he : 0 ≤ e := by dsimp [e]; linarith
  have he' : e ≤ 1/64 := by dsimp [e]; linarith
  have hta : 0 ≤ t := by linarith [ht.1]
  have htb : 0 ≤ 1-t := by linarith [ht.2]
  have hs : |4*t-3|^p ≤ (4*t-3)^2 := by
    have ha := abs_nonneg (4*t-3)
    have hb : |4*t-3| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := Real.rpow_le_rpow_of_exponent_ge' ha hb (by norm_num : (0:ℝ) ≤ 2) hp
    simpa only [← Real.rpow_two, sq_abs, Real.rpow_two] using h
  have hr : (2*t)^p ≤ (2*t)^2*(1+e) := by
    have h := (Real.rpow_le_rpow (show 0 ≤ 2*t by positivity) (by linarith [ht.2]) he).trans
      (two_rpow_le_one_add e he (by linarith))
    have hpow : (2*t)^p = (2*t)^2*(2*t)^e := by
      rw [← Real.rpow_two, ← Real.rpow_add (show 0 < 2*t by linarith [ht.1])]
      congr 1
      dsimp [e]
      ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hz : 2*(2*t)^2*e ≤ 1/8 := by
    have hsquare : (2*t)^2 ≤ 4 := by nlinarith [ht.2, mul_nonneg hta htb]
    have := mul_le_mul_of_nonneg_right hsquare he
    linarith
  have hu : (1/4:ℝ) ≤ 2*t-1 := by linarith
  have hsq : (1/16:ℝ) ≤ (2*t-1)^2 := by nlinarith [sq_nonneg (2*t-1-1/4)]
  have hmain := mul_le_mul_of_nonneg_left hs hta
  have haux := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*(1-t) by linarith)
  have hslack := mul_le_mul_of_nonneg_right (show (1/8:ℝ) ≤ 2*(2*t-1)^2 by linarith) htb
  have herr := mul_le_mul_of_nonneg_right hz htb
  nlinarith


private noncomputable def halfProfilePotential (p t : ℝ) : ℝ :=
  if 1/2 ≤ t then (1/2 : ℝ)^p / 2 * |4*t-3|^p else (1-t)^p-(1/2 : ℝ)^p / 2

private lemma center_power_domination (p x y : ℝ) (hp : 1 ≤ p) :
    |x-y|^p ≤ (1/2 : ℝ)^p / 2 * |4*x-3|^p +
      (1/2 : ℝ)^p / 2 * |4*y-3|^p := by
  let a := |4*x-3|
  let b := |4*y-3|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have htri : 2*|x-y| ≤ a/2+b/2 := by
    have h := abs_sub_le (4*x-3) 0 (4*y-3)
    rw [sub_zero, zero_sub, abs_neg, show 4*x-3-(4*y-3)=4*(x-y) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at h
    linarith
  have hJ := (convexOn_rpow hp).2 (show a ∈ Set.Ici (0:ℝ) from ha)
    (show b ∈ Set.Ici (0:ℝ) from hb)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [smul_eq_mul] at hJ
  have ht := Real.rpow_le_rpow (by positivity : 0 ≤ 2*|x-y|) htri (by linarith : 0 ≤ p)
  have hJ' : (a/2+b/2)^p ≤ (a^p+b^p)/2 := by
    rw [show a/2+b/2=(1/2)*a+(1/2)*b by ring,
      show (a^p+b^p)/2=(1/2)*a^p+(1/2)*b^p by ring]
    exact hJ
  have hscale : (1/2 : ℝ)^p * (2*|x-y|)^p = |x-y|^p := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) (by positivity),
      show (1/2:ℝ)*(2*|x-y|)=|x-y| by ring]
  calc
    _ = (1/2 : ℝ)^p * (2*|x-y|)^p := hscale.symm
    _ ≤ (1/2 : ℝ)^p * ((a^p+b^p)/2) :=
      mul_le_mul_of_nonneg_left (ht.trans hJ') (by positivity)
    _ = _ := by dsimp [a,b]; ring

private lemma mixed_diff_increasing (p x a : ℝ) (hp : 1 ≤ p)
    (hx : x ∈ Set.Icc (1/2:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) (1/2)) :
    (x-a)^p - (1-a)^p ≤ (x-1/2)^p - (1/2 : ℝ)^p := by
  let K := Set.Icc (0:ℝ) (1/2)
  let f := fun t : ℝ => (x-t)^p-(1-t)^p
  have hD (t : ℝ) : HasDerivAt f (-(p*(x-t)^(p-1)) + p*(1-t)^(p-1)) t := by
    have hd (r : ℝ) := (Real.hasDerivAt_rpow_const (p := p) (x := r-t) (Or.inr hp)).comp t
      ((hasDerivAt_id t).const_sub r)
    convert! (hd x).sub (hd 1) using 1
    ring
  have hM : MonotoneOn f K :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hD t).continuousAt.continuousWithinAt)
      (fun t _ => (hD t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hD t).deriv]
        have ht' : t ∈ K := interior_subset ht
        have hpow := Real.rpow_le_rpow (show 0 ≤ x-t by linarith [hx.1, ht'.2])
          (show x-t ≤ 1-t by linarith [hx.2]) (show 0 ≤ p-1 by linarith)
        have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ p by linarith)
        linarith)
  have h := hM ha (show (1/2 : ℝ) ∈ K by norm_num [K]) ha.2
  simpa only [f, show (1:ℝ)-1/2=1/2 by norm_num] using h

theorem halfProfilePotential_major (p : ℝ) (hp : 1 ≤ p) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |x-y|^p ≤ halfProfilePotential p x + halfProfilePotential p y := by
  have hp₀ : 0 ≤ p := by linarith
  have hmixed (u v : ℝ) (hu : u ∈ Set.Icc (1/2 : ℝ) 1)
      (hv : v ∈ Set.Icc (0 : ℝ) 1) (hvl : v < 1/2) :
      |u-v|^p ≤ halfProfilePotential p u + halfProfilePotential p v := by
    have hv' : v ∈ Set.Icc (0:ℝ) (1/2) := ⟨hv.1, hvl.le⟩
    have ha := mixed_diff_increasing p u v hp hu hv'
    have hb := center_power_domination p u (1/2) hp
    rw [abs_of_nonneg (show 0 ≤ u-1/2 by linarith [hu.1])] at hb
    norm_num at hb
    rw [halfProfilePotential, if_pos hu.1, halfProfilePotential, if_neg (not_le.mpr hvl),
      abs_of_nonneg (show 0 ≤ u-v by linarith [hu.1])]
    linarith
  by_cases hx' : 1/2 ≤ x <;> by_cases hy' : 1/2 ≤ y
  · simp only [halfProfilePotential, if_pos hx', if_pos hy']
    exact center_power_domination p x y hp
  · exact hmixed x y ⟨hx', hx.2⟩ hy (lt_of_not_ge hy')
  · simpa only [abs_sub_comm x y, add_comm] using hmixed y x ⟨hy', hy.2⟩ hx (lt_of_not_ge hx')
  · have hdist : |x-y| ≤ 1/2 := abs_le.2 ⟨by linarith [hx.1, lt_of_not_ge hy'],
        by linarith [hy.1, lt_of_not_ge hx']⟩
    have hh := Real.rpow_le_rpow (abs_nonneg _) hdist hp₀
    have hhx := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2)
      (show 1/2 ≤ 1-x by linarith [lt_of_not_ge hx']) hp₀
    have hhy := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2)
      (show 1/2 ≤ 1-y by linarith [lt_of_not_ge hy']) hp₀
    simp only [halfProfilePotential, if_neg hx', if_neg hy']
    linarith

theorem halfProfilePotential_budget (p : ℝ) (hp : 2 ≤ p) (hp' : p ≤ 2+1/64)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    2*(t*halfProfilePotential p t+(1-t)*halfProfilePotential p (1-t)) ≤ (1/2:ℝ)^p := by
  have halfBudget (x : ℝ) (hx : x ∈ Set.Icc (1/2:ℝ) 1) :
      2*(x*halfProfilePotential p x+(1-x)*halfProfilePotential p (1-x)) ≤ (1/2:ℝ)^p := by
    by_cases hx' : x = 1/2
    · subst x
      have hh : (1:ℝ)-1/2=1/2 := by norm_num
      rw [hh, halfProfilePotential, if_pos (le_refl _)]
      norm_num
      linarith
    have hxlow : ¬1/2 ≤ 1-x := by linarith [lt_of_le_of_ne hx.1 (Ne.symm hx')]
    rw [halfProfilePotential, if_pos hx.1, halfProfilePotential, if_neg hxlow,
      show 1-(1-x)=x by ring]
    have h := normalized_budget p x hp hp' hx
    have hscale : (1/2 : ℝ)^p * (2*x)^p = x^p := by
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) (by linarith [hx.1]),
        show (1/2:ℝ)*(2*x)=x by ring]
    have H := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) p)
    calc
      _ = (1/2:ℝ)^p * (x*|4*x-3|^p + (1-x)*(2*(2*x)^p-1)) := by
        rw [← hscale]
        ring
      _ ≤ _ := by simpa only [mul_one] using H
  by_cases ht' : 1/2 ≤ t
  · exact halfBudget t ⟨ht', ht.2⟩
  · have hh := halfBudget (1-t) ⟨by linarith [lt_of_not_ge ht'], by linarith [ht.1]⟩
    rw [show 1-(1-t)=t by ring, add_comm] at hh
    exact hh

end RearrangementEstimate

namespace OMA.R_mo_385193_R1

open OMA.S_mo_385193 RearrangementEstimate

/-- Certify the two-level value in the parameter range where it bounds the explicit curves. -/
def H1 : Prop := ∀ p : ℝ, 2+1/64 < p →
  (∀ x ∈ Set.Icc (1/2 : ℝ) 1, (max (max (2*(1-x)*(2*x-1)^p) (2*((1-x)/(2-x))*x^p)) ((1-x)*x^p+x*(1-x)^p)) ≤ (1/2 : ℝ)^p) →
  (∃ φ : ℝ → ℝ, (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |s-t|^p ≤ φ s + φ t) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 2*(t*φ t+(1-t)*φ (1-t)) ≤ ((1/2 : ℝ)^p))

/-- Certify an explicit three-level value in the range where such profiles outperform the two-level law. -/
def H2 : Prop := ∀ p : ℝ, 2+1/64 < p →
  (∃ x ∈ Set.Icc (1/2 : ℝ) 1, (1/2 : ℝ)^p < (max (max (2*(1-x)*(2*x-1)^p) (2*((1-x)/(2-x))*x^p)) ((1-x)*x^p+x*(1-x)^p))) →
  ∃ y ∈ Set.Icc (1/2 : ℝ) 1, (∃ φ : ℝ → ℝ, (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |s-t|^p ≤ φ s + φ t) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 2*(t*φ t+(1-t)*φ (1-t)) ≤ (max (max (2*(1-y)*(2*y-1)^p) (2*((1-y)/(2-y))*y^p)) ((1-y)*y^p+y*(1-y)^p)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_385193.main := by
  classical
  intro hhalf hthree p hp
  have pos : 0 < p := by linarith
  have hh : (1/2 : ℝ) ∈ Set.Icc (1/2 : ℝ) 1 := by norm_num
  have hq : (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  by_cases hlow : p ≤ 2
  · exact ⟨_,hh,_,hq,half_attains_spread p pos.le hlow centered_second⟩
  by_cases hnear : p ≤ 2+1/64
  · refine ⟨_,hh,_,hq,threeLevels_half_admissible,fun w hw => ?_⟩
    rw [spread_threeLevels_half]
    exact spread_dual_bound w hw _ _ (halfProfilePotential p) (halfProfilePotential_major p hp.le)
      (halfProfilePotential_budget p (le_of_not_ge hlow) hnear)
  by_cases hc : ∀ x ∈ Set.Icc (1/2 : ℝ) 1, threeCurveMaximum p x ≤ (1/2 : ℝ)^p
  · obtain ⟨φ,hφ,hB⟩ := hhalf p (lt_of_not_ge hnear) hc
    refine ⟨_,hh,_,hq,threeLevels_half_admissible,fun w hw => ?_⟩
    rw [spread_threeLevels_half]
    exact spread_dual_bound w hw _ _ φ hφ hB
  · push_neg at hc
    obtain ⟨y,hy,φ,hφ,hB⟩ := hthree p (lt_of_not_ge hnear) hc
    obtain ⟨x,hx,q,hq',ha,hmax⟩ := exists_threeCurve_maximizer p pos
    exact ⟨x,hx,q,hq',ha,fun w hw => (spread_dual_bound w hw _ _ φ hφ hB).trans (hmax y hy)⟩

end OMA.R_mo_385193_R1
