import OMAReductions.R_Erdos352_erdos_352_R1_H1_R1
import Mathlib

/-! Compact approximation and digitization for unit-area triangle avoidance. -/
open MeasureTheory Affine EuclideanGeometry Set
open scoped ENNReal EuclideanGeometry
namespace Grid352
noncomputable section

abbrev XY := ℝ × ℝ
abbrev Site := ℤ × ℤ
def pt (p : XY) : ℝ² := WithLp.toLp 2 ![p.1,p.2]
def d (p q r : XY) := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
def dz (p q r : Site) := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
def idx (m : ℕ) (p : XY) : Site := (⌊(m:ℝ)*p.1⌋,⌊(m:ℝ)*p.2⌋)
def grid (m : ℕ) (z : Site) : XY := ((z.1:ℝ)/m,(z.2:ℝ)/m)

lemma area_coord (p q r : XY) : triangle_area (pt p) (pt q) (pt r) = d p q r/2 := by
  rw [triangle_area_eq_det,Matrix.det_fin_three]
  change (p.1*q.2*1-p.1*r.2*1-q.1*p.2*1+q.1*r.2*1+r.1*p.2*1-r.1*q.2*1)/2 = _
  unfold d
  ring

lemma witness {A : Set ℝ²} {p q r : XY} (hp : pt p ∈ A) (hq : pt q ∈ A)
    (hr : pt r ∈ A) (hd : d p q r = 2) :
    ∃ t : Affine.Triangle ℝ ℝ², (∀ i : Fin 3, t.points i ∈ A) ∧
      triangle_area (t.points 0) (t.points 1) (t.points 2) = 1 := by
  have ai : AffineIndependent ℝ ![pt p,pt q,pt r] := by
    apply affineIndependent_iff_not_collinear_set.mpr
    intro col
    obtain ⟨w,hw⟩ := (collinear_iff_of_mem (p₀ := pt p)
      (by simp : pt p ∈ ({pt p,pt q,pt r}:Set ℝ²))).mp col
    obtain ⟨k,hk⟩ := hw (pt q) (by simp)
    obtain ⟨l,hl⟩ := hw (pt r) (by simp)
    have hz : triangle_area (pt q) (pt r) (pt p) = 0 := by
      unfold triangle_area
      rw [hk,hl]
      simp
    rw [area_coord] at hz
    unfold d at hd hz
    linarith
  refine ⟨⟨![pt p,pt q,pt r],ai⟩,?_,?_⟩
  · intro i
    fin_cases i
    · exact hp
    · exact hq
    · exact hr
  · change triangle_area (pt p) (pt q) (pt r) = 1
    rw [area_coord,hd]
    norm_num

lemma round_bounds (m : ℕ) (hm : 0 < (m:ℝ)) (x : ℝ) :
    ((⌊(m:ℝ)*x⌋:ℤ):ℝ)/m ≤ x ∧ x ≤ (((⌊(m:ℝ)*x⌋:ℤ):ℝ)+1)/m := by
  constructor
  · apply (div_le_iff₀ hm).mpr
    simpa [mul_comm] using Int.floor_le ((m:ℝ)*x)
  · apply (le_div_iff₀ hm).mpr
    simpa [mul_comm] using (Int.lt_floor_add_one ((m:ℝ)*x)).le

lemma round_dist (m : ℕ) (hm : 0 < (m:ℝ)) (p : XY) :
    dist (grid m (idx m p)) p ≤ 1/(m:ℝ) := by
  have coord (x : ℝ) : dist (((⌊(m:ℝ)*x⌋:ℤ):ℝ)/m) x ≤ 1/(m:ℝ) := by
    obtain ⟨lo,hi⟩ := round_bounds m hm x
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr lo)]
    rw [add_div] at hi
    linarith
  exact max_le (coord _) (coord _)

lemma stable {K : Set XY} (hK : IsCompact K) (ne : K.Nonempty)
    (avoid : ∀ p ∈ K, ∀ q ∈ K, ∀ r ∈ K, d p q r ≠ 2) :
    ∃ e > (0:ℝ), ∃ δ > (0:ℝ), ∀ m : ℕ, 0 < (m:ℝ) → 1/(m:ℝ) < δ →
      ∀ p ∈ K, ∀ q ∈ K, ∀ r ∈ K,
        e < |d (grid m (idx m p)) (grid m (idx m q)) (grid m (idx m r))-2| := by
  let C := K ×ˢ (K ×ˢ K)
  let F := fun v : XY × XY × XY => |d v.1 v.2.1 v.2.2 - 2|
  have ct : Continuous F := by dsimp [F,d]; fun_prop
  have kc : IsCompact C := hK.prod (hK.prod hK)
  obtain ⟨t,ht,hmin⟩ := kc.exists_isMinOn (ne.prod (ne.prod ne)) ct.continuousOn
  have pos : 0 < F t := abs_pos.mpr (sub_ne_zero.mpr
    (avoid _ ht.1 _ ht.2.1 _ ht.2.2))
  have sub : C ⊆ {v | F t/2 < F v} := by
    intro v hv
    exact lt_of_lt_of_le (show F t/2 < F t by linarith) (hmin hv)
  obtain ⟨δ,hδ,thick⟩ := kc.exists_thickening_subset_open
    (isOpen_lt continuous_const ct) sub
  refine ⟨F t/2,by positivity,δ,hδ,?_⟩
  intro m hm small p hp q hq r hr
  apply thick (a := (grid m (idx m p),grid m (idx m q),grid m (idx m r)))
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(p,q,r),⟨hp,hq,hr⟩,lt_of_le_of_lt ?_ small⟩
  exact max_le (round_dist m hm p) (max_le (round_dist m hm q) (round_dist m hm r))

def cell (m : ℕ) (z : Site) : Set XY :=
  Icc ((z.1:ℝ)/m) (((z.1:ℝ)+1)/m) ×ˢ Icc ((z.2:ℝ)/m) (((z.2:ℝ)+1)/m)

lemma cell_measure (m : ℕ) (hm : 0 < (m:ℝ)) (z : Site) :
    volume (cell m z) = ENNReal.ofReal (1/(m:ℝ)^2) := by
  rw [cell,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
  simp only [add_div,add_sub_cancel_left]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma count {K : Set XY} {m B : ℕ} (hm : 0 < (m:ℝ)) (large : (B:ℝ≥0∞) < volume K)
    (S : Finset Site) (covers : ∀ p ∈ K, idx m p ∈ S) : B*m^2 < S.card := by
  have sub : K ⊆ ⋃ z ∈ S, cell m z := by
    intro p hp
    exact mem_iUnion₂.mpr ⟨_,covers _ hp,round_bounds m hm _,round_bounds m hm _⟩
  have cap := (measure_mono (μ := (volume : Measure XY)) sub).trans
    (measure_biUnion_finset_le S (cell m))
  simp only [cell_measure m hm,Finset.sum_const,nsmul_eq_mul] at cap
  by_contra! small
  have bounded : (S.card:ℝ) ≤ (B:ℝ)*(m:ℝ)^2 := by exact_mod_cast small
  have bound := ENNReal.ofReal_le_ofReal ((div_le_iff₀ (sq_pos_of_pos hm)).mpr bounded)
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast] at bound
  rw [one_div] at cap
  exact large.not_ge (cap.trans bound)

lemma finite_idx {K : Set XY} (m : ℕ) (R : ℝ)
    (bounds : ∀ p ∈ K, |p.1| ≤ R ∧ |p.2| ≤ R) : (idx m '' K).Finite := by
  let I := Set.Icc ⌊(m:ℝ)*(-R)⌋ ⌊(m:ℝ)*R⌋
  have fi : I.Finite := Set.finite_Icc _ _
  apply (fi.prod fi).subset
  rintro _ ⟨p,hp,rfl⟩
  have coord (x : ℝ) (hx : |x| ≤ R) : ⌊(m:ℝ)*x⌋ ∈ I := by
    obtain ⟨lo,hi⟩ := abs_le.mp hx
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_left lo (by positivity)),
      Int.floor_mono (mul_le_mul_of_nonneg_left hi (by positivity))⟩
  exact ⟨coord _ (bounds p hp).1,coord _ (bounds p hp).2⟩

lemma scale (m : ℕ) (hm : 0 < (m:ℝ)) (a b c : Site) :
    |d (grid m a) (grid m b) (grid m c)-2| *(m:ℝ)^2 =
      ((|dz a b c-2*(m:ℤ)^2|:ℤ):ℝ) := by
  have eq : (d (grid m a) (grid m b) (grid m c)-2)*(m:ℝ)^2 =
      ((dz a b c-2*(m:ℤ)^2:ℤ):ℝ) := by
    dsimp [d,grid,dz]
    push_cast
    field_simp
  simpa [abs_mul,abs_of_nonneg (sq_nonneg (m:ℝ))] using congrArg abs eq

lemma span_bound (m : ℕ) (hm : 1 ≤ (m:ℝ)) {R : ℝ} {p q : XY}
    (hp : |p.1| ≤ R ∧ |p.2| ≤ R) (hq : |q.1| ≤ R ∧ |q.2| ≤ R) :
    ((max |(idx m q).1-(idx m p).1| |(idx m q).2-(idx m p).2| : ℤ):ℝ) ≤
      (2*(R+1))*(m:ℝ) := by
  have coord (x y : ℝ) (hx : |x| ≤ R) (hy : |y| ≤ R) :
      |((⌊(m:ℝ)*y⌋:ℤ):ℝ)-((⌊(m:ℝ)*x⌋:ℤ):ℝ)| ≤ (2*(R+1))*(m:ℝ) := by
    have h (w : ℝ) (hw : |w| ≤ R) : -(m:ℝ)*R-1 ≤ ((⌊(m:ℝ)*w⌋:ℤ):ℝ) ∧
        ((⌊(m:ℝ)*w⌋:ℤ):ℝ) ≤ (m:ℝ)*R := by
      obtain ⟨l,u⟩ := abs_le.mp hw
      have l' := mul_le_mul_of_nonneg_left l (show 0 ≤ (m:ℝ) by positivity)
      have u' := mul_le_mul_of_nonneg_left u (show 0 ≤ (m:ℝ) by positivity)
      exact ⟨by linarith [Int.lt_floor_add_one ((m:ℝ)*w)],(Int.floor_le _).trans u'⟩
    obtain ⟨xl,xu⟩ := h x hx
    obtain ⟨yl,yu⟩ := h y hy
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  dsimp [idx]
  push_cast
  exact max_le (coord _ _ hp.1 hq.1) (coord _ _ hp.2 hq.2)

end
end Grid352

open Grid352 in
theorem OMA.solution : OMA.R_Erdos352_erdos_352_R1_H1_R1.H3 := by
  classical
  intro A meas avoids B large
  have mp : MeasurePreserving pt volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  rw [← mp.measure_preimage meas.nullMeasurableSet] at large
  obtain ⟨K,sub,kc,hK⟩ := (mp.measurable meas).exists_lt_isCompact large
  have ne : K.Nonempty := by
    by_contra! empty
    rw [empty,measure_empty] at hK
    exact (not_lt_of_ge (bot_le : (0:ℝ≥0∞) ≤ B)) hK
  obtain ⟨e,he,δ,hδ,stable⟩ := stable kc ne fun p hp q hq r hr eq =>
    avoids (witness (sub hp) (sub hq) (sub hr) eq)
  obtain ⟨R,bound⟩ := kc.exists_bound_of_continuousOn (continuous_id (X := XY)).continuousOn
  have bounds (p : XY) (hp : p ∈ K) : |p.1| ≤ R ∧ |p.2| ≤ R := by
    have b := bound p hp
    change max |p.1| |p.2| ≤ R at b
    exact max_le_iff.mp b
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (max (1/δ) ((2*(R+1))/e)))
  have mh : 1 < (m:ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have pos : 0 < (m:ℝ) := by linarith
  have hrest := lt_of_le_of_lt (le_max_right _ _) hm
  have hδm := (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_left _ _) hrest)
  have small : 1/(m:ℝ) < δ := (div_lt_iff₀ pos).mpr (by linarith only [hδm])
  have hem := (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_right _ _) hrest)
  let fin := finite_idx m R bounds
  let S := fin.toFinset
  have mem (p : XY) (hp : p ∈ K) : idx m p ∈ S :=
    fin.mem_toFinset.mpr ⟨p,hp,rfl⟩
  refine ⟨m,by exact_mod_cast pos,S,count pos hK S mem,?_⟩
  intro a ha b hb c hc
  obtain ⟨p,hp,rfl⟩ := fin.mem_toFinset.mp ha
  obtain ⟨q,hq,rfl⟩ := fin.mem_toFinset.mp hb
  obtain ⟨r,hr,rfl⟩ := fin.mem_toFinset.mp hc
  have h := stable m pos small p hp q hq r hr
  have gap := mul_lt_mul_of_pos_right h (sq_pos_of_pos pos)
  rw [scale m pos] at gap
  have mid : (2*(R+1))*(m:ℝ) < e*(m:ℝ)^2 := by
    nlinarith only [mul_lt_mul_of_pos_right hem pos]
  have last := lt_of_le_of_lt (span_bound m mh.le (bounds p hp) (bounds q hq)) (mid.trans gap)
  exact_mod_cast last
