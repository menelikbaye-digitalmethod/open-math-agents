import OMAStatements.S_mo_277303

open Set Metric Function Topology
open Topology.CWComplex
noncomputable section
namespace Mo277303Proof

/- Mathlib models an n-disk by the max-norm unit ball in the space of n coordinates. -/
private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev B (n : ℕ) : Set (V n) := ball 0 1
private abbrev D (n : ℕ) : Set (V n) := closedBall 0 1
private abbrev S (n : ℕ) : Set (V n) := sphere 0 1

private def pole (n : ℕ) : V (n + 1) := Fin.cons (α := fun _ => ℝ) 1 0

private lemma norm_cons {n : ℕ} (x : ℝ) (v : V n) :
    ‖Fin.cons (α := fun _ => ℝ) x v‖ = max |x| ‖v‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg v) (le_max_right _ _))]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Real.norm_eq_abs] using (le_max_left |x| ‖v‖)
    · simpa using (norm_le_pi_norm v j).trans (le_max_right |x| ‖v‖)
  · apply max_le
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (Fin.cons (α := fun _ => ℝ) x v) 0
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      simpa using norm_le_pi_norm (Fin.cons (α := fun _ => ℝ) x v) j.succ

private lemma norm_pole (n : ℕ) : ‖pole n‖ = 1 := by simp [pole, norm_cons]

private lemma cont_cons {A : Type*} [TopologicalSpace A] {n : ℕ} {f : A → ℝ}
    {g : A → V n} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => Fin.cons (α := fun _ => ℝ) (f a) (g a)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hf
  · simpa [Function.comp_def] using (continuous_apply j).comp hg

private lemma cont_tail (n : ℕ) : Continuous (Fin.tail : V (n+1) → V n) :=
  continuous_pi fun j => continuous_apply j.succ

private def weight {n : ℕ} (v : V (n + 1)) : ℝ := |v 0| + ‖Fin.tail v‖

private lemma weight_cons {n : ℕ} (a : ℝ) (b : V n) :
    weight (Fin.cons (α := fun _ => ℝ) a b) = |a| + ‖b‖ := by simp [weight]

private lemma weight_smul {n : ℕ} (r : ℝ) (v : V (n+1)) :
    weight (r • v) = |r| * weight v := by
  have htail : Fin.tail (r • v) = r • Fin.tail v := rfl
  rw [weight, htail, norm_smul, Real.norm_eq_abs, weight, mul_add]
  change |r * v 0| + |r| * ‖Fin.tail v‖ = _
  rw [abs_mul]

private lemma norm_le_weight {n : ℕ} (v : V (n+1)) : ‖v‖ ≤ weight v := by
  conv_lhs => rw [← Fin.cons_self_tail v, norm_cons]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

private lemma norm_pos_of_weight {n : ℕ} {v : V (n+1)} (h : weight v = 1) :
    0 < ‖v‖ := by
  apply norm_pos_iff.mpr
  intro hv
  subst v
  have htail : Fin.tail (0 : V (n+1)) = (0 : V n) := rfl
  simp [weight, htail] at h

/- The boundary of the double cone has equation |head| + ‖tail‖ = 1.
The angular map parametrizes this boundary from a disk. Its open disk covers
the boundary except the pole, and its sphere maps to the pole. -/
private def angleScale (r : ℝ) := 2 * (1-r) / max r (1-r)

private lemma scale_denom (r : ℝ) : 0 < max r (1-r) := by
  have a := le_max_left r (1-r)
  have b := le_max_right r (1-r)
  linarith

private lemma scale_pos {r : ℝ} (hr : r < 1) : 0 < angleScale r :=
  div_pos (by linarith) (scale_denom _)

private lemma scale_nonneg {r : ℝ} (hr : r ≤ 1) : 0 ≤ angleScale r :=
  div_nonneg (by linarith) (scale_denom _).le

private lemma angleScale_mul (r : ℝ) :
    |2*r-1| + angleScale r * r = 1 := by
  rcases le_total r (1-r) with h | h
  · have h' : 0 < 1-r := by linarith
    rw [angleScale, max_eq_right h, abs_of_nonpos (by linarith)]
    field_simp
    ring
  · have h' : 0 < r := by linarith
    rw [angleScale, max_eq_left h, abs_of_nonneg (by linarith)]
    field_simp
    ring

private def angle {n : ℕ} (w : V n) : V (n+1) :=
  Fin.cons (α := fun _ => ℝ) (2*‖w‖-1) (angleScale ‖w‖ • w)

private lemma cont_angle (n : ℕ) : Continuous (angle : V n → V (n+1)) := by
  apply cont_cons
  · fun_prop
  · have hs : Continuous (fun a : V n => angleScale ‖a‖) := by
      unfold angleScale
      exact Continuous.div (by fun_prop) (by fun_prop) fun w => (scale_denom ‖w‖).ne'
    exact hs.smul continuous_id

private lemma weight_angle {n : ℕ} {w : V n} (hw : ‖w‖ ≤ 1) :
    weight (angle w) = 1 := by
  rw [angle, weight_cons, norm_smul, Real.norm_eq_abs, abs_of_nonneg (scale_nonneg hw)]
  exact angleScale_mul ‖w‖

private lemma angle_of_norm_one {n : ℕ} {w : V n} (hw : ‖w‖ = 1) :
    angle w = pole n := by norm_num [angle, hw, angleScale, pole]

private lemma angle_inj {n : ℕ} : InjOn (angle : V n → V (n+1)) (B n) := by
  intro w hw z hz h
  have hn : ‖w‖ = ‖z‖ := by
    have h0 := congrFun h 0
    simp [angle] at h0
    linarith
  have ht := congrArg Fin.tail h
  change angleScale ‖w‖ • w = angleScale ‖z‖ • z at ht
  rw [← hn] at ht
  have hw' : ‖w‖ < 1 := by simpa using hw
  have h2 := congrArg ((angleScale ‖w‖)⁻¹ • ·) ht
  simpa only [smul_smul, inv_mul_cancel₀ (scale_pos hw').ne', one_smul] using h2

private lemma angle_ne_pole {n : ℕ} {w : V n} (hw : ‖w‖ < 1) :
    angle w ≠ pole n := by
  intro h
  have h0 := congrFun h 0
  simp [angle, pole] at h0
  linarith

private lemma angle_surj {n : ℕ} {v : V (n+1)} (hv : weight v = 1)
    (hp : v ≠ pole n) : ∃ w ∈ B n, angle w = v := by
  let r : ℝ := (1 + v 0) / 2
  have ha : |v 0| ≤ 1 := by
    dsimp [weight] at hv
    linarith [norm_nonneg (Fin.tail v)]
  have hr₁ : r < 1 := by
    by_contra! h
    have hhead : v 0 = 1 := by dsimp [r] at h; linarith [(abs_le.mp ha).2]
    have htail : ‖Fin.tail v‖ = 0 := by simpa [weight, hhead] using hv
    apply hp
    rw [← Fin.cons_self_tail v, hhead, norm_eq_zero.mp htail, pole]
  let w : V n := (angleScale r)⁻¹ • Fin.tail v
  have hrp := scale_pos hr₁
  have hhead : 2*r-1 = v 0 := by dsimp [r]; ring
  have hnorm : ‖w‖ = r := by
    have h := angleScale_mul r
    rw [hhead] at h
    have ht : ‖Fin.tail v‖ = angleScale r * r := by
      dsimp [weight] at hv
      linarith
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrp), ht, ← mul_assoc,
      inv_mul_cancel₀ hrp.ne', one_mul]
  refine ⟨w, by simpa [hnorm] using hr₁, ?_⟩
  rw [angle, hnorm, hhead]
  dsimp [w]
  rw [smul_smul, mul_inv_cancel₀ hrp.ne', one_smul, Fin.cons_self_tail]

private def direction {n : ℕ} (v : V (n+1)) : V (n+1) := ‖v‖⁻¹ • v

private lemma norm_direction {n : ℕ} {v : V (n+1)} (hv : 0 < ‖v‖) :
    ‖direction v‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv),
    inv_mul_cancel₀ hv.ne']

private lemma normalizeDirection {n : ℕ} {v : V (n+1)} (hv : weight v = 1) :
    (weight (direction v))⁻¹ • direction v = v := by
  have hh := norm_pos_of_weight hv
  rw [direction, weight_smul, abs_of_pos (inv_pos.mpr hh), hv, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ hh.ne', one_smul]

private lemma direction_pole (n : ℕ) : direction (pole n) = pole n := by
  simp [direction, norm_pole]

private lemma weight_pole (n : ℕ) : weight (pole n) = 1 := by
  simp [pole, weight_cons]

private def radius (t : ℝ) := (t+1)/2

/- Radial parametrization of the open disk with the center and one radial segment removed. -/
private def cone {n : ℕ} (v : V (n+1)) : V (n+1) :=
  radius (v 0) • direction (angle (Fin.tail v))

private def ray (n : ℕ) (v : V 1) : V (n+1) := radius (v 0) • pole n

private lemma tail_in_disk {n : ℕ} {v : V (n+1)} (hv : ‖v‖ ≤ 1) :
    ‖Fin.tail v‖ ≤ 1 := by
  rw [← Fin.cons_self_tail v, norm_cons] at hv
  exact (le_max_right _ _).trans hv

private lemma head_in_disk {n : ℕ} {v : V (n+1)} (hv : ‖v‖ ≤ 1) :
    |v 0| ≤ 1 := (norm_le_pi_norm v (0 : Fin (n+1))).trans hv

private lemma cont_cone (n : ℕ) : ContinuousOn (cone : V (n+1) → V (n+1)) (D (n+1)) := by
  apply ContinuousOn.smul (show Continuous (fun v : V (n+1) => radius (v 0)) by
    unfold radius; fun_prop).continuousOn
  have hc := (cont_angle n).comp (cont_tail n)
  have hi : ContinuousOn (fun v : V (n+1) => ‖angle (Fin.tail v)‖⁻¹) (D (n+1)) :=
    hc.norm.continuousOn.inv₀ (fun v hv =>
      (norm_pos_of_weight (weight_angle (tail_in_disk (by simpa using hv)))).ne')
  exact hi.smul hc.continuousOn

private lemma cont_ray (n : ℕ) : Continuous (ray n) := by
  unfold ray radius
  fun_prop

private lemma norm_cone {n : ℕ} {v : V (n+1)} (hv : ‖v‖ ≤ 1) :
    ‖cone v‖ = radius (v 0) := by
  have hh : 0 ≤ radius (v 0) := by unfold radius; linarith [(abs_le.mp (head_in_disk hv)).1]
  rw [cone, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh,
    norm_direction (norm_pos_of_weight (weight_angle (tail_in_disk hv))), mul_one]

private lemma norm_ray (n : ℕ) {v : V 1} (hv : ‖v‖ ≤ 1) :
    ‖ray n v‖ = radius (v 0) := by
  have hh : 0 ≤ radius (v 0) := by unfold radius; linarith [(abs_le.mp (head_in_disk hv)).1]
  rw [ray, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh, norm_pole, mul_one]

private lemma abs_head_tail_lt {n : ℕ} {v : V (n+1)} (hv : ‖v‖ < 1) :
    |v 0| < 1 ∧ ‖Fin.tail v‖ < 1 := by
  exact max_lt_iff.mp (show max |v 0| ‖Fin.tail v‖ < 1 by rwa [← norm_cons, Fin.cons_self_tail])

private lemma radius_open {t : ℝ} (h : |t| < 1) : 0 < radius t ∧ radius t < 1 := by
  rw [abs_lt] at h
  unfold radius
  constructor <;> linarith

private lemma positive_cancel_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {x y : V n} (h : c • x = c • y) : x = y := by
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using congrArg (c⁻¹ • ·) h

private lemma dir_inj {n : ℕ} {v w : V (n+1)} (hv : weight v = 1)
    (hw : weight w = 1) (h : direction v = direction w) : v = w := by
  rw [← normalizeDirection hv, ← normalizeDirection hw, h]

private lemma inj_cone (n : ℕ) : InjOn (cone : V (n+1) → V (n+1)) (B (n+1)) := by
  intro v hv w hw h
  have hv' : ‖v‖ < 1 := by simpa using hv
  have hw' : ‖w‖ < 1 := by simpa using hw
  have hr : radius (v 0) = radius (w 0) := by
    rw [← norm_cone hv'.le, ← norm_cone hw'.le, h]
  have hh : v 0 = w 0 := by unfold radius at hr; linarith
  have ha := abs_head_tail_lt hv'
  have hb := abs_head_tail_lt hw'
  have hdir : direction (angle (Fin.tail v)) = direction (angle (Fin.tail w)) := by
    apply positive_cancel_smul (radius_open ha.1).1.ne'
    simpa only [cone, ← hr] using h
  have ht := angle_inj (by simpa using ha.2) (by simpa using hb.2)
    (dir_inj (weight_angle ha.2.le) (weight_angle hb.2.le) hdir)
  rw [← Fin.cons_self_tail v, ← Fin.cons_self_tail w, hh, ht]

private lemma inj_ray (n : ℕ) : InjOn (ray n) (B 1) := by
  intro v hv w hw h
  have hv' : ‖v‖ < 1 := by simpa using hv
  have hw' : ‖w‖ < 1 := by simpa using hw
  have hr : radius (v 0) = radius (w 0) := by
    rw [← norm_ray n hv'.le, ← norm_ray n hw'.le, h]
  have hh : v 0 = w 0 := by unfold radius at hr; linarith
  ext i
  fin_cases i
  exact hh


private lemma ray_sphere (n : ℕ) : MapsTo (ray n) (S 1) ({0, pole n} : Set (V (n+1))) := by
  intro v hv
  have hv' : ‖v‖ = 1 := by simpa using hv
  have he : v = Fin.cons (α := fun _ => ℝ) (v 0) 0 := by
    calc
      v = Fin.cons (α := fun _ => ℝ) (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
      _ = _ := by rw [show Fin.tail v = 0 from Subsingleton.elim _ _]
  have ha : |v 0| = 1 := by
    calc
      |v 0| = ‖Fin.cons (α := fun _ => ℝ) (v 0) (0 : V 0)‖ := by rw [norm_cons, norm_zero, max_eq_left (abs_nonneg _)]
      _ = 1 := by rw [← he, hv']
  have hh : v 0 = -1 ∨ v 0 = 1 := by
    rcases le_or_gt (v 0) 0 with h | h
    · left; rw [abs_of_nonpos h] at ha; linarith
    · right; simpa [abs_of_pos h] using ha
  rcases hh with h | h <;> simp [ray, radius, h]

private lemma cone_sphere (n : ℕ) : MapsTo (cone : V (n+1) → V (n+1)) (S (n+1))
    (S (n+1) ∪ ({0} ∪ (ray n '' B 1 ∩ {_z | 0 < n}))) := by
  intro v hv
  have hv' : ‖v‖ = 1 := by simpa using hv
  have hh : max |v 0| ‖Fin.tail v‖ = 1 := by rwa [← norm_cons, Fin.cons_self_tail]
  rcases (le_total ‖Fin.tail v‖ |v 0|) with h | h
  · have hhead : |v 0| = 1 := (max_eq_left h).symm.trans hh
    rcases le_or_gt (v 0) 0 with hle | hgt
    · have h0 : v 0 = -1 := by rw [abs_of_nonpos hle] at hhead; linarith
      right; left
      simp [cone, radius, h0]
    · have h1 : v 0 = 1 := by simpa [abs_of_pos hgt] using hhead
      left
      have hn := norm_cone hv'.le
      rw [h1, radius] at hn
      norm_num at hn
      simpa using hn
  · have ht : ‖Fin.tail v‖ = 1 := (max_eq_right h).symm.trans hh
    have eq : cone v = ray n (Fin.cons (α := fun _ => ℝ) (v 0) (0 : V 0)) := by
      simp [cone, ray, angle_of_norm_one ht, direction_pole]
    have hh' := (head_in_disk hv'.le)
    rcases eq_or_lt_of_le hh' with he | hl
    · rcases le_or_gt (v 0) 0 with hz | hz
      · have h0 : v 0 = -1 := by rw [abs_of_nonpos hz] at he; linarith
        right; left; simp [cone, radius, h0]
      · have h1 : v 0 = 1 := by simpa [abs_of_pos hz] using he
        left
        have hn := norm_cone hv'.le
        rw [h1, radius] at hn
        norm_num at hn
        simpa using hn
    · right; right
      refine ⟨⟨Fin.cons (α := fun _ => ℝ) (v 0) 0, ?_, eq.symm⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_cons, norm_zero, max_eq_left (abs_nonneg _)]
        exact hl
      · change 0 < n
        by_contra! h
        obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h
        have hzero : Fin.tail v = 0 := Subsingleton.elim _ _
        rw [hzero, norm_zero] at ht
        norm_num at ht

private lemma cone_open (n : ℕ) : MapsTo (cone : V (n+1) → V (n+1)) (B (n+1))
    (B (n+1) \ ({0} ∪ ray n '' B 1)) := by
  intro v hv
  have hv' : ‖v‖ < 1 := by simpa using hv
  have h := abs_head_tail_lt hv'
  have hr := radius_open h.1
  refine ⟨by simpa [norm_cone hv'.le] using hr.2, ?_⟩
  rintro (h0 | ⟨p,hp,he⟩)
  · have hh : cone v = 0 := h0
    have hh' := norm_cone hv'.le
    rw [hh, norm_zero] at hh'
    linarith
  · have hp' : ‖p‖ < 1 := by simpa using hp
    have hh := congrArg norm he
    rw [norm_ray n hp'.le, norm_cone hv'.le] at hh
    have hd : direction (angle (Fin.tail v)) = pole n := by
      apply positive_cancel_smul hr.1.ne'
      simpa only [cone, ray, hh] using he.symm
    exact angle_ne_pole h.2 (dir_inj (weight_angle h.2.le) (weight_pole _) (hd.trans (direction_pole _).symm))

private lemma ray_open (n : ℕ) : MapsTo (ray n) (B 1) (B (n+1) \ {0}) := by
  intro v hv
  have hv' : ‖v‖ < 1 := by simpa using hv
  have hr := radius_open (abs_head_tail_lt hv').1
  refine ⟨by simpa [norm_ray n hv'.le] using hr.2, ?_⟩
  intro h
  have h' : ray n v = 0 := h
  have hh := norm_ray n hv'.le
  rw [h', norm_zero] at hh
  linarith

private lemma cone_ray_cover (n : ℕ) : B (n+1) ⊆
    ({0} : Set (V (n+1))) ∪ ray n '' B 1 ∪ cone '' B (n+1) := by
  intro x hx
  have hx' : ‖x‖ < 1 := by simpa using hx
  by_cases h0 : x = 0
  · exact Or.inl (Or.inl h0)
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr h0
  let t := 2*‖x‖-1
  have ht : |t| < 1 := by dsimp [t]; rw [abs_lt]; constructor <;> linarith
  have hrt : radius t = ‖x‖ := by unfold radius t; ring
  have hw : 0 < weight x := hxp.trans_le (norm_le_weight x)
  let v : V (n+1) := (weight x)⁻¹ • x
  have hvw : weight v = 1 := by
    simp [v, weight_smul, abs_of_pos (inv_pos.mpr hw), hw.ne']
  have hdir : direction v = ‖x‖⁻¹ • x := by
    dsimp [v, direction]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw), smul_smul]
    congr 1
    field_simp
  have hvx : radius t • direction v = x := by
    rw [hrt, hdir, smul_smul, mul_inv_cancel₀ hxp.ne', one_smul]
  by_cases hp : v = pole n
  · apply Or.inl ∘ Or.inr
    refine ⟨Fin.cons (α := fun _ => ℝ) t (0 : V 0), by rw [mem_ball_zero_iff, norm_cons, norm_zero, max_eq_left (abs_nonneg _)]; exact ht, ?_⟩
    simpa [ray, hp, direction_pole] using hvx
  · obtain ⟨w, hw', he⟩ := angle_surj hvw hp
    have hw'' : ‖w‖ < 1 := by simpa using hw'
    exact Or.inr ⟨Fin.cons (α := fun _ => ℝ) t w, by simpa [norm_cons, max_lt_iff] using And.intro ht hw'',
      by simpa [cone, Fin.tail, he] using hvx⟩

/- A reparametrization of the disk sending zero to the chosen interior point.
It fixes the sphere, and the inverse equation has a unique fixed point by contraction. -/
private def move {n : ℕ} (a v : V n) : V n := v + (1 - ‖v‖) • a

private lemma cont_move {n : ℕ} (a : V n) : Continuous (move a) := by
  unfold move
  fun_prop

private lemma move_eq_self {n : ℕ} (a : V n) {v : V n} (hv : v ∈ S n) :
    move a v = v := by
  have hv' : ‖v‖ = 1 := by simpa using hv
  simp [move, hv']

private lemma move_zero {n : ℕ} (a : V n) : move a 0 = a := by simp [move]

private lemma move_lower {n : ℕ} (a v : V n) :
    ‖v‖ ≤ ‖move a v‖ + |1 - ‖v‖| * ‖a‖ := by
  have h := norm_sub_le (move a v) ((1 - ‖v‖) • a)
  rwa [move, add_sub_cancel_right, norm_smul, Real.norm_eq_abs] at h

private lemma norm_move_lt_iff {n : ℕ} {a : V n} (ha : ‖a‖ < 1) (v : V n) :
    ‖move a v‖ < 1 ↔ ‖v‖ < 1 := by
  constructor
  · intro h
    by_contra! hv
    have hl := move_lower a v
    rw [abs_of_nonpos (by linarith)] at hl
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr ha.le)]
  · intro hv
    have h := norm_add_le v ((1 - ‖v‖) • a)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hv)] at h
    change ‖move a v‖ ≤ _ at h
    nlinarith [mul_pos (sub_pos.mpr hv) (sub_pos.mpr ha)]

private lemma norm_move_le_iff {n : ℕ} {a : V n} (ha : ‖a‖ < 1) (v : V n) :
    ‖move a v‖ ≤ 1 ↔ ‖v‖ ≤ 1 := by
  rcases lt_trichotomy ‖v‖ 1 with hv | hv | hv
  · exact iff_of_true ((norm_move_lt_iff ha v).mpr hv).le hv.le
  · have he := move_eq_self a (show v ∈ S n by simpa using hv)
    rw [he]
  · have hl := move_lower a v
    rw [abs_of_nonpos (by linarith)] at hl
    have hh : 1 < ‖move a v‖ := by
      nlinarith [mul_pos (sub_pos.mpr hv) (sub_pos.mpr ha)]
    exact iff_of_false (not_le.mpr hh) (not_le.mpr hv)

private lemma move_bijective {n : ℕ} {a : V n} (ha : ‖a‖ < 1) : Bijective (move a) := by
  have contract (y : V n) : ContractingWith ‖a‖₊ (fun v : V n => y - (1-‖v‖) • a) := by
    refine ⟨ha, LipschitzWith.of_dist_le_mul fun s t => ?_⟩
    rw [dist_eq_norm, sub_sub_sub_cancel_left, ← sub_smul]
    have he : 1 - ‖t‖ - (1 - ‖s‖) = ‖s‖ - ‖t‖ := by ring
    rw [he, norm_smul, Real.norm_eq_abs, dist_eq_norm]
    simpa only [coe_nnnorm, mul_comm] using
      mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le s t) (norm_nonneg a)
  constructor
  · intro s t h
    apply (contract (move a s)).fixedPoint_unique'
    · change move a s - (1-‖s‖) • a = s
      simp [move]
    · change move a s - (1-‖t‖) • a = t
      rw [h]
      simp [move]
  · intro y
    have hf := (contract y).fixedPoint_isFixedPt
    let v := (contract y).fixedPoint _
    have hv : y - (1 - ‖v‖) • a = v := hf
    exact ⟨v, by unfold move; exact (sub_eq_iff_eq_add.mp hv).symm⟩


private lemma continuousOn_of_compact_image {A X Y : Type*}
    [TopologicalSpace A] [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {s : Set A} {f : A → X} {g : X → Y} (hs : IsCompact s)
    (hf : ContinuousOn f s) (hg : ContinuousOn (g ∘ f) s) : ContinuousOn g (f '' s) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
  intro K hK
  have h₁ : IsCompact (((g ∘ f) ∘ Subtype.val) ⁻¹' K : Set s) := by
    letI := isCompact_iff_compactSpace.mp hs
    exact (hK.preimage (continuousOn_iff_continuous_domRestrict.mp hg)).isCompact
  have h₂ := h₁.image (continuousOn_iff_continuous_domRestrict.mp hf)
  have h₃ : IsClosed (g ⁻¹' K ∩ f '' s) := by
    have he : s.domRestrict f '' (((g ∘ f) ∘ Subtype.val) ⁻¹' K : Set s) = g ⁻¹' K ∩ f '' s := by
      ext x
      constructor
      · rintro ⟨⟨a,ha⟩, hK, rfl⟩
        exact ⟨hK, ⟨a,ha,rfl⟩⟩
      · rintro ⟨hK, a, ha, rfl⟩
        exact ⟨⟨a,ha⟩,hK,rfl⟩
    rw [← he]
    exact h₂.isClosed
  have he : (f '' s).domRestrict g ⁻¹' K =
      (Subtype.val : (f '' s) → X) ⁻¹' (g ⁻¹' K ∩ f '' s) := by
    ext x
    exact ⟨fun hx => ⟨hx,x.2⟩, fun hx => hx.1⟩
  rw [he]
  exact h₃.preimage continuous_subtype_val

/- Recover the inverse on the open cell by restricting the closed quotient map
of the whole compact disk to the image of the interior. -/
private lemma inverse_continuous {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : V n → X} (hf : ContinuousOn f (D n)) (hi : InjOn f (B n))
    (hd : Disjoint (f '' B n) (f '' S n)) :
    ContinuousOn (hi.toPartialEquiv f (B n)).symm (f '' B n) := by
  let p := hi.toPartialEquiv f (B n)
  let F : D n → X := (D n).domRestrict f
  let T : Set X := f '' B n
  letI : CompactSpace (D n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hF : Continuous F := continuousOn_iff_continuous_domRestrict.mp hf
  have hq : IsQuotientMap (T.restrictPreimage F) := by
    refine (hF.isClosedMap.restrictPreimage _).isQuotientMap hF.restrictPreimage ?_
    rintro ⟨x, v, hv, rfl⟩
    exact ⟨⟨⟨v,ball_subset_closedBall hv⟩,⟨v,hv,rfl⟩⟩,rfl⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (T.domRestrict p.symm)
  apply hq.continuous_iff.mpr
  have he : T.domRestrict p.symm ∘ T.restrictPreimage F =
      fun w => ((w.1 : D n) : V n) := by
    funext w
    apply p.left_inv
    have hw : ((w.1 : D n) : V n) ∈ D n := w.1.2
    change ((w.1 : D n) : V n) ∈ closedBall 0 1 at hw
    rw [← sphere_union_ball] at hw
    rcases hw with hw | hw
    · exact False.elim ((disjoint_left.mp hd) w.2 ⟨_,hw,rfl⟩)
    · exact hw
  rw [he]
  exact continuous_subtype_val.comp continuous_subtype_val

private lemma contOn_CW {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {C : Set X} [CWComplex C] {f : X → Y}
    (h : ∀ n (i : cell C n), ContinuousOn (f ∘ map n i) (D n)) : ContinuousOn f C := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
  intro K hK
  have hc : IsClosed (C ∩ f ⁻¹' K) := by
    apply (CWComplex.closed C _ inter_subset_left).mpr
    intro n j
    have hcont := continuousOn_of_compact_image (isCompact_closedBall _ _)
      (RelCWComplex.continuousOn n j) (h n j)
    have H : IsClosed ((closedCell n j : Set X).domRestrict f ⁻¹' K) :=
      hK.preimage (continuousOn_iff_continuous_domRestrict.mp hcont)
    have hh := (CWComplex.isClosed_closedCell (i := j)).isClosedEmbedding_subtypeVal.isClosedMap _ H
    convert hh using 1
    ext x
    have hsub := CWComplex.closedCell_subset_complex n j
    simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, Set.domRestrict]
    grind
  have he : C.domRestrict f ⁻¹' K = (Subtype.val : C → X) ⁻¹' (C ∩ f ⁻¹' K) := by
    ext x
    exact ⟨fun hx => ⟨x.2,hx⟩, fun hx => hx.2⟩
  rw [he]
  exact hc.preimage continuous_subtype_val


/- To build a CW structure, specify the characteristic maps in a single indexed family.
The finite frontier covers below ensure closure-finiteness and dimension bounds. -/
private structure Cells (X : Type u) [TopologicalSpace X] where
  Index : Type u
  dim : Index → ℕ
  char : ∀ i, V (dim i) → X
  cont : ∀ i, ContinuousOn (char i) (D (dim i))
  inj : ∀ i, InjOn (char i) (B (dim i))

private def Cells.openPart {X : Type*} [TopologicalSpace X] (A : Cells X) (i : A.Index) :
    Set X := A.char i '' B (A.dim i)

private def Cells.closedPart {X : Type*} [TopologicalSpace X] (A : Cells X) (i : A.Index) :
    Set X := A.char i '' D (A.dim i)

private def Cells.boundary {X : Type*} [TopologicalSpace X] (A : Cells X) (i : A.Index) :
    Set X := A.char i '' S (A.dim i)

private lemma Cells.open_subset_closed {X : Type*} [TopologicalSpace X] (A : Cells X)
    (i : A.Index) : A.openPart i ⊆ A.closedPart i := image_mono ball_subset_closedBall

private lemma Cells.isClosed {X : Type*} [TopologicalSpace X] [T2Space X] (A : Cells X)
    (i : A.Index) : IsClosed (A.closedPart i) :=
  ((isCompact_closedBall _ _).image_of_continuousOn (A.cont i)).isClosed

private def Cells.Lower {X : Type*} [TopologicalSpace X] (A : Cells X) (i : A.Index) : Prop :=
  ∃ J : Finset A.Index, (∀ j ∈ J, A.dim j < A.dim i) ∧
    A.boundary i ⊆ ⋃ j ∈ J, A.openPart j

private def Cells.asCW {X : Type u} [TopologicalSpace X] [T2Space X]
    (A : Cells X) (hd : Pairwise (Disjoint on A.openPart))
    (hl : ∀ i, A.Lower i)
    (hu : ⋃ i, A.openPart i = univ)
    (hc : ∀ K : Set X, (∀ i, IsClosed (K ∩ A.closedPart i)) → IsClosed K) :
    CWComplex (univ : Set X) where
  cell n := {i : A.Index // A.dim i = n}
  map n i := by
    obtain ⟨i, rfl⟩ := i
    exact (A.inj i).toPartialEquiv (A.char i) (B (A.dim i))
  source_eq n i := by obtain ⟨i, rfl⟩ := i; rfl
  continuousOn n i := by obtain ⟨i, rfl⟩ := i; exact A.cont i
  continuousOn_symm n i := by
    obtain ⟨i, rfl⟩ := i
    apply inverse_continuous (A.cont i)
    obtain ⟨J, hj, hJ⟩ := hl i
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨j, h⟩ := mem_iUnion.mp (hJ hy)
    obtain ⟨hjJ, hxj⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (hd (ne_of_gt (hj j hjJ) ∘ congrArg A.dim)) hx hxj
  pairwiseDisjoint' := by
    intro i _ j _ hij
    obtain ⟨n, i, rfl⟩ := i
    obtain ⟨m, j, rfl⟩ := j
    exact hd (by rintro rfl; exact hij rfl)
  mapsTo' n i := by
    classical
    obtain ⟨i, rfl⟩ := i
    obtain ⟨J, hdim, hJ⟩ := hl i
    let G (m : ℕ) := J.filter (fun j => A.dim j = m)
    let emb (m : ℕ) : ↥(G m) ↪ {k : A.Index // A.dim k = m} :=
      ⟨fun j => ⟨j.1, (Finset.mem_filter.mp (show j.1 ∈ J.filter _ from j.2)).2⟩,
       fun _ _ h => Subtype.ext (congrArg (fun k : {k : A.Index // A.dim k = m} => k.1) h)⟩
    let F (m : ℕ) := (G m).attach.map (emb m)
    refine ⟨F, fun v hv => ?_⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hJ ⟨v,hv,rfl⟩)
    obtain ⟨hjJ,hx⟩ := mem_iUnion.mp hj
    refine mem_iUnion.mpr ⟨A.dim j, mem_iUnion.mpr ⟨hdim j hjJ, ?_⟩⟩
    refine mem_iUnion.mpr ⟨⟨j,rfl⟩, mem_iUnion.mpr ⟨?_, A.open_subset_closed j hx⟩⟩
    exact Finset.mem_map.mpr ⟨⟨j,Finset.mem_filter.mpr ⟨hjJ,rfl⟩⟩, Finset.mem_attach _ _, rfl⟩
  closed' K _ h := by
    apply hc K
    intro i
    have hi := h (A.dim i) ⟨i,rfl⟩
    exact hi
  union' := by
    apply eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ i, A.openPart i := by rw [hu]; trivial
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨A.dim i, mem_iUnion.mpr ⟨⟨i,rfl⟩, A.open_subset_closed i hi⟩⟩

private def Cells.fromCW {X : Type u} [TopologicalSpace X] (C : CWComplex (univ : Set X)) :
    Cells X where
  Index := Σ n, @CWComplex.cell X _ univ C n
  dim i := i.1
  char i := @CWComplex.map X _ univ C i.1 i.2
  cont i := @CWComplex.continuousOn X _ univ C i.1 i.2
  inj i := by
    intro u hu v hv he
    have h : (C.map i.1 i.2).source = B i.1 := C.source_eq i.1 i.2
    rw [← h] at hu hv
    exact (C.map i.1 i.2).injOn hu hv he

private lemma Cells.fromCW_lower {X : Type u} [TopologicalSpace X] [T2Space X]
    (C : CWComplex (univ : Set X)) (i : (Cells.fromCW C).Index) : (Cells.fromCW C).Lower i := by
  classical
  letI := C
  let A := Cells.fromCW C
  obtain ⟨I,hI⟩ := CWComplex.cellFrontier_subset_finite_openCell i.1 i.2
  let J : Finset A.Index := (Finset.range i.1).sigma I
  refine ⟨J, fun j hj => Finset.mem_range.mp (Finset.mem_sigma.mp hj).1, ?_⟩
  intro x hx
  obtain ⟨m, hm⟩ := mem_iUnion.mp (hI hx)
  obtain ⟨hlt, hm⟩ := mem_iUnion.mp hm
  obtain ⟨j, hj⟩ := mem_iUnion.mp hm
  obtain ⟨hjI,hx⟩ := mem_iUnion.mp hj
  exact mem_iUnion.mpr ⟨⟨m,j⟩, mem_iUnion.mpr
    ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hlt,hjI⟩, hx⟩⟩

private lemma Cells.fromCW_disj {X : Type u} [TopologicalSpace X]
    (C : CWComplex (univ : Set X)) : Pairwise (Disjoint on (Cells.fromCW C).openPart) :=
  fun _ _ h => C.pairwiseDisjoint' (mem_univ _) (mem_univ _) h

private lemma Cells.fromCW_cover {X : Type u} [TopologicalSpace X] [T2Space X]
    (C : CWComplex (univ : Set X)) : ⋃ i, (Cells.fromCW C).openPart i = univ := by
  letI := C
  change (⋃ i : Σ n, cell (univ : Set X) n, openCell i.1 i.2) = univ
  rw [iUnion_sigma]
  exact CWComplex.iUnion_openCell_eq_complex

private lemma Cells.fromCW_weak {X : Type u} [TopologicalSpace X]
    (C : CWComplex (univ : Set X)) {K : Set X}
    (h : ∀ i, IsClosed (K ∩ (Cells.fromCW C).closedPart i)) : IsClosed K :=
  C.closed' K (subset_univ _) fun n i => h ⟨n,i⟩

/- Finite covers of old open cells by new closed cells also cover the old closed cells.
This lets the weak topology test pass from the new closed cells to the original ones. -/
private lemma Cells.closed_of_cover {X : Type u} [TopologicalSpace X] [T2Space X]
    (A A' : Cells X) (i : A.Index) (J : Finset A'.Index)
    (h : A.openPart i ⊆ ⋃ j ∈ J, A'.closedPart j)
    (hcl : closure (A.openPart i) = A.closedPart i) {K : Set X}
    (hK : ∀ j, IsClosed (K ∩ A'.closedPart j)) :
    IsClosed (K ∩ A.closedPart i) := by
  have hclosed : IsClosed (⋃ j ∈ J, A'.closedPart j) :=
    J.finite_toSet.isClosed_biUnion fun j _ => A'.isClosed j
  have hcov : A.closedPart i ⊆ ⋃ j ∈ J, A'.closedPart j := by
    rw [← hcl]
    exact closure_minimal h hclosed
  have he : K ∩ A.closedPart i = ⋃ j ∈ J, (K ∩ A'.closedPart j) ∩ A.closedPart i := by
    ext x
    constructor
    · rintro ⟨hx,hxi⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hxi)
      obtain ⟨hjJ,hxj⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjJ, ⟨⟨hx,hxj⟩,hxi⟩⟩⟩
    · simp only [mem_iUnion, mem_inter_iff]
      rintro ⟨j,_,⟨h,_⟩,hh⟩
      exact ⟨h,hh⟩
  rw [he]
  exact J.finite_toSet.isClosed_biUnion fun j _ => (hK j).inter (A.isClosed i)



/- The closed characteristic disk is replaced by three open cells. The new segment
attaches at the selected boundary point, whose image must already be a vertex. -/
private structure Split {X : Type*} [TopologicalSpace X] {n : ℕ} (f : V (n+1) → X) (x y : X) where
  top : V (n+1) → X
  edge : V 1 → X
  top_cont : ContinuousOn top (D (n+1))
  edge_cont : ContinuousOn edge (D 1)
  top_inj : InjOn top (B (n+1))
  edge_inj : InjOn edge (B 1)
  cover : f '' B (n+1) = ({x} ∪ edge '' B 1) ∪ top '' B (n+1)
  top_disjoint : Disjoint (top '' B (n+1)) ({x} ∪ edge '' B 1)
  edge_disjoint : Disjoint (edge '' B 1) {x}
  edge_boundary : edge '' S 1 ⊆ {x,y}
  top_boundary : top '' S (n+1) ⊆
    f '' S (n+1) ∪ ({x} ∪ (edge '' B 1 ∩ {_z | 0 < n}))

private def splitChar {X : Type*} [TopologicalSpace X] {n : ℕ} {f : V (n+1) → X}
    (hc : ContinuousOn f (D (n+1))) (hi : InjOn f (B (n+1))) {a : V (n+1)}
    (ha : a ∈ B (n+1)) : Split f (f a) (f (pole n)) := by
  let g := f ∘ move a
  have ha' : ‖a‖ < 1 := by simpa using ha
  have hmap : MapsTo (move a) (B (n+1)) (B (n+1)) :=
    fun z hz => mem_ball_zero_iff.mpr ((norm_move_lt_iff ha' _).mpr (mem_ball_zero_iff.mp hz))
  have hg : InjOn g (B (n+1)) :=
    hi.comp (move_bijective ha').1.injOn hmap
  have hgD : ContinuousOn g (D (n+1)) :=
    hc.comp (cont_move a).continuousOn (fun z hz =>
      mem_closedBall_zero_iff.mpr ((norm_move_le_iff ha' _).mpr (mem_closedBall_zero_iff.mp hz)))
  have hz : g 0 = f a := by simp [g, move_zero]
  have hS : EqOn g f (S (n+1)) :=
    fun v hv => congrArg f (move_eq_self a hv)
  have hB : g '' B (n+1) = f '' B (n+1) := by
    rw [show g '' B (n+1) = f '' (move a '' B (n+1)) from (image_image f (move a) _).symm]
    apply congrArg (image f)
    apply subset_antisymm hmap.image_subset
    intro z hz
    obtain ⟨v,rfl⟩ := (move_bijective ha').2 z
    exact ⟨v, mem_ball_zero_iff.mpr ((norm_move_lt_iff ha' _).mp (mem_ball_zero_iff.mp hz)), rfl⟩
  have h0 : (0 : V (n+1)) ∈ B (n+1) := by simp
  have coneD : MapsTo cone (D (n+1)) (D (n+1)) := by
    intro v hv
    have hv' := mem_closedBall_zero_iff.mp hv
    rw [mem_closedBall_zero_iff, norm_cone hv'] -- the closed-ball bound is already weak
    unfold radius
    linarith [(abs_le.mp (head_in_disk hv')).2]
  have rayD : MapsTo (ray n) (D 1) (D (n+1)) := by
    intro v hv
    have hv' := mem_closedBall_zero_iff.mp hv
    rw [mem_closedBall_zero_iff, norm_ray n hv']
    unfold radius
    linarith [(abs_le.mp (head_in_disk hv')).2]
  refine ⟨g ∘ cone, g ∘ ray n, hgD.comp (cont_cone n) coneD,
    hgD.comp (cont_ray n).continuousOn rayD,
    hg.comp (inj_cone n) (fun v hv => (cone_open n hv).1),
    hg.comp (inj_ray n) (fun v hv => (ray_open n hv).1), ?_, ?_, ?_, ?_, ?_⟩
  · have hcov : B (n+1) = ({0} ∪ ray n '' B 1) ∪ cone '' B (n+1) := by
      apply subset_antisymm (cone_ray_cover n)
      exact union_subset (union_subset (singleton_subset_iff.mpr h0)
        (fun z hz => by obtain ⟨v,hv,rfl⟩ := hz; exact (ray_open n hv).1))
        (fun z hz => by obtain ⟨v,hv,rfl⟩ := hz; exact (cone_open n hv).1)
    calc
      f '' B (n+1) = g '' B (n+1) := hB.symm
      _ = g '' (({0} ∪ ray n '' B 1) ∪ cone '' B (n+1)) := congrArg (image g) hcov
      _ = _ := by simp only [image_union, image_singleton, hz, image_image]; rfl
  · apply disjoint_left.mpr
    rintro z ⟨v,hv,rfl⟩ (h | ⟨w,hw,he⟩)
    · have h' : g (cone v) = g 0 := h.trans hz.symm
      exact (cone_open n hv).2 (Or.inl (hg (cone_open n hv).1 h0 h'))
    · have h' : ray n w = cone v := hg (ray_open n hw).1 (cone_open n hv).1 he
      exact (cone_open n hv).2 (Or.inr ⟨w,hw,h'⟩)
  · apply disjoint_left.mpr
    rintro z ⟨v,hv,rfl⟩ h
    have h' : g (ray n v) = g 0 := h.trans hz.symm
    exact (ray_open n hv).2 (hg (ray_open n hv).1 h0 h')
  · rintro z ⟨v,hv,rfl⟩
    rcases ray_sphere n hv with h | h
    · have h' : ray n v = 0 := h
      exact Or.inl (by simp [h', hz])
    · have h' : ray n v = pole n := h
      exact Or.inr (by rw [Function.comp_apply, h', hS (by simpa using norm_pole n)]; rfl)
  · rintro z ⟨v,hv,rfl⟩
    rcases cone_sphere n hv with h | h | ⟨hr,hn⟩
    · exact Or.inl ⟨cone v,h,(hS h).symm⟩
    · have h' : cone v = 0 := h
      exact Or.inr (Or.inl (by simp [h', hz]))
    · obtain ⟨w,hw,he⟩ := hr
      exact Or.inr (Or.inr ⟨⟨w,hw,congrArg g he⟩,hn⟩)


private lemma transported_image {X : Type*} {m n : ℕ} (h : m = n)
    (f : V m → X) (K : ∀ k, Set (V k)) : (h ▸ f) '' K n = f '' K m := by
  subst n
  rfl

private lemma transported_cont {X : Type*} [TopologicalSpace X] {m n : ℕ} (h : m = n)
    (f : V m → X) (hf : ContinuousOn f (D m)) :
    ContinuousOn (h ▸ f : V n → X) (D n) := by
  subst n
  exact hf

private lemma transported_inj {X : Type*} {m n : ℕ} (h : m = n)
    (f : V m → X) (hf : InjOn f (B m)) :
    InjOn (h ▸ f : V n → X) (B n) := by
  subst n
  exact hf

private noncomputable def replacementChar {X : Type u} [TopologicalSpace X]
    (A : Cells X) {n : ℕ} (i : A.Index) (hi : A.dim i = n+1)
    {x y : X} (s : Split (hi ▸ A.char i) x y) :
    (j : A.Index ⊕ Bool) → V (j.elim A.dim Bool.toNat) → X
  | .inl j => by
    classical
    change V (A.dim j) → X
    exact if h : j = i then (congrArg A.dim h |>.trans hi).symm ▸ s.top else A.char j
  | .inr false => fun _ => x
  | .inr true => s.edge

private abbrev replacement {X : Type u} [TopologicalSpace X]
    (A : Cells X) {n : ℕ} (i : A.Index) (hi : A.dim i = n+1)
    {x y : X} (s : Split (hi ▸ A.char i) x y) : Cells X where
  Index := A.Index ⊕ Bool
  dim j := j.elim A.dim Bool.toNat
  char := replacementChar A i hi s
  cont j := by
    classical
    cases j with
    | inl j =>
      simp only [replacementChar]
      split
      · exact transported_cont _ _ s.top_cont
      · exact A.cont j
    | inr b => cases b; exact continuous_const.continuousOn; exact s.edge_cont
  inj j := by
    classical
    cases j with
    | inl j =>
      simp only [replacementChar]
      split
      · exact transported_inj _ _ s.top_inj
      · exact A.inj j
    | inr b =>
      cases b
      · change InjOn (fun _ : V 0 => x) (B 0)
        intro a _ b _ _
        exact Subsingleton.elim a b
      · exact s.edge_inj

private lemma replacement_old_char {X : Type u} [TopologicalSpace X]
    (A : Cells X) {n : ℕ} (i j : A.Index) (hi : A.dim i = n+1)
    {x y : X} (s : Split (hi ▸ A.char i) x y) (hne : j ≠ i) :
    (replacement A i hi s).char (.inl j) = A.char j := by
  simp [replacement, replacementChar, hne]

private lemma replacement_split_img {X : Type u} [TopologicalSpace X]
    (A : Cells X) {n : ℕ} (i : A.Index) (hi : A.dim i = n+1)
    {x y : X} (s : Split (hi ▸ A.char i) x y) (K : ∀ k, Set (V k)) :
    (replacement A i hi s).char (.inl i) '' K (A.dim i) = s.top '' K (n+1) := by
  have hEq : (replacement A i hi s).char (.inl i) =
      (hi.symm ▸ s.top : V (A.dim i) → X) := by
    classical
    change (if h : i = i then
      (((congrArg A.dim h).trans hi).symm ▸ s.top : V (A.dim i) → X) else A.char i) = _
    rw [dif_pos rfl]
  rw [hEq]
  exact transported_image hi.symm s.top K

private lemma insertPoint {X : Type u} [TopologicalSpace X] [T2Space X]
    (A : Cells X) (hd : Pairwise (Disjoint on A.openPart))
    (hl : ∀ j, A.Lower j) (hu : ⋃ j, A.openPart j = univ)
    (hcl : ∀ j, closure (A.openPart j) = A.closedPart j)
    (hweak : ∀ K, (∀ j, IsClosed (K ∩ A.closedPart j)) → IsClosed K)
    {n : ℕ} (i k : A.Index) (hi : A.dim i = n+1) (hk : A.dim k = 0)
    {x y : X} (s : Split (hi ▸ A.char i) x y) (hy : y ∈ A.openPart k) :
    ∃ C : CWComplex (univ : Set X), (∃ j : C.cell 0, C.map 0 j 0 = x) ∧
      ∀ j : A.Index, A.dim j ≠ n+1 →
        ∃ k : C.cell (A.dim j), (C.map (A.dim j) k : V (A.dim j) → X) = A.char j := by
  classical
  let A' := replacement A i hi s
  let top : A'.Index := Sum.inl i
  let vertex : A'.Index := Sum.inr false
  let edge : A'.Index := Sum.inr true
  have htop : A'.openPart top = s.top '' B (n+1) := by
    unfold Cells.openPart
    exact replacement_split_img A i hi s B
  have htopS : A'.boundary top = s.top '' S (n+1) := by
    unfold Cells.boundary
    exact replacement_split_img A i hi s S
  have hv : A'.openPart vertex = {x} := by
    change (fun _ : V 0 => x) '' B 0 = _
    exact (nonempty_ball.mpr zero_lt_one).image_const x
  have he : A'.openPart edge = s.edge '' B 1 := rfl
  have heS : A'.boundary edge = s.edge '' S 1 := rfl
  have hvS : A'.boundary vertex = ∅ := by
    change (fun _ : V 0 => x) '' S 0 = _
    have hz : S 0 = ∅ := by
      ext v
      have hv' : v = 0 := Subsingleton.elim _ _
      change dist v (0 : V 0) = 1 ↔ False
      rw [hv', dist_self]
      norm_num
    rw [hz, image_empty]
  have hn : ∀ j, j ≠ i → A'.openPart (Sum.inl j) = A.openPart j := by
    intro j hj
    exact congrArg (fun f => f '' B _) (replacement_old_char A i j hi s hj)
  have hnS : ∀ j, j ≠ i → A'.boundary (Sum.inl j) = A.boundary j := by
    intro j hj
    exact congrArg (fun f => f '' S _) (replacement_old_char A i j hi s hj)
  have hsplit : A.openPart i = (A'.openPart vertex ∪ A'.openPart edge) ∪ A'.openPart top := by
    rw [hv,he,htop]
    exact (transported_image hi (A.char i) B).symm.trans s.cover
  have hSplitS : A'.boundary top ⊆ A.boundary i ∪
      (A'.openPart vertex ∪ (A'.openPart edge ∩ {z | 0 < n})) := by
    rw [htopS, hv, he]
    simpa only [Cells.boundary, transported_image hi (A.char i) S] using s.top_boundary
  have hki : k ≠ i := by
    intro h
    rw [h, hi] at hk
    omega
  have hpiece : ∀ j : A'.Index, A'.openPart j ⊆ A.openPart (j.elim id fun _ => i) := by
    intro j
    cases j with
    | inr b =>
      change A'.openPart (Sum.inr b) ⊆ A.openPart i
      rw [hsplit]
      cases b
      · exact subset_union_left.trans subset_union_left
      · exact subset_union_right.trans subset_union_left
    | inl j =>
      change A'.openPart (Sum.inl j) ⊆ A.openPart j
      by_cases e : j = i
      · subst j
        rw [hsplit]
        exact subset_union_right
      · rw [hn j e]
  have hDisj : Pairwise (Disjoint on A'.openPart) := by
    intro j l hjl
    cases j with
    | inl j =>
      cases l with
      | inl l =>
        exact (hd (fun e => hjl (congrArg Sum.inl e))).mono (hpiece _) (hpiece _)
      | inr l =>
        by_cases hh : j = i
        · subst j
          cases l
          · change Disjoint (A'.openPart top) (A'.openPart vertex)
            rw [htop,hv]
            exact s.top_disjoint.mono_right subset_union_left
          · change Disjoint (A'.openPart top) (A'.openPart edge)
            rw [htop,he]
            exact s.top_disjoint.mono_right subset_union_right
        · exact (hd hh).mono (hpiece _) (hpiece _)
    | inr j =>
      cases l with
      | inl l =>
        by_cases hh : l = i
        · subst l
          cases j
          · exact ((show Disjoint (A'.openPart top) (A'.openPart vertex ∪ A'.openPart edge) by
              rw [htop, hv, he]; exact s.top_disjoint).mono_right subset_union_left).symm
          · exact ((show Disjoint (A'.openPart top) (A'.openPart vertex ∪ A'.openPart edge) by
              rw [htop, hv, he]; exact s.top_disjoint).mono_right subset_union_right).symm
        · exact (hd (Ne.symm hh)).mono (hpiece _) (hpiece _)
      | inr l =>
        cases j <;> cases l
        · exact (hjl rfl).elim
        · exact (show Disjoint (A'.openPart edge) (A'.openPart vertex) by
            rw [he,hv]; exact s.edge_disjoint).symm
        · exact (show Disjoint (A'.openPart edge) (A'.openPart vertex) by
            rw [he,hv]; exact s.edge_disjoint)
        · exact (hjl rfl).elim
  let repl (j : A.Index) : Finset A'.Index :=
    if j = i then {vertex,edge,top} else {Sum.inl j}
  have hrepl (j : A.Index) : (∀ z ∈ repl j, A'.dim z ≤ A.dim j) ∧
      A.openPart j ⊆ ⋃ z ∈ repl j, A'.openPart z := by
    by_cases e : j = i
    · subst j
      simp only [repl, if_pos rfl, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro z (rfl | rfl | rfl)
        · change 0 ≤ _; omega
        · change 1 ≤ _; omega
        · exact le_rfl
      · rw [hsplit]
        intro z hz
        rcases hz with (hz | hz) | hz
        · exact mem_iUnion.mpr ⟨vertex, mem_iUnion.mpr ⟨Or.inl rfl, hz⟩⟩
        · exact mem_iUnion.mpr ⟨edge, mem_iUnion.mpr ⟨Or.inr (Or.inl rfl),hz⟩⟩
        · exact mem_iUnion.mpr ⟨top, mem_iUnion.mpr ⟨Or.inr (Or.inr rfl),hz⟩⟩
    · rw [show repl j = {Sum.inl j} by simp [repl,e]]
      constructor
      · intro z hz
        obtain rfl := Finset.mem_singleton.mp hz
        exact le_rfl
      · intro z hz
        exact mem_iUnion.mpr ⟨Sum.inl j, mem_iUnion.mpr
          ⟨Finset.mem_singleton_self _, (hn j e).symm ▸ hz⟩⟩
  have hOldLower (j : A.Index) : ∃ J : Finset A'.Index,
      (∀ z ∈ J, A'.dim z < A.dim j) ∧ A.boundary j ⊆ ⋃ z ∈ J, A'.openPart z := by
    obtain ⟨J, hJ, h⟩ := hl j
    refine ⟨J.biUnion repl, ?_, ?_⟩
    · intro z hz
      obtain ⟨l,hl, hz⟩ := Finset.mem_biUnion.mp hz
      exact ((hrepl l).1 z hz).trans_lt (hJ l hl)
    · intro z hz
      obtain ⟨l,hl⟩ := mem_iUnion.mp (h hz)
      obtain ⟨hlJ, hz⟩ := mem_iUnion.mp hl
      obtain ⟨q,hq⟩ := mem_iUnion.mp ((hrepl l).2 hz)
      obtain ⟨hql,hzq⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨Finset.mem_biUnion.mpr ⟨l,hlJ,hql⟩, hzq⟩⟩
  have hLower : ∀ j, A'.Lower j := by
    intro j
    cases j with
    | inr b =>
      cases b
      · change A'.Lower vertex
        exact ⟨∅, by simp, by rw [hvS]; exact empty_subset _⟩
      · change A'.Lower edge
        refine ⟨{vertex, Sum.inl k}, ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro z (rfl | rfl)
          · exact Nat.zero_lt_one
          · change A.dim k < 1
            omega
        · rw [heS]
          intro z hz
          rcases s.edge_boundary hz with hz | hz
          · apply mem_iUnion.mpr
            exact ⟨vertex, mem_iUnion.mpr ⟨by simp, by rwa [hv]⟩⟩
          · have hzy : z = y := hz
            exact mem_iUnion.mpr ⟨Sum.inl k, mem_iUnion.mpr ⟨by simp, by rw [hn _ hki,hzy]; exact hy⟩⟩
    | inl j =>
      by_cases h : j = i
      · subst j
        change A'.Lower top
        obtain ⟨J, hdim,hJ⟩ := hOldLower i
        let J' := insert vertex (if 0 < n then insert edge J else J)
        have hsub : J ⊆ J' := by
          intro j hj
          apply Finset.mem_insert_of_mem
          split <;> simp [hj]
        refine ⟨J', ?_, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · change 0 < A.dim i; omega
          · split at hj
            · rcases Finset.mem_insert.mp hj with rfl | hj
              · change 1 < A.dim i; omega
              · exact hdim _ hj
            · exact hdim _ hj
        · intro z hz
          rcases hSplitS hz with hz | hz | ⟨hz,hn⟩
          · obtain ⟨j,hj⟩ := mem_iUnion.mp (hJ hz)
            obtain ⟨hjJ,hzj⟩ := mem_iUnion.mp hj
            exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hsub hjJ,hzj⟩⟩
          · exact mem_iUnion.mpr ⟨vertex, mem_iUnion.mpr ⟨by simp [J'], hz⟩⟩
          · exact mem_iUnion.mpr ⟨edge, mem_iUnion.mpr ⟨by simp [J', show 0 < n from hn], hz⟩⟩
      · obtain ⟨J, hd,hJ⟩ := hOldLower j
        exact ⟨J, hd, by rwa [hnS _ h]⟩
  have hCover : ⋃ j, A'.openPart j = univ := by
    apply eq_univ_of_forall
    intro z
    have hz : z ∈ ⋃ j, A.openPart j := by rw [hu]; trivial
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    obtain ⟨k,hk⟩ := mem_iUnion.mp ((hrepl j).2 hj)
    exact mem_iUnion.mpr ⟨k, (mem_iUnion.mp hk).2⟩
  have hWeak K (hK : ∀ j, IsClosed (K ∩ A'.closedPart j)) : IsClosed K := by
    apply hweak K
    intro j
    apply Cells.closed_of_cover A A' j (repl j) _ (hcl j) hK
    exact (hrepl j).2.trans (iUnion₂_mono fun z _ => A'.open_subset_closed z)
  let C := A'.asCW hDisj hLower hCover hWeak
  refine ⟨C, ⟨⟨vertex,rfl⟩,rfl⟩, ?_⟩
  intro j hj
  refine ⟨⟨Sum.inl j,rfl⟩, ?_⟩
  exact replacement_old_char A i j hi s (by rintro rfl; exact hj hi)


open scoped unitInterval

private abbrev DiskTime (n : ℕ) := ↥(D n) × unitInterval

private def side {n : ℕ} : Set (DiskTime n) :=
  {z | ‖(z.1 : V n)‖ = 1}

private def bottom {n : ℕ} : Set (DiskTime n) := {z | z.2 = 0}

private def denom {n : ℕ} (z : DiskTime n) : ℝ :=
  max ‖(z.1 : V n)‖ (1 - (z.2 : ℝ)/2)

private lemma denom_pos {n : ℕ} (z : DiskTime n) : 0 < denom z :=
  lt_of_lt_of_le (by linarith [z.2.2.2]) (le_max_right _ _)

private lemma denom_le_one {n : ℕ} (z : DiskTime n) : denom z ≤ 1 :=
  max_le (mem_closedBall_zero_iff.mp z.1.2) (by linarith [z.2.2.1])

/- Project from height two onto the bottom or the side of the unit cylinder. -/
private def retractDisk {n : ℕ} (z : DiskTime n) : DiskTime n :=
  (⟨(denom z)⁻¹ • (z.1 : V n), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (denom_pos z)),
      inv_mul_eq_div, div_le_iff₀ (denom_pos z), one_mul]
    exact le_max_left _ _⟩,
   ⟨2 - (2 - (z.2 : ℝ)) / denom z, by
    have hn := denom_pos z
    have hd := denom_le_one z
    have h₁ : (2 - (z.2 : ℝ)) / denom z ≤ 2 :=
      (div_le_iff₀ hn).mpr (by
        have hh : 1 - (z.2 : ℝ)/2 ≤ denom z := le_max_right _ _
        linarith)
    have h₂ : 2 - (z.2 : ℝ) ≤ (2 - (z.2 : ℝ)) / denom z := by
      apply (le_div_iff₀ hn).mpr
      exact mul_le_of_le_one_right (by linarith [z.2.2.2]) hd
    exact ⟨by linarith,by linarith [z.2.2.2]⟩⟩)

private lemma retractDisk_cont (n : ℕ) : Continuous (@retractDisk n) := by
  have hv : Continuous (fun z : DiskTime n => (z.1 : V n)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun z : DiskTime n => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hd : Continuous (@denom n) := by
    unfold denom
    fun_prop
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact (hd.inv₀ (fun z => (denom_pos z).ne')).smul hv
  · apply Continuous.subtype_mk
    exact continuous_const.sub ((continuous_const.sub ht).div hd (fun z => (denom_pos z).ne'))

private lemma retractDisk_range {n : ℕ} : MapsTo (@retractDisk n) univ (bottom ∪ side) := by
  intro z _
  rcases le_total ‖(z.1 : V n)‖ (1 - (z.2 : ℝ)/2) with h | h
  · left
    change (retractDisk z).2 = 0
    apply Subtype.ext
    change 2 - (2 - (z.2 : ℝ)) / denom z = 0
    have hp := denom_pos z
    rw [denom, max_eq_right h] at hp ⊢
    apply sub_eq_zero.mpr
    apply ((div_eq_iff hp.ne').mpr ?_).symm
    ring
  · right
    change ‖(denom z)⁻¹ • (z.1 : V n)‖ = 1
    have hp := denom_pos z
    rw [denom, max_eq_left h] at hp ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

private lemma retractDisk_fixed {n : ℕ} {z : DiskTime n} (hz : z ∈ bottom ∪ side) :
    retractDisk z = z := by
  have hd : denom z = 1 := by
    apply le_antisymm (denom_le_one z)
    rcases hz with h | h
    · have h' : (z.2 : ℝ) = 0 := congrArg Subtype.val h
      unfold denom
      rw [h',zero_div,sub_zero]
      exact le_max_right _ _
    · unfold denom
      rw [show ‖(z.1 : V n)‖ = 1 from h]
      exact le_max_left _ _
  apply Prod.ext <;> apply Subtype.ext
  · change (denom z)⁻¹ • (z.1 : V n) = z.1
    simp [hd]
  · change 2 - (2 - (z.2 : ℝ)) / denom z = z.2
    simp [hd]

private lemma extendDisk {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    {f : V n → Y} {p : V n → C(unitInterval,Y)}
    (hf : ContinuousOn f (D n)) (hp : ContinuousOn p (S n))
    (h0 : ∀ v, p v 0 = f v) :
    ∃ e : C(D n, C(unitInterval,Y)), (∀ v : D n, e v 0 = f v) ∧
      ∀ (v : D n), (v : V n) ∈ S n → e v = p v := by
  classical
  let g (z : DiskTime n) := if z.2 = 0 then f z.1 else p z.1 z.2
  have hbottom : IsClosed (bottom : Set (DiskTime n)) :=
    isClosed_eq continuous_snd continuous_const
  have hv : Continuous (fun z : DiskTime n => (z.1 : V n)) :=
    continuous_subtype_val.comp continuous_fst
  have hside : IsClosed (side : Set (DiskTime n)) := isClosed_eq hv.norm continuous_const
  have hgb : ContinuousOn g bottom := by
    apply (hf.comp_continuous hv fun z => z.1.2).continuousOn.congr
    exact fun z hz => if_pos hz
  have hgs : ContinuousOn g side := by
    have hpp : ContinuousOn (fun z : DiskTime n => p z.1) side :=
      hp.comp hv.continuousOn (fun z hz => (show _ ∈ S n by simpa [side] using hz))
    have he : Continuous (fun w : C(unitInterval,Y) × unitInterval => w.1 w.2) :=
      continuous_eval
    apply (he.comp_continuousOn (hpp.prodMk continuous_snd.continuousOn)).congr
    intro z _
    by_cases h : z.2 = 0
    · rw [show g z = f z.1 from if_pos h]
      change f z.1 = p z.1 z.2
      rw [h,h0]
    · exact if_neg h
  have hg : Continuous (g ∘ @retractDisk n) :=
    (hgb.union_of_isClosed hgs hbottom hside).comp_continuous (retractDisk_cont n)
      (fun z => retractDisk_range (mem_univ z))
  refine ⟨(⟨_, hg⟩ : C(DiskTime n,Y)).curry, ?_, ?_⟩
  · intro v
    change g (retractDisk (v,0)) = f v
    rw [retractDisk_fixed (Or.inl rfl)]
    exact if_pos rfl
  · intro v hv
    ext t
    change g (retractDisk (v,t)) = p v t
    rw [retractDisk_fixed (Or.inr ((show ‖(v : V n)‖ = 1 by simpa using hv)))]
    by_cases ht : t = 0
    · exact (if_pos ht).trans (by rw [ht,h0])
    · exact if_neg ht

private abbrev skelSub {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] (n : ℕ) :
    RelCWComplex.Subcomplex (D := ∅) (univ : Set X) :=
  RelCWComplex.skeletonLT (D := ∅) univ (n : ℕ∞)

private abbrev skel {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] (n : ℕ) : Set X :=
  (skelSub (X := X) n).carrier

private lemma skel_mono {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    {i j : ℕ} (h : i ≤ j) : (skel i : Set X) ⊆ skel j :=
  RelCWComplex.skeletonLT_mono (ENat.natCast_le_natCast.mpr h)

private lemma closed_skel {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    {n k : ℕ} (h : k < n) (j : cell (univ : Set X) k) : closedCell k j ⊆ (skel n : Set X) :=
  (RelCWComplex.closedCell_subset_skeletonLT k j).trans
    (RelCWComplex.skeletonLT_mono (by exact_mod_cast Nat.succ_le_of_lt h))

private lemma contOnSkel {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [CWComplex (univ : Set X)] {f : X → Y} {n : ℕ}
    (h : ∀ k < n, ∀ j : cell (univ : Set X) k, ContinuousOn (f ∘ map k j) (D k)) :
    ContinuousOn f (skel n : Set X) := by
  let _ : CWComplex (skel n : Set X) := CWComplex.Subcomplex.instCWComplex (skelSub n)
  apply contOn_CW
  intro k j
  change ContinuousOn (f ∘ map k (j.1 : cell (univ : Set X) k)) (D k)
  apply h k _ j.1
  have he : (skelSub (X := X) n).I k =
      {q : cell (univ : Set X) k | (k : ℕ∞) < (n : ℕ∞)} := by
    simp only [skelSub, RelCWComplex.skeletonLT_I]
  have hj := (congrArg (fun U : Set (cell (univ : Set X) k) => j.1 ∈ U) he).mp j.2
  exact ENat.natCast_lt_natCast.mp hj

/- Use the disk extensions on the new open cells and retain the old paths on the
lower skeleton. Each disk boundary agrees with the old extension. -/
private lemma attachPaths {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [CWComplex (univ : Set X)] {f : X → Y} (hf : Continuous f)
    {n : ℕ} {p : X → C(unitInterval,Y)} (hp : ContinuousOn p (skel n : Set X))
    (h0 : ∀ z, p z 0 = f z) :
    ∃ q : X → C(unitInterval,Y), ContinuousOn q (skel (n+1) : Set X) ∧
      EqOn q p (skel n : Set X) ∧ ∀ z, q z 0 = f z := by
  classical
  let U : Set X := univ
  have H (i : cell U n) := extendDisk
    (f := f ∘ map n i) (p := p ∘ map n i)
    (hf.comp_continuousOn (RelCWComplex.continuousOn n i))
    (hp.comp ((RelCWComplex.continuousOn n i).mono sphere_subset_closedBall)
      (fun _ hv => RelCWComplex.cellFrontier_subset_skeletonLT n i ⟨_,hv,rfl⟩))
    (fun _ => h0 _)
  choose e he0 heS using H
  let χ (a : Σ _ : cell U n, B n) : X := map n a.1 a.2
  have hinj : Injective χ := by
    rintro ⟨i,v⟩ ⟨j,w⟩ h
    by_cases hij : i = j
    · subst j
      have hsource := RelCWComplex.source_eq n i
      have hex := (map n i).injOn (by rw [hsource]; exact v.2) (by rw [hsource]; exact w.2) h
      obtain rfl : v = w := Subtype.ext hex
      rfl
    · have hd := RelCWComplex.disjoint_openCell_of_ne (C := U)
        (show (⟨n,i⟩ : Σ k, cell U k) ≠ ⟨n,j⟩ by simpa using hij)
      exact (disjoint_left.mp hd (show χ ⟨i,v⟩ ∈ openCell n i from ⟨_,v.2,rfl⟩)
        (show χ ⟨i,v⟩ ∈ openCell n j from ⟨_,w.2,h.symm⟩)).elim
  let ep (a : Σ _ : cell U n, B n) := e a.1 ⟨a.2,ball_subset_closedBall a.2.2⟩
  let q := χ.extend ep p
  have hqp : EqOn q p (skel n : Set X) := by
    intro x hx
    apply Function.extend_apply'
    rintro ⟨⟨i,v⟩,rfl⟩
    exact disjoint_left.mp
      (RelCWComplex.disjoint_skeletonLT_openCell (C := U) (j := i) le_rfl) hx ⟨_,v.2,rfl⟩
  have hqmap (i : cell U n) (v : D n) : q (map n i v) = e i v := by
    have hv := v.2
    change (v : V n) ∈ closedBall 0 1 at hv
    rw [← sphere_union_ball] at hv
    rcases hv with hv | hv
    · rw [heS i v hv]
      exact hqp (RelCWComplex.cellFrontier_subset_skeletonLT n i ⟨_,hv,rfl⟩)
    · exact hinj.extend_apply ep p ⟨i,⟨v,hv⟩⟩
  refine ⟨q, ?_, hqp, ?_⟩
  · apply contOnSkel
    intro k hk i
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · exact (hp.comp (RelCWComplex.continuousOn k i) (fun v hv => closed_skel h i ⟨v,hv,rfl⟩)).congr
        (fun v hv => hqp (closed_skel h i ⟨v,hv,rfl⟩))
    · apply continuousOn_iff_continuous_domRestrict.mpr
      convert (e i).continuous using 1
      exact funext (hqmap i)
  · intro z
    by_cases hz : ∃ a, χ a = z
    · obtain ⟨⟨i,v⟩,rfl⟩ := hz
      change q (map n i v) 0 = f (map n i v)
      rw [hqmap i ⟨v,ball_subset_closedBall v.2⟩]
      exact he0 i _
    · exact (congrArg (fun u : C(unitInterval,Y) => u 0) (Function.extend_apply' ep p z hz)).trans (h0 z)

private lemma vertexHEP {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [CWComplex (univ : Set X)] {x : X} (i : cell (univ : Set X) 0)
    (hx : map 0 i 0 = x) (f : C(X,Y)) (b : C(unitInterval,Y)) (hb : b 0 = f x) :
    ∃ p : C(X,C(unitInterval,Y)), (∀ z, p z 0 = f z) ∧ p x = b := by
  classical
  let p₀ (z : X) := if z = x then b else ContinuousMap.const unitInterval (f z)
  have h00 (z : X) : p₀ z 0 = f z := by
    by_cases hz : z = x
    · subst z; simpa [p₀] using hb
    · simp [p₀,hz]
  have hp₀ : ContinuousOn p₀ (skel 1 : Set X) := by
    apply contOnSkel
    intro k hk j
    obtain rfl : k = 0 := by omega
    have : p₀ ∘ map 0 j = fun _ => p₀ (map 0 j 0) :=
      funext fun v => congrArg (p₀ ∘ map 0 j) (Subsingleton.elim v 0)
    rw [this]
    exact continuous_const.continuousOn
  let P (n : ℕ) := {p : X → C(unitInterval,Y) //
    ContinuousOn p (skel (n+1) : Set X) ∧ ∀ z, p z 0 = f z}
  let step (n : ℕ) (p : P n) : P (n+1) :=
    let h := attachPaths f.continuous p.2.1 p.2.2
    ⟨h.choose,h.choose_spec.1,h.choose_spec.2.2⟩
  let stages (n : ℕ) : P n := Nat.rec (motive := P) ⟨p₀,hp₀,h00⟩ step n
  have hstep (n : ℕ) : EqOn (stages (n+1)).1 (stages n).1 (skel (n+1) : Set X) :=
    (attachPaths f.continuous (stages n).2.1 (stages n).2.2).choose_spec.2.1
  have hstable {k n : ℕ} (h : k ≤ n) : EqOn (stages n).1 (stages k).1 (skel (k+1) : Set X) := by
    induction n, h using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ n h ih =>
      exact ((hstep n).mono (skel_mono (Nat.succ_le_succ h))).trans ih
  have hex (z : X) : ∃ n, z ∈ (skel (n+1) : Set X) := by
    have hu := CWComplex.union (C := (univ : Set X))
    have hh : z ∈ ⋃ n, ⋃ j : cell (univ : Set X) n, closedCell n j := by rw [hu]; trivial
    obtain ⟨n,hn⟩ := mem_iUnion.mp hh
    obtain ⟨j,hj⟩ := mem_iUnion.mp hn
    exact ⟨n,closed_skel (Nat.lt_succ_self n) j hj⟩
  let p (z : X) := (stages (Nat.find (hex z))).1 z
  have hP (n : ℕ) : EqOn p (stages n).1 (skel (n+1) : Set X) := by
    intro z hz
    exact (hstable (Nat.find_min' (hex z) hz) (Nat.find_spec (hex z))).symm
  have hpc : Continuous p := by
    apply continuousOn_univ.mp
    apply contOn_CW
    intro n j
    have hm : MapsTo (map n j) (D n) (skel (n+1) : Set X) :=
      fun v hv => closed_skel (Nat.lt_succ_self n) j ⟨v,hv,rfl⟩
    exact ((stages n).2.1.comp (RelCWComplex.continuousOn n j) hm).congr (fun _ hv => hP n (hm hv))
  refine ⟨⟨p,hpc⟩, fun z => (stages _).2.2 z, ?_⟩
  apply (hP 0 (closed_skel (by omega) i ?_)).trans (if_pos rfl)
  exact ⟨0, by simp, hx⟩


/- Promote the attaching image first. Strong induction preserves the original
characteristic maps above the dimension in which the promotion takes place. -/
private lemma promote {X : Type u} [TopologicalSpace X] [T2Space X] (n : ℕ) :
    ∀ (C : CWComplex (univ : Set X)) (i : C.cell n) (a : V n), a ∈ B n →
    ∃ C' : CWComplex (univ : Set X),
      (∃ j : C'.cell 0, C'.map 0 j 0 = C.map n i a) ∧
      ∀ m > n, ∀ j : C.cell m, ∃ k : C'.cell m,
        (C'.map m k : V m → X) = C.map m j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro C i a ha
    cases n with
    | zero =>
      have h : a = 0 := Subsingleton.elim _ _
      exact ⟨C, ⟨i,by rw [h]⟩, fun _ _ j => ⟨j,rfl⟩⟩
    | succ n =>
      let A := Cells.fromCW C
      let iA : A.Index := ⟨n+1,i⟩
      let y := C.map (n+1) i (pole n)
      have hy : y ∈ A.boundary iA := by
        refine ⟨pole n, ?_, rfl⟩
        change pole n ∈ sphere (0 : V (n+1)) 1
        simpa using norm_pole n
      obtain ⟨J,hJ,hcov⟩ := Cells.fromCW_lower C iA
      obtain ⟨⟨m,j⟩, hj⟩ := mem_iUnion.mp (hcov hy)
      obtain ⟨hjJ, b, hb, he⟩ := mem_iUnion.mp hj
      have hm : m < n+1 := hJ _ hjJ
      have hby : C.map m j b = y := he
      obtain ⟨C₀,⟨j₀,hj₀⟩,hRet⟩ := ih m hm C j b hb
      obtain ⟨i₀,hEq⟩ := hRet (n+1) hm i
      let A₀ := Cells.fromCW C₀
      let I₀ : A₀.Index := ⟨n+1,i₀⟩
      let J₀ : A₀.Index := ⟨0,j₀⟩
      let s := splitChar (A₀.cont I₀) (A₀.inj I₀) ha
      have hy₀ : C₀.map (n+1) i₀ (pole n) ∈ A₀.openPart J₀ := by
        exact ⟨0, by simp, hj₀.trans (hby.trans (congrFun hEq _).symm)⟩
      have hcl (j : A₀.Index) : closure (A₀.openPart j) = A₀.closedPart j := by
        letI := C₀
        change closure (openCell (C := (univ : Set X)) j.1 j.2) = closedCell (C := (univ : Set X)) j.1 j.2
        exact RelCWComplex.closure_openCell_eq_closedCell (C := (univ : Set X))
      obtain ⟨C',⟨j',hj'⟩,hKeep⟩ := insertPoint A₀
        (Cells.fromCW_disj C₀) (Cells.fromCW_lower C₀) (Cells.fromCW_cover C₀) hcl
        (fun _ => Cells.fromCW_weak C₀) I₀ J₀ rfl rfl s hy₀
      refine ⟨C',⟨j',hj'.trans (congrFun hEq a)⟩,?_⟩
      intro k hk j
      obtain ⟨j₀,hj₀⟩ := hRet k (hm.trans hk) j
      obtain ⟨j',hj'⟩ := hKeep ⟨k,j₀⟩ (ne_of_gt hk)
      exact ⟨j',hj'.trans hj₀⟩

end Mo277303Proof

open OMA.S_mo_277303 in
theorem OMA.solution : type_of% @OMA.S_mo_277303.main := by
  intro X _ _ C x
  let A := Mo277303Proof.Cells.fromCW C
  have hx : x ∈ ⋃ i, A.openPart i := by
    rw [Mo277303Proof.Cells.fromCW_cover C]
    trivial
  obtain ⟨⟨n,i⟩,v,hv,he⟩ := Set.mem_iUnion.mp hx
  obtain ⟨D,⟨j,hj⟩,_⟩ := Mo277303Proof.promote n C i v hv
  have hjx := hj.trans he
  constructor
  · refine ⟨D, ?_⟩
    letI := D
    exact ⟨j,0,by simp,hjx⟩
  · intro Y _ f p hp
    letI := D
    obtain ⟨q,hq,hqx⟩ := Mo277303Proof.vertexHEP j hjx f p hp
    refine ⟨q.uncurry, hq, ?_⟩
    intro t
    exact congrArg (fun a : C(unitInterval,Y) => a t) hqx
