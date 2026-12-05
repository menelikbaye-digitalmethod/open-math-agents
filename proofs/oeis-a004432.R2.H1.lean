import OMAReductions.R_oeis_a004432_R2

-- Credit: @MattGaiser

namespace A004432ShortVectors

open MeasureTheory Module
open scoped ENNReal

abbrev Coordinates := EuclideanSpace ℝ (Fin 4)

/-- The rank-four Minkowski bound needed for quaternion lattices of index p². -/
theorem exists_short_vector (p : ℕ) (hp : 0 < p)
    (L : Submodule ℤ Coordinates) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L = (p : ℝ) ^ 2) :
    ∃ v : L, v ≠ 0 ∧ ‖(v : Coordinates)‖ ^ 2 < 2 * (p : ℝ) := by
  let b := Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hfund := ZLattice.isAddFundamentalDomain b (volume : Measure Coordinates)
  change IsAddFundamentalDomain L F volume at hfund
  have hFfinite : volume F ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hF : volume F = ENNReal.ofReal ((p : ℝ) ^ 2) := by
    rw [← hc, ZLattice.covolume_eq_measure_fundamentalDomain L volume hfund,
      measureReal_def, ENNReal.ofReal_toReal hFfinite]
  let r := Real.sqrt (2 * (p : ℝ))
  let B := Metric.ball (0 : Coordinates) r
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = 2 * (p : ℝ) := Real.sq_sqrt (by positivity)
  have hvol : volume F * 2 ^ finrank ℝ Coordinates < volume B := by
    have hf : finrank ℝ Coordinates = 4 := by simp [Coordinates]
    have hball := InnerProductSpace.volume_ball_of_dim_even (k := 2) (by omega :
      finrank ℝ Coordinates = 2 * 2) (0 : Coordinates) r
    change volume B = _ at hball
    rw [hF, hball, hf, ← ENNReal.ofReal_pow hr]
    have h16 : (2 : ℝ≥0∞) ^ 4 = ENNReal.ofReal 16 := by norm_num
    rw [h16, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
    have hpi : 8 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hnum := mul_lt_mul_of_pos_right hpi (sq_pos_of_pos hpr)
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hrsq]
    norm_num
    nlinarith
  have hsymm : ∀ x ∈ B, -x ∈ B := by
    intro x hx
    simpa [B, Metric.mem_ball, dist_zero_right] using hx
  have : Countable ↥L.toAddSubgroup := by
    change Countable ↥L
    exact b.repr.injective.countable
  obtain ⟨v, hv, hnorm⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L := L.toAddSubgroup) hfund hsymm (convex_ball _ _) hvol
  have hnorm' : ‖(v : Coordinates)‖ < r := by
    simpa only [B, Metric.mem_ball, dist_zero_right] using hnorm
  refine ⟨v, hv, ?_⟩
  rw [← hrsq]
  exact pow_lt_pow_left₀ hnorm' (norm_nonneg _) (by decide)

/-- If squared norms in the lattice are integral multiples of p, the short
vector has squared norm exactly p. -/
theorem exists_vector_of_squared_norm (p : ℕ) (hp : 0 < p)
    (L : Submodule ℤ Coordinates) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L = (p : ℝ) ^ 2)
    (hdiv : ∀ v : L, ∃ k : ℤ, ‖(v : Coordinates)‖ ^ 2 = (p : ℝ) * (k : ℝ)) :
    ∃ v : L, ‖(v : Coordinates)‖ ^ 2 = (p : ℝ) := by
  obtain ⟨v, hv, hlt⟩ := exists_short_vector p hp L hc
  obtain ⟨k, hk⟩ := hdiv v
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hv' : (v : Coordinates) ≠ 0 := fun h => hv (Subtype.ext h)
  have hpos : 0 < ‖(v : Coordinates)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv')
  rw [hk] at hpos hlt
  have hkpos : (0 : ℝ) < (k : ℝ) := pos_of_mul_pos_right hpos hp'.le
  have hklt : (k : ℝ) < 2 := by
    rw [mul_comm (2 : ℝ)] at hlt
    exact (mul_lt_mul_iff_right₀ hp').mp hlt
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hkpos
  have hk2 : k < (2 : ℤ) := by exact_mod_cast hklt
  have hki : k = 1 := by omega
  exact ⟨v, by simpa [hki] using hk⟩

end A004432ShortVectors

open Module Matrix MeasureTheory

namespace A004432Congruence

/-- Rows generate all integer vectors with first two coordinates congruent
to A s + B t and B s - A t for the last two coordinates s,t. -/
private def generators (p A B : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p,0,0,0; 0,p,0,0; A,B,1,0; B,-A,0,1]

private theorem det_generators (p A B : ℝ) :
    (generators p A B).det = p ^ 2 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [Fin.prod_univ_four, generators, pow_two]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬ _ ) hij)

/-- A norm-p integral quaternion in the two prescribed congruence planes.
The scalar and final coordinates are determined modulo p by the middle two. -/
theorem exists_norm_lift (p : ℕ) (hp : 0 < p) (A B : ℤ)
    (hab : (A : ZMod p)^2 + (B : ZMod p)^2 + 1 = 0) :
    ∃ r s t u : ℤ, r^2+s^2+t^2+u^2 = (p : ℤ) ∧
      (r : ZMod p) = (A : ZMod p)*s + (B : ZMod p)*t ∧
      (u : ZMod p) = (B : ZMod p)*s - (A : ZMod p)*t := by
  classical
  let M := generators (p : ℝ) (A : ℝ) (B : ℝ)
  have hd : M.det = (p : ℝ)^2 := det_generators _ _ _
  have hne : M.det ≠ 0 := by rw [hd]; positivity
  let b := basisOfPiSpaceOfLinearIndependent (Matrix.linearIndependent_rows_of_det_ne_zero hne)
  have hb : ⇑b = M.row := coe_basisOfPiSpaceOfLinearIndependent _
  let L := Submodule.span ℤ (Set.range b)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  let LE := ZLattice.comap ℝ L e.toLinearMap
  have hcov : ZLattice.covolume LE = (p : ℝ)^2 := by
    trans ZLattice.covolume L volume
    · exact ZLattice.covolume_comap L volume volume (e := e) (PiLp.volume_preserving_ofLp _)
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume (ZSpan.isAddFundamentalDomain b volume),
      ZSpan.volume_real_fundamentalDomain, hb]
    change |M.det| = _
    simp [hd]
  have integerCoords (v : LE) : ∃ r s t u : ℤ,
      (v : A004432ShortVectors.Coordinates) 0 = (r : ℝ) ∧
      (v : A004432ShortVectors.Coordinates) 1 = (u : ℝ) ∧
      (v : A004432ShortVectors.Coordinates) 2 = (s : ℝ) ∧
      (v : A004432ShortVectors.Coordinates) 3 = (t : ℝ) ∧
      (r : ZMod p) = (A : ZMod p)*s + (B : ZMod p)*t ∧
      (u : ZMod p) = (B : ZMod p)*s - (A : ZMod p)*t := by
    have hmem : e v.val ∈ Submodule.span ℤ (Set.range b) := v.property
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
    rw [hb] at hc
    have hcoords (i : Fin 4) := congrFun hc i
    refine ⟨p*c 0 + A*c 2 + B*c 3, c 2, c 3, p*c 1 + B*c 2 - A*c 3,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hcoords 0
      simp [Fin.sum_univ_four, M, generators, Matrix.row, e] at h
      push_cast
      linarith
    · have h := hcoords 1
      simp [Fin.sum_univ_four, M, generators, Matrix.row, e] at h
      push_cast
      linarith
    · have h := hcoords 2
      simpa [Fin.sum_univ_four, M, generators, Matrix.row, e] using h.symm
    · have h := hcoords 3
      simpa [Fin.sum_univ_four, M, generators, Matrix.row, e] using h.symm
    · simp
    · simp
  have normCoords (v : LE) (r s t u : ℤ)
      (hr : (v : A004432ShortVectors.Coordinates) 0 = (r : ℝ))
      (hu : (v : A004432ShortVectors.Coordinates) 1 = (u : ℝ))
      (hs : (v : A004432ShortVectors.Coordinates) 2 = (s : ℝ))
      (ht : (v : A004432ShortVectors.Coordinates) 3 = (t : ℝ)) :
      ‖(v : A004432ShortVectors.Coordinates)‖^2 =
        ((r^2+s^2+t^2+u^2 : ℤ) : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, hr, hu, hs, ht]
    push_cast
    ring
  have hdiv (v : LE) : ∃ k : ℤ, ‖(v : A004432ShortVectors.Coordinates)‖^2 =
      (p : ℝ) * (k : ℝ) := by
    obtain ⟨r,s,t,u,hr,hu,hs,ht,h₁,h₂⟩ := integerCoords v
    have hz : ((r^2+s^2+t^2+u^2 : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [h₁, h₂]
      linear_combination ((s : ZMod p)^2+(t : ZMod p)^2)*hab
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    refine ⟨k, (normCoords v r s t u hr hu hs ht).trans ?_⟩
    exact_mod_cast hk
  obtain ⟨v,hv⟩ := A004432ShortVectors.exists_vector_of_squared_norm p hp LE hcov hdiv
  obtain ⟨r,s,t,u,hr,hu,hs,ht,h₁,h₂⟩ := integerCoords v
  refine ⟨r,s,t,u, ?_, h₁, h₂⟩
  rw [normCoords v r s t u hr hu hs ht] at hv
  exact_mod_cast hv

end A004432Congruence


namespace OMA.S_oeis_a004432

theorem square_mod_eight (x : ℕ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  have hx : x % 8 < 8 := Nat.mod_lt _ (by decide)
  have he : x^2 % 8 = (x % 8)^2 % 8 := Nat.pow_mod x 2 8
  interval_cases h : x % 8 <;> norm_num [h] at he <;> omega

theorem sum_three_not_seven (n : ℕ) (hsum : IsSumOfThreeSquares n) : n % 8 ≠ 7 := by
  rintro hn
  obtain ⟨a, b, c, rfl⟩ := hsum
  have ha := square_mod_eight a
  have hb := square_mod_eight b
  have hc := square_mod_eight c
  have hm : (a ^ 2 % 8 + b ^ 2 % 8 + c ^ 2 % 8) % 8 =
      (a ^ 2 + b ^ 2 + c ^ 2) % 8 :=
    ((Nat.mod_modEq (a ^ 2) 8).add (Nat.mod_modEq (b ^ 2) 8)).add
      (Nat.mod_modEq (c ^ 2) 8)
  rw [← hm] at hn
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rcases hc with hc | hc | hc <;> norm_num [ha, hb, hc] at hn

end OMA.S_oeis_a004432

namespace A004432Neighbors

open OMA.S_oeis_a004432

set_option maxHeartbeats 4000000 in
/-- Convert three nonzero signed coordinates with distinct magnitudes into the
ordered natural-number representation used by the exact OEIS statement. -/
theorem signed_to_distinct (n : ℕ) (x y z : ℤ)
    (hn : (n : ℤ) = x^2+y^2+z^2)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x.natAbs ≠ y.natAbs) (hxz : x.natAbs ≠ z.natAbs)
    (hyz : y.natAbs ≠ z.natAbs) : IsSumOfThreeDistinctNonzeroSquares n := by
  have ha : 0 < x.natAbs := Int.natAbs_pos.mpr hx
  have hb : 0 < y.natAbs := Int.natAbs_pos.mpr hy
  have hc : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have he : n = x.natAbs^2+y.natAbs^2+z.natAbs^2 := by
    have he' : (n : ℤ) = (x.natAbs : ℤ)^2+(y.natAbs : ℤ)^2+(z.natAbs : ℤ)^2 := by
      simpa [Int.natCast_natAbs, sq_abs] using hn
    exact_mod_cast he'
  rcases lt_or_gt_of_ne hxy with hxy | hyx <;>
    rcases lt_or_gt_of_ne hxz with hxz | hzx <;>
    rcases lt_or_gt_of_ne hyz with hyz | hzy
  all_goals first
  | exact ⟨x.natAbs,y.natAbs,z.natAbs,ha,by omega,by omega,by omega⟩
  | exact ⟨x.natAbs,z.natAbs,y.natAbs,ha,by omega,by omega,by omega⟩
  | exact ⟨y.natAbs,x.natAbs,z.natAbs,hb,by omega,by omega,by omega⟩
  | exact ⟨y.natAbs,z.natAbs,x.natAbs,hb,by omega,by omega,by omega⟩
  | exact ⟨z.natAbs,x.natAbs,y.natAbs,hc,by omega,by omega,by omega⟩
  | exact ⟨z.natAbs,y.natAbs,x.natAbs,hc,by omega,by omega,by omega⟩
  | omega


section
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
/-- For a nonzero norm-zero quaternion in odd characteristic, its
conjugation action on pure quaternions is nonzero. In fact, at least one
of the three diagonal coefficients is nonzero. -/
theorem isotropic_rotation_nonzero (r s t u : K) (h2 : (2 : K) ≠ 0)
    (hn : r^2+s^2+t^2+u^2 = 0)
    (hne : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0 ∨ u ≠ 0) :
    r^2+s^2-t^2-u^2 ≠ 0 ∨ r^2-s^2+t^2-u^2 ≠ 0 ∨
      r^2-s^2-t^2+u^2 ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨h1,h2',h3⟩ := h
  have hr2 : r^2 = 0 := by
    have he : ((2 : K)*2)*r^2 = 0 := by linear_combination hn+h1+h2'+h3
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero h2 h2)
  have hs2 : s^2 = 0 := by
    have he : (2 : K)*s^2 = 0 := by linear_combination hn+h1-2*hr2
    exact (mul_eq_zero.mp he).resolve_left h2
  have ht2 : t^2 = 0 := by
    have he : (2 : K)*t^2 = 0 := by linear_combination hn+h2'-2*hr2
    exact (mul_eq_zero.mp he).resolve_left h2
  have hu2 : u^2 = 0 := by
    have he : (2 : K)*u^2 = 0 := by linear_combination hn+h3-2*hr2
    exact (mul_eq_zero.mp he).resolve_left h2
  have hr : r=0 := (mul_self_eq_zero.mp (by simpa [pow_two] using hr2))
  have hs : s=0 := (mul_self_eq_zero.mp (by simpa [pow_two] using hs2))
  have ht : t=0 := (mul_self_eq_zero.mp (by simpa [pow_two] using ht2))
  have hu : u=0 := (mul_self_eq_zero.mp (by simpa [pow_two] using hu2))
  exact hne.elim (fun h => h hr) (fun h => h.elim (fun h => h hs)
    (fun h => h.elim (fun h => h ht) (fun h => h hu)))

end

structure Vec (R : Type*) where
  x : R
  y : R
  z : R

private theorem Vec.extensional {R : Type*} {v w : Vec R}
    (hx : v.x = w.x) (hy : v.y = w.y) (hz : v.z = w.z) : v = w := by
  cases v
  cases w
  simp_all

set_option maxHeartbeats 4000000 in
instance {R : Type*} [Zero R] : Zero (Vec R) := ⟨⟨0,0,0⟩⟩

@[simp] private theorem zero_x {R} [Zero R] : (0 : Vec R).x = 0 := rfl
@[simp] private theorem zero_y {R} [Zero R] : (0 : Vec R).y = 0 := rfl
@[simp] private theorem zero_z {R} [Zero R] : (0 : Vec R).z = 0 := rfl

set_option maxHeartbeats 4000000 in
private def scale {R} [Mul R] (a : R) (v : Vec R) : Vec R :=
  ⟨a*v.x, a*v.y, a*v.z⟩

set_option maxHeartbeats 4000000 in
private def diff {R} [Sub R] (v w : Vec R) : Vec R :=
  ⟨v.x-w.x, v.y-w.y, v.z-w.z⟩

set_option maxHeartbeats 4000000 in
def dot {R} [CommRing R] (v w : Vec R) : R :=
  v.x*w.x + v.y*w.y + v.z*w.z

set_option maxHeartbeats 4000000 in
def lenSq {R} [CommRing R] (v : Vec R) : R := v.x^2 + v.y^2 + v.z^2

set_option maxHeartbeats 4000000 in
private def cross {R} [CommRing R] (v w : Vec R) : Vec R :=
  ⟨v.y*w.z-v.z*w.y, v.z*w.x-v.x*w.z, v.x*w.y-v.y*w.x⟩

set_option maxHeartbeats 4000000 in
private def cycle {R} (v : Vec R) : Vec R := ⟨v.y,v.z,v.x⟩

set_option maxHeartbeats 4000000 in
def red (p : ℕ) (v : Vec ℤ) : Vec (ZMod p) := ⟨v.x, v.y, v.z⟩

set_option maxHeartbeats 4000000 in
private theorem vec_zero_iff {R} [Zero R] (v : Vec R) :
    v = 0 ↔ v.x = 0 ∧ v.y = 0 ∧ v.z = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨a,b,c⟩
    exact Vec.extensional a b c

@[simp] private theorem scale_zero_left {R} [CommRing R] (v : Vec R) : scale 0 v = 0 := by
  apply Vec.extensional <;> simp [scale] <;> rfl

@[simp] private theorem scale_one_left {R} [CommRing R] (v : Vec R) : scale 1 v = v := by
  apply Vec.extensional <;> simp [scale]

set_option maxHeartbeats 4000000 in
private theorem scale_eq_zero {R} [CommRing R] [IsDomain R] {a : R} {v : Vec R}
    (ha : a ≠ 0) : scale a v = 0 ↔ v = 0 := by
  simp only [vec_zero_iff, scale, mul_eq_zero, ha, false_or]

set_option maxHeartbeats 4000000 in
private theorem diff_zero {R} [CommRing R] {v w : Vec R} :
    diff v w = 0 ↔ v = w := by
  rw [vec_zero_iff]
  simp only [diff, sub_eq_zero]
  constructor
  · rintro ⟨h,k,j⟩
    exact Vec.extensional h k j
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 4000000 in
private theorem dot_comm {R} [CommRing R] (v w : Vec R) : dot v w = dot w v := by
  unfold dot
  ring

set_option maxHeartbeats 4000000 in
private theorem dot_self {R} [CommRing R] (v : Vec R) : dot v v = lenSq v := by
  simp [dot, lenSq, pow_two]

set_option maxHeartbeats 4000000 in
private theorem len_scale {R} [CommRing R] (a : R) (v : Vec R) :
    lenSq (scale a v) = a^2 * lenSq v := by
  unfold lenSq scale
  ring

set_option maxHeartbeats 4000000 in
private theorem dot_scale {R} [CommRing R] (a : R) (v w : Vec R) :
    dot (scale a v) w = a * dot v w := by
  unfold dot scale
  ring

set_option maxHeartbeats 4000000 in
private theorem len_nonneg (v : Vec ℤ) : 0 ≤ lenSq v := by unfold lenSq; positivity

set_option maxHeartbeats 4000000 in
private theorem cross_zero_right {R} [CommRing R] (v : Vec R) : cross v 0 = 0 := by
  apply Vec.extensional <;> change _ * 0 - _ * 0 = 0 <;> ring

set_option maxHeartbeats 4000000 in
private theorem cross_cross {R} [CommRing R] (b v w : Vec R) :
    cross b (cross v w) = diff (scale (dot b w) v) (scale (dot b v) w) := by
  apply Vec.extensional <;> dsimp [cross, diff, scale, dot] <;> ring

set_option maxHeartbeats 4000000 in
private theorem len_cross {R} [CommRing R] (u w : Vec R) :
    lenSq (cross u w) = lenSq u * lenSq w - (dot u w)^2 := by
  dsimp [lenSq, cross, dot]
  ring

@[simp] private theorem red_zero (p : ℕ) : red p 0 = 0 := by
  apply Vec.extensional <;> simp [red]

set_option maxHeartbeats 4000000 in
private theorem red_cross (p : ℕ) (u w : Vec ℤ) :
    red p (cross u w) = cross (red p u) (red p w) := by
  apply Vec.extensional <;> simp [red,cross]

set_option maxHeartbeats 4000000 in
private theorem red_scale (p : ℕ) (a : ℤ) (v : Vec ℤ) :
    red p (scale a v) = scale (a : ZMod p) (red p v) := by
  apply Vec.extensional <;> simp [red,scale]

set_option maxHeartbeats 4000000 in
private theorem red_len (p : ℕ) (v : Vec ℤ) :
    ((lenSq v : ℤ) : ZMod p) = lenSq (red p v) := by simp [red,lenSq]

set_option maxHeartbeats 4000000 in
private theorem red_dot (p : ℕ) (v w : Vec ℤ) :
    ((dot v w : ℤ) : ZMod p) = dot (red p v) (red p w) := by simp [red,dot]

set_option maxHeartbeats 4000000 in
/-- A primitive integral vector is nonzero modulo every prime. -/
def Primitive (v : Vec ℤ) : Prop := ∀ p : ℕ, p.Prime → red p v ≠ 0

set_option maxHeartbeats 4000000 in
private theorem bezout_of_primitive (v : Vec ℤ) (h : Primitive v) :
    ∃ b : Vec ℤ, dot b v = 1 := by
  let g := Int.gcd v.y v.z
  let d := Int.gcd v.x (g : ℤ)
  have hd : d = 1 := by
    by_contra hne
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpd' : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast hpd
    have hx : (p : ℤ) ∣ v.x := hpd'.trans (Int.gcd_dvd_left _ _)
    have hg : (p : ℤ) ∣ (g : ℤ) := hpd'.trans (Int.gcd_dvd_right _ _)
    have hy : (p : ℤ) ∣ v.y := hg.trans (Int.gcd_dvd_left _ _)
    have hz : (p : ℤ) ∣ v.z := hg.trans (Int.gcd_dvd_right _ _)
    apply h p hp
    exact (vec_zero_iff _).mpr ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hy,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz⟩
  let a := Int.gcdA v.x g
  let b := Int.gcdB v.x g
  refine ⟨⟨a, b * Int.gcdA v.y v.z, b * Int.gcdB v.y v.z⟩, ?_⟩
  have h₁ : (d : ℤ) = v.x*a + (g : ℤ)*b := Int.gcd_eq_gcd_ab _ _
  have h₂ : (g : ℤ) = v.y * Int.gcdA v.y v.z + v.z * Int.gcdB v.y v.z :=
    Int.gcd_eq_gcd_ab _ _
  rw [hd] at h₁
  dsimp only [dot]
  linear_combination -h₁ - b*h₂

set_option maxHeartbeats 4000000 in
/-- Two short integral vectors perpendicular to a primitive vector cannot span
a parallelogram of positive area smaller than the length of that vector. -/
theorem short_perpendiculars_parallel (v u w : Vec ℤ) (hpr : Primitive v)
    (hu : dot v u = 0) (hw : dot v w = 0) (hsmall : lenSq u * lenSq w < lenSq v) :
    cross u w = 0 := by
  obtain ⟨b,hb⟩ := bezout_of_primitive v hpr
  let c := cross u w
  have hvc : cross v c = 0 := by
    change cross v (cross u w) = 0
    rw [cross_cross, hu, hw]
    simp [diff_zero]
  have hpar := cross_cross b v c
  rw [hvc, cross_zero_right, hb, scale_one_left] at hpar
  have he : scale (dot b c) v = c := diff_zero.mp hpar.symm
  have hlen : lenSq c < lenSq v := by
    dsimp only [c]
    rw [len_cross]
    linarith [sq_nonneg (dot u w)]
  have hk : dot b c = 0 := by
    by_contra h
    have hpos : 0 < (dot b c)^2 := sq_pos_of_ne_zero h
    have hle := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ (dot b c)^2 by omega) (len_nonneg v)
    have hn := congrArg lenSq he
    rw [len_scale] at hn
    linarith
  change c = 0
  simpa [hk] using he.symm

set_option maxHeartbeats 4000000 in
private theorem isotropic_cross_ne {F} [Field F] (u w : Vec F) (hu : u ≠ 0)
    (hl : lenSq u = 0) (hw : lenSq w ≠ 0) : cross u w ≠ 0 := by
  intro he
  have h := cross_cross w u w
  rw [he, cross_zero_right, dot_self] at h
  have h' := diff_zero.mp h.symm
  have hnorm := congrArg lenSq h'
  rw [len_scale, len_scale, hl, mul_zero] at hnorm
  have hdu : dot w u = 0 := by
    have hh := (mul_eq_zero.mp hnorm.symm).resolve_right hw
    simpa using hh
  rw [hdu, scale_zero_left] at h'
  exact hu ((scale_eq_zero hw).mp h')

set_option maxHeartbeats 4000000 in
private def Wall (w : Vec ℤ) := lenSq w = 1 ∨ lenSq w = 2

set_option maxHeartbeats 4000000 in
private theorem bad_normal (n : ℕ) (v : Vec ℤ) (hn : (n : ℤ) = lenSq v)
    (hbad : ¬IsSumOfThreeDistinctNonzeroSquares n) :
    ∃ w : Vec ℤ, Wall w ∧ dot v w = 0 := by
  by_contra H
  push_neg at H
  have wall (a b c : ℤ) (hw : a^2+b^2+c^2=1 ∨ a^2+b^2+c^2=2) :
      v.x*a+v.y*b+v.z*c ≠ 0 := H ⟨a,b,c⟩ hw
  have abs_ne (a b : ℤ) (he : a ≠ b) (ho : a ≠ -b) : a.natAbs ≠ b.natAbs := by
    intro h
    have hh := congrArg (fun k : ℕ => (k : ℤ)) h
    simp only [Int.natCast_natAbs] at hh
    exact (abs_eq_abs.mp hh).elim he ho
  apply hbad
  apply signed_to_distinct n v.x v.y v.z hn
  · simpa using wall 1 0 0 (by norm_num)
  · simpa using wall 0 1 0 (by norm_num)
  · simpa using wall 0 0 1 (by norm_num)
  · apply abs_ne
    · have h := wall 1 (-1) 0 (by norm_num)
      intro e
      apply h
      rw [e]
      ring
    · have h := wall 1 1 0 (by norm_num)
      intro e
      apply h
      rw [e]
      ring
  · apply abs_ne
    · have h := wall 1 0 (-1) (by norm_num)
      intro e
      apply h
      rw [e]
      ring
    · have h := wall 1 0 1 (by norm_num)
      intro e
      apply h
      rw [e]
      ring
  · apply abs_ne
    · have h := wall 0 1 (-1) (by norm_num)
      intro e
      apply h
      rw [e]
      ring
    · have h := wall 0 1 1 (by norm_num)
      intro e
      apply h
      rw [e]
      ring

set_option maxHeartbeats 4000000 in
private theorem zmod_two_ne {p : ℕ} (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro hz
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

set_option maxHeartbeats 4000000 in
private theorem wall_unit {p : ℕ} [Fact p.Prime] (ho : 2 < p) {w : Vec ℤ}
    (hw : Wall w) : lenSq (red p w) ≠ 0 := by
  rw [← red_len]
  rcases hw with h | h
  · simp [h]
  · simpa [h] using zmod_two_ne ho

set_option maxHeartbeats 4000000 in
/-- An isotropic short normal certifies a strict representation of the same integer. -/
theorem strict_of_short_normal {p n : ℕ} [Fact p.Prime] (ho : 2 < p) (v u : Vec ℤ)
    (hn : (n : ℤ) = lenSq v) (hv : Primitive v) (hperp : dot v u = 0)
    (hu : red p u ≠ 0) (hi : lenSq (red p u) = 0) (hs : 2*lenSq u < lenSq v) :
    IsSumOfThreeDistinctNonzeroSquares n := by
  by_contra hbad
  obtain ⟨w,hw,hwv⟩ := bad_normal n v hn hbad
  have hlt : lenSq u * lenSq w < lenSq v := by
    rcases hw with h|h <;> rw [h] <;> linarith [len_nonneg u]
  have he := short_perpendiculars_parallel v u w hv hperp hwv hlt
  apply isotropic_cross_ne (red p u) (red p w) hu hi (wall_unit ho hw)
  rw [← red_cross, he, red_zero]

set_option maxHeartbeats 4000000 in
/-- The transpose of the integral quaternion conjugation matrix. -/
private def turn {R} [CommRing R] (r s t u : R) (v : Vec R) : Vec R :=
  ⟨(r^2+s^2-t^2-u^2)*v.x + 2*(s*t+r*u)*v.y + 2*(s*u-r*t)*v.z,
   2*(s*t-r*u)*v.x + (r^2-s^2+t^2-u^2)*v.y + 2*(t*u+r*s)*v.z,
   2*(s*u+r*t)*v.x + 2*(t*u-r*s)*v.y + (r^2-s^2-t^2+u^2)*v.z⟩

set_option maxHeartbeats 4000000 in
private theorem turn_dot {R} [CommRing R] (r s t u : R) (v w : Vec R) :
    dot (turn r s t u v) (turn r s t u w) = (r^2+s^2+t^2+u^2)^2 * dot v w := by
  dsimp [dot,turn]
  ring

set_option maxHeartbeats 4000000 in
private theorem unturn {R} [CommRing R] (r s t u : R) (v : Vec R) :
    turn r (-s) (-t) (-u) (turn r s t u v) = scale ((r^2+s^2+t^2+u^2)^2) v := by
  apply Vec.extensional <;> dsimp [turn,scale] <;> ring

@[simp] private theorem turn_zero {R} [CommRing R] (r s t u : R) :
    turn r s t u 0 = 0 := by apply Vec.extensional <;> simp [turn]

set_option maxHeartbeats 4000000 in
private theorem red_turn (p : ℕ) (r s t u : ℤ) (v : Vec ℤ) :
    red p (turn r s t u v) = turn (r : ZMod p) s t u (red p v) := by
  apply Vec.extensional <;> simp [red,turn]

set_option maxHeartbeats 4000000 in
private def lineCoeff {F} [Field F] (A B s t : F) : Vec F :=
  ⟨2*(B*(s^2-t^2)-2*A*s*t), 2*(A*(s^2-t^2)+2*B*s*t), -2*(s^2+t^2)⟩

set_option maxHeartbeats 4000000 in
/-- Modulo the prime, the rotation is the product of a column and a row. -/
private theorem turn_factor {F} [Field F] (A B r s t u : F) (v : Vec F)
    (hab : A^2+B^2+1 = 0) (hr : r = A*s+B*t) (hu : u = B*s-A*t) :
    turn r s t u v = scale (dot ⟨-B,A,1⟩ v) (lineCoeff A B s t) := by
  rw [hr,hu]
  apply Vec.extensional <;> dsimp [turn,scale,dot,lineCoeff]
  · linear_combination ((s^2-t^2)*v.x+2*s*t*v.y)*hab
  · linear_combination (2*s*t*v.x-(s^2-t^2)*v.y)*hab
  · linear_combination ((s^2+t^2)*v.z)*hab

set_option maxHeartbeats 4000000 in
private theorem nonzero_quaternion {p : ℕ} (hp : p.Prime) (r s t u : ℤ)
    (hn : r^2+s^2+t^2+u^2 = (p:ℤ)) :
    (r : ZMod p) ≠ 0 ∨ (s : ZMod p) ≠ 0 ∨ (t : ZMod p) ≠ 0 ∨ (u : ZMod p) ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  obtain ⟨a,ra⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
  obtain ⟨b,sb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
  obtain ⟨c,tc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h3
  obtain ⟨d,ud⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h4
  rw [ra,sb,tc,ud] at hn
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hmul : (p:ℤ) * (p*(a^2+b^2+c^2+d^2)-1) = 0 := by linear_combination hn
  have he := (mul_eq_zero.mp hmul).resolve_left hp0
  have hd : (p:ℤ) ∣ 1 := ⟨a^2+b^2+c^2+d^2, by linarith⟩
  have hd' : p ∣ (1:ℕ) := by exact_mod_cast hd
  exact hp.not_dvd_one hd'

/-- The map has integral coefficients, multiplies inner products by p², is
invertible modulo each other prime, and has kernel l-perp modulo p. -/
private structure Rotation (p : ℕ) (l : Vec (ZMod p)) where
  act : Vec ℤ → Vec ℤ
  inner_eq : ∀ v w, dot (act v) (act w) = (p:ℤ)^2 * dot v w
  kernel_at : ∀ v, red p (act v) = 0 ↔ dot l (red p v) = 0
  away : ∀ q : ℕ, q.Prime → q ≠ p → ∀ v, red q (act v) = 0 → red q v = 0

set_option maxHeartbeats 4000000 in
private theorem len_act {p l} (R : Rotation p l) (v : Vec ℤ) :
    lenSq (R.act v) = (p:ℤ)^2 * lenSq v := by
  simpa only [dot_self] using R.inner_eq v v

set_option maxHeartbeats 4000000 in
private theorem rotation_chart {p : ℕ} [Fact p.Prime] (hp : p.Prime) (ho : 2 < p)
    (A B : ZMod p) (hab : A^2+B^2+1 = 0) : Nonempty (Rotation p ⟨-B,A,1⟩) := by
  obtain ⟨az,ha⟩ := ZMod.intCast_surjective (n := p) A
  obtain ⟨bz,hb⟩ := ZMod.intCast_surjective (n := p) B
  obtain ⟨r,s,t,u,hn,hr,hu⟩ := A004432Congruence.exists_norm_lift p hp.pos az bz
    (by simpa only [ha,hb] using hab)
  rw [ha,hb] at hr hu
  have modnorm (q : ℕ) :
      (r : ZMod q)^2 + (s : ZMod q)^2 + (t : ZMod q)^2 + (u : ZMod q)^2 = (p : ZMod q) := by
    simpa using congrArg (fun i : ℤ => (i : ZMod q)) hn
  let C := lineCoeff A B (s : ZMod p) (t : ZMod p)
  have hC : C ≠ 0 := by
    intro h
    have hz (v : Vec (ZMod p)) : turn (r : ZMod p) s t u v = 0 := by
      rw [turn_factor A B _ _ _ _ v hab hr hu]
      change scale _ C = 0
      rw [h]
      apply Vec.extensional <;> simp [scale]
    have d₁ := congrArg Vec.x (hz ⟨1,0,0⟩)
    have d₂ := congrArg Vec.y (hz ⟨0,1,0⟩)
    have d₃ := congrArg Vec.z (hz ⟨0,0,1⟩)
    simp [turn] at d₁ d₂ d₃
    rcases isotropic_rotation_nonzero (r : ZMod p) s t u (zmod_two_ne ho)
      (by simpa using modnorm p) (nonzero_quaternion hp _ _ _ _ hn) with h₁|h₂|h₃
    · exact h₁ d₁
    · exact h₂ d₂
    · exact h₃ d₃
  refine ⟨⟨turn r s t u, ?_, ?_, ?_⟩⟩
  · intro v w
    rw [turn_dot, hn]
  · intro v
    rw [red_turn, turn_factor A B _ _ _ _ _ hab hr hu]
    constructor
    · intro h
      by_contra hne
      exact hC ((scale_eq_zero hne).mp h)
    · intro h
      rw [h, scale_zero_left]
  · intro q hq hqp v hv
    letI : Fact q.Prime := ⟨hq⟩
    have hpn : (p : ZMod q) ≠ 0 := by
      intro h
      rcases (Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp h) with h|h
      · exact hq.ne_one h
      · exact hqp h
    rw [red_turn] at hv
    have hu' := unturn (r : ZMod q) (s : ZMod q) (t : ZMod q) (u : ZMod q) (red q v)
    rw [hv, turn_zero, modnorm q] at hu'
    exact (scale_eq_zero (pow_ne_zero 2 hpn)).mp hu'.symm

set_option maxHeartbeats 4000000 in
private theorem cycle_dot {F} [CommRing F] (l v : Vec F) :
    dot (cycle l) (cycle v) = dot l v := by dsimp [dot,cycle]; ring

set_option maxHeartbeats 4000000 in
private theorem rotation_uncycle {p l} (R : Rotation p (cycle l)) :
    Nonempty (Rotation p l) := by
  refine ⟨⟨fun v => R.act (cycle v), ?_, ?_, ?_⟩⟩
  · intro v w
    rw [R.inner_eq, cycle_dot]
  · intro v
    rw [R.kernel_at]
    change dot (cycle l) (cycle (red p v)) = 0 ↔ _
    rw [cycle_dot]
  · intro q hq hqp v h
    obtain ⟨h1,h2,h3⟩ := (vec_zero_iff _).mp (R.away q hq hqp (cycle v) h)
    exact (vec_zero_iff _).mpr ⟨h3,h1,h2⟩

set_option maxHeartbeats 4000000 in
private theorem rotation_of_isotropic {p : ℕ} [Fact p.Prime] (hp : p.Prime) (ho : 2 < p)
    (l : Vec (ZMod p)) (hi : lenSq l = 0) (hne : l ≠ 0) : Nonempty (Rotation p l) := by
  have chart (k : Vec (ZMod p)) (h : lenSq k = 0) (hz : k.z ≠ 0) :
      Nonempty (Rotation p k) := by
    let A := k.y/k.z
    let B := -k.x/k.z
    have hab : A^2+B^2+1 = 0 := by
      dsimp [A,B]
      dsimp [lenSq] at h
      field_simp [hz] <;> linear_combination h
    obtain ⟨R⟩ := rotation_chart hp ho A B hab
    have he (v : Vec (ZMod p)) : k.z * dot ⟨-B,A,1⟩ v = dot k v := by
      dsimp [dot,A,B]
      field_simp [hz] <;> ring
    refine ⟨⟨R.act,R.inner_eq,?_,R.away⟩⟩
    intro v
    rw [R.kernel_at, ← he, mul_eq_zero, or_iff_right hz]
  have cy (v : Vec (ZMod p)) : lenSq (cycle v) = lenSq v := by dsimp [lenSq,cycle]; ring
  by_cases hz : l.z ≠ 0
  · exact chart l hi hz
  by_cases hx : l.x ≠ 0
  · obtain ⟨R⟩ := chart (cycle l) ((cy l).trans hi) hx
    exact rotation_uncycle R
  · have hy : l.y ≠ 0 := fun hy => hne ((vec_zero_iff _).mpr ⟨not_ne_iff.mp hx,hy,not_ne_iff.mp hz⟩)
    obtain ⟨R⟩ := chart (cycle (cycle l)) ((cy _).trans ((cy l).trans hi)) hy
    obtain ⟨R'⟩ := rotation_uncycle R
    exact rotation_uncycle R'

set_option maxHeartbeats 4000000 in
private theorem integral_factor {p : ℕ} {v : Vec ℤ} (h : red p v = 0) :
    ∃ b : Vec ℤ, v = scale (p : ℤ) b := by
  obtain ⟨h1,h2,h3⟩ := (vec_zero_iff _).mp h
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h3
  exact ⟨⟨a,b,c⟩, Vec.extensional ha hb hc⟩

set_option maxHeartbeats 4000000 in
private def tangent {F} [Field F] (v w : Vec F) (t : F) : Vec F :=
  let c := cross v w
  ⟨c.x+t*w.x,c.y+t*w.y,c.z+t*w.z⟩

set_option maxHeartbeats 4000000 in
private theorem tangent_len {F} [Field F] (v w : Vec F) (t : F) :
    lenSq (tangent v w t) = (lenSq v + t^2)*lenSq w - (dot v w)^2 := by
  dsimp [lenSq,tangent,cross,dot]
  ring

set_option maxHeartbeats 4000000 in
private theorem tangent_v {F} [Field F] (v w : Vec F) (t : F) :
    dot (tangent v w t) v = t * dot v w := by
  dsimp [dot,tangent,cross]
  ring

set_option maxHeartbeats 4000000 in
private theorem tangent_w {F} [Field F] (v w : Vec F) (t : F) :
    dot (tangent v w t) w = t * lenSq w := by
  dsimp [lenSq,dot,tangent,cross]
  ring

set_option maxHeartbeats 4000000 in
/-- A split prime smaller than half the radius suffices for a primitive
representation, including when its norm has square factors. -/
theorem strict_of_primitive_split {p n : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hs : 4*p^2 < n) (t : ZMod p) (ht : t ≠ 0) (htn : t^2 + (n : ZMod p) = 0)
    (v : Vec ℤ) (hpr : Primitive v) (hn : (n:ℤ) = lenSq v) :
    IsSumOfThreeDistinctNonzeroSquares n := by
  letI : Fact p.Prime := ⟨hp⟩
  by_contra hbad
  obtain ⟨w,hw,hperp⟩ := bad_normal n v hn hbad
  have hnv : lenSq (red p v) = (n : ZMod p) := by rw [← red_len, ← hn]; simp
  have hpv : dot (red p v) (red p w) = 0 := by rw [← red_dot, hperp]; simp
  let l := tangent (red p v) (red p w) t
  have hli : lenSq l = 0 := by
    change lenSq (tangent (red p v) (red p w) t) = 0
    rw [tangent_len, hpv, hnv, add_comm (n : ZMod p) (t^2), htn] <;> simp
  have hlv : dot l (red p v) = 0 := by
    change dot (tangent (red p v) (red p w) t) (red p v) = 0
    rw [tangent_v, hpv, mul_zero]
  have hlw : dot l (red p w) ≠ 0 := by
    change dot (tangent _ _ _) _ ≠ 0
    rw [tangent_w]
    exact mul_ne_zero ht (wall_unit ho hw)
  have hlne : l ≠ 0 := fun h => hlw (by rw [h]; simp [dot])
  obtain ⟨R⟩ := rotation_of_isotropic hp ho l hli hlne
  obtain ⟨y,he⟩ := integral_factor ((R.kernel_at v).mpr hlv)
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hlen : lenSq y = lenSq v := by
    have h := len_act R v
    rw [he, len_scale] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h
  have hpy : Primitive y := by
    intro q hq hy
    by_cases eqp : q = p
    · subst q
      have h : (n : ZMod p) = 0 := by
        rw [← hnv, ← red_len, ← hlen, red_len, hy]
        simp [lenSq]
      exact (pow_ne_zero 2 ht) (by simpa [h] using htn)
    · apply hpr q hq
      apply R.away q hq eqp v
      rw [he, red_scale, hy]
      apply Vec.extensional <;> simp [scale]
  have hpyw : dot y (R.act w) = 0 := by
    have h := R.inner_eq v w
    rw [he, dot_scale, hperp, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hp0
  have hiw : lenSq (red p (R.act w)) = 0 := by
    rw [← red_len, len_act]
    simp
  have hsz : (4:ℤ)*p^2 < (n : ℤ) := by exact_mod_cast hs
  have hshort : 2 * lenSq (R.act w) < lenSq y := by
    rw [len_act, hlen, ← hn]
    rcases hw with h|h <;> rw [h] <;> nlinarith [sq_nonneg (p:ℤ)]
  exact hbad (strict_of_short_normal ho y (R.act w) (hn.trans hlen.symm) hpy hpyw
    (fun h => hlw ((R.kernel_at w).mp h)) hiw hshort)

set_option maxHeartbeats 4000000 in
/-- An isotropic vector pairs nontrivially with any given nonzero vector. -/
private theorem transverse_isotropic {p : ℕ} [Fact p.Prime] (ho : 2 < p)
    (v : Vec (ZMod p)) (hv : v ≠ 0) :
    ∃ l : Vec (ZMod p), lenSq l = 0 ∧ dot l v ≠ 0 := by
  obtain ⟨a,b,hab⟩ := ZMod.sq_add_sq p (-1)
  by_contra H
  push_neg at H
  have orth (x y z : ZMod p) (h : x^2+y^2+z^2=0) :
      x*v.x+y*v.y+z*v.z=0 := H ⟨x,y,z⟩ h
  have h2 := zmod_two_ne ho
  apply hv
  apply (vec_zero_iff _).mpr
  refine ⟨?_,?_,?_⟩
  · have h := orth 1 a b (by linear_combination hab)
    have h' := orth (-1) a b (by linear_combination hab)
    have hc : (2:ZMod p)*v.x=0 := by linear_combination h-h'
    exact (mul_eq_zero.mp hc).resolve_left h2
  · have h := orth a 1 b (by linear_combination hab)
    have h' := orth a (-1) b (by linear_combination hab)
    have hc : (2:ZMod p)*v.y=0 := by linear_combination h-h'
    exact (mul_eq_zero.mp hc).resolve_left h2
  · have h := orth a b 1 (by linear_combination hab)
    have h' := orth a b (-1) (by linear_combination hab)
    have hc : (2:ZMod p)*v.z=0 := by linear_combination h-h'
    exact (mul_eq_zero.mp hc).resolve_left h2

set_option maxHeartbeats 4000000 in
/-- Multiplication by an odd prime square preserves primitive representability. -/
theorem primitive_prime_scale {p : ℕ} (hp : p.Prime) (ho : 2 < p)
    (v : Vec ℤ) (hv : Primitive v) :
    ∃ u : Vec ℤ, Primitive u ∧ lenSq u = (p:ℤ)^2 * lenSq v := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨l,hi,ht⟩ := transverse_isotropic ho (red p v) (hv p hp)
  have hl : l ≠ 0 := fun h => ht (by rw [h]; simp [dot])
  obtain ⟨R⟩ := rotation_of_isotropic hp ho l hi hl
  refine ⟨R.act v, ?_, len_act R v⟩
  intro q hq hzero
  by_cases he : q = p
  · subst q
    exact ht ((R.kernel_at v).mp hzero)
  · exact hv q hq (R.away q hq he v hzero)

set_option maxHeartbeats 4000000 in
private theorem primitive_replace (n : ℕ) :
    0 < n → ¬4 ∣ n → ∀ v : Vec ℤ, (n:ℤ) = lenSq v →
    ∃ u : Vec ℤ, Primitive u ∧ (n:ℤ) = lenSq u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn h4 v hnv
    by_cases hv : Primitive v
    · exact ⟨v,hv,hnv⟩
    unfold Primitive at hv
    push_neg at hv
    obtain ⟨p,hp,hp0⟩ := hv
    obtain ⟨b,he⟩ := integral_factor hp0
    let m := (lenSq b).toNat
    have hm : (m:ℤ) = lenSq b := Int.toNat_of_nonneg (len_nonneg b)
    have hnm : n = p^2*m := by
      rw [he,len_scale,← hm] at hnv
      exact_mod_cast hnv
    have hm0 : 0 < m := by
      by_contra! z
      have : m = 0 := by omega
      simp [this] at hnm
      omega
    have hm4 : ¬4 ∣ m := by
      intro h
      apply h4
      rw [hnm]
      exact dvd_mul_of_dvd_right h (p^2)
    have h2 : 2 < p := by
      have hp2 := hp.two_le
      by_contra! h
      have heq : p=2 := by omega
      apply h4
      exact ⟨m, by simpa [heq] using hnm⟩
    have hmn : m < n := by
      rw [hnm]
      have hle := Nat.pow_le_pow_left hp.two_le 2
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < p^2 by omega) hm0
    obtain ⟨u,hu,hum⟩ := ih m hmn hm0 hm4 b hm
    obtain ⟨w,hw,hwn⟩ := primitive_prime_scale hp h2 u hu
    refine ⟨w, hw, ?_⟩
    rw [hwn, ← hum]
    exact_mod_cast hnm

set_option maxHeartbeats 4000000 in
/-- The split-prime test for every positive four-free represented core. -/
theorem distinct_of_small_split_prime {n p : ℕ} (hn : 0 < n) (h4 : ¬ 4 ∣ n)
    (hsum : IsSumOfThreeSquares n) (hp : p.Prime) (ho : 2 < p) (hs : 4*p^2 < n)
    (t : ZMod p) (ht : t ≠ 0) (htn : t^2 + (n : ZMod p) = 0) :
    IsSumOfThreeDistinctNonzeroSquares n := by
  obtain ⟨a,b,c,hnv⟩ := hsum
  let v : Vec ℤ := ⟨a,b,c⟩
  have hvn : (n:ℤ) = lenSq v := by
    dsimp [lenSq,v]
    exact_mod_cast hnv
  obtain ⟨w,hw,hwn⟩ := primitive_replace n hn h4 v hvn
  exact strict_of_primitive_split hp ho hs t ht htn w hw hwn

end A004432Neighbors


namespace A004432Neighbors

open OMA.S_oeis_a004432

def HasSmallSplit (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 2 < p ∧ 4*p^2 < n ∧
    ∃ t : ZMod p, t ≠ 0 ∧ t^2 + (n : ZMod p) = 0

private structure SieveRow where
  p : ℕ
  depth : ℕ
  mask : ℕ
  deriving DecidableEq

set_option maxHeartbeats 4000000 in
/-- Bit r is clear precisely on the negatives of nonzero squares modulo p. -/
private def rows : List SieveRow :=
  [⟨3,16,3⟩, ⟨5,15,13⟩, ⟨7,15,23⟩,
   ⟨11,14,571⟩, ⟨13,14,2533⟩, ⟨17,13,23785⟩,
   ⟨19,13,199411⟩, ⟨23,13,340831⟩, ⟨29,13,204397837⟩,
   ⟨31,13,303908791⟩, ⟨37,12,41370444133⟩, ⟨41,12,328519579849⟩,
   ⟨43,12,3678700564051⟩, ⟨47,12,4626135339999⟩, ⟨53,12,3697175711994157⟩,
   ⟨59,12,156326468341437115⟩, ⟨61,12,642916798280633797⟩, ⟨67,11,61808106872519771731⟩,
   ⟨71,11,20052041432995567487⟩, ⟨73,11,384875580742593342625⟩, ⟨79,11,89932533647391829339959⟩,
   ⟨83,11,2911111237809585785085595⟩, ⟨89,11,92163013807473543562719433⟩, ⟨97,11,6380052750319376475725948065⟩,
   ⟨101,11,984868415575749434490170416525⟩, ⟨103,11,1760368345969468176824550810519⟩, ⟨107,11,50079290986288516948354744811035⟩,
   ⟨109,11,176014145500707040523653282164037⟩, ⟨113,11,1797644397492755318821822240789609⟩, ⟨127,11,30790515292689894969866990722818747159⟩,
   ⟨131,10,736595995152387833549853625256200223419⟩, ⟨137,10,30179077125861480759279369339831925617769⟩, ⟨139,10,264983527547230301571683161851591864167155⟩,
   ⟨149,10,271771707175801987860979625893642796133580045⟩]

set_option maxHeartbeats 4000000 in
private def Valid (d : SieveRow) : Prop :=
  d.p.Prime ∧ 2 < d.p ∧ 4*d.p^2 < 131072 ∧ 131072 + d.p ≤ d.p*2^d.depth ∧
  ∀ r : Fin d.p, d.mask.testBit r.val = false →
    ∃ t : Fin d.p, 0 < t.val ∧ (t.val^2 + r.val) % d.p = 0

set_option maxHeartbeats 4000000 in
private instance (d : SieveRow) : Decidable (Valid d) := by unfold Valid; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 4000000 in
private theorem rows_cert : rows.all (fun d => decide (Valid d)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem row_valid (d : SieveRow) (hd : d ∈ rows) : Valid d :=
  of_decide_eq_true ((List.all_eq_true.mp rows_cert) d hd)

set_option maxHeartbeats 4000000 in
private theorem split_of_bit {n : ℕ} {d : SieveRow} (h : Valid d)
    (hlt : 4*d.p^2 < n) (hbit : d.mask.testBit (n % d.p) = false) : HasSmallSplit n := by
  obtain ⟨hp,ho,_,_,hr⟩ := h
  obtain ⟨t,ht,he⟩ := hr ⟨n % d.p,Nat.mod_lt _ hp.pos⟩ hbit
  refine ⟨d.p,hp,ho,hlt,(t.val : ZMod d.p),?_,?_⟩
  · intro hz
    exact (not_le_of_gt t.isLt) (Nat.le_of_dvd ht ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  · have hz : ((t.val^2 + n % d.p : ℕ) : ZMod d.p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero he)
    simpa using hz

set_option maxHeartbeats 4000000 in
private def remaining : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1,0,0,0), (2,0,0,0), (3,0,0,0), (5,0,0,0), (6,0,0,0),
   (9,0,0,0), (10,0,0,0), (11,0,0,0), (13,0,0,0), (14,1,2,3),
   (17,0,0,0), (18,0,0,0), (19,0,0,0), (21,1,2,4), (22,0,0,0),
   (25,0,0,0), (26,1,3,4), (27,0,0,0), (29,2,3,4), (30,1,2,5),
   (33,0,0,0), (34,0,0,0), (35,1,3,5), (37,0,0,0), (42,1,4,5),
   (43,0,0,0), (45,2,4,5), (46,1,3,6), (49,2,3,6), (51,0,0,0),
   (54,1,2,7), (57,0,0,0), (58,0,0,0), (61,3,4,6), (66,1,4,7),
   (67,0,0,0), (69,1,2,8), (70,3,5,6), (73,0,0,0), (75,1,5,7),
   (78,2,5,7), (81,1,4,8), (82,0,0,0), (85,0,0,0), (90,1,5,8),
   (91,1,3,9), (93,2,5,8), (94,2,3,9), (97,0,0,0), (99,0,0,0),
   (102,0,0,0), (105,1,2,10), (115,3,5,9), (117,1,4,10), (118,1,6,9),
   (123,0,0,0), (130,0,0,0), (133,4,6,9), (138,1,4,11), (142,5,6,9),
   (145,3,6,10), (147,1,5,11), (150,1,7,10), (153,2,7,10), (157,2,3,12),
   (162,4,5,11), (163,0,0,0), (165,1,8,10), (177,0,0,0), (178,3,5,12),
   (187,0,0,0), (190,3,9,10), (193,0,0,0), (195,1,5,13), (198,2,5,13),
   (205,5,6,12), (210,4,5,13), (217,3,8,12), (225,2,5,14), (235,1,3,15),
   (238,2,3,15), (253,3,10,12), (267,0,0,0), (270,1,10,13), (273,1,4,16),
   (277,4,6,15), (282,1,5,16), (298,3,8,15), (310,2,9,15), (315,1,5,17),
   (322,3,12,13), (330,4,5,17), (333,4,11,14), (337,2,3,18), (345,5,8,16),
   (357,1,10,16), (358,3,5,18), (373,2,12,15), (378,1,4,19), (382,3,7,18),
   (385,4,12,15), (387,1,5,19), (393,2,10,17), (403,3,13,15), (417,1,4,20),
   (427,9,11,15), (435,5,7,19), (438,7,10,17), (442,3,12,17), (445,3,6,20),
   (450,1,7,20), (457,6,14,15), (462,1,10,19), (477,3,12,18), (478,1,6,21),
   (483,1,11,19), (498,4,11,19), (522,1,11,20), (550,1,15,18), (553,2,15,18),
   (555,1,5,23), (562,9,15,16), (595,3,15,19), (597,1,14,20), (603,5,7,23),
   (610,3,5,24), (625,9,12,20), (627,0,0,0), (630,1,2,25), (658,1,9,24),
   (697,0,0,0), (702,1,5,26), (715,3,9,25), (730,8,15,21), (793,6,9,26),
   (795,1,13,25), (837,2,7,28), (858,1,4,29), (918,2,17,25), (925,3,4,30),
   (973,3,8,30), (982,1,9,30), (1038,1,14,29), (1045,1,12,30), (1138,3,20,27),
   (1155,1,23,25), (1170,4,23,25), (1285,6,15,32), (1302,1,25,26), (1365,2,20,31),
   (1422,1,14,35), (1435,9,25,27), (1450,9,12,35), (1467,1,25,29), (1593,7,10,38),
   (1677,8,13,38), (1710,1,22,35), (1890,1,17,40), (1995,1,25,37), (2737,6,10,51),
   (2842,3,23,48), (2893,6,16,51), (2907,1,35,41), (2970,1,37,40), (3003,5,13,53),
   (3315,1,17,55), (4075,5,9,63), (4158,1,26,59), (5377,6,21,70), (5413,2,15,72),
   (7065,7,46,70)]

set_option maxHeartbeats 4000000 in
private def entryOK (d : ℕ × ℕ × ℕ × ℕ) : Prop :=
  d.1 ∈ exceptions ∨
    0 < d.2.1 ∧ d.2.1 < d.2.2.1 ∧ d.2.2.1 < d.2.2.2 ∧
    d.1 = d.2.1^2 + d.2.2.1^2 + d.2.2.2^2

set_option maxHeartbeats 4000000 in
private instance (d) : Decidable (entryOK d) := by unfold entryOK; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem entries_cert : remaining.all (fun d => decide (entryOK d)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem remaining_covered {n : ℕ} (h : n ∈ remaining.map Prod.fst) :
    n ∈ exceptions ∨ IsSumOfThreeDistinctNonzeroSquares n := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
  have h' : entryOK d := of_decide_eq_true ((List.all_eq_true.mp entries_cert) d hd)
  rcases h' with he | hs
  · exact Or.inl he
  · exact Or.inr ⟨d.2.1,d.2.2.1,d.2.2.2,hs⟩

set_option maxHeartbeats 4000000 in
private def hit (n : ℕ) (d : SieveRow) : Bool :=
  decide (4*d.p^2 < n) && !(d.mask.testBit (n % d.p))

set_option maxHeartbeats 4000000 in
private def lowOK (n : ℕ) : Prop :=
  n % 4 = 0 ∨ n % 8 = 7 ∨ rows.any (hit n) = true ∨ n ∈ remaining.map Prod.fst

set_option maxHeartbeats 4000000 in
private instance (n) : Decidable (lowOK n) := by unfold lowOK; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem low_cert (b : Fin 256) :
    ∀ k : Fin 512, lowOK (b.val*512+k.val) := by
  fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem low_coverage {n : ℕ} (hn : n < 131072) (h4 : n%4 ≠ 0) (h7 : n%8 ≠ 7) :
    HasSmallSplit n ∨ n ∈ exceptions ∨ IsSumOfThreeDistinctNonzeroSquares n := by
  have h := low_cert ⟨n/512,by omega⟩ ⟨n%512,Nat.mod_lt _ (by decide)⟩
  change lowOK (n/512*512+n%512) at h
  rw [show n/512*512+n%512=n by omega] at h
  rcases h with h|h|h|h
  · exact (h4 h).elim
  · exact (h7 h).elim
  · obtain ⟨d,hd,hb⟩ := List.any_eq_true.mp h
    have hc : 4*d.p^2 < n ∧ d.mask.testBit (n%d.p) = false := by simpa [hit] using hb
    exact Or.inl (split_of_bit (row_valid d hd) hc.1 hc.2)
  · exact Or.inr (remaining_covered h)

set_option maxHeartbeats 4000000 in
/-- Repeat a p-bit pattern by doubling. Retaining a bit is sufficient for
the sieve soundness argument. -/
private def tile (p mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | k+1 =>
    let old := tile p mask k
    old ||| (old <<< (p*2^k))

set_option maxHeartbeats 4000000 in
private theorem tile_keeps (p mask k i : ℕ) (hi : i < p*2^k)
    (hbit : mask.testBit (i%p) = true) : (tile p mask k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    have hlt : i < p := by simpa using hi
    simpa only [tile,Nat.mod_eq_of_lt hlt] using hbit
  | succ k ih =>
    let t := p*2^k
    have he : p*2^(k+1) = t+t := by dsimp [t]; rw [pow_succ]; ring
    rw [he] at hi
    by_cases hlt : i < t
    · have hx := ih i hlt hbit
      simp [tile, Nat.testBit_or, hx]
    · have hle : t ≤ i := by omega
      have hsub : (i-t)%p = i%p := by
        calc
          _ = ((i-t)+p*2^k)%p := by simp [Nat.add_mod]
          _ = i%p := congrArg (fun a => a%p) (Nat.sub_add_cancel hle)
      have hx := ih (i-t) (by change i-t < t; omega) (by rw [hsub]; exact hbit)
      change ((tile p mask k) ||| (tile p mask k <<< t)).testBit i = true
      simp [Nat.testBit_or, Nat.testBit_shiftLeft, hle, hx]

set_option maxHeartbeats 4000000 in
private def filterBlock (base : ℕ) : List SieveRow → ℕ → ℕ
  | [], bits => bits
  | d::tail, bits =>
    if bits = 0 then 0 else
      filterBlock base tail (bits &&& (tile d.p d.mask d.depth >>> (base%d.p)))

set_option maxHeartbeats 4000000 in
private theorem block_keeps (base k : ℕ) (hb : 131072 ≤ base) (hk : k < 131072)
    (hn : ¬HasSmallSplit (base+k)) :
    ∀ ds : List SieveRow, (∀ d ∈ ds, Valid d) → ∀ bits : ℕ, bits.testBit k = true →
      (filterBlock base ds bits).testBit k = true := by
  intro ds
  induction ds with
  | nil => intro _ bits h; exact h
  | cons d ds ih =>
    intro hv bits hbits
    have hd := hv d (by simp)
    have hsize := hd.2.2.1
    have hwidth := hd.2.2.2.1
    have hmask : d.mask.testBit ((base+k)%d.p) = true := by
      cases he : d.mask.testBit ((base+k)%d.p) with
      | false => exact (hn (split_of_bit hd (by omega) he)).elim
      | true => rfl
    have hmod : (base%d.p+k)%d.p = (base+k)%d.p := by simp [Nat.add_mod]
    have hlt := Nat.mod_lt base hd.1.pos
    have htile := tile_keeps d.p d.mask d.depth (base%d.p + k) (by omega) (by simpa only [hmod] using hmask)
    have hne : bits ≠ 0 := by rintro rfl; simpa using hbits
    rw [filterBlock, if_neg hne]
    apply ih (fun r hr => hv r (by simp [hr]))
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, hbits, htile, Bool.true_and]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 4000000 in
private theorem high_cert (b : Fin 128) :
    ∀ k : Fin 64, b.val*64+k.val = 0 ∨
      filterBlock ((b.val*64+k.val)*131072) rows (2^131072-1) = 0 := by
  fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem high_coverage {n : ℕ} (hl : 131072 ≤ n) (hu : n < 1073741824) :
    HasSmallSplit n := by
  by_contra hn
  let j := n/131072
  let k := n%131072
  have hk : k < 131072 := Nat.mod_lt _ (by decide)
  have hn' : j*131072 + k = n := by dsimp [j,k]; omega
  have hj0 : 0 < j := by dsimp [j]; omega
  have hj : j < 8192 := by dsimp [j]; omega
  have he := high_cert ⟨j/64,by omega⟩ ⟨j%64,Nat.mod_lt _ (by decide)⟩
  change j/64*64+j%64 = 0 ∨ filterBlock ((j/64*64+j%64)*131072) rows (2^131072-1) = 0 at he
  rw [show j/64*64+j%64=j by omega] at he
  have hzero := he.resolve_left (by omega)
  have hb := block_keeps (j*131072) k (by omega) hk (by rwa [hn']) rows row_valid
    (2^131072-1) (by simp [hk])
  simp [hzero] at hb

set_option maxHeartbeats 4000000 in
private theorem strict_of_split {n : ℕ} (hn : 0 < n) (h4 : ¬4 ∣ n)
    (hrep : IsSumOfThreeSquares n) (h : HasSmallSplit n) : IsSumOfThreeDistinctNonzeroSquares n := by
  obtain ⟨p,hp,ho,hs,t,ht,he⟩ := h
  exact distinct_of_small_split_prime hn h4 hrep hp ho hs t ht he

set_option maxHeartbeats 4000000 in
/-- The numerical sieve and quaternion criterion classify every core below 2³⁰. -/
theorem bounded_core_classification {n : ℕ} (hn : 0 < n) (h4 : ¬4 ∣ n)
    (hrep : IsSumOfThreeSquares n) (hu : n < 1073741824)
    (hbad : ¬IsSumOfThreeDistinctNonzeroSquares n) : n ∈ exceptions := by
  by_cases hl : n < 131072
  · rcases low_coverage hl (mt Nat.dvd_of_mod_eq_zero h4) (sum_three_not_seven n hrep) with hs|he|hd
    · exact (hbad (strict_of_split hn h4 hrep hs)).elim
    · exact he
    · exact (hbad hd).elim
  · exact (hbad (strict_of_split hn h4 hrep (high_coverage (by omega) hu))).elim

end A004432Neighbors

namespace A004432RationalDescent

open OMA.S_oeis_a004432

private theorem rounded_remainder (a d : ℤ) (hd : 0 < d) :
    ∃ q r : ℤ, a = d * q + r ∧ 2 * |r| ≤ d := by
  have h := Int.mul_ediv_add_emod a d
  have h0 := Int.emod_nonneg a hd.ne'
  have hlt := Int.emod_lt_of_pos a hd
  by_cases hnear : 2 * (a % d) ≤ d
  · exact ⟨a / d, a % d, by omega, by simpa [abs_of_nonneg h0] using hnear⟩
  · refine ⟨a / d + 1, a % d - d, ?_, ?_⟩
    · rw [mul_add, mul_one]
      omega
    · rw [abs_of_nonpos (by omega : a % d - d ≤ 0)]
      omega

private theorem rounded_square_bound (r d : ℤ) (hd : 0 < d) (hr : 2 * |r| ≤ d) :
    4 * r^2 ≤ d^2 := by
  have h := (sq_le_sq₀ (by positivity : 0 ≤ 2 * |r|) hd.le).mpr hr
  simpa [mul_pow] using h

/-- Rounding the coordinates of an integral-norm rational triple and reflecting
in the rounding error lowers its common denominator unless it is integral. -/
private theorem integral_triple (m : ℕ) (d : ℕ) (hd : 0 < d)
    (a b c : ℤ) (h : a^2 + b^2 + c^2 = (m : ℤ) * (d : ℤ)^2) :
    ∃ x y z : ℤ, (m : ℤ) = x^2 + y^2 + z^2 := by
  induction d using Nat.strong_induction_on generalizing a b c with
  | h d ih =>
    let D : ℤ := d
    have hD : 0 < D := by
      change (0 : ℤ) < (d : ℤ)
      exact_mod_cast hd
    obtain ⟨x, r, ha, hr⟩ := rounded_remainder a D hD
    obtain ⟨y, s, hb, hs⟩ := rounded_remainder b D hD
    obtain ⟨z, t, hc, ht⟩ := rounded_remainder c D hD
    let S := x^2 + y^2 + z^2
    let T := x*r + y*s + z*t
    let C := r^2 + s^2 + t^2
    let e := D * ((m : ℤ) - S) - 2*T
    have hnorm : D^2*S + 2*D*T + C = (m : ℤ)*D^2 := by
      calc
        D^2*S + 2*D*T + C = a^2 + b^2 + c^2 := by
          rw [ha, hb, hc]
          dsimp [S, T, C]
          ring
        _ = (m : ℤ)*D^2 := h
    have hCe : C = D*e := by
      dsimp [e]
      linear_combination hnorm
    have hCnonneg : 0 ≤ C := by dsimp [C]; positivity
    by_cases hzero : C = 0
    · have hzero' : r^2 + s^2 + t^2 = 0 := hzero
      have hr0 : r = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
      have hs0 : s = 0 := by nlinarith [sq_nonneg r, sq_nonneg t]
      have ht0 : t = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
      have hT : T = 0 := by simp [T, hr0, hs0, ht0]
      refine ⟨x, y, z, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 hD.ne')
      simpa [hT, hzero, mul_comm] using hnorm.symm
    · have hCpos : 0 < C := lt_of_le_of_ne hCnonneg (Ne.symm hzero)
      have hC4 : 4*C ≤ 3*D^2 := by
        dsimp [C]
        linarith [rounded_square_bound r D hD hr, rounded_square_bound s D hD hs,
          rounded_square_bound t D hD ht]
      have hClt : C < D^2 := by linarith [sq_pos_of_pos hD]
      have hepos : 0 < e := pos_of_mul_pos_right (hCe ▸ hCpos) hD.le
      have helt : e < D := (mul_lt_mul_iff_right₀ hD).mp (by rwa [← hCe, ← pow_two])
      have heNat : (e.toNat : ℤ) = e := Int.toNat_of_nonneg hepos.le
      have he0 : 0 < e.toNat := by exact_mod_cast (heNat ▸ hepos)
      have heD : e.toNat < d := by
        have : (e.toNat : ℤ) < (d : ℤ) := by rw [heNat]; exact helt
        exact_mod_cast this
      have hrel : 2*T + D*(S-(m : ℤ)) = -e := by dsimp [e]; ring
      have hnext : (e*x+(S-(m : ℤ))*r)^2 + (e*y+(S-(m : ℤ))*s)^2 +
          (e*z+(S-(m : ℤ))*t)^2 = (m : ℤ)*e^2 := by
        calc
          _ = e^2*S + 2*e*(S-(m : ℤ))*T + (S-(m : ℤ))^2*C := by
            dsimp [S, T, C]
            ring
          _ = _ := by
            rw [hCe]
            linear_combination (e*(S-(m : ℤ)))*hrel
      apply ih e.toNat heD he0 (e*x+(S-(m : ℤ))*r) (e*y+(S-(m : ℤ))*s) (e*z+(S-(m : ℤ))*t)
      simpa only [heNat] using hnext

private theorem natAbs_square (n : ℤ) : ((n.natAbs : ℕ) : ℤ)^2 = n^2 := by
  rcases Int.natAbs_eq n with h | h
  · exact congrArg (fun x : ℤ => x^2) h.symm
  · calc
      (n.natAbs : ℤ)^2 = (-(n.natAbs : ℤ))^2 := by ring
      _ = n^2 := congrArg (fun x : ℤ => x^2) h.symm

/-- Dividing a sum of three squares by any nonzero square preserves
three-square representability when the quotient is integral. -/
theorem represented_of_square_mul {d m : ℕ} (hd : 0 < d)
    (h : IsSumOfThreeSquares (d^2 * m)) : IsSumOfThreeSquares m := by
  obtain ⟨a, b, c, h⟩ := h
  have hi : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 = (m : ℤ)*(d : ℤ)^2 := by
    have h' : a^2 + b^2 + c^2 = m*d^2 := by rw [← h, mul_comm]
    exact_mod_cast h'
  obtain ⟨x, y, z, hxyz⟩ := integral_triple m d hd a b c hi
  refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
  have hi' : (m : ℤ) = (x.natAbs : ℤ)^2 + (y.natAbs : ℤ)^2 + (z.natAbs : ℤ)^2 := by
    simpa only [natAbs_square] using hxyz
  exact_mod_cast hi'

end A004432RationalDescent



namespace A004432Neighbors

open OMA.S_oeis_a004432

private theorem scale_distinct (k m : ℕ) (hk : 0 < k)
    (hm : IsSumOfThreeDistinctNonzeroSquares m) :
    IsSumOfThreeDistinctNonzeroSquares (k^2*m) := by
  obtain ⟨a,b,c,ha,hab,hbc,he⟩ := hm
  refine ⟨k*a,k*b,k*c, Nat.mul_pos hk ha, Nat.mul_lt_mul_of_pos_left hab hk,
    Nat.mul_lt_mul_of_pos_left hbc hk, ?_⟩
  rw [he]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- One splitting prime and one strict triple at its square suffice for
every sufficiently large square multiple of each entry. -/
private theorem listed_seed {s : ℕ} (hs : s ∈ exceptions) :
    ∃ p t a b c : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 41 ∧ 0 < t ∧ t < p ∧
      (t^2+s)%p=0 ∧ 0<a ∧ a<b ∧ b<c ∧ p^2*s=a^2+b^2+c^2 := by
  fin_cases hs
  all_goals first
  | exact ⟨13,5,3,4,12,by decide +kernel⟩
  | exact ⟨11,3,1,4,15,by decide +kernel⟩
  | exact ⟨7,2,1,5,11,by decide +kernel⟩
  | exact ⟨3,1,2,4,5,by decide +kernel⟩
  | exact ⟨5,2,1,7,10,by decide +kernel⟩
  | exact ⟨5,1,2,5,14,by decide +kernel⟩
  | exact ⟨7,2,3,9,20,by decide +kernel⟩
  | exact ⟨5,2,1,7,15,by decide +kernel⟩
  | exact ⟨7,1,3,12,22,by decide +kernel⟩
  | exact ⟨3,1,2,7,10,by decide +kernel⟩
  | exact ⟨11,2,3,12,45,by decide +kernel⟩
  | exact ⟨5,1,3,5,21,by decide +kernel⟩
  | exact ⟨13,2,3,30,53,by decide +kernel⟩
  | exact ⟨13,1,7,24,60,by decide +kernel⟩
  | exact ⟨7,1,1,19,31,by decide +kernel⟩
  | exact ⟨7,3,1,4,40,by decide +kernel⟩
  | exact ⟨5,1,3,20,21,by decide +kernel⟩
  | exact ⟨19,1,12,42,107,by decide +kernel⟩
  | exact ⟨11,1,1,21,69,by decide +kernel⟩
  | exact ⟨5,2,1,7,35,by decide +kernel⟩
  | exact ⟨11,3,2,13,82,by decide +kernel⟩
  | exact ⟨31,2,17,132,195,by decide +kernel⟩
  | exact ⟨17,1,3,65,123,by decide +kernel⟩
  | exact ⟨7,2,2,18,57,by decide +kernel⟩
  | exact ⟨7,3,11,36,51,by decide +kernel⟩
  | exact ⟨11,5,6,40,93,by decide +kernel⟩
  | exact ⟨7,1,3,30,62,by decide +kernel⟩
  | exact ⟨5,1,1,25,43,by decide +kernel⟩
  | exact ⟨23,6,2,65,223,by decide +kernel⟩
  | exact ⟨11,3,7,65,103,by decide +kernel⟩
  | exact ⟨23,10,9,33,260,by decide +kernel⟩
  | exact ⟨41,1,15,103,513,by decide +kernel⟩
  | exact ⟨31,3,4,265,316,by decide +kernel⟩
  | exact ⟨7,3,1,51,81,by decide +kernel⟩
  | exact ⟨11,4,4,51,144,by decide +kernel⟩
  | exact ⟨23,3,1,211,311,by decide +kernel⟩
  | exact ⟨13,6,1,221,239,by decide +kernel⟩
  | exact ⟨19,5,12,97,492,by decide +kernel⟩

/-- The same prime works for all square factors of a given listed core.
The cutoff is four times the square of the largest of the 38 chosen primes. -/
theorem strict_large_listed_square {k s : ℕ} (hs : s ∈ exceptions) (hk : 0 < k)
    (hl : 6724 < k^2*s) (h4 : ¬4 ∣ k^2*s) (hr : IsSumOfThreeSquares (k^2*s)) :
    IsSumOfThreeDistinctNonzeroSquares (k^2*s) := by
  obtain ⟨p,t,a,b,c,hp,ho,hp41,ht,htp,hres,ha,hab,hbc,he⟩ := listed_seed hs
  by_cases hpk : p ∣ k
  · obtain ⟨j,hj⟩ := hpk
    have hjpos : 0 < j := by
      by_contra! hz
      have hj0 : j = 0 := by omega
      simp [hj0] at hj
      omega
    rw [show k^2*s=j^2*(p^2*s) by rw [hj]; ring]
    exact scale_distinct j _ hjpos ⟨a,b,c,ha,hab,hbc,he⟩
  letI : Fact p.Prime := ⟨hp⟩
  have htz : (t : ZMod p) ≠ 0 := by
    intro hz
    exact htp.not_ge (Nat.le_of_dvd ht ((ZMod.natCast_eq_zero_iff t p).mp hz))
  have hkz : (k : ZMod p) ≠ 0 := fun e => hpk ((ZMod.natCast_eq_zero_iff k p).mp e)
  have heq : (t : ZMod p)^2+(s : ZMod p)=0 := by
    simpa using (ZMod.natCast_eq_zero_iff (t^2+s) p).mpr (Nat.dvd_of_mod_eq_zero hres)
  have hsz : 4*p^2 < k^2*s := by
    have hh := Nat.pow_le_pow_left hp41 2
    norm_num at hh
    omega
  apply distinct_of_small_split_prime (by omega) h4 hr hp ho hsz
    ((k : ZMod p)*(t : ZMod p)) (mul_ne_zero hkz htz)
  push_cast
  linear_combination (k : ZMod p)^2 * heq

/-- A large counterexample has a squarefree counterexample outside the list
as its squarefree part. -/
theorem large_bad_squarefree_part {n : ℕ} (hl : 6724 < n) (h4 : ¬4 ∣ n)
    (hr : IsSumOfThreeSquares n) (hb : ¬IsSumOfThreeDistinctNonzeroSquares n) :
    ∃ s k : ℕ, 0<s ∧ 0<k ∧ n=k^2*s ∧ Squarefree s ∧
      IsSumOfThreeSquares s ∧ ¬IsSumOfThreeDistinctNonzeroSquares s ∧ s ∉ exceptions := by
  obtain ⟨s,k,hs,hk,he,hsf⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < n by omega)
  subst n
  have hsr := A004432RationalDescent.represented_of_square_mul hk hr
  exact ⟨s,k,hs,hk,rfl,hsf,hsr,fun h => hb (scale_distinct k s hk h),
    fun h => hb (strict_large_listed_square h hk hl h4 hr)⟩

end A004432Neighbors

open OMA.S_oeis_a004432

theorem OMA.solution : OMA.R_oeis_a004432_R2.H1 := by
  intro n hn hfour hr hb
  by_cases small : n < 2 ^ 30
  · exact Or.inl (A004432Neighbors.bounded_core_classification hn hfour hr small hb)
  obtain ⟨s, k, hs, _, he, hsf, hrep, hbad, hout⟩ :=
    A004432Neighbors.large_bad_squarefree_part (by omega) hfour hr hb
  have hsfour : ¬ 4 ∣ s := (Nat.squarefree_iff_prime_squarefree.mp hsf) 2 Nat.prime_two
  have hlarge : 2 ^ 30 ≤ s := by
    by_contra! h
    exact hout (A004432Neighbors.bounded_core_classification hs hsfour hrep h hbad)
  exact Or.inr ⟨s, k, he, hlarge, hsf, hrep, hbad⟩
