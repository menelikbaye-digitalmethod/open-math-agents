import OMAStatements.S_oeis_a351415
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Preorder.Finite

import Mathlib.Tactic.Positivity

namespace OpenMath.A351415

open Filter Topology

open OMA.S_oeis_a351415 (alpha InBeatty Mem Consecutive)

private theorem alpha_pos : 0 < alpha := by
  have hs : (1 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold alpha
  linarith

private theorem alpha_lt : alpha < 1 := by
  have hs : Real.sqrt 5 < (3 : ℝ) :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  unfold alpha
  linarith

private theorem alpha_sq : alpha ^ 2 + alpha = 1 := by
  unfold alpha
  nlinarith [show (Real.sqrt 5) ^ 2 = 5 from Real.sq_sqrt (by norm_num)]

open Set in
/-- The dense golden-ratio rotation on the unit circle returns at arbitrarily
large natural times to every open subinterval of the unit interval. -/
theorem arbitrarily_late_phase (N : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ k : ℕ, N < k ∧ a < Int.fract ((k : ℝ) * alpha) ∧ Int.fract ((k : ℝ) * alpha) < b := by
  have hr : Irrational alpha := by
    simpa [alpha] using (((show Nat.Prime 5 by decide).irrational_sqrt.sub_intCast 1).div_intCast (m := 2) (by decide))
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨m,ham,hmb⟩ := exists_between hab
  let f : ℝ → AddCircle (1 : ℝ) := (↑)
  have hd : DenseRange (fun k : ℤ => k • f alpha) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hr)
  have hc : MapClusterPt (f m) atTop (fun k : ℕ => k • f alpha) :=
    ((mapClusterPt_atTop_nsmul_tfae (f m) (f alpha)).out 0 3).2 (hd _)
  have ho : IsOpen (f '' Ioo a b) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨k,hk,x,hx,he⟩ := frequently_atTop.1
    (hc.frequently (ho.mem_nhds ⟨m,⟨ham,hmb⟩,rfl⟩)) (N+1)
  have hx' : x ∈ Ico 0 (0 + (1 : ℝ)) := ⟨ha.trans hx.1.le,by simpa using hx.2.trans_le hb⟩
  have eq : f (Int.fract ((k : ℝ)*alpha)) = f x := by
    dsimp [f] at *
    rw [AddCircle.coe_fract, ← nsmul_eq_mul, AddCircle.coe_nsmul, he]
  have hfrac : Int.fract ((k : ℝ)*alpha) = x :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico
      ⟨Int.fract_nonneg _, by simpa using Int.fract_lt_one ((k : ℝ)*alpha)⟩ hx').mp eq
  exact ⟨k,hk,by simpa [hfrac] using hx.1,by simpa [hfrac] using hx.2⟩

private theorem alpha_mul_phi : (alpha + 1) * alpha = 1 := by
  nlinarith [alpha_sq]

private theorem phi_mul_alpha : alpha * (alpha + 1) = 1 :=
  mul_comm _ _ |>.trans alpha_mul_phi

private theorem inPhi_iff (alpha_irrational : Irrational alpha) (m : ℤ) (hm : 0 < m) :
    InBeatty (alpha + 1) m ↔ 1 - alpha < Int.fract ((m : ℝ) * alpha) := by
  let z : ℝ := (m : ℝ) * alpha
  let f : ℤ := ⌊z⌋
  have hf0 : (f : ℝ) ≤ z := Int.floor_le _
  have hf1 : z < (f : ℝ) + 1 := Int.lt_floor_add_one _
  have hz : Irrational z := alpha_irrational.intCast_mul hm.ne'
  have phi_pos : 0 < alpha + 1 := by linarith [alpha_pos]
  constructor
  · rintro ⟨i,_,hi⟩
    obtain ⟨hi0,hi1⟩ := Int.floor_eq_iff.mp hi
    have hlow : z ≤ (i : ℝ) := by
      have hh := mul_le_mul_of_nonneg_right hi0 alpha_pos.le
      simpa only [mul_assoc, alpha_mul_phi, mul_one] using hh
    have hhigh : (i : ℝ) < z + alpha := by
      have hh := mul_lt_mul_of_pos_right hi1 alpha_pos
      rw [mul_assoc, alpha_mul_phi, mul_one, add_mul, one_mul] at hh
      exact hh
    have hl : (f : ℝ) < (i : ℝ) :=
      hf0.trans_lt (lt_of_le_of_ne hlow (hz.ne_nat i))
    have hil : f < (i : ℤ) := by exact_mod_cast hl
    have hil' : (f : ℝ) + 1 ≤ (i : ℝ) := by
      exact_mod_cast (show f + 1 ≤ (i : ℤ) by omega)
    change 1 - alpha < z - (f : ℝ)
    linarith
  · intro hh
    change 1 - alpha < z - (f : ℝ) at hh
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hf : 0 ≤ f := Int.floor_nonneg.mpr (mul_nonneg hm'.le alpha_pos.le)
    let i : ℕ := (f + 1).toNat
    have hic : (i : ℝ) = (f : ℝ) + 1 := by
      have hi' := Int.toNat_of_nonneg (show 0 ≤ f + 1 by omega)
      exact_mod_cast hi'
    have hip : 0 < i := by
      have hh' : (0 : ℝ) < i := by rw [hic]; exact_mod_cast (show 0 < f + 1 by omega)
      exact_mod_cast hh'
    refine ⟨i,hip,Int.floor_eq_iff.mpr ⟨?_,?_⟩⟩
    · have hlow : z ≤ (i : ℝ) := by rw [hic]; exact hf1.le
      have hz' := mul_le_mul_of_nonneg_right hlow phi_pos.le
      simpa only [z, mul_assoc, phi_mul_alpha, mul_one] using hz'
    · have hhigh : (i : ℝ) < z + alpha := by rw [hic]; linarith
      have hz' := mul_lt_mul_of_pos_right hhigh phi_pos
      simpa only [z, add_mul, mul_assoc, phi_mul_alpha, mul_one] using hz'


private noncomputable def root := Real.sqrt 5
private noncomputable def b := root / 5
private noncomputable def a := (1 - b) / 2

private theorem root_sq : root ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private theorem root_lo : (2236 / 1000 : ℝ) < root :=
  Real.lt_sqrt_of_sq_lt (by norm_num)
private theorem root_hi : root < (2237 / 1000 : ℝ) :=
  (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

private theorem root_irr : Irrational root := by
  simpa [root] using (show Nat.Prime 5 by decide).irrational_sqrt

private theorem alpha_irr : Irrational alpha := by
  simpa [alpha, root] using (root_irr.sub_intCast 1).div_intCast (m := 2) (by decide)

private theorem frac_as {x : ℝ} {q : ℤ} (hl : (q : ℝ) ≤ x) (hu : x < (q : ℝ) + 1) :
    Int.fract x = x - (q : ℝ) := by
  unfold Int.fract
  rw [Int.floor_eq_iff.mpr ⟨hl, hu⟩]

private theorem root_slope_pos : 0 < root / 2 := by linarith [root_lo]
private theorem root_slope_times_b : root / 2 * b = 1 / 2 := by
  unfold b
  nlinarith [root_sq]

private theorem root_slope_times_two_b : root / 2 * (2 * b) = 1 := by
  linear_combination 2 * root_slope_times_b

private theorem root_slope_times_one_sub_b : root / 2 * (1 - b) = alpha := by
  change root / 2 * (1 - b) = (root - 1) / 2
  linear_combination -root_slope_times_b

private theorem root_slope_times_one_sub_two_b : root / 2 * (1 - 2 * b) = alpha - 1 / 2 := by
  change root / 2 * (1 - 2 * b) = (root - 1) / 2 - 1 / 2
  linear_combination -2 * root_slope_times_b

private theorem positive_fraction_even {y : ℝ} (hy : 0 < y) (hy' : y < 1) (hb : y ≠ 2 * b) :
    1 - alpha < Int.fract (-(root / 2 * y)) ↔ y < 1 - b ∨ 2 * b < y := by
  have halpha : alpha = (root - 1) / 2 := rfl
  by_cases hsmall : y < 2 * b
  · have hlow := mul_pos root_slope_pos hy
    have hhigh := mul_lt_mul_of_pos_left hsmall root_slope_pos
    rw [root_slope_times_two_b] at hhigh
    rw [frac_as (q := -1) (by norm_num; linarith) (by norm_num; linarith)]
    norm_num
    have he : y < 1 - b ↔ root / 2 * y < alpha := by
      rw [← root_slope_times_one_sub_b]
      exact ⟨fun hl => mul_lt_mul_of_pos_left hl root_slope_pos,
        fun hl => lt_of_mul_lt_mul_left hl root_slope_pos.le⟩
    constructor
    · intro h
      exact Or.inl (he.mpr (by linarith only [h]))
    · rintro (h | h)
      · linarith only [he.mp h]
      · linarith only [h, hsmall]
  · have hlarge : 2*b < y := lt_of_le_of_ne (le_of_not_gt hsmall) (Ne.symm hb)
    have hlow := mul_lt_mul_of_pos_left hlarge root_slope_pos
    have hhigh := mul_lt_mul_of_pos_left hy' root_slope_pos
    rw [root_slope_times_two_b] at hlow
    rw [mul_one] at hhigh
    rw [frac_as (q := -2) (by norm_num; linarith [root_hi]) (by norm_num; linarith)]
    norm_num
    constructor
    · intro _
      exact Or.inr hlarge
    · intro _
      linarith [hhigh, halpha]

private theorem positive_fraction_odd {y : ℝ} (hy : 0 < y) (hy' : y < 1) (hb : y ≠ b) :
    1 - alpha < Int.fract (-(root / 2 * y) - 1 / 2) ↔ y < 1 - 2 * b ∨ b < y := by
  have halpha : alpha = (root - 1) / 2 := rfl
  by_cases hsmall : y < b
  · have hlow := mul_pos root_slope_pos hy
    have hhigh := mul_lt_mul_of_pos_left hsmall root_slope_pos
    rw [root_slope_times_b] at hhigh
    rw [frac_as (q := -1) (by norm_num; linarith) (by norm_num; linarith)]
    norm_num
    have he : y < 1 - 2 * b ↔ root / 2 * y < alpha - 1/2 := by
      rw [← root_slope_times_one_sub_two_b]
      exact ⟨fun hl => mul_lt_mul_of_pos_left hl root_slope_pos,
        fun hl => lt_of_mul_lt_mul_left hl root_slope_pos.le⟩
    constructor
    · intro h
      exact Or.inl (he.mpr (by linarith only [h]))
    · rintro (h | h)
      · linarith only [he.mp h]
      · linarith only [h, hsmall]
  · have hlarge : b < y := lt_of_le_of_ne (le_of_not_gt hsmall) (Ne.symm hb)
    have hlow := mul_lt_mul_of_pos_left hlarge root_slope_pos
    have hhigh := mul_lt_mul_of_pos_left hy' root_slope_pos
    rw [root_slope_times_b] at hlow
    rw [mul_one] at hhigh
    rw [frac_as (q := -2) (by norm_num; linarith [root_hi]) (by norm_num; linarith)]
    norm_num
    constructor
    · intro _
      exact Or.inr hlarge
    · intro _
      linarith [hhigh, halpha]


private def Arc (t : ℝ) : Prop := t < a ∨ (b < t ∧ t < 1 - b) ∨ 1 - a < t
private noncomputable def phase (k : ℕ) : ℝ := Int.fract ((k : ℝ) * alpha)
private noncomputable def v (k : ℕ) : ℤ := ⌊(k : ℝ) * root⌋

private theorem unreach (k : ℕ) (hk : 0 < k) (r c : ℚ) (hc : c < 1/2) :
    phase k ≠ (r : ℝ) + (c : ℝ) * root := by
  intro he
  let f : ℤ := ⌊(k : ℝ) * alpha⌋
  have hkc : (1 : ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hden : (k : ℚ)/2 - c ≠ 0 := by linarith
  have hden' : (k : ℝ)/2 - (c : ℝ) ≠ 0 := by
    have hcast : (((k : ℚ)/2-c : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hden
    push_cast at hcast
    exact hcast
  apply root_irr.ne_rat ((r + (f : ℚ) + (k : ℚ)/2) / ((k : ℚ)/2 - c))
  change (k : ℝ) * ((root - 1)/2) - (f : ℝ) = (r : ℝ) + (c : ℝ) * root at he
  push_cast
  rw [eq_div_iff hden']
  linarith only [he]

private theorem arc_iff (k : ℕ) (hk : 0 < k) : Mem (v k) ↔ Arc (phase k) := by
  have hva : InBeatty (Real.sqrt 5) (v k) := ⟨k, hk, rfl⟩
  have km : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hv : 0 < v k := by
    apply (show (1 : ℤ) ≤ v k → 0 < v k by omega)
    apply Int.le_floor.mpr
    have hm := mul_le_mul_of_nonneg_right km (by linarith [root_lo] : 0 ≤ root)
    norm_num at hm ⊢
    linarith [root_lo]
  rw [Mem, and_iff_left hva, inPhi_iff alpha_irr _ hv]
  let t := phase k
  let y := Int.fract ((k : ℝ) * root)
  let f : ℤ := ⌊(k : ℝ) * alpha⌋
  let p : ℤ := ⌊2 * t⌋
  have hpos : (k : ℝ) * root = (v k : ℝ) + y := by
    change (k : ℝ)*root = (v k : ℝ) + ((k : ℝ)*root - (v k : ℝ))
    ring
  have hcoords : (k : ℝ) * root = 2 * t + (((2 * f + (k : ℤ)) : ℤ) : ℝ) := by
    have htf : t = (k : ℝ)*alpha - (f : ℝ) := rfl
    rw [htf, show alpha = (root - 1)/2 from rfl]
    push_cast
    ring
  have hV : v k = 2 * f + (k : ℤ) + p := by
    change ⌊(k : ℝ) * root⌋ = _
    rw [hcoords, Int.floor_add_intCast]
    change p + (2*f + (k : ℤ)) = _
    omega
  have hyt : y = 2 * t - (p : ℝ) := by
    change (k : ℝ) * root - (v k : ℝ) = _
    rw [hcoords, hV]
    push_cast
    ring
  have hQ : (v k : ℝ) * alpha = (5 * (k : ℝ) - (v k : ℝ)) / 2 - root/2*y := by
    change (v k : ℝ) * ((root-1)/2) = _
    linear_combination ((k : ℝ)/2) * root_sq - (root/2) * hpos
  have hPhase : Int.fract ((v k : ℝ) * alpha) =
      Int.fract (-(root/2*y) - (p : ℝ)/2) := by
    have he : (v k : ℝ) * alpha = -(root/2*y) - (p : ℝ)/2 + (((2*(k : ℤ)-f) : ℤ) : ℝ) := by
      rw [hQ, hV]
      push_cast
      ring
    rw [he, Int.fract_add_intCast]
  have hy0 : 0 < y := by
    have hn : 0 ≤ y := Int.fract_nonneg _
    by_contra! hy
    exact (root_irr.natCast_mul hk.ne').ne_int (v k) (by linarith only [hn, hy, hpos])
  have hy1 : y < 1 := Int.fract_lt_one _
  have htl : 0 ≤ t := Int.fract_nonneg _
  have htu : t < 1 := Int.fract_lt_one _
  have hp0 : 0 ≤ p := Int.floor_nonneg.mpr (by linarith)
  have hp1 : p < 2 := by
    have h : (p : ℝ) < 2 := lt_of_le_of_lt (Int.floor_le _) (by linarith)
    exact_mod_cast h
  have hb0 : (0 : ℝ) < b := by unfold b; linarith [root_lo]
  have hb1 : b < 1/2 := by unfold b; linarith [root_hi]
  have ha0 : a = (1 - b)/2 := rfl
  rw [hPhase]
  have hp : p = 0 ∨ p = 1 := by omega
  rcases hp with hp | hp
  · rw [hp] at hyt ⊢
    norm_num at hyt ⊢
    have hyt0 : y ≠ 2 * b := by
      intro hh
      apply unreach k hk 0 (1/5) (by norm_num)
      change t = ((0 : ℚ) : ℝ) + (((1/5 : ℚ)) : ℝ) * root
      unfold b at hh
      push_cast
      linarith only [hh, hyt]
    rw [positive_fraction_even hy0 hy1 hyt0]
    have ht1 : t < 1/2 := by linarith only [hyt, hy1]
    unfold Arc
    constructor
    · rintro (h | h)
      · exact Or.inl (by linarith only [h, hyt, ha0])
      · exact Or.inr (Or.inl ⟨by linarith only [h, hyt], by linarith only [ht1, hb1]⟩)
    · rintro (h | ⟨hl,_⟩ | h)
      · exact Or.inl (by linarith only [h, hyt, ha0])
      · exact Or.inr (by linarith only [hl, hyt])
      · exfalso
        linarith only [h, ht1, ha0, hb0]
  · rw [hp] at hyt ⊢
    norm_num at hyt ⊢
    have hyt0 : y ≠ b := by
      intro hh
      apply unreach k hk (1/2) (1/10) (by norm_num)
      change t = (((1/2 : ℚ)) : ℝ) + (((1/10 : ℚ)) : ℝ) * root
      unfold b at hh
      push_cast
      linarith only [hh, hyt]
    rw [positive_fraction_odd hy0 hy1 hyt0]
    have ht0 : 1/2 < t := by linarith only [hyt, hy0]
    unfold Arc
    constructor
    · rintro (h | h)
      · exact Or.inr (Or.inl ⟨by linarith only [ht0, hb1], by linarith only [h, hyt]⟩)
      · exact Or.inr (Or.inr (by linarith only [h, hyt, ha0]))
    · rintro (h | ⟨_,hu⟩ | h)
      · exfalso
        linarith only [h, ht0, ha0, hb0]
      · exact Or.inl (by linarith only [hu, hyt])
      · exact Or.inr (by linarith only [h, hyt, ha0])


private theorem phase_bounds (k : ℕ) : 0 ≤ phase k ∧ phase k < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private theorem phase_step (k d : ℕ) :
    phase (k + d) = Int.fract (phase k + (d : ℝ) * alpha) := by
  let f : ℤ := ⌊(k : ℝ) * alpha⌋
  have hf : (k : ℝ) * alpha = phase k + (f : ℝ) := by
    change (k : ℝ)*alpha = ((k : ℝ)*alpha - (f : ℝ)) + (f : ℝ)
    ring
  change Int.fract (((k+d : ℕ) : ℝ) * alpha) = _
  rw [Nat.cast_add, add_mul, hf, add_right_comm, Int.fract_add_intCast]

private theorem root_phase (k : ℕ) :
    Int.fract ((k : ℝ) * root) = Int.fract (2 * phase k) := by
  let f : ℤ := ⌊(k : ℝ) * alpha⌋
  have hcoords : (k : ℝ) * root = 2 * phase k + (((2 * f + (k : ℤ)) : ℤ) : ℝ) := by
    have hphase : phase k = (k : ℝ)*alpha - (f : ℝ) := rfl
    rw [hphase, show alpha = (root - 1)/2 from rfl]
    push_cast
    ring
  rw [hcoords, Int.fract_add_intCast]

private theorem jump (k d : ℕ) :
    v (k+d) - v k = ⌊Int.fract (2 * phase k) + (d : ℝ)*root⌋ := by
  have hx : (k : ℝ)*root = Int.fract ((k : ℝ)*root) + (v k : ℝ) := by
    change (k : ℝ)*root = ((k : ℝ)*root - (v k : ℝ)) + (v k : ℝ)
    ring
  change ⌊((k+d : ℕ):ℝ) * root⌋ - v k = _
  rw [Nat.cast_add, add_mul, hx, add_right_comm, Int.floor_add_intCast, root_phase]
  omega

private theorem v_mono : StrictMono v := by
  intro i j hij
  have hij' : (i : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast (show i+1≤j by omega)
  have hmul := mul_le_mul_of_nonneg_right hij' (by linarith [root_lo] : 0 ≤ root)
  have hi : (v i : ℝ) ≤ (i : ℝ)*root := Int.floor_le _
  have h : ((v i + 1 : ℤ):ℝ) ≤ (j : ℝ)*root := by
    push_cast
    linarith [root_lo]
  have hh : v i + 1 ≤ v j := Int.le_floor.mpr h
  omega

/-- The three components of the return arc are partitioned at the inverse
images of their endpoints. Each cell specifies a delay and its integer winding
number; the linear inequalities check the translated cell lands in the arc. -/
private theorem one_small_return (k : ℕ) (hk : 0 < k) (hA : Arc (phase k)) :
    ∃ d : ℕ, (1 ≤ d ∧ d ≤ 3) ∧ Arc (phase (k+d)) ∧ (d=3 → phase k < 1-2*b) := by
  let t := phase k
  have low : 0 ≤ t := (phase_bounds k).1
  have high : t < 1 := (phase_bounds k).2
  have c1 := unreach k hk (5/2) (-11/10) (by norm_num)
  have c2 := unreach k hk 1 (-2/5) (by norm_num)
  have c3 := unreach k hk (3/2) (-3/10) (by norm_num)
  have c4 := unreach k hk (5/2) (-7/10) (by norm_num)
  change Arc t at hA
  change t ≠ _ at c1 c2 c3 c4
  push_cast at c1 c2 c3 c4
  have lo := root_lo
  have hi := root_hi
  let hit (d : ℕ) (q : ℤ) : Prop :=
    (1 ≤ d ∧ d ≤ 3) ∧ (q : ℝ) ≤ t+d*alpha ∧ t+d*alpha < q+1 ∧
      Arc (t+d*alpha-q) ∧ (d=3 → t < 1-2*b)
  suffices cover : ∃ d q, hit d q by
    obtain ⟨d,q,hd,hq,hq',arc,short⟩ := cover
    refine ⟨d, hd, ?_, short⟩
    rw [phase_step, frac_as hq hq']
    exact arc
  let shift : ℕ × ℤ :=
    if t < a then
      if t < 5/2-11*root/10 then (2,1)
      else if t < 1-2*b then (3,1) else (1,0)
    else if t < 1-b then (1,1)
    else if t < 3/2-3*root/10 then
      if t+2*alpha < 2 then (2,1) else (2,2)
    else if t < 5/2-7*root/10 then (1,1) else (2,2)
  refine ⟨shift.1, shift.2, ?_⟩
  dsimp only [shift]
  split_ifs <;> dsimp [hit, Arc] at * <;>
    norm_num [a, b, show alpha = (root-1)/2 from rfl] at * <;> grind only

private def HasSample (g : ℤ) : Prop :=
    ∃ l u : ℝ, 0 ≤ l ∧ l < u ∧ u ≤ 1 ∧
      ∀ t : ℝ, l < t → t < u → Arc t ∧
        ∃ d : ℕ, 0 < d ∧ Arc (Int.fract (t+(d : ℝ)*alpha)) ∧
          (∀ j : ℕ, 0 < j → j < d → ¬Arc (Int.fract (t+(j : ℝ)*alpha))) ∧
          ⌊Int.fract (2*t) + (d : ℝ)*root⌋ = g

-- Verify the integer offsets used to take fractional parts across a sample interval.
private theorem sampleFromOffsets (g : ℤ) (l u : ℝ) (d : ℕ) (qGap : ℤ) (offset : ℕ → ℤ)
    (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ 1) (hd : 0 < d)
    (check : ∀ t : ℝ, l < t → t < u → Arc t ∧
      ((qGap : ℝ) ≤ 2 * t ∧ 2 * t < qGap + 1) ∧
      ((g : ℝ) ≤ 2 * t - qGap + (d : ℝ) * root ∧ 2 * t - qGap + (d : ℝ) * root < g + 1) ∧
      ∀ j : ℕ, 0 < j → j ≤ d →
        (offset j : ℝ) ≤ t + (j : ℝ) * alpha ∧ t + (j : ℝ) * alpha < offset j + 1 ∧
        (Arc (t + (j : ℝ) * alpha - offset j) ↔ j = d)) :
    HasSample g := by
  refine ⟨l, u, hl, hlu, hu, fun t ht ht' => ?_⟩
  obtain ⟨hArc, ⟨hq, hq'⟩, hgap, hshift⟩ := check t ht ht'
  refine ⟨hArc, d, hd, ?_, ?_, ?_⟩
  · obtain ⟨h, h', harc⟩ := hshift d hd le_rfl
    rw [frac_as h h']
    exact harc.mpr rfl
  · intro j hj hjd
    obtain ⟨h, h', harc⟩ := hshift j hj hjd.le
    rw [frac_as h h']
    exact fun hArc' => hjd.ne (harc.mp hArc')
  · rw [frac_as hq hq']
    exact Int.floor_eq_iff.mpr hgap

private theorem sample (g : ℤ) (hg0 : 2 ≤ g) (hg1 : g ≤ 6) : HasSample g := by
  have ta : a = (1 - root / 5) / 2 := rfl
  have tb : b = root / 5 := rfl
  have tr : alpha = (root - 1) / 2 := rfl
  have hrl := root_lo
  have hrh := root_hi
  interval_cases g
  all_goals
    first
    | refine sampleFromOffsets 2 (15/100) (16/100) 1 0 (fun _ => 0)
        (by norm_num) (by norm_num) (by norm_num) (by decide) ?_
    | refine sampleFromOffsets 3 (47/100) (48/100) 1 0 (fun _ => 1)
        (by norm_num) (by norm_num) (by norm_num) (by decide) ?_
    | refine sampleFromOffsets 4 (1/100) (2/100) 2 0 (fun j => if j = 1 then 0 else 1)
        (by norm_num) (by norm_num) (by norm_num) (by decide) ?_
    | refine sampleFromOffsets 5 (78/100) (79/100) 2 1 (fun j => if j = 1 then 1 else 2)
        (by norm_num) (by norm_num) (by norm_num) (by decide) ?_
    | refine sampleFromOffsets 6 (5/100) (6/100) 3 0 (fun j => if j = 1 then 0 else 1)
        (by norm_num) (by norm_num) (by norm_num) (by decide) ?_
  all_goals
    intro t hlo hhi
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold Arc
      first
      | exact Or.inl (by linarith)
      | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      | exact Or.inr (Or.inr (by linarith))
    · constructor <;> norm_num <;> linarith
    · constructor <;> norm_num <;> linarith
    · intro j hj hjd
      interval_cases j
      all_goals
        refine ⟨?_, ?_, ?_⟩
        · norm_num
          linarith
        · norm_num
          linarith
        · norm_num
          unfold Arc
          first
          | exact Or.inl (by linarith)
          | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
          | exact Or.inr (Or.inr (by linarith))
          | rintro (h | ⟨hm, hm'⟩ | h) <;> linarith

private theorem consecutive_from_index {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hx : Arc (phase k)) (hy : Arc (phase (k+d)))
    (hbetween : ∀ j : ℕ, 0 < j → j < d → ¬Arc (phase (k+j))) :
    Consecutive (v k) (v (k+d)) := by
  refine ⟨v_mono (by omega), (arc_iff k hk).mpr hx, (arc_iff (k+d) (by omega)).mpr hy, ?_⟩
  intro z hlo hhi hz
  obtain ⟨i,hi,he⟩ := hz.2
  change v i = z at he
  have hik : k < i := v_mono.lt_iff_lt.mp (by rwa [he])
  have hid : i < k+d := v_mono.lt_iff_lt.mp (by rwa [he])
  have hARC := (arc_iff i hi).mp (he.symm ▸ hz)
  exact hbetween (i-k) (by omega) (by omega) (by rwa [show k+(i-k)=i by omega])

private theorem bounded_gap (x y : ℤ) (h : Consecutive x y) :
    2 ≤ y-x ∧ y-x ≤ 6 := by
  obtain ⟨k,hk,hx⟩ := h.2.1.2
  obtain ⟨i,hi,hy⟩ := h.2.2.1.2
  change v k = x at hx
  change v i = y at hy
  subst x y
  have hki : k < i := v_mono.lt_iff_lt.mp h.1
  let d := i-k
  have hd : 0 < d := by dsimp [d]; omega
  have hid : i = k+d := by dsimp [d]; omega
  have hA := (arc_iff k hk).mp h.2.1
  obtain ⟨e,⟨he,he3⟩,hArc,hcond⟩ := one_small_return k hk hA
  have hde : d ≤ e := by
    by_contra! hbad
    exact h.2.2.2 (v (k+e)) (v_mono (by omega)) (v_mono (by omega))
      ((arc_iff (k+e) (by omega)).mpr hArc)
  rw [hid, jump]
  let w := Int.fract (2*phase k)
  change 2 ≤ ⌊w + (d : ℝ)*root⌋ ∧ ⌊w + (d : ℝ)*root⌋ ≤ 6
  have hw : 0 ≤ w := Int.fract_nonneg _
  have hw' : w < 1 := Int.fract_lt_one _
  have hr : 0 ≤ root := by linarith only [root_lo]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hlo : (2 : ℝ) ≤ w + (d : ℝ)*root := by
    have hp := mul_le_mul_of_nonneg_right hd1 hr
    rw [one_mul] at hp
    linarith only [root_lo, hw, hp]
  have hhi : w + (d : ℝ)*root < 7 := by
    by_cases hd2 : d ≤ 2
    · have hcast : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
      have hp := mul_le_mul_of_nonneg_right hcast hr
      linarith only [hw', root_hi, hp]
    · have heq : d=3 := by omega
      have hbound : phase k < 1-2*b := hcond (by omega)
      have hb : b = root/5 := rfl
      have hf : w = 2 * phase k := by
        apply Int.fract_eq_self.mpr
        exact ⟨by linarith only [(phase_bounds k).1],
          by linarith only [hbound, hb, root_lo]⟩
      rw [hf, heq]
      norm_num
      linarith only [hbound, hb, root_hi]
  have hh : ⌊w + (d : ℝ)*root⌋ < (7 : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hhi)
  exact ⟨Int.le_floor.mpr (by exact_mod_cast hlo), by omega⟩

private theorem v_ge_index (k : ℕ) : (k : ℤ) ≤ v k := by
  apply Int.le_floor.mpr
  push_cast
  have h : (1 : ℝ) ≤ root := by linarith only [root_lo]
  have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ k by positivity)
  rwa [mul_one] at h'

private theorem infinitely_often (g : ℤ) (hg0 : 2 ≤ g) (hg1 : g ≤ 6) :
    {x : ℤ | Consecutive x (x+g)}.Infinite := by
  obtain ⟨a',b',ha,hab,hb,hsample⟩ := sample g hg0 hg1
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hk,hl,hu⟩ := arbitrarily_late_phase N.toNat ha hb hab
  have hk0 : 0 < k := by omega
  have hkN : N < (k : ℤ) := by omega
  obtain ⟨hx,d,hd,htarget,hmid,hg⟩ := hsample (phase k) hl hu
  have hy : Arc (phase (k+d)) := by rwa [phase_step]
  have hmid' (j : ℕ) (hj : 0 < j) (hjd : j < d) : ¬Arc (phase (k+j)) := by
    rw [phase_step]
    exact hmid j hj hjd
  have hcon := consecutive_from_index hk0 hd hx hy hmid'
  have hstep := jump k d
  have hg' : v (k+d) = v k + g := by omega
  rw [hg'] at hcon
  exact ⟨v k, hcon, lt_of_lt_of_le hkN (v_ge_index k)⟩

theorem main :
    (∀ x y : ℤ, Consecutive x y → 2 ≤ y - x ∧ y - x ≤ 6) ∧
    (∀ g : ℤ, 2 ≤ g → g ≤ 6 → {x : ℤ | Consecutive x (x+g)}.Infinite) :=
  ⟨bounded_gap, infinitely_often⟩

end OpenMath.A351415

theorem OMA.solution : type_of% @OMA.S_oeis_a351415.main :=
  OpenMath.A351415.main
