import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1
import Mathlib

/-!
# Proof of BealConjecture.beal_conjecture.R2.H2.R1.H4

Proves both parts of `OMA.R_BealConjecture_beal_conjecture_R2_H2_R1.H4`:
1. `IsCoprime a b -> a^3 + b^23 = 2^k -> 3 | k \/ 23 | k \/ k % 69 = 1`
   via unique factorization in `Z[cbrt(2)]` and a 23rd-power character sieve at 277, 691, 1657.
2. `Odd a -> Odd b -> 2 < k -> a^3 + b^2 = 2^k` has only `(7, +-13, 9)`, `(-1, +-3, 3)`, `(-17, +-71, 7)`
   via `Z[cbrt(2)]` descent when `3` does not divide `k`, elementary factorization for `3 | k` with `k >= 6`,
   and `Z[sqrt(2)]` descent + 3-adic Skolem argument in `Z[w]/(w^3 + 3w - 2)` for `k = 3`.
-/

namespace BealH4

namespace CubicRing

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

theorem ext {x y : Cubic} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; congr

instance : Add Cubic := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg Cubic := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Zero Cubic := ⟨⟨0, 0, 0⟩⟩
instance : One Cubic := ⟨⟨1, 0, 0⟩⟩
instance : Mul Cubic := ⟨fun x y =>
  ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a + 2 * x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a⟩⟩

theorem mul_a (x y : Cubic) : (x * y).a = x.a * y.a + 2 * (x.b * y.c + x.c * y.b) := rfl
theorem mul_b (x y : Cubic) : (x * y).b = x.a * y.b + x.b * y.a + 2 * x.c * y.c := rfl
theorem mul_c (x y : Cubic) : (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a := rfl
theorem add_a (x y : Cubic) : (x + y).a = x.a + y.a := rfl
theorem add_b (x y : Cubic) : (x + y).b = x.b + y.b := rfl
theorem add_c (x y : Cubic) : (x + y).c = x.c + y.c := rfl
theorem neg_a (x : Cubic) : (-x).a = -x.a := rfl
theorem neg_b (x : Cubic) : (-x).b = -x.b := rfl
theorem neg_c (x : Cubic) : (-x).c = -x.c := rfl
theorem zero_a : (0 : Cubic).a = 0 := rfl
theorem zero_b : (0 : Cubic).b = 0 := rfl
theorem zero_c : (0 : Cubic).c = 0 := rfl
theorem one_a : (1 : Cubic).a = 1 := rfl
theorem one_b : (1 : Cubic).b = 0 := rfl
theorem one_c : (1 : Cubic).c = 0 := rfl

instance : CommRing Cubic := by
  apply CommRing.ofMinimalAxioms <;> intros <;>
    apply ext <;> simp only [mul_a, mul_b, mul_c, add_a, add_b, add_c, neg_a, neg_b, neg_c,
      zero_a, zero_b, zero_c, one_a, one_b, one_c] <;> ring

instance : Nontrivial Cubic := ⟨0, 1, by decide⟩

def scalar (z : ℤ) : Cubic := ⟨z, 0, 0⟩

def intMap : ℤ →+* Cubic where
  toFun := scalar
  map_zero' := rfl
  map_one' := rfl
  map_add' := by intro x y; apply ext <;> simp [scalar, add_a, add_b, add_c]
  map_mul' := by intro x y; apply ext <;> simp [scalar, mul_a, mul_b, mul_c]

theorem scalar_eq (z : ℤ) : scalar z = (z : Cubic) := map_intCast intMap z

def norm (x : Cubic) : ℤ := x.a ^ 3 + 2 * x.b ^ 3 + 4 * x.c ^ 3 - 6 * x.a * x.b * x.c

theorem norm_mul (x y : Cubic) : norm (x * y) = norm x * norm y := by
  change (x.a * y.a + 2 * (x.b * y.c + x.c * y.b)) ^ 3 +
    2 * (x.a * y.b + x.b * y.a + 2 * x.c * y.c) ^ 3 +
    4 * (x.a * y.c + x.b * y.b + x.c * y.a) ^ 3 -
    6 * (x.a * y.a + 2 * (x.b * y.c + x.c * y.b)) *
      (x.a * y.b + x.b * y.a + 2 * x.c * y.c) *
      (x.a * y.c + x.b * y.b + x.c * y.a) = _
  simp only [norm]
  ring

theorem norm_one : norm 1 = 1 := rfl
theorem norm_zero : norm 0 = 0 := rfl
theorem norm_scalar (z : ℤ) : norm (scalar z) = z ^ 3 := by simp [norm, scalar]

def adj (x : Cubic) : Cubic :=
  ⟨x.a ^ 2 - 2 * x.b * x.c, 2 * x.c ^ 2 - x.a * x.b, x.b ^ 2 - x.a * x.c⟩

theorem mul_adj (x : Cubic) : x * adj x = scalar (norm x) := by
  apply ext <;> simp only [mul_a, mul_b, mul_c, adj, scalar, norm] <;> ring

theorem norm_adj (x : Cubic) : norm (adj x) = (norm x) ^ 2 := by
  simp only [adj, norm]; ring

theorem even_of_cube_even {z : ℤ} (hz : 2 ∣ z ^ 3) : 2 ∣ z :=
  Int.prime_two.dvd_of_dvd_pow hz

private theorem even_coordinates {x : Cubic} (hx : norm x = 0) :
    2 ∣ x.a ∧ 2 ∣ x.b ∧ 2 ∣ x.c := by
  rcases x with ⟨a, b, c⟩
  change a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 0 at hx
  have ha : 2 ∣ a := even_of_cube_even ⟨-b ^ 3 - 2 * c ^ 3 + 3 * a * b * c, by linarith⟩
  obtain ⟨u, rfl⟩ := ha
  have hb : 2 ∣ b := even_of_cube_even ⟨-2 * u ^ 3 - c ^ 3 + 3 * u * b * c, by nlinarith only [hx]⟩
  obtain ⟨v, rfl⟩ := hb
  have hc : 2 ∣ c := even_of_cube_even ⟨-u ^ 3 - 2 * v ^ 3 + 3 * u * v * c, by nlinarith only [hx]⟩
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, hc⟩

theorem eq_zero_of_norm_zero (x : Cubic) (hx : norm x = 0) : x = 0 := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ := even_coordinates hx
  by_cases h : u = 0 ∧ v = 0 ∧ w = 0
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact ext (by simpa [zero_a] using hu) (by simpa [zero_b] using hv) (by simpa [zero_c] using hw)
  · let y : Cubic := ⟨u, v, w⟩
    have hy : norm y = 0 := by
      dsimp [norm] at hx
      rw [hu, hv, hw] at hx
      dsimp [y, norm]
      nlinarith only [hx]
    have hsmall : u.natAbs + v.natAbs + w.natAbs < x.a.natAbs + x.b.natAbs + x.c.natAbs := by
      rw [hu, hv, hw]
      simp only [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]
      have := Int.natAbs_eq_zero (a := u)
      have := Int.natAbs_eq_zero (a := v)
      have := Int.natAbs_eq_zero (a := w)
      omega
    have he := eq_zero_of_norm_zero y hy
    exact False.elim (h ⟨congrArg Cubic.a he, congrArg Cubic.b he, congrArg Cubic.c he⟩)
termination_by x.a.natAbs + x.b.natAbs + x.c.natAbs
decreasing_by exact hsmall

end CubicRing

namespace NormCover

structure Box where
  lo : ℚ
  hi : ℚ

def Box.contains (I : Box) (x : ℚ) : Prop := I.lo ≤ x ∧ x ≤ I.hi

def Box.mul (I J : Box) : Box :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
   max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))⟩

private theorem linear_between {x l h s : ℚ} {I : Box} (hx : l ≤ x ∧ x ≤ h)
    (hl : I.contains (l * s)) (hh : I.contains (h * s)) : I.contains (x * s) := by
  rcases le_total 0 s with hs | hs
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hx.1 hs),
      (mul_le_mul_of_nonneg_right hx.2 hs).trans hh.2⟩
  · exact ⟨hh.1.trans (mul_le_mul_of_nonpos_right hx.2 hs),
      (mul_le_mul_of_nonpos_right hx.1 hs).trans hl.2⟩

theorem Box.contains_mul {I J : Box} {x y : ℚ} (hx : I.contains x) (hy : J.contains y) :
    (I.mul J).contains (x * y) := by
  apply linear_between hx
  all_goals rw [mul_comm _ y]; apply linear_between hy
  all_goals
    dsimp only [Box.mul, Box.contains]
    simp only [min_le_iff, le_max_iff]
    constructor <;> first
      | left; left; exact le_of_eq (mul_comm ..)
      | left; right; exact le_of_eq (mul_comm ..)
      | right; left; exact le_of_eq (mul_comm ..)
      | right; right; exact le_of_eq (mul_comm ..)

def cell (i : Fin 6) (u : Fin 2) : Box :=
  let a : ℚ := (i.val : ℚ) - 6 * (u.val : ℚ)
  ⟨a, a + 1⟩

def good (I J K : Box) : Prop :=
  let P := (I.mul J).mul K
  (-216 : ℚ) < I.lo ^ 3 + 2 * J.lo ^ 3 + 4 * K.lo ^ 3 - 6 * P.hi ∧
    I.hi ^ 3 + 2 * J.hi ^ 3 + 4 * K.hi ^ 3 - 6 * P.lo < 216

instance (I J K : Box) : Decidable (good I J K) := by unfold good; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem cells_cover : ∀ i j k : Fin 6, ∃ u v w : Fin 2,
    good (cell i u) (cell j v) (cell k w) := by decide +kernel

private theorem choose_cell (x : ℚ) :
    ∃ n : ℤ, ∃ i : Fin 6, (i.val : ℚ) ≤ 6 * (x - n) ∧ 6 * (x - n) ≤ i.val + 1 := by
  let n := ⌊x⌋
  let r := 6 * (x - (n : ℚ))
  have hn := Int.floor_le x
  have hn' := Int.lt_floor_add_one x
  have hr : 0 ≤ r := by change 0 ≤ 6 * (x - ↑⌊x⌋); linarith
  have hr' : r < 6 := by change 6 * (x - ↑⌊x⌋) < 6; linarith
  have hi : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr hr
  have hi' : ⌊r⌋ < 6 := (Int.floor_lt).mpr (by exact_mod_cast hr')
  refine ⟨n, ⟨⌊r⌋.toNat, by omega⟩, ?_, ?_⟩
  · change (⌊r⌋.toNat : ℚ) ≤ r
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hi]
    exact Int.floor_le r
  · change r ≤ (⌊r⌋.toNat : ℚ) + 1
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hi]
    exact (Int.lt_floor_add_one r).le

private theorem shifted_cell {x : ℚ} {n : ℤ} {i : Fin 6}
    (h : (i.val : ℚ) ≤ 6 * (x - n) ∧ 6 * (x - n) ≤ i.val + 1) (u : Fin 2) :
    (cell i u).contains (6 * (x - ((n + (u.val : ℤ) : ℤ) : ℚ))) := by
  dsimp [cell, Box.contains]
  push_cast
  constructor <;> linarith [h.1, h.2]

def form (x y z : ℚ) : ℚ := x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z

private theorem bound {I J K : Box} (hg : good I J K) {x y z : ℚ}
    (hx : I.contains x) (hy : J.contains y) (hz : K.contains z) :
    |form x y z| < 216 := by
  have hp := Box.contains_mul (Box.contains_mul hx hy) hz
  have cube_mono : Monotone (fun v : ℚ => v ^ 3) := (by decide : Odd 3).strictMono_pow.monotone
  rcases hg with ⟨hl, hh⟩
  apply abs_lt.mpr
  dsimp [form]
  constructor
  · linarith only [cube_mono hx.1, cube_mono hy.1, cube_mono hz.1, hp.2, hl]
  · linarith only [cube_mono hx.2, cube_mono hy.2, cube_mono hz.2, hp.1, hh]

theorem round (x y z : ℚ) : ∃ a b c : ℤ, |form (x - a) (y - b) (z - c)| < 1 := by
  obtain ⟨n, i, hi⟩ := choose_cell x
  obtain ⟨m, j, hj⟩ := choose_cell y
  obtain ⟨l, k, hk⟩ := choose_cell z
  obtain ⟨u, v, w, h⟩ := cells_cover i j k
  refine ⟨n + u.val, m + v.val, l + w.val, ?_⟩
  have hb := bound h (shifted_cell hi u) (shifted_cell hj v) (shifted_cell hk w)
  have scale (A B C : ℚ) : form (6 * A) (6 * B) (6 * C) = 216 * form A B C := by
    dsimp [form]; ring
  rw [scale, abs_mul] at hb
  norm_num at hb
  push_cast
  exact hb

end NormCover

namespace CubicRing

theorem division (x y : Cubic) (hy : y ≠ 0) :
    ∃ t : Cubic, |norm (x - y * t)| < |norm y| := by
  let d := norm y
  let e := x * adj y
  have hdi : d ≠ 0 := fun h => hy (eq_zero_of_norm_zero y h)
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast hdi
  obtain ⟨u, v, w, h⟩ := NormCover.round (e.a / d) (e.b / d) (e.c / d)
  let t : Cubic := ⟨u, v, w⟩
  refine ⟨t, ?_⟩
  have he : (x - y * t) * adj y = e - scalar d * t := by
    dsimp only [e, d]
    rw [← mul_adj]; ring
  have hn : norm (x - y * t) * d ^ 2 = norm (e - scalar d * t) := by
    rw [← he, norm_mul, norm_adj]
  have hc : (norm (e - scalar d * t) : ℚ) =
      (d : ℚ) ^ 3 * NormCover.form (e.a / d - u) (e.b / d - v) (e.c / d - w) := by
    simp only [sub_eq_add_neg, norm, add_a, add_b, add_c, neg_a, neg_b, neg_c, mul_a, mul_b, mul_c,
      scalar, t, Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_zero,
      Int.cast_ofNat, NormCover.form]
    field_simp
    ring
  have hnq : (norm (x - y * t) : ℚ) * (d : ℚ) ^ 2 = (norm (e - scalar d * t) : ℚ) := by
    exact_mod_cast hn
  have hr : (norm (x - y * t) : ℚ) / d = NormCover.form (e.a / d - u) (e.b / d - v) (e.c / d - w) := by
    apply (div_eq_iff hd).2
    apply mul_right_cancel₀ (pow_ne_zero 2 hd)
    linear_combination hnq.trans hc
  rw [← hr, abs_div, div_lt_one (abs_pos.mpr hd)] at h
  exact_mod_cast h

noncomputable def quotient (x y : Cubic) : Cubic :=
  if h : y = 0 then 0 else (division x y h).choose

noncomputable instance : EuclideanDomain Cubic where
  quotient := quotient
  quotient_zero _ := dif_pos rfl
  remainder x y := x - y * quotient x y
  quotient_mul_add_remainder_eq x y := by ring
  r x y := (norm x).natAbs < (norm y).natAbs
  r_wellFounded := (measure fun x : Cubic => (norm x).natAbs).wf
  remainder_lt x y hy := by
    rw [quotient, dif_neg hy]
    have transfer (a b : ℤ) (h : |a| < |b|) : a.natAbs < b.natAbs := by
      simp only [Int.abs_eq_natAbs] at h
      exact_mod_cast h
    exact transfer _ _ (division x y hy).choose_spec
  mul_left_not_lt x y hy := by
    rw [norm_mul, Int.natAbs_mul]
    have hb := Nat.pos_of_ne_zero (fun h => hy (eq_zero_of_norm_zero _ (Int.natAbs_eq_zero.mp h)))
    nlinarith only [Nat.mul_le_mul_left (norm x).natAbs hb]

noncomputable def root : ℝ := (2 : ℝ) ^ ((3 : ℝ)⁻¹)

theorem root_cube : root ^ 3 = 2 :=
  Real.rpow_inv_natCast_pow (n := 3) (by norm_num) (by decide)

theorem root_bounds : 1 < root ∧ root < 13 / 10 := by
  have h := root_cube
  have hm : StrictMono (fun t : ℝ => t ^ 3) := (by decide : Odd 3).strictMono_pow
  exact ⟨hm.lt_iff_lt.mp (by norm_num [h]), hm.lt_iff_lt.mp (by norm_num [h])⟩

noncomputable def realValue : Cubic →+* ℝ where
  toFun x := x.a + x.b * root + x.c * root ^ 2
  map_zero' := by simp [zero_a, zero_b, zero_c]
  map_one' := by simp [one_a, one_b, one_c]
  map_add' := by intro x y; simp only [add_a, add_b, add_c, Int.cast_add]; ring
  map_mul' := by
    intro x y
    simp only [mul_a, mul_b, mul_c, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination -((x.b : ℝ) * y.c + x.c * y.b + x.c * y.c * root) * root_cube

def normHom : Cubic →* ℤ where
  toFun := norm
  map_one' := norm_one
  map_mul' := norm_mul

theorem unit_norm (u : Cubicˣ) : norm (u : Cubic) = 1 ∨ norm (u : Cubic) = -1 :=
  Int.isUnit_iff.mp (u.isUnit.map normHom)

def epsilon : Cubicˣ := ⟨⟨1, 1, 1⟩, ⟨-1, 1, 0⟩, by decide, by decide⟩

theorem epsilon_value : realValue (epsilon : Cubic) = 1 + root + root ^ 2 := by
  norm_num [realValue, epsilon]

private theorem epsilon_bounds : 1 < realValue (epsilon : Cubic) ∧ realValue (epsilon : Cubic) < 4 := by
  rw [epsilon_value]
  have h := root_bounds
  constructor
  · nlinarith only [h.1, sq_nonneg root]
  · have hs : root ^ 2 < (13 / 10 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ h.2 (by linarith [h.1]) (by decide)
    linarith

private theorem coord_choices (n : ℤ) (t S : ℝ) (ht : 1 ≤ t)
    (hs : 1 ≤ S ∧ S < 4) (hc : (3 * ((n : ℝ) * t) - S) ^ 2 ≤ 2 ^ 2) : n = 0 ∨ n = 1 := by
  obtain ⟨hl, hh⟩ := abs_le_of_sq_le_sq' hc (by norm_num : (0 : ℝ) ≤ 2)
  by_contra! h
  rcases (show n ≤ -1 ∨ 2 ≤ n by omega) with hn | hn
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_right hn' (by linarith : 0 ≤ t)
    linarith [hs.1]
  · have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_right hn' (by linarith : 0 ≤ t)
    linarith [hs.2]

theorem unit_in_interval (u : Cubicˣ) (hl : 1 ≤ realValue (u : Cubic))
    (hh : realValue (u : Cubic) < realValue (epsilon : Cubic)) : u = 1 := by
  let x : Cubic := u
  let A : ℝ := x.a
  let B : ℝ := x.b * root
  let C : ℝ := x.c * root ^ 2
  let S := A + B + C
  let Q := A ^ 2 + B ^ 2 + C ^ 2 - A * B - A * C - B * C
  have hN : S * Q = (norm x : ℝ) := by
    dsimp only [S, Q, A, B, C, norm]
    push_cast
    linear_combination ((x.b : ℝ) ^ 3 + (x.c : ℝ) ^ 3 * (root ^ 3 + 2) - 3 * x.a * x.b * x.c) * root_cube
  have hs : 1 ≤ S ∧ S < 4 := ⟨hl, hh.trans epsilon_bounds.2⟩
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    nlinarith only [sq_nonneg (A - B), sq_nonneg (A - C), sq_nonneg (B - C)]
  have norm1 : norm x = 1 := by
    rcases unit_norm u with h | h
    · exact h
    · change norm x = -1 at h
      rw [h] at hN
      norm_num at hN
      nlinarith [mul_nonneg (show 0 ≤ S by linarith [hs.1]) hQ]
  have hQ' : Q ≤ 1 := by
    rw [norm1, Int.cast_one] at hN
    nlinarith [mul_nonneg (show 0 ≤ S - 1 by linarith [hs.1]) hQ]
  have coeff (D E F : ℝ) (hS : S = D + E + F) (hq : Q = D ^ 2 + E ^ 2 + F ^ 2 - D * E - D * F - E * F) :
      (3 * D - S) ^ 2 ≤ 2 ^ 2 := by
    rw [hS]
    rw [hq] at hQ'
    nlinarith only [hQ', sq_nonneg (E - F)]
  have aa := coeff A B C rfl rfl
  have bb := coeff B A C (by dsimp [S]; ring) (by dsimp [Q]; ring)
  have cc := coeff C A B (by dsimp [S]; ring) (by dsimp [Q]; ring)
  have ha := coord_choices x.a 1 S le_rfl hs (by simpa [A] using aa)
  have hb := coord_choices x.b root S root_bounds.1.le hs bb
  have hc := coord_choices x.c (root ^ 2) S (by nlinarith [root_bounds.1, sq_nonneg (root - 1)]) hs cc
  change realValue x < realValue (epsilon : Cubic) at hh
  have hval : realValue x = (x.a : ℝ) + x.b * root + x.c * root ^ 2 := rfl
  rw [epsilon_value, hval] at hh
  dsimp only [norm] at norm1
  apply Units.ext
  change x = 1
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    first | exact ext ha hb hc | solve | norm_num [ha, hb, hc] at norm1 | simp [ha, hb, hc] at hh

private theorem realValue_zpow (u : Cubicˣ) (n : ℤ) :
    realValue ((u ^ n : Cubicˣ) : Cubic) = realValue (u : Cubic) ^ n := by
  change ((Units.map realValue.toMonoidHom (u ^ n) : ℝˣ) : ℝ) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

private theorem positive_units (u : Cubicˣ) (hu : 0 < realValue (u : Cubic)) :
    ∃ n : ℤ, u = epsilon ^ n := by
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow hu epsilon_bounds.1
  let v : Cubicˣ := u / epsilon ^ n
  have epos : 0 < realValue (epsilon : Cubic) := lt_trans zero_lt_one epsilon_bounds.1
  have vp : realValue (v : Cubic) = realValue (u : Cubic) / realValue (epsilon : Cubic) ^ n := by
    change realValue ((u : Cubic) * ↑((epsilon ^ n)⁻¹ : Cubicˣ)) = _
    rw [map_mul, map_units_inv, realValue_zpow, div_eq_mul_inv]
  have hvl : 1 ≤ realValue (v : Cubic) := by
    rw [vp, le_div_iff₀ (zpow_pos epos _), one_mul]
    exact hn
  have hvh : realValue (v : Cubic) < realValue (epsilon : Cubic) := by
    rw [vp, div_lt_iff₀ (zpow_pos epos _)]
    rwa [zpow_add_one₀ epos.ne', mul_comm] at hn'
  have hv := unit_in_interval v hvl hvh
  exact ⟨n, div_eq_one.mp hv⟩

theorem all_units (u : Cubicˣ) : ∃ n : ℤ, u = epsilon⁻¹ ^ n ∨ u = -(epsilon⁻¹ ^ n) := by
  have hne : realValue (u : Cubic) ≠ 0 := (u.isUnit.map realValue).ne_zero
  rcases lt_or_gt_of_ne hne with h | h
  · have hn : 0 < realValue ((-u : Cubicˣ) : Cubic) := by simpa using h
    obtain ⟨n, hn⟩ := positive_units (-u) hn
    refine ⟨-n, Or.inr ?_⟩
    rw [inv_zpow, zpow_neg, inv_inv, ← hn, neg_neg]
  · obtain ⟨n, hn⟩ := positive_units u h
    refine ⟨-n, Or.inl ?_⟩
    rw [inv_zpow, zpow_neg, inv_inv, hn]

def alpha : Cubic := ⟨0, 1, 0⟩

theorem alpha_cubed : alpha ^ 3 = 2 := by decide

theorem unit_mod_23 (v : Cubicˣ) :
    ∃ i : Fin 23, ∃ w : Cubicˣ, v = epsilon⁻¹ ^ i.val * w ^ 23 := by
  obtain ⟨n, hn | hn⟩ := all_units v
  · let r : ℕ := (n % 23).toNat
    have hr0 : 0 ≤ n % 23 := Int.emod_nonneg n (by decide)
    have hr23 : n % 23 < 23 := Int.emod_lt_of_pos n (by decide)
    have hr_lt : r < 23 := by omega
    have hnr : n = (r : ℤ) + (n / 23) * 23 := by
      dsimp [r]
      omega
    refine ⟨⟨r, hr_lt⟩, epsilon⁻¹ ^ (n / 23), ?_⟩
    have hsplit : epsilon⁻¹ ^ n = epsilon⁻¹ ^ r * (epsilon⁻¹ ^ (n / 23)) ^ 23 := by
      conv_lhs => rw [hnr]
      rw [zpow_add, zpow_mul]
      simp [zpow_natCast]
    exact hn.trans hsplit
  · let r : ℕ := (n % 23).toNat
    have hr0 : 0 ≤ n % 23 := Int.emod_nonneg n (by decide)
    have hr23 : n % 23 < 23 := Int.emod_lt_of_pos n (by decide)
    have hr_lt : r < 23 := by omega
    have hnr : n = (r : ℤ) + (n / 23) * 23 := by
      dsimp [r]
      omega
    refine ⟨⟨r, hr_lt⟩, -(epsilon⁻¹ ^ (n / 23)), ?_⟩
    have hsplit : -(epsilon⁻¹ ^ n) = epsilon⁻¹ ^ r * (-(epsilon⁻¹ ^ (n / 23))) ^ 23 := by
      rw [(by decide : Odd 23).neg_pow, mul_neg]
      congr 1
      conv_lhs => rw [hnr]
      rw [zpow_add, zpow_mul]
      simp [zpow_natCast]
    exact hn.trans hsplit

private theorem unit_mod_squares (v : Cubicˣ) : ∃ w : Cubicˣ,
    v = w ^ 2 ∨ v = -(w ^ 2) ∨ v = epsilon⁻¹ * w ^ 2 ∨ v = -(epsilon⁻¹ * w ^ 2) := by
  obtain ⟨m, hm⟩ := all_units v
  let w := epsilon⁻¹ ^ (m / 2)
  have he : (epsilon⁻¹) ^ m = (epsilon⁻¹) ^ (m % 2) * w ^ 2 := by
    dsimp [w]
    rw [← zpow_natCast (epsilon⁻¹ ^ (m / 2)) 2, ← zpow_mul, ← zpow_add]
    congr 1
    omega
  refine ⟨w, ?_⟩
  have modtwo : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases modtwo with e | e <;> rw [he, e] at hm
  · simp only [zpow_zero, one_mul] at hm
    exact hm.imp_right Or.inl
  · simp only [zpow_one] at hm
    exact Or.inr (Or.inr hm)

private theorem odd_unit_coeff (z : Cubic) :
    Even ((((epsilon⁻¹ : Cubicˣ) : Cubic) * z ^ 2).a + (((epsilon⁻¹ : Cubicˣ) : Cubic) * z ^ 2).b) := by
  refine ⟨2 * z.a * z.c + z.b ^ 2 - z.a * z.b - z.c ^ 2, ?_⟩
  simp [epsilon, pow_two, mul_a, mul_b, mul_c]
  ring

theorem integral_square {x y v : Cubic} (rel : IsRelPrime x y)
    (hp : x * y = v ^ 2) (pos : 0 < norm x) (ho : x.a % 2 = 1) (he : x.b % 2 = 0) :
    ∃ w : Cubic, w ^ 2 = x := by
  let _ := IsBezout.toGCDDomain Cubic
  obtain ⟨w, u, hw⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr rel) hp
  obtain ⟨t, h | h | h | h⟩ := unit_mod_squares u
  · exact ⟨w * (t : Cubic), by simpa only [mul_pow, Units.val_pow_eq_pow_val, h] using hw⟩
  · let z := w * (t : Cubic)
    have hz : -(z ^ 2) = x := by
      simpa only [z, mul_pow, h, Units.val_neg, Units.val_pow_eq_pow_val, mul_neg] using hw
    have normneg (a : Cubic) : norm (-a) = -norm a := by simp [norm, neg_a, neg_b, neg_c]; ring
    rw [← hz, normneg, pow_two, norm_mul] at pos
    nlinarith [sq_nonneg (norm z)]
  · let z := w * (t : Cubic)
    have hz : ((epsilon⁻¹ : Cubicˣ) : Cubic) * z ^ 2 = x := by
      rw [← hw, h, Units.val_mul, Units.val_pow_eq_pow_val]
      dsimp [z]; ring
    obtain ⟨a, ha⟩ := odd_unit_coeff z
    rw [hz] at ha
    omega
  · let z := w * (t : Cubic)
    have hz : -(((epsilon⁻¹ : Cubicˣ) : Cubic) * z ^ 2) = x := by
      rw [← hw, h, Units.val_neg, Units.val_mul, Units.val_pow_eq_pow_val]
      dsimp [z]; ring
    obtain ⟨a, ha⟩ := odd_unit_coeff z
    rw [← hz, neg_a] at ho
    rw [← hz, neg_b] at he
    omega

theorem coprime_three_of_cube_add_pow {a b : ℤ} {q j n : ℕ} (hn : 2 ≤ n)
    (hj : j = 1 ∨ j = 2) (heq : a ^ 3 + b ^ n = (2 : ℤ) ^ (3 * q + j)) :
    IsCoprime (3 : ℤ) b := by
  apply (show Prime (3 : ℤ) by norm_num).irreducible.coprime_iff_not_dvd.mpr
  intro db
  have nine : (9 : ℤ) ∣ b ^ n :=
    (show (9 : ℤ) = 3 ^ 2 by norm_num) ▸
      (pow_dvd_pow_of_dvd db 2).trans (pow_dvd_pow b hn)
  have eqn : a ^ 3 + b ^ n = 2 ^ j * ((2 : ℤ) ^ q) ^ 3 := by
    rw [← pow_mul, Nat.mul_comm q 3, ← pow_add, Nat.add_comm]
    exact heq
  have tab : ∀ x y : ZMod 9, x ^ 3 = 2 * y ^ 3 ∨ x ^ 3 = 4 * y ^ 3 → y ^ 3 = 0 := by
    decide +kernel
  have he := congrArg (fun w : ℤ => (w : ZMod 9)) eqn
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr nine
  push_cast at he zero
  rw [zero, add_zero] at he
  have : Fact (1 < 9) := ⟨by decide⟩
  have htwo : IsUnit (2 : ZMod 9) := ⟨⟨2, 5, by decide, by decide⟩, rfl⟩
  exact ((htwo.pow q).pow 3).ne_zero (tab _ _ (by
    rcases hj with rfl | rfl
    · exact Or.inl (by simpa using he)
    · exact Or.inr (by simpa only [show (2 : ZMod 9) ^ 2 = 4 by decide] using he)))

end CubicRing

open CubicRing

namespace Part1

def modPow (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m => (b * modPow b e m) % m

theorem modPow_lt {b e p : ℕ} (hp : 1 < p) : modPow b e p < p := by
  cases e <;> exact Nat.mod_lt _ (by omega)

theorem modPow_cast (b e p : ℕ) : ((modPow b e p : ℕ) : ZMod p) = (b : ZMod p) ^ e := by
  induction e with
  | zero => simp [modPow]
  | succ e ih =>
    simp only [modPow, ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ']

def evalMod (p : ℕ) (r : ZMod p) (hr : r ^ 3 = 2) : Cubic →+* ZMod p where
  toFun x := (x.a : ZMod p) + (x.b : ZMod p) * r + (x.c : ZMod p) * r ^ 2
  map_zero' := by simp [zero_a, zero_b, zero_c]
  map_one' := by simp [one_a, one_b, one_c]
  map_add' := by intro x y; simp only [add_a, add_b, add_c, Int.cast_add]; ring
  map_mul' := by
    intro x y
    simp only [mul_a, mul_b, mul_c, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination -((x.b : ZMod p) * y.c + x.c * y.b + x.c * y.c * r) * hr

theorem evalMod_epsInv (p : ℕ) (r : ZMod p) (hr : r ^ 3 = 2) :
    evalMod p r hr ((epsilon⁻¹ : Cubicˣ) : Cubic) = r - 1 := by
  simp [evalMod, epsilon]
  ring

theorem sieve_cond {p e q j : ℕ} [hp : Fact p.Prime] (hpe : 23 * e = p - 1)
    (hp2 : (2 : ZMod p) ≠ 0) (hj : j = 1 ∨ j = 2) {a : ℤ} {i : Fin 23} {w : Cubic}
    (hx : (⟨-a, if j = 1 then (2 : ℤ) ^ q else 0, if j = 2 then (2 : ℤ) ^ q else 0⟩ : Cubic) =
      ((epsilon⁻¹ : Cubicˣ) : Cubic) ^ i.val * w ^ 23)
    (r : ZMod p) (rNat : ℕ) (hrNat : (rNat : ZMod p) = r) (hr : r ^ 3 = 2) :
    let tNat := (-(a : ZMod p) * ((2 : ZMod p) ^ q)⁻¹).val
    let v := modPow (tNat + rNat ^ j) e p
    let g2 := modPow 2 e p
    let c := modPow (rNat + p - 1) e p
    tNat < p ∧ (v = 0 ∨ (modPow g2 (q % 23) p * v) % p = modPow c i.val p) := by
  have hp1 : 1 < p := hp.out.one_lt
  have h2q : (2 : ZMod p) ^ q ≠ 0 := pow_ne_zero q hp2
  let t : ZMod p := -(a : ZMod p) * ((2 : ZMod p) ^ q)⁻¹
  refine ⟨t.val_lt, ?_⟩
  have ht : (t.val : ZMod p) = t := ZMod.natCast_zmod_val t
  let f := evalMod p r hr
  have hcancel : (2 : ZMod p) ^ q * t = -(a : ZMod p) := by
    dsimp [t]
    rw [mul_comm (-(a : ZMod p)) _, ← mul_assoc, mul_inv_cancel₀ h2q, one_mul]
  have hfx_lhs : f ⟨-a, if j = 1 then (2 : ℤ) ^ q else 0, if j = 2 then (2 : ℤ) ^ q else 0⟩ =
      (2 : ZMod p) ^ q * (t + r ^ j) := by
    dsimp [f, evalMod]
    rcases hj with rfl | rfl
    · simp only [↓reduceIte, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_zero,
        show (1 : ℕ) = 2 ↔ False by decide, zero_mul, add_zero, pow_one]
      linear_combination -hcancel
    · simp only [show (2 : ℕ) = 1 ↔ False by decide, ↓reduceIte, Int.cast_neg, Int.cast_zero,
        zero_mul, add_zero, Int.cast_pow, Int.cast_ofNat]
      linear_combination -hcancel
  have hfx_rhs : f (((epsilon⁻¹ : Cubicˣ) : Cubic) ^ i.val * w ^ 23) =
      (r - 1) ^ i.val * (f w) ^ 23 := by
    rw [map_mul, map_pow, map_pow, evalMod_epsInv]
  have hfx : (2 : ZMod p) ^ q * (t + r ^ j) = (r - 1) ^ i.val * (f w) ^ 23 := by
    rw [← hfx_lhs, ← hfx_rhs, hx]
  have hpow := congrArg (fun z : ZMod p => z ^ e) hfx
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, hpe] at hpow
  have h2p : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp2
  have h2mod : ((2 : ZMod p) ^ e) ^ q = ((2 : ZMod p) ^ e) ^ (q % 23) := by
    conv_lhs => rw [← Nat.div_add_mod q 23, pow_add, pow_mul]
    have h23 : ((2 : ZMod p) ^ e) ^ 23 = 1 := by
      rw [← pow_mul, Nat.mul_comm e 23, hpe]
      exact h2p
    rw [h23, one_pow, one_mul]
  have h2q_comm : (2 : ZMod p) ^ (q * e) = ((2 : ZMod p) ^ e) ^ (q % 23) := by
    rw [Nat.mul_comm q e, pow_mul, h2mod]
  rw [h2q_comm] at hpow
  have hv_cast : ((modPow (t.val + rNat ^ j) e p : ℕ) : ZMod p) = (t + r ^ j) ^ e := by
    rw [modPow_cast, Nat.cast_add, Nat.cast_pow, ht, hrNat]
  have hg2_cast : ((modPow (modPow 2 e p) (q % 23) p : ℕ) : ZMod p) = ((2 : ZMod p) ^ e) ^ (q % 23) := by
    rw [modPow_cast, modPow_cast, Nat.cast_ofNat]
  have hc_cast : ((modPow (modPow (rNat + p - 1) e p) i.val p : ℕ) : ZMod p) =
      ((r - 1) ^ e) ^ i.val := by
    rw [modPow_cast, modPow_cast]
    have hrm1 : ((rNat + p - 1 : ℕ) : ZMod p) = r - 1 := by
      have hp1le : 1 ≤ rNat + p := by omega
      rw [Nat.cast_sub hp1le, Nat.cast_add, ZMod.natCast_self, add_zero, hrNat, Nat.cast_one]
    rw [hrm1, ← pow_mul, Nat.mul_comm e i.val, pow_mul]
  by_cases hfw : f w = 0
  · have hepos : 0 < p - 1 := by
      have := hp.out.two_le
      omega
    rw [hfw, zero_pow hepos.ne', mul_zero] at hpow
    have hg_ne : ((2 : ZMod p) ^ e) ^ (q % 23) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp2)
    have hte : (t + r ^ j) ^ e = 0 := (mul_eq_zero.mp hpow).resolve_left hg_ne
    left
    have hvz := congrArg ZMod.val (hv_cast.trans hte)
    rw [ZMod.val_natCast_of_lt (modPow_lt hp1), ZMod.val_zero] at hvz
    exact hvz
  · have hfwp : (f w) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hfw
    rw [hfwp, mul_one] at hpow
    right
    have hlhs : (((modPow (modPow 2 e p) (q % 23) p * modPow (t.val + rNat ^ j) e p) % p : ℕ) : ZMod p) =
        ((modPow (modPow (rNat + p - 1) e p) i.val p : ℕ) : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, hg2_cast, hv_cast, hc_cast]
      rw [← pow_mul (r - 1) e i.val, Nat.mul_comm e i.val]
      exact hpow
    have hval := congrArg ZMod.val hlhs
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
      ZMod.val_natCast_of_lt (modPow_lt hp1)] at hval

def buildRows (p e r0 r1 r2 : ℕ) (pairs : List (ℕ × ℕ)) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let g2 := modPow 2 e p
  let c0 := modPow (r0 + p - 1) e p
  let c1 := modPow (r1 + p - 1) e p
  let c2 := modPow (r2 + p - 1) e p
  pairs.map fun iq =>
    (iq.1, iq.2, modPow g2 iq.2 p, modPow c0 iq.1 p, modPow c1 iq.1 p, modPow c2 iq.1 p)

def checkRows (p e r0 r1 r2 j : ℕ) (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let r0j := r0 ^ j
  let r1j := r1 ^ j
  let r2j := r2 ^ j
  (List.range p).all fun t =>
    let v0 := modPow (t + r0j) e p
    let v1 := modPow (t + r1j) e p
    let v2 := modPow (t + r2j) e p
    rows.all fun row =>
      let g := row.2.2.1
      let d0 := row.2.2.2.1
      let d1 := row.2.2.2.2.1
      let d2 := row.2.2.2.2.2
      !((v0 == 0 || (g * v0) % p == d0) &&
        (v1 == 0 || (g * v1) % p == d1) &&
        (v2 == 0 || (g * v2) % p == d2))

theorem checkRows_sound {p e r0 r1 r2 j : ℕ} {pairs : List (ℕ × ℕ)}
    (h : checkRows p e r0 r1 r2 j (buildRows p e r0 r1 r2 pairs) = true)
    {t i qm : ℕ} (ht : t < p) (hp : (i, qm) ∈ pairs) :
    ¬ ((modPow (t + r0 ^ j) e p = 0 ∨
         (modPow (modPow 2 e p) qm p * modPow (t + r0 ^ j) e p) % p =
           modPow (modPow (r0 + p - 1) e p) i p) ∧
       (modPow (t + r1 ^ j) e p = 0 ∨
         (modPow (modPow 2 e p) qm p * modPow (t + r1 ^ j) e p) % p =
           modPow (modPow (r1 + p - 1) e p) i p) ∧
       (modPow (t + r2 ^ j) e p = 0 ∨
         (modPow (modPow 2 e p) qm p * modPow (t + r2 ^ j) e p) % p =
           modPow (modPow (r2 + p - 1) e p) i p)) := by
  dsimp [checkRows] at h
  rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht)
  rw [List.all_eq_true] at ht'
  have hrow := ht' _ (List.mem_map_of_mem hp)
  dsimp [buildRows] at hrow
  simp only [Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false,
    Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hrow
  intro ⟨h0, h1, h2⟩
  rcases hrow with (hrow | ⟨h2a, h2b⟩)
  · rcases hrow with ⟨h0a, h0b⟩ | ⟨h1a, h1b⟩
    · exact h0.elim h0a h0b
    · exact h1.elim h1a h1b
  · exact h2.elim h2a h2b

def L1_277 : List (ℕ × ℕ) :=
  [(0, 2), (0, 15), (1, 0), (3, 2), (3, 3), (4, 13), (5, 2), (5, 12),
   (7, 19), (9, 5), (9, 14), (10, 2), (11, 5), (12, 22), (15, 22), (16, 14), (18, 1)]

def L2_277 : List (ℕ × ℕ) :=
  [(0, 7), (0, 17), (1, 7), (3, 1), (3, 18), (4, 12), (5, 4), (5, 10),
   (7, 7), (9, 16), (9, 20), (10, 16), (11, 14), (12, 16), (15, 6), (16, 22), (18, 1)]

def allPairs : List (ℕ × ℕ) :=
  (List.range 23).flatMap fun i => (List.range 23).map fun qm => (i, qm)

def badPairs (keep : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  allPairs.filter fun iq => !keep.contains iq

theorem mem_allPairs {i qm : ℕ} (hi : i < 23) (hq : qm < 23) : (i, qm) ∈ allPairs := by
  simp only [allPairs, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨i, hi, qm, hq, rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check_277_1 :
    checkRows 277 12 152 181 221 1 (buildRows 277 12 152 181 221 (badPairs L1_277)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check_277_2 :
    checkRows 277 12 152 181 221 2 (buildRows 277 12 152 181 221 (badPairs L2_277)) = true := by
  decide +kernel

def L1_691 : List (ℕ × ℕ) := [(0, 15), (1, 0), (3, 2), (7, 19), (16, 14)]
def L2_691 : List (ℕ × ℕ) := [(0, 7), (1, 7)]

def bad1_691 : List (ℕ × ℕ) := L1_277.filter fun iq => !L1_691.contains iq
def bad2_691 : List (ℕ × ℕ) := L2_277.filter fun iq => !L2_691.contains iq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check_691_1 :
    checkRows 691 30 94 288 309 1 (buildRows 691 30 94 288 309 bad1_691) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check_691_2 :
    checkRows 691 30 94 288 309 2 (buildRows 691 30 94 288 309 bad2_691) = true := by
  decide +kernel

def bad1_1657 : List (ℕ × ℕ) := [(3, 2), (7, 19), (16, 14)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check_1657_1 :
    checkRows 1657 72 49 116 1492 1 (buildRows 1657 72 49 116 1492 bad1_1657) = true := by
  decide +kernel

private theorem p277_prime : Fact (Nat.Prime 277) := ⟨by decide +kernel⟩
private theorem p691_prime : Fact (Nat.Prime 691) := ⟨by decide +kernel⟩
private theorem p1657_prime : Fact (Nat.Prime 1657) := ⟨by decide +kernel⟩

private theorem sieve_j1 {a : ℤ} {q : ℕ} {i : Fin 23} {w : Cubic}
    (hx : (⟨-a, (2 : ℤ) ^ q, 0⟩ : Cubic) =
      ((epsilon⁻¹ : Cubicˣ) : Cubic) ^ i.val * w ^ 23) :
    (i.val, q % 23) ∈ [(0, 15), (1, 0)] := by
  have hx' : (⟨-a, if (1 : ℕ) = 1 then (2 : ℤ) ^ q else 0,
      if (1 : ℕ) = 2 then (2 : ℤ) ^ q else 0⟩ : Cubic) =
      ((epsilon⁻¹ : Cubicˣ) : Cubic) ^ i.val * w ^ 23 := by simpa using hx
  have h277 : (i.val, q % 23) ∈ L1_277 := by
    let _ := p277_prime
    have c0 := sieve_cond (p := 277) (e := 12) (by decide) (by decide) (Or.inl rfl) hx'
      (152 : ZMod 277) 152 rfl (by decide)
    have c1 := sieve_cond (p := 277) (e := 12) (by decide) (by decide) (Or.inl rfl) hx'
      (181 : ZMod 277) 181 rfl (by decide)
    have c2 := sieve_cond (p := 277) (e := 12) (by decide) (by decide) (Or.inl rfl) hx'
      (221 : ZMod 277) 221 rfl (by decide)
    by_contra hnot
    have hmem : (i.val, q % 23) ∈ badPairs L1_277 := by
      simp only [badPairs, List.mem_filter, Bool.not_eq_true']
      refine ⟨mem_allPairs i.isLt (Nat.mod_lt q (by decide)), ?_⟩
      exact Bool.eq_false_iff.mpr (fun hc => hnot (List.contains_iff_mem.mp hc))
    exact checkRows_sound check_277_1 c0.1 hmem ⟨c0.2, c1.2, c2.2⟩
  have h691 : (i.val, q % 23) ∈ L1_691 := by
    let _ := p691_prime
    have c0 := sieve_cond (p := 691) (e := 30) (by decide) (by decide) (Or.inl rfl) hx'
      (94 : ZMod 691) 94 rfl (by decide)
    have c1 := sieve_cond (p := 691) (e := 30) (by decide) (by decide) (Or.inl rfl) hx'
      (288 : ZMod 691) 288 rfl (by decide)
    have c2 := sieve_cond (p := 691) (e := 30) (by decide) (by decide) (Or.inl rfl) hx'
      (309 : ZMod 691) 309 rfl (by decide)
    by_contra hnot
    have hmem : (i.val, q % 23) ∈ bad1_691 := by
      simp only [bad1_691, List.mem_filter, Bool.not_eq_true']
      refine ⟨h277, ?_⟩
      exact Bool.eq_false_iff.mpr (fun hc => hnot (List.contains_iff_mem.mp hc))
    exact checkRows_sound check_691_1 c0.1 hmem ⟨c0.2, c1.2, c2.2⟩
  have h1657 : (i.val, q % 23) ∉ bad1_1657 := by
    let _ := p1657_prime
    have c0 := sieve_cond (p := 1657) (e := 72) (by decide) (by decide) (Or.inl rfl) hx'
      (49 : ZMod 1657) 49 rfl (by decide)
    have c1 := sieve_cond (p := 1657) (e := 72) (by decide) (by decide) (Or.inl rfl) hx'
      (116 : ZMod 1657) 116 rfl (by decide)
    have c2 := sieve_cond (p := 1657) (e := 72) (by decide) (by decide) (Or.inl rfl) hx'
      (1492 : ZMod 1657) 1492 rfl (by decide)
    intro hmem
    exact checkRows_sound check_1657_1 c0.1 hmem ⟨c0.2, c1.2, c2.2⟩
  rcases (by simpa [L1_691] using h691 : (i.val, q % 23) = (0, 15) ∨
      (i.val, q % 23) = (1, 0) ∨ (i.val, q % 23) = (3, 2) ∨
      (i.val, q % 23) = (7, 19) ∨ (i.val, q % 23) = (16, 14)) with h | h | h | h | h
  · rw [h]; simp
  · rw [h]; simp
  · exact absurd (by rw [h]; simp [bad1_1657]) h1657
  · exact absurd (by rw [h]; simp [bad1_1657]) h1657
  · exact absurd (by rw [h]; simp [bad1_1657]) h1657

private theorem sieve_j2 {a : ℤ} {q : ℕ} {i : Fin 23} {w : Cubic}
    (hx : (⟨-a, 0, (2 : ℤ) ^ q⟩ : Cubic) =
      ((epsilon⁻¹ : Cubicˣ) : Cubic) ^ i.val * w ^ 23) :
    (i.val, q % 23) ∈ [(0, 7), (1, 7)] := by
  have hx' : (⟨-a, if (2 : ℕ) = 1 then (2 : ℤ) ^ q else 0,
      if (2 : ℕ) = 2 then (2 : ℤ) ^ q else 0⟩ : Cubic) =
      ((epsilon⁻¹ : Cubicˣ) : Cubic) ^ i.val * w ^ 23 := by simpa using hx
  have h277 : (i.val, q % 23) ∈ L2_277 := by
    let _ := p277_prime
    have c0 := sieve_cond (p := 277) (e := 12) (by decide) (by decide) (Or.inr rfl) hx'
      (152 : ZMod 277) 152 rfl (by decide)
    have c1 := sieve_cond (p := 277) (e := 12) (by decide) (by decide) (Or.inr rfl) hx'
      (181 : ZMod 277) 181 rfl (by decide)
    have c2 := sieve_cond (p := 277) (e := 12) (by decide) (by decide) (Or.inr rfl) hx'
      (221 : ZMod 277) 221 rfl (by decide)
    by_contra hnot
    have hmem : (i.val, q % 23) ∈ badPairs L2_277 := by
      simp only [badPairs, List.mem_filter, Bool.not_eq_true']
      refine ⟨mem_allPairs i.isLt (Nat.mod_lt q (by decide)), ?_⟩
      exact Bool.eq_false_iff.mpr (fun hc => hnot (List.contains_iff_mem.mp hc))
    exact checkRows_sound check_277_2 c0.1 hmem ⟨c0.2, c1.2, c2.2⟩
  let _ := p691_prime
  have c0 := sieve_cond (p := 691) (e := 30) (by decide) (by decide) (Or.inr rfl) hx'
    (94 : ZMod 691) 94 rfl (by decide)
  have c1 := sieve_cond (p := 691) (e := 30) (by decide) (by decide) (Or.inr rfl) hx'
    (288 : ZMod 691) 288 rfl (by decide)
  have c2 := sieve_cond (p := 691) (e := 30) (by decide) (by decide) (Or.inr rfl) hx'
    (309 : ZMod 691) 309 rfl (by decide)
  by_contra hnot
  have hmem : (i.val, q % 23) ∈ bad2_691 := by
    simp only [bad2_691, List.mem_filter, Bool.not_eq_true']
    refine ⟨h277, ?_⟩
    exact Bool.eq_false_iff.mpr (fun hc => hnot (List.contains_iff_mem.mp hc))
  exact checkRows_sound check_691_2 c0.1 hmem ⟨c0.2, c1.2, c2.2⟩

theorem solve_part1 {a b : ℤ} {k : ℕ} (hcop : IsCoprime a b) (heq : a ^ 3 + b ^ 23 = (2 : ℤ) ^ k) :
    3 ∣ k ∨ 23 ∣ k ∨ k % 69 = 1 := by
  by_cases hk0 : k = 0
  · subst hk0; left; exact dvd_zero 3
  by_cases hk1 : k = 1
  · subst hk1; right; right; decide
  by_cases hk3 : 3 ∣ k
  · exact Or.inl hk3
  have hk2 : 2 ≤ k := by omega
  let q := k / 3
  let j := k % 3
  have hkj : k = 3 * q + j := (Nat.div_add_mod k 3).symm
  have hj : j = 1 ∨ j = 2 := by
    have : j < 3 := Nat.mod_lt k (by decide)
    have : j ≠ 0 := fun h => hk3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have heq' : a ^ 3 + b ^ 23 = (2 : ℤ) ^ (3 * q + j) := hkj ▸ heq
  have cp3 : IsCoprime (3 : ℤ) b := coprime_three_of_cube_add_pow (by decide) hj heq'
  have cp : IsCoprime (b ^ 23) (3 * a ^ 2) :=
    (cp3.symm.mul_right (hcop.symm.pow_right)).pow_left
  have icp : IsCoprime ((b : Cubic) ^ 23) (3 * (a : Cubic) ^ 2) := by
    simpa using cp.intCast (R := Cubic)
  let s : Cubic := (2 : Cubic) ^ q * alpha ^ j
  let x := s - (a : Cubic)
  let y := s ^ 2 + s * (a : Cubic) + (a : Cubic) ^ 2
  have eqn : a ^ 3 + b ^ 23 = 2 ^ j * ((2 : ℤ) ^ q) ^ 3 := by
    rw [← pow_mul, Nat.mul_comm q 3, ← pow_add, Nat.add_comm]
    exact heq'
  have heq_c := congrArg (fun z : ℤ => (z : Cubic)) eqn
  push_cast at heq_c
  have ej : (alpha ^ j) ^ 3 = (alpha ^ 3) ^ j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have ss : s ^ 3 = (2 : Cubic) ^ j * ((2 : Cubic) ^ q) ^ 3 := by
    dsimp [s]; rw [mul_pow, ej, alpha_cubed, mul_comm]
  have hp : x * y = (b : Cubic) ^ 23 := by dsimp [x, y]; linear_combination ss - heq_c
  have diff : y - (s + 2 * (a : Cubic)) * x = 3 * (a : Cubic) ^ 2 := by dsimp [x, y]; ring
  have rel : IsRelPrime x y := by
    intro d ha hb
    apply icp.isRelPrime
    · rw [← hp]; exact ha.trans (dvd_mul_right _ _)
    · rw [← diff]; exact dvd_sub hb (dvd_mul_of_dvd_right ha _)
  let _ := IsBezout.toGCDDomain Cubic
  obtain ⟨w, u, hw⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr rel) hp
  obtain ⟨i, t, hu⟩ := unit_mod_23 u
  let w' : Cubic := w * (t : Cubic)
  have hxw : x = ((epsilon⁻¹ : Cubicˣ) : Cubic) ^ i.val * w' ^ 23 := by
    rw [← hw, hu, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    dsimp [w']
    ring
  have hs_2q : (2 : Cubic) ^ q = scalar ((2 : ℤ) ^ q) := by
    rw [scalar_eq]; push_cast; rfl
  have ha_sc : (a : Cubic) = scalar a := (scalar_eq a).symm
  have ha2 : alpha ^ 2 = ⟨0, 0, 1⟩ := by decide
  rcases hj with hj1 | hj2
  · have hxform : x = ⟨-a, (2 : ℤ) ^ q, 0⟩ := by
      dsimp [x, s]
      rw [hj1, pow_one, hs_2q, ha_sc, sub_eq_add_neg]
      apply ext <;> simp [alpha, scalar, add_a, add_b, add_c, neg_a, neg_b, neg_c, mul_a, mul_b, mul_c]
    rw [hxform] at hxw
    have hsieve := sieve_j1 hxw
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsieve
    rcases hsieve with ⟨_, hq15⟩ | ⟨_, hq0⟩
    · right; left
      refine ⟨(3 * (q / 23) + 2), ?_⟩
      omega
    · right; right
      omega
  · have hxform : x = ⟨-a, 0, (2 : ℤ) ^ q⟩ := by
      dsimp [x, s]
      rw [hj2, ha2, hs_2q, ha_sc, sub_eq_add_neg]
      apply ext <;> simp [scalar, add_a, add_b, add_c, neg_a, neg_b, neg_c, mul_a, mul_b, mul_c]
    rw [hxform] at hxw
    have hsieve := sieve_j2 hxw
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsieve
    rcases hsieve with ⟨_, hq7⟩ | ⟨_, hq7⟩
    · right; left
      refine ⟨(3 * (q / 23) + 1), ?_⟩
      omega
    · right; left
      refine ⟨(3 * (q / 23) + 1), ?_⟩
      omega

end Part1

namespace Part2NotThree

private theorem cube_gap_valuation {a k h : ℕ} (ha : 0 < a) (gap : a ^ 3 + 2 ^ k = 2 ^ h) : 3 ∣ k := by
  have less : k < h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by
    have := Nat.pow_pos (n := 3) ha
    omega)
  let z := 2 ^ (h - k) - 1
  have big : 1 < 2 ^ (h - k) := Nat.one_lt_two_pow (by omega)
  have pe : 2 ∣ 2 ^ (h - k) := dvd_pow_self _ (by omega)
  have oz : ¬ 2 ∣ z := by dsimp [z]; omega
  have nz : z ≠ 0 := by dsimp [z]; omega
  have f : a ^ 3 = 2 ^ k * z := by
    have ep : 2 ^ h = 2 ^ k * 2 ^ (h - k) := by rw [← pow_add]; congr 1; omega
    have ez : 2 ^ (h - k) = z + 1 := by dsimp [z]; omega
    rw [ep, ez, Nat.mul_add, Nat.mul_one] at gap
    omega
  have val := congrArg (fun n : ℕ => n.factorization 2) f
  rw [Nat.factorization_mul (by positivity) nz, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd oz,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at val
  exact ⟨a.factorization 2, by omega⟩

private theorem cube_gap_valuation_neg {m h k : ℕ} (hm : 0 < m) (hgap : m ^ 3 + 2 ^ (2 * h) = 2 ^ k) :
    3 ∣ 2 * h ∧ ∃ s : ℕ, h = 3 * s ∧ m = 2 ^ (2 * s) := by
  have less : 2 * h < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by
    have := Nat.pow_pos (n := 3) hm
    omega)
  let z := 2 ^ (k - 2 * h) - 1
  have big : 1 < 2 ^ (k - 2 * h) := Nat.one_lt_two_pow (by omega)
  have pe : 2 ∣ 2 ^ (k - 2 * h) := dvd_pow_self _ (by omega)
  have oz : ¬ 2 ∣ z := by dsimp [z]; omega
  have nz : z ≠ 0 := by dsimp [z]; omega
  have f : m ^ 3 = 2 ^ (2 * h) * z := by
    have ep : 2 ^ k = 2 ^ (2 * h) * 2 ^ (k - 2 * h) := by rw [← pow_add]; congr 1; omega
    have ez : 2 ^ (k - 2 * h) = z + 1 := by dsimp [z]; omega
    rw [ep, ez, Nat.mul_add, Nat.mul_one] at hgap
    omega
  have val := congrArg (fun n : ℕ => n.factorization 2) f
  rw [Nat.factorization_mul (by positivity) nz, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd oz,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at val
  have h3h : 3 ∣ h := by
    have h2 : 3 ∣ 2 * h := ⟨m.factorization 2, by omega⟩
    exact (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h2
  obtain ⟨s, rfl⟩ := h3h
  have hmul : (2 ^ (2 * s)) ^ 3 ∣ m ^ 3 := by
    rw [← pow_mul, show 2 * s * 3 = 2 * (3 * s) by omega, f]
    exact dvd_mul_right _ _
  have hdvd : 2 ^ (2 * s) ∣ m := Nat.pow_dvd_pow_iff (by omega) |>.mp hmul
  obtain ⟨q, rfl⟩ := hdvd
  have hq : q ^ 3 = z := by
    apply Nat.mul_left_cancel (pow_pos (Nat.two_pow_pos (2 * s)) 3)
    rw [← mul_pow, f, ← pow_mul, show 2 * s * 3 = 2 * (3 * s) by omega]
  have hqpos : 0 < q := by
    by_contra h0
    have : q = 0 := by omega
    subst this; norm_num at hq; exact nz hq.symm
  have hqp1 : q ^ 3 + 1 = 2 ^ (k - 2 * (3 * s)) := by dsimp [z] at hq; omega
  have hfac : (q + 1) * (q ^ 2 - q + 1) = 2 ^ (k - 2 * (3 * s)) := by
    have hqle : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
    zify [hqle]
    linarith
  have hdvd_odd : q ^ 2 - q + 1 ∣ 2 ^ (k - 2 * (3 * s)) :=
    ⟨q + 1, by rw [mul_comm (q ^ 2 - q + 1) (q + 1)]; exact hfac.symm⟩
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_odd
  have hodd : (q ^ 2 - q + 1) % 2 = 1 := by
    have hqle : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
    have hqmod : ((q ^ 2 - q + 1 : ℕ) : ℤ) % 2 = 1 := by
      rw [Nat.cast_add, Nat.cast_sub hqle, Nat.cast_pow, Nat.cast_one]
      rcases Int.emod_two_eq_zero_or_one (q : ℤ) with hq0 | hq1
      · obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hq0
        rw [hu]; ring_nf; omega
      · have hqeq : (q : ℤ) = 2 * ((q : ℤ) / 2) + 1 := by omega
        rw [hqeq]; ring_nf; omega
    omega
  have he0 : e = 0 := by
    by_contra hne
    have h2dvd : 2 ∣ q ^ 2 - q + 1 := he ▸ dvd_pow_self 2 hne
    omega
  rw [he0, pow_zero] at he
  have hq1 : q = 1 := by
    have hqle : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
    have hqq : q ^ 2 = q := by omega
    have : q * q = q * 1 := by simpa [sq] using hqq
    exact Nat.mul_left_cancel hqpos this
  rw [hq1, mul_one]
  exact ⟨⟨2 * s, by omega⟩, s, rfl, rfl⟩

theorem solve_part2_not_three {a b : ℤ} {k : ℕ} (ha : Odd a) (hb : Odd b)
    (hk : 2 < k) (hk3 : ¬ 3 ∣ k) (heq : a ^ 3 + b ^ 2 = (2 : ℤ) ^ k) :
    a = -17 ∧ b.natAbs = 71 ∧ k = 7 := by
  let q := k / 3
  let j := k % 3
  have hkj : k = 3 * q + j := (Nat.div_add_mod k 3).symm
  have hj : j = 1 ∨ j = 2 := by
    have : j < 3 := Nat.mod_lt k (by decide)
    have : j ≠ 0 := fun h => hk3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hqpos : 0 < q := by omega
  have heq' : a ^ 3 + b ^ 2 = (2 : ℤ) ^ (3 * q + j) := hkj ▸ heq
  have hcop : IsCoprime a b := by
    have h2 : a.natAbs.Coprime b.natAbs := by
      apply Nat.coprime_of_dvd
      intro p pp pa pb
      have hpa : (p : ℤ) ∣ a := Int.natCast_dvd.mpr pa
      have hpb : (p : ℤ) ∣ b := Int.natCast_dvd.mpr pb
      have hp2k : (p : ℤ) ∣ (2 : ℤ) ^ k := by
        rw [← heq]
        exact dvd_add (dvd_pow hpa (by decide)) (dvd_pow hpb (by decide))
      have hp2 : p ∣ 2 ^ k := Int.natCast_dvd_natCast.mp hp2k
      have hp2' : p ∣ 2 := pp.dvd_of_dvd_pow hp2
      have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp hp2'
      exact False.elim (by
        have : 2 ∣ a.natAbs := hp_eq ▸ pa
        obtain ⟨m, hm⟩ := ha
        omega)
    exact Int.isCoprime_iff_nat_coprime.mpr h2
  have cp3 : IsCoprime (3 : ℤ) b := coprime_three_of_cube_add_pow (by decide) hj heq'
  have cp : IsCoprime (b ^ 2) (3 * a ^ 2) := (cp3.symm.mul_right hcop.symm.pow_right).pow_left
  have icp : IsCoprime ((b : Cubic) ^ 2) (3 * (a : Cubic) ^ 2) := by simpa using cp.intCast (R := Cubic)
  let s : Cubic := (2 : Cubic) ^ q * alpha ^ j
  let x := s - (a : Cubic)
  let y := s ^ 2 + s * (a : Cubic) + (a : Cubic) ^ 2
  have eqn : a ^ 3 + b ^ 2 = 2 ^ j * ((2 : ℤ) ^ q) ^ 3 := by
    rw [← pow_mul, Nat.mul_comm q 3, ← pow_add, Nat.add_comm]
    exact heq'
  have heq_c := congrArg (fun z : ℤ => (z : Cubic)) eqn
  push_cast at heq_c
  have ej : (alpha ^ j) ^ 3 = (alpha ^ 3) ^ j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have ss : s ^ 3 = (2 : Cubic) ^ j * ((2 : Cubic) ^ q) ^ 3 := by
    dsimp [s]; rw [mul_pow, ej, alpha_cubed, mul_comm]
  have hp : x * y = (b : Cubic) ^ 2 := by dsimp [x, y]; linear_combination ss - heq_c
  have diff : y - (s + 2 * (a : Cubic)) * x = 3 * (a : Cubic) ^ 2 := by dsimp [x, y]; ring
  have rel : IsRelPrime x y := by
    intro d ha hb
    apply icp.isRelPrime
    · rw [← hp]; exact ha.trans (dvd_mul_right _ _)
    · rw [← diff]; exact dvd_sub hb (dvd_mul_of_dvd_right ha _)
  have hs_2q : (2 : Cubic) ^ q = scalar ((2 : ℤ) ^ q) := by rw [scalar_eq]; push_cast; rfl
  have ha_sc : (a : Cubic) = scalar a := (scalar_eq a).symm
  have ha2 : alpha ^ 2 = ⟨0, 0, 1⟩ := by decide
  have hxform : x = ⟨-a, if j = 1 then (2 : ℤ) ^ q else 0, if j = 2 then (2 : ℤ) ^ q else 0⟩ := by
    dsimp [x, s]
    rcases hj with hj1 | hj2
    · rw [hj1, pow_one, hs_2q, ha_sc, sub_eq_add_neg]
      apply ext <;> simp [alpha, scalar, add_a, add_b, add_c, neg_a, neg_b, neg_c, mul_a, mul_b, mul_c]
    · rw [hj2, ha2, hs_2q, ha_sc, sub_eq_add_neg]
      apply ext <;> simp [scalar, add_a, add_b, add_c, neg_a, neg_b, neg_c, mul_a, mul_b, mul_c]
  have hb_pos : 0 < b ^ 2 := by
    have hb_ne : b ≠ 0 := fun h => by obtain ⟨m, hm⟩ := hb; omega
    exact sq_pos_of_ne_zero hb_ne
  have hpos : 0 < CubicRing.norm x := by
    rw [hxform, CubicRing.norm]
    rcases hj with hj1 | hj2
    · rw [hj1]; simp only [↓reduceIte]
      rw [hj1] at eqn; norm_num at eqn ⊢; linarith
    · rw [hj2]; simp only [OfNat.ofNat_ne_one, ↓reduceIte]
      rw [hj2] at eqn; norm_num at eqn ⊢; linarith
  have hxa : x.a % 2 = 1 := by
    rw [hxform]
    change (-a) % 2 = 1
    obtain ⟨m, hm⟩ := ha
    omega
  have hxb : x.b % 2 = 0 := by
    rw [hxform]
    change (if j = 1 then (2 : ℤ) ^ q else 0) % 2 = 0
    have dv := dvd_pow_self (2 : ℤ) (show q ≠ 0 by omega)
    split <;> simp [Int.emod_eq_zero_of_dvd dv]
  obtain ⟨w, hw⟩ := integral_square rel hp hpos hxa hxb
  rw [hxform, pow_two] at hw
  have ha0 := congrArg (fun z : Cubic => z.a) hw
  have hb0 := congrArg (fun z : Cubic => z.b) hw
  have hc0 := congrArg (fun z : Cubic => z.c) hw
  simp only [mul_a, mul_b, mul_c] at ha0 hb0 hc0
  let P : ℤ := if j = 1 then (2 : ℤ) ^ q else 0
  let Q : ℤ := if j = 2 then (2 : ℤ) ^ q else 0
  have hwa : w.a ^ 2 + 4 * w.b * w.c = -a := by linear_combination ha0
  have hwb : 2 * w.a * w.b + 2 * w.c ^ 2 = P := by dsimp [P]; linear_combination hb0
  have hwc : 2 * w.a * w.c + w.b ^ 2 = Q := by dsimp [Q]; linear_combination hc0
  have hpq : P * Q = 0 := by
    dsimp [P, Q]
    rcases hj with hj1 | hj2 <;> [simp [hj1]; simp [hj2]]
  have hpow : 2 * P ^ 3 + 4 * Q ^ 3 = (2 : ℤ) ^ k := by
    dsimp [P, Q]
    rcases hj with hj1 | hj2
    · simp only [hj1]
      norm_num
      rw [hkj, hj1, ← pow_mul, Nat.mul_comm q 3, pow_add, pow_one]; ring
    · simp only [hj2]
      norm_num
      rw [hkj, hj2, ← pow_mul, Nat.mul_comm q 3, pow_add]; ring
  let T := 3 * w.a
  let S := 3 * (w.a ^ 2 - 2 * w.b * w.c)
  let N := w.a ^ 3 + 2 * w.b ^ 3 + 4 * w.c ^ 3 - 6 * w.a * w.b * w.c
  have ht : T ^ 2 = 2 * S - 3 * a := by dsimp [T, S]; linear_combination 3 * hwa
  have hs : S ^ 2 - 2 * T * N = 3 * a ^ 2 := by
    have e : S ^ 2 - 2 * T * N = 3 * ((w.a ^ 2 + 4 * w.b * w.c) ^ 2 -
        2 * (2 * w.a * w.b + 2 * w.c ^ 2) * (2 * w.a * w.c + w.b ^ 2)) := by
      dsimp [S, T, N]; ring
    rw [e, hwa, hwb, hwc]
    linear_combination -6 * hpq
  have hn : N ^ 2 + a ^ 3 = (2 : ℤ) ^ k := by
    have e : N ^ 2 = (w.a ^ 2 + 4 * w.b * w.c) ^ 3 + 2 * (2 * w.a * w.b + 2 * w.c ^ 2) ^ 3 +
        4 * (2 * w.a * w.c + w.b ^ 2) ^ 3 -
        6 * (w.a ^ 2 + 4 * w.b * w.c) * (2 * w.a * w.b + 2 * w.c ^ 2) * (2 * w.a * w.c + w.b ^ 2) := by
      dsimp [N]; ring
    rw [e, hwa, hwb, hwc]
    linear_combination hpow + 6 * a * hpq
  let A := S - a
  let B := T * S - N
  have eA : 2 * w.a * B = A ^ 2 := by
    have e3 : 2 * T * B = 3 * A ^ 2 := by dsimp [A, B]; linear_combination 2 * S * ht + hs
    dsimp [T] at e3; linarith only [e3]
  have eB : B ^ 2 = A ^ 3 + (2 : ℤ) ^ k := by
    dsimp [A, B]; linear_combination S ^ 2 * ht + S * hs + hn
  have dvdA : B ∣ A ^ 2 := ⟨2 * w.a, by linarith only [eA]⟩
  have dvdA3 : B ∣ A ^ 3 := dvdA.trans (pow_dvd_pow A (by decide : 2 ≤ 3))
  have dvdB : B ∣ (2 : ℤ) ^ k := by
    rw [show (2 : ℤ) ^ k = B ^ 2 - A ^ 3 by omega]
    exact dvd_sub (dvd_pow_self _ (by decide : 2 ≠ 0)) dvdA3
  have nd : B.natAbs ∣ (2 : ℕ) ^ k := by
    simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by decide] using (Int.natAbs_dvd_natAbs.mpr dvdB)
  obtain ⟨h, _, bh⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp nd
  have b2 : B ^ 2 = (2 : ℤ) ^ (2 * h) := by
    have n : (B.natAbs : ℤ) ^ 2 = B ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
    rw [← n, bh]
    push_cast
    rw [← pow_mul, Nat.mul_comm]
  have hBne : B ≠ 0 := by
    intro h0; rw [h0, Int.natAbs_zero] at bh; exact (Nat.two_pow_pos h).ne' bh.symm
  rcases lt_trichotomy (2 * h) k with hlt | heq2 | hgt
  · have hlt2 : (2 : ℤ) ^ (2 * h) < (2 : ℤ) ^ k := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    have hAneg : A ^ 3 < 0 := by linarith [b2, eB, hlt2]
    have hA_lt : A < 0 := by nlinarith [sq_nonneg A]
    let M := (-A).toNat
    have hMeq : (M : ℤ) = -A := Int.toNat_of_nonneg (by omega)
    have hMpos : 0 < M := by omega
    have hgap : M ^ 3 + 2 ^ (2 * h) = 2 ^ k := by
      zify
      rw [hMeq, show (-A) ^ 3 = -(A ^ 3) by ring]
      linarith only [eB, b2]
    obtain ⟨_, s, rfl, hM⟩ := cube_gap_valuation_neg hMpos hgap
    have hk_eq : k = 6 * s + 1 := by
      rw [hM, ← pow_mul, show 2 * s * 3 = 6 * s by omega,
        show 2 * (3 * s) = 6 * s by omega, show (2 ^ (6 * s) : ℕ) + 2 ^ (6 * s) = 2 ^ (6 * s + 1) by
          rw [pow_succ]; omega] at hgap
      exact (Nat.pow_right_inj (by decide : 1 < 2)).mp hgap.symm
    have hs_pos : 1 ≤ s := by omega
    have hAe : A.natAbs = 2 ^ (2 * s) := by omega
    have hnat : 2 * w.a.natAbs * B.natAbs = A.natAbs ^ 2 := by
      have := congrArg Int.natAbs eA
      simpa only [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by decide] using this
    rw [bh, hAe, ← pow_mul, show 2 * s * 2 = 4 * s by omega] at hnat
    have ha0_eq : 2 * w.a.natAbs = 2 ^ s := by
      apply Nat.mul_right_cancel (Nat.two_pow_pos (3 * s))
      rw [hnat, ← pow_add, show s + 3 * s = 4 * s by omega]
    have hs1 : s = 1 := by
      by_contra hne
      have hs2 : 2 ≤ s := by omega
      have h2wa : 2 ∣ w.a.natAbs := by
        have hdiv : 2 * 2 ∣ 2 * w.a.natAbs := by
          rw [ha0_eq, show s = 2 + (s - 2) by omega, pow_add]
          exact dvd_mul_right _ _
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdiv
      have h2waZ : (2 : ℤ) ∣ w.a := Int.natCast_dvd.mpr h2wa
      have h2a : (2 : ℤ) ∣ a := by
        rw [show a = -(w.a ^ 2 + 4 * w.b * w.c) by omega]
        exact (dvd_add (dvd_pow h2waZ (by decide)) ⟨2 * w.b * w.c, by ring⟩).neg_right
      obtain ⟨m, hm⟩ := ha
      omega
    subst hs1
    have hwa_sq : w.a ^ 2 = 1 := by
      have : w.a.natAbs = 1 := by omega
      have : w.a = 1 ∨ w.a = -1 := by omega
      rcases this with h1 | h1 <;> simp [h1]
    have hA4 : A = -4 := by omega
    have ha17 : a = -17 := by
      dsimp [T, A] at ht hA4
      rw [show (3 * w.a) ^ 2 = 9 * w.a ^ 2 by ring] at ht
      linarith only [ht, hA4, hwa_sq]
    have hb2 : b ^ 2 = 71 ^ 2 := by
      rw [ha17, hk_eq] at heq
      norm_num at heq
      linarith only [heq]
    have hbnat : b.natAbs = 71 := by
      have hbn2 : b.natAbs ^ 2 = 71 ^ 2 := by
        exact_mod_cast (by rw [Int.natCast_natAbs, sq_abs, hb2] : (b.natAbs : ℤ) ^ 2 = 71 ^ 2)
      by_contra hne
      rcases (by omega : b.natAbs ≤ 70 ∨ 72 ≤ b.natAbs) with h1 | h1
      · have hle := Nat.pow_le_pow_left h1 2; linarith only [hbn2, hle]
      · have hge := Nat.pow_le_pow_left h1 2; linarith only [hbn2, hge]
    exact ⟨ha17, hbnat, hk_eq⟩
  · rw [← heq2, b2] at eB
    have hA0 : A = 0 := by nlinarith only [show A ^ 3 = 0 by linarith only [eB], sq_nonneg A]
    rw [hA0, show (0 : ℤ) ^ 2 = 0 by rfl, mul_eq_zero] at eA
    rcases eA with hwa0 | hB0
    · have hwaz : w.a = 0 := by omega
      rw [hwaz] at hwa
      obtain ⟨m, hm⟩ := ha
      have hwa' : 4 * (w.b * w.c) = -(2 * m + 1) := by linarith only [hwa, hm]
      omega
    · exact (hBne hB0).elim
  · have hlt2 : (2 : ℤ) ^ k < (2 : ℤ) ^ (2 * h) := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hgt
    have hApos : 0 < A ^ 3 := by linarith only [b2, eB, hlt2]
    have hA_gt : 0 < A := by nlinarith only [hApos, sq_nonneg A]
    let m := A.toNat
    have hmeq : (m : ℤ) = A := Int.toNat_of_nonneg hA_gt.le
    have hmpos : 0 < m := by omega
    have hgap : m ^ 3 + 2 ^ k = 2 ^ (2 * h) := by
      zify
      rw [hmeq]
      linarith only [eB, b2]
    exact (hk3 (cube_gap_valuation hmpos hgap)).elim

end Part2NotThree

namespace Sqrt2Ring

open Zsqrtd

private theorem rounded_square (a : ℤ) (m : ℕ) (hm : 0 < m) :
    4 * (a - (m : ℤ) * a.bdiv m) ^ 2 ≤ (m : ℤ) ^ 2 := by
  rw [← Int.bmod_eq_self_sub_mul_bdiv]
  have lo := Int.le_bmod (x := a) hm
  have hi := Int.bmod_le (x := a) hm
  have h1 : 0 ≤ (m : ℤ) - 2 * a.bmod m := by omega
  have h2 : 0 ≤ (m : ℤ) + 2 * a.bmod m := by omega
  nlinarith only [mul_nonneg h1 h2]

private theorem even_of_sq_even {z : ℤ} (hz : 2 ∣ z ^ 2) : 2 ∣ z :=
  Int.prime_two.dvd_of_dvd_pow hz

private theorem eq_zero_of_norm_zero (x : Zsqrtd 2) (hx : x.norm = 0) : x = 0 := by
  rw [Zsqrtd.norm_def] at hx
  have ha : 2 ∣ x.re := even_of_sq_even ⟨x.im ^ 2, by nlinarith only [hx]⟩
  obtain ⟨u, hu⟩ := ha
  have hb : 2 ∣ x.im := even_of_sq_even ⟨u ^ 2, by
    have hx' := hx; rw [hu] at hx'; nlinarith only [hx']⟩
  obtain ⟨v, hv⟩ := hb
  by_cases h : u = 0 ∧ v = 0
  · rcases h with ⟨rfl, rfl⟩; apply Zsqrtd.ext <;> simp [hu, hv]
  · have hy : (⟨u, v⟩ : Zsqrtd 2).norm = 0 := by
      simp [Zsqrtd.norm_def]
      have hx' := hx; rw [hu, hv] at hx'; nlinarith only [hx']
    have hsmall : u.natAbs + v.natAbs < x.re.natAbs + x.im.natAbs := by
      rw [hu, hv, Int.natAbs_mul, Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]
      omega
    have he := eq_zero_of_norm_zero ⟨u, v⟩ hy
    exact False.elim (h ⟨congrArg Zsqrtd.re he, congrArg Zsqrtd.im he⟩)
termination_by x.re.natAbs + x.im.natAbs
decreasing_by exact hsmall

private theorem division (x y : Zsqrtd 2) (hy : y ≠ 0) :
    ∃ q : Zsqrtd 2, |(x - y * q).norm| < |y.norm| := by
  let s := y.norm
  let m := s.natAbs
  have hs0 : s ≠ 0 := fun h => hy (eq_zero_of_norm_zero y h)
  have hm0 : 0 < m := Int.natAbs_pos.mpr hs0
  let e := x * star y
  let q' : Zsqrtd 2 := ⟨e.re.bdiv m, e.im.bdiv m⟩
  let q : Zsqrtd 2 := if 0 ≤ s then q' else -q'
  refine ⟨q, ?_⟩
  have hsq : (s : Zsqrtd 2) * q = (m : Zsqrtd 2) * q' := by
    by_cases hs : 0 ≤ s
    · have hm : (m : ℤ) = s := by dsimp [m]; omega
      simp [q, ← hm]
    · have hm : (m : ℤ) = -s := by dsimp [m]; omega
      simp only [q, if_neg hs, mul_neg]
      rw [show (m : Zsqrtd 2) = -(s : Zsqrtd 2) by ext <;> simp [hm]]
      ring
  have hf : (x - y * q) * star y = e - (m : Zsqrtd 2) * q' := by
    dsimp only [e]
    rw [sub_mul, mul_assoc, mul_comm q (star y), ← mul_assoc, ← norm_eq_mul_conj]
    change e - (s : Zsqrtd 2) * q = e - (m : Zsqrtd 2) * q'
    rw [hsq]
  have h := congrArg Zsqrtd.norm hf
  rw [Zsqrtd.norm_mul, norm_conj] at h
  have rb := rounded_square e.re m hm0
  have ib := rounded_square e.im m hm0
  have h' : (e - (m : Zsqrtd 2) * q').norm =
      (e.re - m * e.re.bdiv m) ^ 2 - 2 * (e.im - m * e.im.bdiv m) ^ 2 := by
    simp [norm_def, q']; ring
  rw [h'] at h
  have hlo : -2 * (m : ℤ) ^ 2 ≤ 4 * ((x - y * q).norm * s) := by
    rw [h]
    nlinarith [sq_nonneg (e.re - m * e.re.bdiv m), ib]
  have hhi : 4 * ((x - y * q).norm * s) ≤ (m : ℤ) ^ 2 := by
    rw [h]
    nlinarith [rb, sq_nonneg (e.im - m * e.im.bdiv m)]
  have habs : 4 * |(x - y * q).norm * s| ≤ 2 * (m : ℤ) ^ 2 := by
    rcases abs_choice ((x - y * q).norm * s) with hs_eq | hs_eq <;> rw [hs_eq] <;>
      linarith only [hlo, hhi]
  have hm2 : 0 < (m : ℤ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hm0)
  have hlt : |(x - y * q).norm| * |s| < |s| * |s| := by
    rw [← abs_mul, show |s| * |s| = (m : ℤ) ^ 2 by
      dsimp [m]; rw [← Int.natCast_natAbs s]; ring]
    linarith only [habs, hm2]
  exact (mul_lt_mul_iff_of_pos_right (abs_pos.mpr hs0)).mp hlt

noncomputable def quotient (x y : Zsqrtd 2) : Zsqrtd 2 :=
  if h : y = 0 then 0 else (division x y h).choose

noncomputable instance : EuclideanDomain (Zsqrtd 2) where
  quotient := quotient
  quotient_zero _ := dif_pos rfl
  remainder x y := x - y * quotient x y
  quotient_mul_add_remainder_eq x y := by ring
  r x y := x.norm.natAbs < y.norm.natAbs
  r_wellFounded := (measure fun x : Zsqrtd 2 => x.norm.natAbs).wf
  remainder_lt x y hy := by
    rw [quotient, dif_neg hy]
    have transfer (a b : ℤ) (h : |a| < |b|) : a.natAbs < b.natAbs := by
      simp only [Int.abs_eq_natAbs] at h
      exact_mod_cast h
    exact transfer _ _ (division x y hy).choose_spec
  mul_left_not_lt x y hy := by
    rw [Zsqrtd.norm_mul, Int.natAbs_mul]
    have hb := Nat.pos_of_ne_zero (fun h => hy (eq_zero_of_norm_zero _ (Int.natAbs_eq_zero.mp h)))
    nlinarith only [Nat.mul_le_mul_left x.norm.natAbs hb]

noncomputable def rt2 : ℝ := Real.sqrt 2

theorem rt2_sq : rt2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem rt2_bounds : 1 < rt2 ∧ rt2 < 3 / 2 := by
  have h1 : (1 : ℝ) ^ 2 < rt2 ^ 2 := by rw [rt2_sq]; norm_num
  have h2 : rt2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [rt2_sq]; norm_num
  have hnn : 0 ≤ rt2 := Real.sqrt_nonneg 2
  exact ⟨by nlinarith, by nlinarith⟩

noncomputable def val2 : Zsqrtd 2 →+* ℝ where
  toFun z := z.re + z.im * rt2
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intro x y; simp; ring
  map_mul' := by
    intro x y
    simp only [re_mul, im_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination -(x.im : ℝ) * y.im * rt2_sq

def normHom2 : Zsqrtd 2 →* ℤ where
  toFun := Zsqrtd.norm
  map_one' := Zsqrtd.norm_one
  map_mul' := Zsqrtd.norm_mul

def eps2 : (Zsqrtd 2)ˣ := ⟨⟨1, 1⟩, ⟨-1, 1⟩, by decide, by decide⟩

theorem eps2_val : val2 (eps2 : Zsqrtd 2) = 1 + rt2 := by simp [val2, eps2]

theorem unit_in_interval2 (u : (Zsqrtd 2)ˣ) (hl : 1 ≤ val2 (u : Zsqrtd 2))
    (hh : val2 (u : Zsqrtd 2) < val2 (eps2 : Zsqrtd 2)) : u = 1 := by
  let x : Zsqrtd 2 := u
  have hnorm : x.norm = 1 ∨ x.norm = -1 := Int.isUnit_iff.mp (u.isUnit.map normHom2)
  have hprod : val2 x * val2 (star x) = (x.norm : ℝ) := by
    simp only [val2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, re_star, im_star, norm_def,
      Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    linear_combination -(x.im : ℝ) ^ 2 * rt2_sq
  have hstar_abs : -1 ≤ val2 (star x) ∧ val2 (star x) ≤ 1 := by
    have h1 : |val2 x * val2 (star x)| = 1 := by
      rw [hprod]
      rcases hnorm with hn | hn <;> simp [hn]
    rw [abs_mul] at h1
    have hvx : 1 ≤ |val2 x| := le_trans hl (le_abs_self _)
    have hvs : |val2 (star x)| ≤ 1 := by nlinarith [abs_nonneg (val2 (star x))]
    exact abs_le.mp hvs
  rw [eps2_val] at hh
  have hvx_val : val2 x = x.re + x.im * rt2 := rfl
  have hvs_val : val2 (star x) = x.re - x.im * rt2 := by simp [val2]; ring
  have hre : (0 : ℝ) ≤ 2 * x.re ∧ 2 * (x.re : ℝ) < 7 / 2 := by
    have := rt2_bounds
    constructor <;> linarith
  have him : (0 : ℝ) ≤ 2 * (x.im : ℝ) * rt2 ∧ 2 * (x.im : ℝ) * rt2 < 7 / 2 := by
    have := rt2_bounds
    constructor <;> linarith
  have hxre : x.re = 0 ∨ x.re = 1 := by
    have h0 : (0 : ℝ) ≤ x.re := by linarith
    have h2 : (x.re : ℝ) < 2 := by linarith
    have : (0 : ℤ) ≤ x.re := by exact_mod_cast h0
    have : x.re < 2 := by exact_mod_cast h2
    omega
  have hxim : x.im = 0 ∨ x.im = 1 := by
    have := rt2_bounds
    have h0 : (0 : ℝ) ≤ x.im := by nlinarith
    have h2 : (x.im : ℝ) < 2 := by nlinarith
    have : (0 : ℤ) ≤ x.im := by exact_mod_cast h0
    have : x.im < 2 := by exact_mod_cast h2
    omega
  apply Units.ext
  change x = 1
  rcases hxre with hre0 | hre1 <;> rcases hxim with him0 | him1
  · exfalso; simp [norm_def, hre0, him0] at hnorm
  · exfalso; simp [norm_def, hre0, him1] at hnorm
  · exact Zsqrtd.ext hre1 him0
  · exfalso; rw [hvx_val, hre1, him1] at hh; push_cast at hh; linarith

private theorem val2_zpow (u : (Zsqrtd 2)ˣ) (n : ℤ) :
    val2 ((u ^ n : (Zsqrtd 2)ˣ) : Zsqrtd 2) = val2 (u : Zsqrtd 2) ^ n := by
  change ((Units.map val2.toMonoidHom (u ^ n) : ℝˣ) : ℝ) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

private theorem positive_units2 (u : (Zsqrtd 2)ˣ) (hu : 0 < val2 (u : Zsqrtd 2)) :
    ∃ n : ℤ, u = eps2 ^ n := by
  have hegt : 1 < val2 (eps2 : Zsqrtd 2) := by rw [eps2_val]; linarith [rt2_bounds.1]
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow hu hegt
  let v : (Zsqrtd 2)ˣ := u / eps2 ^ n
  have epos : 0 < val2 (eps2 : Zsqrtd 2) := lt_trans zero_lt_one hegt
  have vp : val2 (v : Zsqrtd 2) = val2 (u : Zsqrtd 2) / val2 (eps2 : Zsqrtd 2) ^ n := by
    change val2 ((u : Zsqrtd 2) * ↑((eps2 ^ n)⁻¹ : (Zsqrtd 2)ˣ)) = _
    rw [map_mul, map_units_inv, val2_zpow, div_eq_mul_inv]
  have hvl : 1 ≤ val2 (v : Zsqrtd 2) := by
    rw [vp, le_div_iff₀ (zpow_pos epos _), one_mul]
    exact hn
  have hvh : val2 (v : Zsqrtd 2) < val2 (eps2 : Zsqrtd 2) := by
    rw [vp, div_lt_iff₀ (zpow_pos epos _)]
    rwa [zpow_add_one₀ epos.ne', mul_comm] at hn'
  exact ⟨n, div_eq_one.mp (unit_in_interval2 v hvl hvh)⟩

theorem all_units2 (u : (Zsqrtd 2)ˣ) : ∃ n : ℤ, u = eps2 ^ n ∨ u = -(eps2 ^ n) := by
  have hne : val2 (u : Zsqrtd 2) ≠ 0 := (u.isUnit.map val2).ne_zero
  rcases lt_or_gt_of_ne hne with h | h
  · have hn : 0 < val2 ((-u : (Zsqrtd 2)ˣ) : Zsqrtd 2) := by simpa using h
    obtain ⟨n, hn⟩ := positive_units2 (-u) hn
    exact ⟨n, Or.inr (by rw [← hn, neg_neg])⟩
  · exact (positive_units2 u h).imp (fun _ hm => Or.inl hm)

theorem unit_mod_cubes2 (u : (Zsqrtd 2)ˣ) :
    ∃ t : (Zsqrtd 2)ˣ, u = t ^ 3 ∨ u = eps2 * t ^ 3 ∨ u = eps2⁻¹ * t ^ 3 := by
  obtain ⟨n, hn | hn⟩ := all_units2 u
  · rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2
    · refine ⟨eps2 ^ (n / 3), Or.inl ?_⟩
      conv_lhs => rw [hn, show n = (n / 3) * 3 by omega, zpow_mul, zpow_ofNat]
    · refine ⟨eps2 ^ (n / 3), Or.inr (Or.inl ?_)⟩
      conv_lhs => rw [hn, show n = 1 + (n / 3) * 3 by omega, zpow_add, zpow_one, zpow_mul, zpow_ofNat]
    · refine ⟨eps2 ^ (n / 3 + 1), Or.inr (Or.inr ?_)⟩
      conv_lhs => rw [hn, show n = -1 + (n / 3 + 1) * 3 by omega, zpow_add, zpow_neg_one, zpow_mul, zpow_ofNat]
  · rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2
    · refine ⟨-(eps2 ^ (n / 3)), Or.inl ?_⟩
      conv_lhs => rw [hn, show n = (n / 3) * 3 by omega, zpow_mul, zpow_ofNat]
      rw [(by decide : Odd 3).neg_pow]
    · refine ⟨-(eps2 ^ (n / 3)), Or.inr (Or.inl ?_)⟩
      conv_lhs => rw [hn, show n = 1 + (n / 3) * 3 by omega, zpow_add, zpow_one, zpow_mul, zpow_ofNat]
      rw [(by decide : Odd 3).neg_pow, mul_neg]
    · refine ⟨-(eps2 ^ (n / 3 + 1)), Or.inr (Or.inr ?_)⟩
      conv_lhs => rw [hn, show n = -1 + (n / 3 + 1) * 3 by omega, zpow_add, zpow_neg_one, zpow_mul, zpow_ofNat]
      rw [(by decide : Odd 3).neg_pow, mul_neg]

end Sqrt2Ring

namespace ThueRing

structure Thue where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

theorem ext {x y : Thue} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; congr

instance : Add Thue := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg Thue := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Zero Thue := ⟨⟨0, 0, 0⟩⟩
instance : One Thue := ⟨⟨1, 0, 0⟩⟩
instance : Mul Thue := ⟨fun x y =>
  ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a - 3 * (x.b * y.c + x.c * y.b) + 2 * x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - 3 * x.c * y.c⟩⟩

theorem mul_a (x y : Thue) : (x * y).a = x.a * y.a + 2 * (x.b * y.c + x.c * y.b) := rfl
theorem mul_b (x y : Thue) :
    (x * y).b = x.a * y.b + x.b * y.a - 3 * (x.b * y.c + x.c * y.b) + 2 * x.c * y.c := rfl
theorem mul_c (x y : Thue) :
    (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a - 3 * x.c * y.c := rfl
theorem add_a (x y : Thue) : (x + y).a = x.a + y.a := rfl
theorem add_b (x y : Thue) : (x + y).b = x.b + y.b := rfl
theorem add_c (x y : Thue) : (x + y).c = x.c + y.c := rfl
theorem neg_a (x : Thue) : (-x).a = -x.a := rfl
theorem neg_b (x : Thue) : (-x).b = -x.b := rfl
theorem neg_c (x : Thue) : (-x).c = -x.c := rfl
theorem zero_a : (0 : Thue).a = 0 := rfl
theorem zero_b : (0 : Thue).b = 0 := rfl
theorem zero_c : (0 : Thue).c = 0 := rfl
theorem one_a : (1 : Thue).a = 1 := rfl
theorem one_b : (1 : Thue).b = 0 := rfl
theorem one_c : (1 : Thue).c = 0 := rfl

instance : CommRing Thue := by
  apply CommRing.ofMinimalAxioms <;> intros <;>
    apply ext <;> simp only [mul_a, mul_b, mul_c, add_a, add_b, add_c, neg_a, neg_b, neg_c,
      zero_a, zero_b, zero_c, one_a, one_b, one_c] <;> ring

def scalar (z : ℤ) : Thue := ⟨z, 0, 0⟩

theorem scalar_zero : scalar 0 = 0 := rfl
theorem scalar_one : scalar 1 = 1 := rfl
theorem scalar_add (m n : ℤ) : scalar m + scalar n = scalar (m + n) := by
  apply ext <;> simp [scalar, add_a, add_b, add_c]
theorem scalar_mul (m n : ℤ) : scalar m * scalar n = scalar (m * n) := by
  apply ext <;> simp [scalar, mul_a, mul_b, mul_c]
theorem scalar_pow (m : ℤ) (k : ℕ) : scalar m ^ k = scalar (m ^ k) := by
  induction k with
  | zero => simp [scalar_one]
  | succ k ih => rw [pow_succ, pow_succ, ih, scalar_mul]

def norm (x : Thue) : ℤ :=
  x.a * ((x.a - 3 * x.c) * (x.a - 3 * x.c) - x.b * (2 * x.c - 3 * x.b)) -
  2 * x.c * (x.b * (x.a - 3 * x.c) - x.c * (2 * x.c - 3 * x.b)) +
  2 * x.b * (x.b * x.b - x.c * (x.a - 3 * x.c))

theorem norm_mul (x y : Thue) : norm (x * y) = norm x * norm y := by
  dsimp [norm, mul_a, mul_b, mul_c]
  ring

theorem norm_one : norm 1 = 1 := by decide

def adj (x : Thue) : Thue :=
  ⟨x.a ^ 2 - 6 * x.a * x.c + 9 * x.c ^ 2 - 2 * x.b * x.c + 3 * x.b ^ 2,
   2 * x.c ^ 2 - x.a * x.b,
   x.b ^ 2 - x.a * x.c + 3 * x.c ^ 2⟩

theorem mul_adj (x : Thue) : x * adj x = scalar (norm x) := by
  apply ext <;> simp only [mul_a, mul_b, mul_c, adj, scalar, norm] <;> ring

def w0 : Thue := ⟨0, 1, 0⟩
def eta : Thue := ⟨1, -1, -1⟩
def etaInv : Thue := ⟨17, 3, 5⟩

def etaUnit : Thueˣ := ⟨eta, etaInv, by decide, by decide⟩

theorem eta_mul_inv : eta * etaInv = 1 := by decide
theorem inv_mul_eta : etaInv * eta = 1 := by decide
theorem norm_w0 : norm w0 = 2 := by decide
theorem norm_eta : norm eta = 1 := by decide

theorem exists_root : ∃ t : ℝ, t ∈ Set.Icc (596 / 1000 : ℝ) (597 / 1000) ∧ t ^ 3 + 3 * t - 2 = 0 := by
  let f : ℝ → ℝ := fun x => x ^ 3 + 3 * x - 2
  have hc : ContinuousOn f (Set.Icc (596 / 1000) (597 / 1000)) := by fun_prop
  have hlo : f (596 / 1000) ≤ 0 := by dsimp [f]; norm_num
  have hhi : 0 ≤ f (597 / 1000) := by dsimp [f]; norm_num
  have hiv := intermediate_value_Icc (by norm_num : (596 / 1000 : ℝ) ≤ 597 / 1000) hc ⟨hlo, hhi⟩
  rcases hiv with ⟨t, ht, hft⟩
  exact ⟨t, ht, hft⟩

def checkBox : Bool :=
  (List.range 23).all fun ai =>
    (List.range 6).all fun bi =>
      (List.range 6).all fun ci =>
        let a : ℤ := (ai : ℤ) - 2
        let b : ℤ := (bi : ℤ) - 1
        let c : ℤ := (ci : ℤ)
        !(norm ⟨a, b, c⟩ == 1 && decide (980 ≤ 1000 * a + 596 * b + 355 * c)) ||
          ((a == 1 && b == 0 && c == 0) || (a == 17 && b == 3 && c == 5))

theorem checkBox_true : checkBox = true := by decide +kernel

theorem box_sound {a b c : ℤ} (ha : -2 ≤ a ∧ a ≤ 20) (hb : -1 ≤ b ∧ b ≤ 4) (hc : 0 ≤ c ∧ c ≤ 5)
    (hn : norm ⟨a, b, c⟩ = 1) (hv : 980 ≤ 1000 * a + 596 * b + 355 * c) :
    (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 17 ∧ b = 3 ∧ c = 5) := by
  have h := checkBox_true
  dsimp [checkBox] at h
  rw [List.all_eq_true] at h
  have h1 := h (a + 2).toNat (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 (b + 1).toNat (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h2
  have h3 := h2 c.toNat (List.mem_range.mpr (by omega))
  have ha' : (((a + 2).toNat : ℕ) : ℤ) - 2 = a := by omega
  have hb' : (((b + 1).toNat : ℕ) : ℤ) - 1 = b := by omega
  have hc' : ((c.toNat : ℕ) : ℤ) = c := by omega
  rw [ha', hb', hc'] at h3
  simp [hn, hv] at h3
  tauto

noncomputable def thue_root : ℝ := exists_root.choose
theorem thue_root_mem : thue_root ∈ Set.Icc (596 / 1000 : ℝ) (597 / 1000) := exists_root.choose_spec.1
theorem thue_root_eq : thue_root ^ 3 + 3 * thue_root - 2 = 0 := exists_root.choose_spec.2

noncomputable def realVal : Thue →+* ℝ where
  toFun x := x.a + x.b * thue_root + x.c * thue_root ^ 2
  map_zero' := by simp [zero_a, zero_b, zero_c]
  map_one' := by simp [one_a, one_b, one_c]
  map_add' := by intro x y; simp only [add_a, add_b, add_c, Int.cast_add]; ring
  map_mul' := by
    intro x y
    simp only [mul_a, mul_b, mul_c, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    linear_combination -((x.b : ℝ) * y.c + x.c * y.b + x.c * y.c * thue_root) * thue_root_eq

private theorem realVal_mul_Q (x : Thue) :
    realVal x * ((x.a - thue_root / 2 * x.b - (thue_root ^ 2 / 2 + 3) * x.c) ^ 2 +
      (3 * thue_root ^ 2 + 12) / 4 * (x.b - thue_root * x.c) ^ 2) = (norm x : ℝ) := by
  dsimp only [realVal, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, norm]
  push_cast
  linear_combination (-3 * (x.a : ℝ) * x.b * x.c + (x.b : ℝ) ^ 3 + 3 * (x.b : ℝ) * x.c ^ 2 +
    (x.c : ℝ) ^ 3 * (thue_root ^ 3 + 3 * thue_root + 2)) * thue_root_eq

theorem etaInv_gt_one : 1 < realVal etaInv := by
  have ht := thue_root_mem
  have hlo : (596 / 1000 : ℝ) ≤ thue_root := ht.1
  dsimp [realVal, etaInv]
  push_cast
  nlinarith only [hlo]

theorem unit_in_interval_thue (u : Thueˣ) (hn : norm (u : Thue) = 1)
    (hl : 1 ≤ realVal (u : Thue)) (hh : realVal (u : Thue) < realVal etaInv) : u = 1 := by
  let x : Thue := u
  let t := thue_root
  have ht : (596 / 1000 : ℝ) ≤ t ∧ t ≤ 597 / 1000 := thue_root_mem
  let L : ℝ := x.a - t / 2 * x.b - (t ^ 2 / 2 + 3) * x.c
  let M : ℝ := x.b - t * x.c
  let Q : ℝ := L ^ 2 + (3 * t ^ 2 + 12) / 4 * M ^ 2
  have hNQ : realVal x * Q = (norm x : ℝ) := realVal_mul_Q x
  have hQnn : 0 ≤ Q := by dsimp [Q]; positivity
  have hQ1 : Q ≤ 1 := by
    rw [hn, Int.cast_one] at hNQ
    nlinarith only [hl, hQnn, hNQ]
  have hM2 : M ^ 2 ≤ 1 / 3 := by
    dsimp [Q] at hQ1
    have ht3 : 3 ≤ (3 * t ^ 2 + 12) / 4 := by nlinarith only [sq_nonneg t]
    nlinarith only [hQ1, ht3, sq_nonneg L, sq_nonneg M]
  have hMabs : -1 ≤ M ∧ M ≤ 1 := by
    constructor <;> nlinarith only [hM2]
  have hL2 : L ^ 2 ≤ 1 := by
    dsimp [Q] at hQ1
    nlinarith only [hQ1, show 0 ≤ (3 * t ^ 2 + 12) / 4 * M ^ 2 by positivity]
  have hLabs : -1 ≤ L ∧ L ≤ 1 := by
    constructor <;> nlinarith only [hL2]
  have hval_hi : realVal x < 21 := by
    have he : realVal etaInv < 21 := by
      dsimp [realVal, etaInv]
      push_cast
      nlinarith only [ht.1, ht.2]
    exact hh.trans he
  have hval_eq : realVal x = (x.a : ℝ) + t * x.b + t ^ 2 * x.c := by
    dsimp [realVal]; ring
  have hlin : realVal x - L = (3 / 2 * t) * M + (3 * t ^ 2 + 3) * x.c := by
    dsimp [L, M]; rw [hval_eq]; ring
  have hcoef_lo : (4 : ℝ) ≤ 3 * t ^ 2 + 3 := by nlinarith only [ht.1]
  have hlo' : (-1 : ℝ) < x.c := by
    have htm_hi : (3 / 2 * t) * M ≤ 3 / 2 * t := by nlinarith only [ht.1, hMabs.2]
    have h1 : 0 ≤ (3 * t ^ 2 + 3) * x.c + 3 / 2 * t := by
      have hlx : 1 ≤ realVal x := hl
      linarith only [hlx, hLabs.2, hlin, htm_hi]
    have ht_hi : 3 / 2 * t < 4 := by linarith only [ht.2]
    nlinarith only [h1, hcoef_lo, ht_hi]
  have hc_hi : (x.c : ℝ) < 6 := by
    have htm_lo : -(3 / 2 * t) ≤ (3 / 2 * t) * M := by nlinarith only [ht.1, hMabs.1]
    have htm_lo' : (-1 : ℝ) ≤ (3 / 2 * t) * M := by linarith only [htm_lo, ht.2]
    have h1 : (3 * t ^ 2 + 3) * x.c < 23 := by
      linarith only [hval_hi, hLabs.1, hlin, htm_lo']
    nlinarith only [h1, hcoef_lo]
  have hc_int : 0 ≤ x.c ∧ x.c ≤ 5 := by
    have hloI : -1 < x.c := by exact_mod_cast hlo'
    have hhiI : x.c < 6 := by exact_mod_cast hc_hi
    omega
  have hcR : (0 : ℝ) ≤ x.c ∧ (x.c : ℝ) ≤ 5 := ⟨by exact_mod_cast hc_int.1, by exact_mod_cast hc_int.2⟩
  have hb_int : -1 ≤ x.b ∧ x.b ≤ 4 := by
    have h1 : (-2 : ℝ) < x.b := by dsimp [M] at hMabs; nlinarith only [hMabs.1, ht.1, hcR.1]
    have h2 : (x.b : ℝ) < 5 := by dsimp [M] at hMabs; nlinarith only [hMabs.2, ht.1, ht.2, hcR.1, hcR.2]
    have h1I : -2 < x.b := by exact_mod_cast h1
    have h2I : x.b < 5 := by exact_mod_cast h2
    omega
  have hbR : (-1 : ℝ) ≤ x.b ∧ (x.b : ℝ) ≤ 4 := ⟨by exact_mod_cast hb_int.1, by exact_mod_cast hb_int.2⟩
  have ha_int : -2 ≤ x.a ∧ x.a ≤ 20 := by
    have ht2_pos : 0 ≤ t ^ 2 / 2 + 3 := by positivity
    have ht2_hi : t ^ 2 / 2 + 3 ≤ 4 := by nlinarith only [ht.1, ht.2]
    have h1 : (-3 : ℝ) < x.a := by
      dsimp [L] at hLabs
      nlinarith only [hLabs.1, ht.1, ht.2, hbR.1, hbR.2, hcR.1, ht2_pos]
    have h2 : (x.a : ℝ) < 21 := by
      dsimp [L] at hLabs
      nlinarith only [hLabs.2, ht.1, ht.2, hbR.1, hbR.2, hcR.2, ht2_hi]
    have h1I : -3 < x.a := by exact_mod_cast h1
    have h2I : x.a < 21 := by exact_mod_cast h2
    omega
  have hv980 : 980 ≤ 1000 * x.a + 596 * x.b + 355 * x.c := by
    have ht2_lo : (355 / 1000 : ℝ) ≤ t ^ 2 := by nlinarith only [ht.1]
    have ht2_hi : t ^ 2 ≤ 357 / 1000 := by nlinarith only [ht.1, ht.2]
    have h1 : (1000 : ℝ) ≤ 1000 * realVal x := by
      have hlx : 1 ≤ realVal x := hl
      linarith only [hlx]
    have hdiff : 1000 * realVal x - (1000 * x.a + 596 * x.b + 355 * x.c) ≤ 14 := by
      rw [hval_eq]
      nlinarith only [ht.1, ht.2, ht2_lo, ht2_hi, hbR.1, hbR.2, hcR.1, hcR.2]
    have hR : (980 : ℝ) < 1000 * x.a + 596 * x.b + 355 * x.c := by linarith only [h1, hdiff]
    exact_mod_cast hR.le
  rcases box_sound ha_int hb_int hc_int hn hv980 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · apply Units.ext
    change x = 1
    exact ext h1 h2 h3
  · exfalso
    have heq : x = etaInv := ext h1 h2 h3
    change realVal x < realVal etaInv at hh
    rw [heq] at hh
    exact lt_irrefl _ hh

private theorem realVal_zpow (u : Thueˣ) (n : ℤ) :
    realVal ((u ^ n : Thueˣ) : Thue) = realVal (u : Thue) ^ n := by
  change ((Units.map realVal.toMonoidHom (u ^ n) : ℝˣ) : ℝ) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

theorem all_norm_one_units (u : Thueˣ) (hn : norm (u : Thue) = 1) :
    ∃ n : ℤ, (u : Thue) = (etaUnit ^ n : Thueˣ) := by
  have hu_pos : 0 < realVal (u : Thue) := by
    have hNQ := realVal_mul_Q (u : Thue)
    rw [hn, Int.cast_one] at hNQ
    have hnn : 0 ≤ (((u : Thue).a - thue_root / 2 * (u : Thue).b - (thue_root ^ 2 / 2 + 3) * (u : Thue).c) ^ 2 +
        (3 * thue_root ^ 2 + 12) / 4 * ((u : Thue).b - thue_root * (u : Thue).c) ^ 2) := by positivity
    by_contra hle
    have : realVal (u : Thue) ≤ 0 := by linarith
    nlinarith only [this, hnn, hNQ]
  have hegt : 1 < realVal (etaUnit⁻¹ : Thueˣ) := etaInv_gt_one
  obtain ⟨m, hm, hm'⟩ := exists_mem_Ico_zpow hu_pos hegt
  let v : Thueˣ := u / etaUnit⁻¹ ^ m
  have epos : 0 < realVal ((etaUnit⁻¹ : Thueˣ) : Thue) := lt_trans zero_lt_one hegt
  have vp : realVal (v : Thue) = realVal (u : Thue) / realVal ((etaUnit⁻¹ : Thueˣ) : Thue) ^ m := by
    change realVal ((u : Thue) * ↑((etaUnit⁻¹ ^ m)⁻¹ : Thueˣ)) = _
    rw [map_mul, map_units_inv, realVal_zpow, div_eq_mul_inv]
  have hvl : 1 ≤ realVal (v : Thue) := by
    rw [vp, le_div_iff₀ (zpow_pos epos _), one_mul]
    exact hm
  have hvh : realVal (v : Thue) < realVal etaInv := by
    rw [vp, div_lt_iff₀ (zpow_pos epos _)]
    change realVal (u : Thue) < realVal ((etaUnit⁻¹ : Thueˣ) : Thue) * realVal ((etaUnit⁻¹ : Thueˣ) : Thue) ^ m
    rw [zpow_add_one₀ epos.ne', mul_comm] at hm'
    exact hm'
  have hnv : norm (v : Thue) = 1 := by
    change norm ((u : Thue) * ↑((etaUnit⁻¹ ^ m)⁻¹ : Thueˣ)) = 1
    rw [norm_mul, hn, one_mul]
    have hne : ∀ k : ℤ, norm ((etaUnit ^ k : Thueˣ) : Thue) = 1 := by
      intro k
      induction k with
      | zero => simp [norm_one]
      | succ k ih =>
        rw [zpow_add, zpow_one, Units.val_mul, norm_mul, ih, one_mul]
        exact norm_eta
      | pred k ih =>
        rw [zpow_sub, zpow_one, Units.val_mul, norm_mul, ih, one_mul]
        exact (by decide : norm etaInv = 1)
    rw [inv_zpow, inv_inv]
    exact hne m
  have hv1 := unit_in_interval_thue v hnv hvl hvh
  refine ⟨-m, ?_⟩
  have huv : u = etaUnit⁻¹ ^ m := div_eq_one.mp hv1
  rw [huv, inv_zpow, zpow_neg]

def delta : Thue := ⟨8, -11, -5⟩
def deltaInv : Thue := ⟨2392, 425, 713⟩

theorem eta_cube : eta ^ 3 = 1 + 3 * delta := by decide
theorem etaInv_cube : etaInv ^ 3 = 1 + 3 * deltaInv := by decide

def scaleT (k : ℤ) (x : Thue) : Thue := ⟨k * x.a, k * x.b, k * x.c⟩

theorem scaleT_eq (k : ℤ) (x : Thue) : scaleT k x = scalar k * x := by
  apply ext <;> simp [scaleT, scalar, mul_a, mul_b, mul_c]

theorem three_pow_expansion (d : Thue) : ∀ v : ℕ,
    ∃ d' : Thue, (1 + scalar 3 * d) ^ (3 ^ v) = 1 + scalar (3 ^ (v + 1)) * d' ∧
      d'.a % 3 = d.a % 3 ∧ d'.b % 3 = d.b % 3 ∧ d'.c % 3 = d.c % 3 := by
  intro v
  induction v with
  | zero =>
    refine ⟨d, by simp, rfl, rfl, rfl⟩
  | succ v ih =>
    obtain ⟨d', hd', ha, hb, hc⟩ := ih
    let s3 := (3 : ℤ) ^ (v + 1)
    let x := scalar s3 * d'
    have hcube : (1 + x) ^ 3 = 1 + scalar 3 * x + scalar 3 * x ^ 2 + x ^ 3 := by
      have h3 : (3 : Thue) = scalar 3 := by decide
      rw [← h3]; ring
    let d'' := d' + scalar s3 * d' ^ 2 + scalar (3 ^ (2 * v + 1)) * d' ^ 3
    have hpow : (1 + scalar 3 * d) ^ (3 ^ (v + 1)) =
        1 + scalar (3 ^ (v + 1 + 1)) * d'' := by
      rw [pow_succ, pow_mul, hd']
      change (1 + x) ^ 3 = 1 + scalar (3 ^ (v + 2)) * d''
      rw [hcube]
      dsimp [x, d'', s3]
      rw [mul_pow, mul_pow, scalar_pow, scalar_pow]
      rw [← mul_assoc (scalar 3) (scalar (3 ^ (v + 1))) d',
        ← mul_assoc (scalar 3) (scalar ((3 ^ (v + 1)) ^ 2)) (d' ^ 2),
        scalar_mul 3, scalar_mul 3]
      have e1 : 3 * (3 : ℤ) ^ (v + 1) = 3 ^ (v + 2) := by rw [pow_succ']; ring
      have e2 : 3 * ((3 : ℤ) ^ (v + 1)) ^ 2 = 3 ^ (v + 2) * 3 ^ (v + 1) := by
        rw [← pow_mul, pow_succ', show (v + 1) * 2 = (v + 1) + (v + 1) by omega, pow_add]; ring
      have e3 : ((3 : ℤ) ^ (v + 1)) ^ 3 = 3 ^ (v + 2) * 3 ^ (2 * v + 1) := by
        rw [← pow_mul, show (v + 1) * 3 = (v + 2) + (2 * v + 1) by omega, pow_add]
      rw [e1, e2, e3, ← scalar_mul (3 ^ (v + 2)) (3 ^ (v + 1)),
        ← scalar_mul (3 ^ (v + 2)) (3 ^ (2 * v + 1)),
        mul_assoc (scalar (3 ^ (v + 2))), mul_assoc (scalar (3 ^ (v + 2)))]
      ring
    have hmul3 (m : ℤ) (z : Thue) (hm : 3 ∣ m) :
        (scalar m * z).a % 3 = 0 ∧ (scalar m * z).b % 3 = 0 ∧ (scalar m * z).c % 3 = 0 := by
      obtain ⟨t, rfl⟩ := hm
      simp [scalar, mul_a, mul_b, mul_c, Int.mul_emod]
    have hm1 : (3 : ℤ) ∣ s3 := dvd_pow_self 3 (by omega)
    have hm2 : (3 : ℤ) ∣ 3 ^ (2 * v + 1) := dvd_pow_self 3 (by omega)
    have h1 := hmul3 s3 (d' ^ 2) hm1
    have h2 := hmul3 (3 ^ (2 * v + 1)) (d' ^ 3) hm2
    refine ⟨d'', hpow, ?_, ?_, ?_⟩ <;>
      simp only [d'', add_a, add_b, add_c] <;> omega

theorem pow_u0_expansion {s : ℕ} (hs : 1 ≤ s) (d : Thue) (u0 : ℕ) :
    ∃ r : Thue, (1 + scalar (3 ^ s) * d) ^ u0 =
      1 + scalar (3 ^ s * u0) * d + scalar (3 ^ (s + 1)) * r := by
  induction u0 with
  | zero => exact ⟨0, by simp [scalar_zero]⟩
  | succ u0 ih =>
    obtain ⟨r, ihr⟩ := ih
    have hdiv : 3 ^ (s + 1) ∣ (3 : ℤ) ^ s * (3 ^ s * u0) := by
      have : (3 : ℤ) ^ s * (3 ^ s * u0) = 3 ^ (s + 1) * (3 ^ (s - 1) * u0) := by
        have hss : s + s = (s + 1) + (s - 1) := by omega
        calc (3 : ℤ) ^ s * (3 ^ s * u0) = (3 ^ s * 3 ^ s) * u0 := by ring
          _ = 3 ^ (s + s) * u0 := by rw [← pow_add]
          _ = 3 ^ ((s + 1) + (s - 1)) * u0 := by rw [hss]
          _ = 3 ^ (s + 1) * (3 ^ (s - 1) * u0) := by rw [pow_add]; ring
      exact ⟨3 ^ (s - 1) * u0, this⟩
    obtain ⟨q1, hq1⟩ := hdiv
    let r' := r + scalar (3 ^ s) * d * r + scalar q1 * d ^ 2
    refine ⟨r', ?_⟩
    rw [pow_succ, ihr]
    have h1 : (1 + scalar (3 ^ s * ↑u0) * d + scalar (3 ^ (s + 1)) * r) * (1 + scalar (3 ^ s) * d) =
        1 + (scalar (3 ^ s * ↑u0) + scalar (3 ^ s)) * d +
        scalar (3 ^ s * (3 ^ s * ↑u0)) * d ^ 2 +
        scalar (3 ^ (s + 1)) * (r + scalar (3 ^ s) * d * r) := by
      rw [← scalar_mul (3 ^ s) (3 ^ s * ↑u0)]
      ring
    rw [h1, scalar_add, hq1, ← scalar_mul (3 ^ (s + 1)) q1, show (3 : ℤ) ^ s * ↑u0 + 3 ^ s = 3 ^ s * ↑(u0 + 1) by
      push_cast; ring]
    dsimp [r']
    ring

theorem three_pow_part {m : ℕ} (hm : 0 < m) :
    ∃ v u0 : ℕ, m = 3 ^ v * u0 ∧ 0 < u0 ∧ ¬ 3 ∣ u0 := by
  let v := m.factorization 3
  let u0 := m / 3 ^ v
  have hdv : 3 ^ v ∣ m := Nat.ordProj_dvd m 3
  have hm_eq : m = 3 ^ v * u0 := (Nat.mul_div_cancel' hdv).symm
  have hu0_pos : 0 < u0 := Nat.div_pos (Nat.le_of_dvd hm hdv) (pow_pos (by decide) v)
  have hu0_ndvd : ¬ 3 ∣ u0 := by
    intro h3
    have hmul : 3 ^ (v + 1) ∣ m := by
      rw [hm_eq, pow_succ]
      exact mul_dvd_mul_left (3 ^ v) h3
    have hle := Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hm.ne' |>.mp hmul
    omega
  exact ⟨v, u0, hm_eq, hu0_pos, hu0_ndvd⟩

theorem mod3_mul_c (x y : Thue) :
    (x * y).c % 3 = (x.a * y.c + x.b * y.b + x.c * y.a) % 3 := by
  rw [mul_c]
  have h : x.a * y.c + x.b * y.b + x.c * y.a - 3 * x.c * y.c =
      (x.a * y.c + x.b * y.b + x.c * y.a) - 3 * (x.c * y.c) := by ring
  rw [h]
  omega

theorem skolem_3adic {n k0 b' : ℤ} (h : w0 * (etaUnit ^ n : Thueˣ) = ⟨2 * k0, -b', 0⟩) :
    n = 0 := by
  let r : ℕ := (n % 3).toNat
  let m : ℤ := n / 3
  have hr0 : 0 ≤ n % 3 := Int.emod_nonneg n (by decide)
  have hr3 : n % 3 < 3 := Int.emod_lt_of_pos n (by decide)
  have hnm : n = (r : ℤ) + 3 * m := by dsimp [r, m]; omega
  have hsplit : (etaUnit ^ n : Thueˣ) = etaUnit ^ r * (etaUnit ^ (3 : ℤ)) ^ m := by
    conv_lhs => rw [hnm]
    rw [zpow_add, zpow_natCast, zpow_mul]
  have heta3_pos : ((etaUnit ^ (3 : ℤ) : Thueˣ) : Thue) = 1 + scalar 3 * delta := by
    change eta ^ 3 = 1 + scalar 3 * delta
    decide
  have heta3_neg : (((etaUnit ^ (3 : ℤ))⁻¹ : Thueˣ) : Thue) = 1 + scalar 3 * deltaInv := by
    change etaInv ^ 3 = 1 + scalar 3 * deltaInv
    decide
  have hc0 : (w0 * ((etaUnit ^ n : Thueˣ) : Thue)).c = 0 := by rw [h]
  have hm_congr : ∀ z : ℤ, ∃ q : Thue, ((etaUnit ^ (3 : ℤ)) ^ z : Thueˣ) = 1 + scalar 3 * q ∧
      (w0 * eta ^ 2 * q).c % 3 = 0 := by
    intro z
    rcases le_or_gt 0 z with hz | hz
    · obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      have h1 : (((etaUnit ^ (3 : ℤ)) ^ (u : ℤ) : Thueˣ) : Thue) = (1 + scalar 3 * delta) ^ u := by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, heta3_pos]
      obtain ⟨r', hr'⟩ := pow_u0_expansion (by decide : 1 ≤ 1) delta u
      rw [pow_one] at hr'
      refine ⟨scalar (u : ℤ) * delta + scalar 3 * r', ?_, ?_⟩
      · rw [h1, hr', show (3 : ℤ) ^ (1 + 1) = 3 * 3 by decide, ← scalar_mul 3 3, ← scalar_mul 3 (u : ℤ)]
        ring
      · have hw2 : w0 * eta ^ 2 = ⟨-8, 17, -6⟩ := by decide
        have hd : delta = ⟨8, -11, -5⟩ := rfl
        have hc1 : (w0 * eta ^ 2 * (scalar (u : ℤ) * delta)).c % 3 = 0 := by
          simp only [hw2, hd, scalar, mul_a, mul_b, mul_c]
          ring_nf
          omega
        have hc2 : (w0 * eta ^ 2 * (scalar 3 * r')).c % 3 = 0 := by
          simp only [hw2, scalar, mul_a, mul_b, mul_c]
          ring_nf
          omega
        rw [mul_add, add_c, Int.add_emod, hc1, hc2]
        decide
    · obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -z by omega)
      have h1 : (((etaUnit ^ (3 : ℤ)) ^ z : Thueˣ) : Thue) = (1 + scalar 3 * deltaInv) ^ u := by
        have hzu : z = -(u : ℤ) := by omega
        rw [hzu, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, heta3_neg]
      obtain ⟨r', hr'⟩ := pow_u0_expansion (by decide : 1 ≤ 1) deltaInv u
      rw [pow_one] at hr'
      refine ⟨scalar (u : ℤ) * deltaInv + scalar 3 * r', ?_, ?_⟩
      · rw [h1, hr', show (3 : ℤ) ^ (1 + 1) = 3 * 3 by decide, ← scalar_mul 3 3, ← scalar_mul 3 (u : ℤ)]
        ring
      · have hw2 : w0 * eta ^ 2 = ⟨-8, 17, -6⟩ := by decide
        have hdi : deltaInv = ⟨2392, 425, 713⟩ := rfl
        have hc1 : (w0 * eta ^ 2 * (scalar (u : ℤ) * deltaInv)).c % 3 = 0 := by
          simp only [hw2, hdi, scalar, mul_a, mul_b, mul_c]
          ring_nf
          omega
        have hc2 : (w0 * eta ^ 2 * (scalar 3 * r')).c % 3 = 0 := by
          simp only [hw2, scalar, mul_a, mul_b, mul_c]
          ring_nf
          omega
        rw [mul_add, add_c, Int.add_emod, hc1, hc2]
        decide
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr0' | hr1' | hr2'
  · by_contra hne
    have hm0 : m ≠ 0 := by omega
    rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
    · let M := (-m).toNat
      have hM : (M : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      have hMpos : 0 < M := by omega
      obtain ⟨v, u0, hM_eq, hu0_pos, hu0_ndvd⟩ := three_pow_part hMpos
      have hpow_m : ((etaUnit ^ n : Thueˣ) : Thue) = (1 + scalar 3 * deltaInv) ^ M := by
        have hn' : n = 3 * (-(M : ℤ)) := by omega
        rw [hn', zpow_mul, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
        change (((etaUnit ^ (3 : ℤ))⁻¹ : Thueˣ) : Thue) ^ M = _
        rw [heta3_neg]
      obtain ⟨d', hd', ha', hb', hc'⟩ := three_pow_expansion deltaInv v
      obtain ⟨rem, hrem⟩ := pow_u0_expansion (by omega : 1 ≤ v + 1) d' u0
      have heta_eq : ((etaUnit ^ n : Thueˣ) : Thue) =
          1 + scalar (3 ^ (v + 1) * u0) * d' + scalar (3 ^ (v + 2)) * rem := by
        rw [hpow_m, hM_eq, pow_mul, hd']
        exact hrem
      rw [heta_eq, mul_add, mul_add, mul_one, add_c, add_c] at hc0
      have hc_w0 : w0.c = 0 := rfl
      have hmul_w0 (z : Thue) (s : ℤ) : (w0 * (scalar s * z)).c = s * z.b := by
        simp only [w0, scalar, mul_a, mul_b, mul_c]; ring
      rw [hc_w0, hmul_w0, hmul_w0, zero_add] at hc0
      have hdiv : (3 : ℤ) ^ (v + 2) ∣ 3 ^ (v + 1) * u0 * d'.b := by
        refine ⟨-rem.b, by linarith⟩
      have hdiv' : (3 : ℤ) ∣ (u0 : ℤ) * d'.b := by
        have hpos : (0 : ℤ) < 3 ^ (v + 1) := by positivity
        rw [pow_succ] at hdiv
        rw [mul_assoc (3 ^ (v + 1)) (u0 : ℤ) d'.b] at hdiv
        exact (mul_dvd_mul_iff_left hpos.ne').mp hdiv
      have hprime3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
      rcases hprime3.dvd_or_dvd hdiv' with h3u | h3d
      · exact hu0_ndvd (Int.natCast_dvd_natCast.mp h3u)
      · have hmod : d'.b % 3 = 2 := by rw [hb']; decide
        omega
    · let M := m.toNat
      have hM : (M : ℤ) = m := Int.toNat_of_nonneg (by omega)
      have hMpos : 0 < M := by omega
      obtain ⟨v, u0, hM_eq, hu0_pos, hu0_ndvd⟩ := three_pow_part hMpos
      have hpow_m : ((etaUnit ^ n : Thueˣ) : Thue) = (1 + scalar 3 * delta) ^ M := by
        have hn' : n = 3 * (M : ℤ) := by omega
        rw [hn', zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, heta3_pos]
      obtain ⟨d', hd', ha', hb', hc'⟩ := three_pow_expansion delta v
      obtain ⟨rem, hrem⟩ := pow_u0_expansion (by omega : 1 ≤ v + 1) d' u0
      have heta_eq : ((etaUnit ^ n : Thueˣ) : Thue) =
          1 + scalar (3 ^ (v + 1) * u0) * d' + scalar (3 ^ (v + 2)) * rem := by
        rw [hpow_m, hM_eq, pow_mul, hd']
        exact hrem
      rw [heta_eq, mul_add, mul_add, mul_one, add_c, add_c] at hc0
      have hc_w0 : w0.c = 0 := rfl
      have hmul_w0 (z : Thue) (s : ℤ) : (w0 * (scalar s * z)).c = s * z.b := by
        simp only [w0, scalar, mul_a, mul_b, mul_c]; ring
      rw [hc_w0, hmul_w0, hmul_w0, zero_add] at hc0
      have hdiv : (3 : ℤ) ^ (v + 2) ∣ 3 ^ (v + 1) * u0 * d'.b := by
        refine ⟨-rem.b, by linarith⟩
      have hdiv' : (3 : ℤ) ∣ (u0 : ℤ) * d'.b := by
        have hpos : (0 : ℤ) < 3 ^ (v + 1) := by positivity
        rw [pow_succ] at hdiv
        rw [mul_assoc (3 ^ (v + 1)) (u0 : ℤ) d'.b] at hdiv
        exact (mul_dvd_mul_iff_left hpos.ne').mp hdiv
      have hprime3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
      rcases hprime3.dvd_or_dvd hdiv' with h3u | h3d
      · exact hu0_ndvd (Int.natCast_dvd_natCast.mp h3u)
      · have hmod : d'.b % 3 = 1 := by rw [hb']; decide
        omega
  · obtain ⟨q, hq, _⟩ := hm_congr m
    have hfull : w0 * ((etaUnit ^ n : Thueˣ) : Thue) = w0 * eta + scalar 3 * (w0 * eta * q) := by
      rw [hsplit, Units.val_mul, hr1', pow_one, hq]
      change w0 * ((eta : Thue) * (1 + scalar 3 * q)) = _
      ring
    rw [hfull, add_c] at hc0
    have hc1 : (w0 * eta).c = -1 := by decide
    have hc2 : (scalar 3 * (w0 * eta * q)).c = 3 * (w0 * eta * q).c := by
      rw [scalar, mul_c]; ring
    rw [hc1, hc2] at hc0
    omega
  · obtain ⟨q, hq, hqmod⟩ := hm_congr m
    have hfull : w0 * ((etaUnit ^ n : Thueˣ) : Thue) = w0 * eta ^ 2 + scalar 3 * (w0 * eta ^ 2 * q) := by
      rw [hsplit, Units.val_mul, hr2', hq]
      change w0 * (eta ^ 2 * (1 + scalar 3 * q)) = _
      ring
    rw [hfull, add_c] at hc0
    have hc1 : (w0 * eta ^ 2).c = -6 := by decide
    have hc2 : (scalar 3 * (w0 * eta ^ 2 * q)).c = 3 * (w0 * eta ^ 2 * q).c := by
      rw [scalar, mul_c]; ring
    rw [hc1, hc2] at hc0
    omega

end ThueRing

namespace Part2Three

open Sqrt2Ring ThueRing

private theorem odd_of_sq_odd {n : ℕ} (h : n ^ 2 % 2 = 1) : Odd n := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
    have h2 : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
    rw [h2] at h
    omega
  · exact Nat.odd_iff.mpr h1

private theorem odd_of_mul_odd {u v : ℤ} (h : Odd (u * v)) : Odd u := by
  rw [Int.odd_iff] at h ⊢
  rw [Int.mul_emod] at h
  rcases Int.emod_two_eq_zero_or_one u with hu | hu <;>
    rcases Int.emod_two_eq_zero_or_one v with hv | hv <;> simp_all

private theorem solve_g1 {a b : ℤ} {t : ℕ} (ht : 0 < t) (ha : Odd a) (hb : Odd b)
    (hdq : ((2 : ℤ) ^ t - a).natAbs.Coprime ((2 : ℤ) ^ (2 * t) + (2 : ℤ) ^ t * a + a ^ 2).natAbs)
    (heq : a ^ 3 + b ^ 2 = (2 : ℤ) ^ (3 * t)) :
    a = 7 ∧ b.natAbs = 13 ∧ 3 * t = 9 := by
  let d : ℤ := (2 : ℤ) ^ t - a
  let q : ℤ := (2 : ℤ) ^ (2 * t) + (2 : ℤ) ^ t * a + a ^ 2
  have ha_ne : a ≠ 0 := fun h => by obtain ⟨m, hm⟩ := ha; omega
  have h22 : (2 : ℤ) ^ (2 * t) = ((2 : ℤ) ^ t) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
  have h3 : (2 : ℤ) ^ (3 * t) = ((2 : ℤ) ^ t) ^ 3 := by rw [← pow_mul, Nat.mul_comm]
  have h4q : 4 * q = ((2 : ℤ) ^ (t + 1) + a) ^ 2 + 3 * a ^ 2 := by
    dsimp [q]; rw [pow_succ, h22]; ring
  have hqpos : 0 < q := by nlinarith only [h4q, sq_nonneg ((2 : ℤ) ^ (t + 1) + a), sq_pos_of_ne_zero ha_ne]
  have hmul : d * q = b ^ 2 := by
    dsimp [d, q]; rw [h22]; linear_combination -heq - h3
  have hb2pos : 0 < b ^ 2 := sq_pos_of_ne_zero (fun h => by obtain ⟨m, hm⟩ := hb; omega)
  have hdpos : 0 < d := by nlinarith only [hb2pos, hqpos, hmul]
  have hnat_mul : d.natAbs * q.natAbs = b.natAbs ^ 2 := by
    zify
    rw [abs_of_nonneg hdpos.le, abs_of_nonneg hqpos.le, sq_abs, hmul]
  have get {u v : ℕ} (c : u.Coprime v) (prod : u * v = b.natAbs ^ 2) : ∃ w : ℕ, u = w ^ 2 :=
    exists_eq_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr (Nat.coprime_iff_isRelPrime.mp c)) prod
  obtain ⟨x, hx⟩ := get hdq hnat_mul
  obtain ⟨y, hy⟩ := get hdq.symm ((Nat.mul_comm _ _).trans hnat_mul)
  have hdx : d = (x : ℤ) ^ 2 := by
    have : (d.natAbs : ℤ) = d := by rw [Int.natCast_natAbs, abs_of_nonneg hdpos.le]
    rw [← this, hx]; push_cast; rfl
  have hqy : q = (y : ℤ) ^ 2 := by
    have : (q.natAbs : ℤ) = q := by rw [Int.natCast_natAbs, abs_of_nonneg hqpos.le]
    rw [← this, hy]; push_cast; rfl
  have hbm : Odd (b ^ 2) := hb.pow
  have hdq_odd : Odd (d * q) := hmul ▸ hbm
  have hxodd : Odd x := by
    have hdo : Odd d := odd_of_mul_odd hdq_odd
    have hxm : (x ^ 2 : ℕ) % 2 = 1 := by
      have h1 : (x : ℤ) ^ 2 % 2 = 1 := by rw [← hdx]; exact Int.odd_iff.mp hdo
      exact_mod_cast h1
    exact odd_of_sq_odd hxm
  have hyodd : Odd y := by
    have hqo : Odd q := odd_of_mul_odd ((mul_comm d q).symm ▸ hdq_odd)
    have hym : (y ^ 2 : ℕ) % 2 = 1 := by
      have h1 : (y : ℤ) ^ 2 % 2 = 1 := by rw [← hqy]; exact Int.odd_iff.mp hqo
      exact_mod_cast h1
    exact odd_of_sq_odd hym
  have ha_eq : a = (2 : ℤ) ^ t - (x : ℤ) ^ 2 := by linarith only [hdx]
  have hidentity : (2 * (y : ℤ)) ^ 2 - (2 * (x : ℤ) ^ 2 - 3 * (2 : ℤ) ^ t) ^ 2 = 3 * (2 : ℤ) ^ (2 * t) := by
    have hqsub : 4 * q = 4 * (x : ℤ) ^ 4 - 12 * (2 : ℤ) ^ t * (x : ℤ) ^ 2 + 12 * (2 : ℤ) ^ (2 * t) := by
      dsimp [q]; rw [ha_eq, h22]; ring
    rw [hqy, h22] at hqsub
    rw [h22]
    linear_combination hqsub
  by_cases ht1 : t = 1
  · subst ht1
    obtain ⟨m, hm⟩ := hxodd
    have h4 : (2 * (x : ℤ) ^ 2 - 3 * 2 ^ 1) = 4 * (2 * (m : ℤ) ^ 2 + 2 * m - 1) := by
      rw [hm]; push_cast; ring
    rw [h4] at hidentity
    norm_num at hidentity
    have hy4 : (y : ℤ) ^ 2 = 4 * (2 * (m : ℤ) ^ 2 + 2 * m - 1) ^ 2 + 3 := by linarith only [hidentity]
    obtain ⟨k, rfl⟩ := hyodd
    push_cast at hy4
    ring_nf at hy4
    omega
  · have ht2 : 2 ≤ t := by omega
    let u1 : ℤ := (y : ℤ) - (x : ℤ) ^ 2 + 3 * (2 : ℤ) ^ (t - 1)
    let u2 : ℤ := (y : ℤ) + (x : ℤ) ^ 2 - 3 * (2 : ℤ) ^ (t - 1)
    have hu_sum : u1 + u2 = 2 * (y : ℤ) := by dsimp [u1, u2]; ring
    have hu_prod' : 4 * (u1 * u2) = 3 * (2 : ℤ) ^ (2 * t) := by
      have h2t : (2 : ℤ) ^ t = 2 * (2 : ℤ) ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
        ring
      dsimp [u1, u2]
      rw [← hidentity, h2t]
      ring
    have hu_prod'' : u1 * u2 = 3 * (2 : ℤ) ^ (2 * t - 2) := by
      have h22t : (2 : ℤ) ^ (2 * t) = 4 * (2 : ℤ) ^ (2 * t - 2) := by
        conv_lhs => rw [show 2 * t = (2 * t - 2) + 2 by omega, pow_add]
        ring
      rw [h22t] at hu_prod'
      linarith only [hu_prod']
    have hypos : 0 < (y : ℤ) := by exact_mod_cast hyodd.pos
    have hupos1 : 0 < u1 := by
      have hprod : 0 < u1 * u2 := by rw [hu_prod'']; positivity
      nlinarith only [hprod, hu_sum, hypos]
    have hupos2 : 0 < u2 := by
      have hprod : 0 < u1 * u2 := by rw [hu_prod'']; positivity
      nlinarith only [hprod, hu_sum, hypos]
    have heven_prod : (2 : ℤ) ∣ u1 * u2 := by
      rw [hu_prod'', show 2 * t - 2 = (2 * t - 3) + 1 by omega, pow_succ]
      exact ⟨3 * (2 : ℤ) ^ (2 * t - 3), by ring⟩
    have heven_both : (2 : ℤ) ∣ u1 ∧ (2 : ℤ) ∣ u2 := by
      have h2u : 2 ∣ u1 ∨ 2 ∣ u2 := Int.prime_two.dvd_or_dvd heven_prod
      rcases h2u with h1 | h2
      · exact ⟨h1, by
          have : u2 = 2 * (y : ℤ) - u1 := by linarith [hu_sum]
          rw [this]; exact dvd_sub ⟨y, rfl⟩ h1⟩
      · exact ⟨by
          have : u1 = 2 * (y : ℤ) - u2 := by linarith [hu_sum]
          rw [this]; exact dvd_sub ⟨y, rfl⟩ h2, h2⟩
    obtain ⟨v1Z, hv1Z⟩ := heven_both.1
    obtain ⟨v2Z, hv2Z⟩ := heven_both.2
    let v1 := v1Z.toNat
    let v2 := v2Z.toNat
    have hv1pos : 0 < v1 := by omega
    have hv2pos : 0 < v2 := by omega
    have hv_sum : v1 + v2 = y := by omega
    have hv_diff : (v2 : ℤ) - (v1 : ℤ) = (x : ℤ) ^ 2 - 3 * (2 : ℤ) ^ (t - 1) := by
      dsimp [u1, u2] at hv1Z hv2Z
      omega
    by_cases ht2' : t = 2
    · subst ht2'
      have hv_prod : v1 * v2 = 3 := by
        zify
        rw [show (v1 : ℤ) = v1Z by omega, show (v2 : ℤ) = v2Z by omega]
        rw [hv1Z, hv2Z] at hu_prod''
        norm_num at hu_prod''
        linarith only [hu_prod'']
      have hcases2 : (v1 = 1 ∧ v2 = 3) ∨ (v1 = 3 ∧ v2 = 1) := by
        have hv1le : v1 ≤ 3 := by nlinarith only [hv_prod, hv2pos]
        have hv2le : v2 ≤ 3 := by nlinarith only [hv_prod, hv1pos]
        interval_cases v1 <;> interval_cases v2 <;> simp_all
      obtain ⟨k, rfl⟩ := hyodd
      rcases hcases2 with ⟨hv1e, hv2e⟩ | ⟨hv1e, hv2e⟩ <;> omega
    · have ht3 : 3 ≤ t := by omega
      have hv_prod : v1 * v2 = 3 * 2 ^ (2 * t - 4) := by
        zify
        rw [show (v1 : ℤ) = v1Z by omega, show (v2 : ℤ) = v2Z by omega]
        have h22' : (2 : ℤ) ^ (2 * t - 2) = 4 * (2 : ℤ) ^ (2 * t - 4) := by
          conv_lhs => rw [show 2 * t - 2 = (2 * t - 4) + 2 by omega, pow_add]
          ring
        rw [h22', hv1Z, hv2Z] at hu_prod''
        linarith only [hu_prod'']
      have hpar : v1 % 2 = 1 ∨ v2 % 2 = 1 := by
        obtain ⟨k, hk⟩ := hyodd
        omega
      have hfactor : ∀ {u w : ℕ}, u * w = 3 * 2 ^ (2 * t - 4) → u % 2 = 1 →
          u = 1 ∨ u = 3 := by
        intro u w huw huo
        have hud : u ∣ 3 * 2 ^ (2 * t - 4) := ⟨w, huw.symm⟩
        have hcop : Nat.Coprime u (2 ^ (2 * t - 4)) :=
          (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr huo)).pow_right _
        have hu3 : u ∣ 3 := hcop.dvd_of_dvd_mul_right hud
        have : u ≤ 3 := Nat.le_of_dvd (by decide) hu3
        interval_cases u <;> simp_all
      have hcases : (v1 = 1 ∧ v2 = 3 * 2 ^ (2 * t - 4)) ∨
          (v1 = 3 ∧ v2 = 2 ^ (2 * t - 4)) ∨
          (v2 = 1 ∧ v1 = 3 * 2 ^ (2 * t - 4)) ∨
          (v2 = 3 ∧ v1 = 2 ^ (2 * t - 4)) := by
        rcases hpar with h1 | h2
        · rcases hfactor hv_prod h1 with hv1e | hv1e
          · left; exact ⟨hv1e, by rw [hv1e, one_mul] at hv_prod; exact hv_prod⟩
          · right; left; exact ⟨hv1e, by rw [hv1e] at hv_prod; omega⟩
        · rcases hfactor (by rw [mul_comm]; exact hv_prod) h2 with hv2e | hv2e
          · right; right; left; exact ⟨hv2e, by rw [hv2e, mul_one] at hv_prod; exact hv_prod⟩
          · right; right; right; exact ⟨hv2e, by rw [hv2e] at hv_prod; omega⟩
      rcases hcases with ⟨hv1e, hv2⟩ | ⟨hv1e, hv2⟩ | ⟨hv2e, hv1⟩ | ⟨hv2e, hv1⟩
      · have hxsq : (x : ℤ) ^ 2 = 3 * (2 : ℤ) ^ (2 * t - 4) + 3 * (2 : ℤ) ^ (t - 1) - 1 := by
          rw [hv1e, hv2] at hv_diff; push_cast at hv_diff; linarith only [hv_diff]
        have h4a : (4 : ℤ) ∣ (2 : ℤ) ^ (2 * t - 4) := by
          simpa only [show (2 : ℤ) ^ 2 = 4 by norm_num] using pow_dvd_pow (2 : ℤ) (by omega : 2 ≤ 2 * t - 4)
        have h4b : (4 : ℤ) ∣ (2 : ℤ) ^ (t - 1) := by
          simpa only [show (2 : ℤ) ^ 2 = 4 by norm_num] using pow_dvd_pow (2 : ℤ) (by omega : 2 ≤ t - 1)
        obtain ⟨u, hu⟩ := h4a
        obtain ⟨v, hv⟩ := h4b
        obtain ⟨m, hm⟩ := hxodd
        have hxsq' : ((2 * m + 1 : ℕ) : ℤ) ^ 2 = 4 * (3 * u + 3 * v) - 1 := by
          rw [← hm, hxsq, hu, hv]; ring
        push_cast at hxsq'
        ring_nf at hxsq'
        omega
      · have hxsq : (x : ℤ) ^ 2 = (2 : ℤ) ^ (2 * t - 4) + 3 * (2 : ℤ) ^ (t - 1) - 3 := by
          rw [hv1e, hv2] at hv_diff; push_cast at hv_diff; linarith only [hv_diff]
        by_cases ht3' : t = 3
        · subst ht3'; norm_num at hxsq
          have hxr : x ≤ 3 ∨ 4 ≤ x := by omega
          rcases hxr with hx3 | hx4
          · interval_cases x <;> norm_num at hxsq
          · have : (16 : ℤ) ≤ (x : ℤ) ^ 2 := by
              have hx4' : (4 : ℤ) ≤ x := by exact_mod_cast hx4
              nlinarith only [hx4']
            linarith only [hxsq, this]
        · have ht4 : 4 ≤ t := by omega
          have h8a : (8 : ℤ) ∣ (2 : ℤ) ^ (2 * t - 4) := by
            simpa only [show (2 : ℤ) ^ 3 = 8 by norm_num] using pow_dvd_pow (2 : ℤ) (by omega : 3 ≤ 2 * t - 4)
          have h8b : (8 : ℤ) ∣ (2 : ℤ) ^ (t - 1) := by
            simpa only [show (2 : ℤ) ^ 3 = 8 by norm_num] using pow_dvd_pow (2 : ℤ) (by omega : 3 ≤ t - 1)
          obtain ⟨u, hu⟩ := h8a
          obtain ⟨v, hv⟩ := h8b
          obtain ⟨m, hm⟩ := hxodd
          have hm8 : ((2 * (m : ℤ) + 1) ^ 2) % 8 = 1 := by
            have : (2 * (m : ℤ) + 1) ^ 2 = 4 * m * (m + 1) + 1 := by ring
            rw [this]
            rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1
            · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hm0
              rw [hk]; ring_nf; omega
            · have hm_eq : (m : ℤ) = 2 * (m / 2) + 1 := by omega
              rw [hm_eq]; ring_nf; omega
          have hxsq' : (2 * (m : ℤ) + 1) ^ 2 = 8 * (u + 3 * v) - 3 := by
            have hxm : (x : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
            rw [hxm] at hxsq
            rw [hxsq, hu, hv]; ring
          omega
      · have hxsq : (x : ℤ) ^ 2 = 1 + 3 * (2 : ℤ) ^ (t - 1) - 3 * (2 : ℤ) ^ (2 * t - 4) := by
          rw [hv2e, hv1] at hv_diff; push_cast at hv_diff; linarith only [hv_diff]
        by_cases ht3' : t = 3
        · subst ht3'; norm_num at hxsq
          have hx1 : x = 1 := by
            rcases hxsq with hx1 | hx1
            · exact hx1
            · omega
          have ha7 : a = 7 := by rw [ha_eq, hx1]; norm_num
          have hb2 : b ^ 2 = 13 ^ 2 := by rw [ha7] at heq; norm_num at heq; linarith only [heq]
          have hbn : b.natAbs = 13 := by
            have hbn2 : b.natAbs ^ 2 = 13 ^ 2 := by
              exact_mod_cast (by rw [Int.natCast_natAbs, sq_abs, hb2] : (b.natAbs : ℤ) ^ 2 = 13 ^ 2)
            by_contra hne
            rcases (by omega : b.natAbs ≤ 12 ∨ 14 ≤ b.natAbs) with h1 | h1
            · have hle := Nat.pow_le_pow_left h1 2; linarith only [hbn2, hle]
            · have hge := Nat.pow_le_pow_left h1 2; linarith only [hbn2, hge]
          exact ⟨ha7, hbn, rfl⟩
        · have ht4 : 4 ≤ t := by omega
          have hpow_le : (2 : ℤ) ^ t ≤ (2 : ℤ) ^ (2 * t - 4) :=
            pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega)
          have h2t : (2 : ℤ) ^ t = 2 * (2 : ℤ) ^ (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
            ring
          have h8 : (8 : ℤ) ≤ (2 : ℤ) ^ (t - 1) := by
            simpa only [show (2 : ℤ) ^ 3 = 8 by norm_num] using
              pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega : 3 ≤ t - 1)
          have hxpos2 : 0 < (x : ℤ) ^ 2 := sq_pos_of_ne_zero (show (x : ℤ) ≠ 0 by exact_mod_cast hxodd.pos.ne')
          linarith only [hxsq, hpow_le, h2t, h8, hxpos2]
      · have hxsq : (x : ℤ) ^ 2 = 3 + 3 * (2 : ℤ) ^ (t - 1) - (2 : ℤ) ^ (2 * t - 4) := by
          rw [hv2e, hv1] at hv_diff; push_cast at hv_diff; linarith only [hv_diff]
        by_cases ht3' : t = 3
        · subst ht3'; norm_num at hxsq
          have hxr : x ≤ 3 ∨ 4 ≤ x := by omega
          rcases hxr with hx3 | hx4
          · interval_cases x <;> norm_num at hxsq
          · have hx4' : (4 : ℤ) ≤ x := by exact_mod_cast hx4
            nlinarith only [hxsq, hx4']
        by_cases ht4' : t = 4
        · subst ht4'; norm_num at hxsq
          have hxr : x ≤ 3 ∨ 4 ≤ x := by omega
          rcases hxr with hx3 | hx4
          · interval_cases x <;> norm_num at hxsq
          · have hx4' : (4 : ℤ) ≤ x := by exact_mod_cast hx4
            nlinarith only [hxsq, hx4']
        · have ht5 : 5 ≤ t := by omega
          have hpow_le : (2 : ℤ) ^ (t + 1) ≤ (2 : ℤ) ^ (2 * t - 4) :=
            pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega)
          have h2t1 : (2 : ℤ) ^ (t + 1) = 4 * (2 : ℤ) ^ (t - 1) := by
            conv_lhs => rw [show t + 1 = (t - 1) + 2 by omega, pow_add]
            ring
          have h16 : (16 : ℤ) ≤ (2 : ℤ) ^ (t - 1) := by
            simpa only [show (2 : ℤ) ^ 4 = 16 by norm_num] using
              pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega : 4 ≤ t - 1)
          have hxpos2 : 0 < (x : ℤ) ^ 2 := sq_pos_of_ne_zero (show (x : ℤ) ≠ 0 by exact_mod_cast hxodd.pos.ne')
          linarith only [hxsq, hpow_le, h2t1, h16, hxpos2]

private theorem solve_k3 {a b : ℤ} (ha : Odd a) (hb : Odd b) (heq : a ^ 3 + b ^ 2 = 8) :
    a = -1 ∧ b.natAbs = 3 := by
  by_cases ha0 : 0 ≤ a
  · have ha1 : a = 1 := by
      have : a ^ 3 ≤ 8 := by linarith [sq_nonneg b]
      have : a < 3 := by
        by_contra h
        have : 3 ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by omega) (by omega) 3
        omega
      obtain ⟨m, rfl⟩ := ha
      omega
    rw [ha1] at heq
    have hb7 : b ^ 2 = 7 := by linarith
    have : b ≤ 2 ∨ 3 ≤ b := by omega
    rcases this with h2 | h3
    · have : -3 ≤ b ∨ b ≤ -4 := by omega
      rcases this with h2' | h4
      · interval_cases b <;> norm_num at hb7
      · nlinarith
    · nlinarith
  · let c : ℤ := -a
    have hcpos : 0 < c := by omega
    have hcodd : Odd c := ha.neg
    have hbc : b ^ 2 - 8 = c ^ 3 := by dsimp [c]; linarith
    let x2 : Zsqrtd 2 := ⟨b, 2⟩
    let y2 : Zsqrtd 2 := ⟨b, -2⟩
    have hprod2 : x2 * y2 = (c : Zsqrtd 2) ^ 3 := by
      have hc3 : (c : Zsqrtd 2) ^ 3 = ((c ^ 3 : ℤ) : Zsqrtd 2) := by push_cast; rfl
      rw [hc3]
      apply Zsqrtd.ext
      · change b * b + 2 * (2 * -2) = c ^ 3
        linarith only [hbc]
      · change b * -2 + 2 * b = 0
        ring
    have hc_cop2 : IsCoprime c (2 : ℤ) := by
      apply IsCoprime.symm
      apply Int.prime_two.irreducible.coprime_iff_not_dvd.mpr
      intro h2
      obtain ⟨m, hm⟩ := hcodd
      omega
    have hicp2 : IsCoprime ((c : Zsqrtd 2) ^ 3) ((2 : Zsqrtd 2) ^ 5) := by
      have h := ((hc_cop2.pow_left (m := 3)).pow_right (n := 5)).map (Int.castRingHom (Zsqrtd 2))
      simpa only [eq_intCast, Int.cast_pow, Int.cast_ofNat] using h
    have hdiff2 : (x2 - y2) * ⟨0, 4⟩ = (2 : Zsqrtd 2) ^ 5 := by
      have h25 : (2 : Zsqrtd 2) ^ 5 = ((32 : ℤ) : Zsqrtd 2) := by push_cast; rfl
      rw [h25]
      apply Zsqrtd.ext <;> simp [x2, y2, Zsqrtd.re_mul, Zsqrtd.im_mul]
    have hrel2 : IsRelPrime x2 y2 := by
      intro d hd1 hd2
      apply hicp2.isRelPrime
      · rw [← hprod2]; exact hd1.trans (dvd_mul_right _ _)
      · rw [← hdiff2]; exact (dvd_sub hd1 hd2).trans (dvd_mul_right _ _)
    let _ := IsBezout.toGCDDomain (Zsqrtd 2)
    obtain ⟨w, u, hw⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr hrel2) hprod2
    obtain ⟨t, ht0 | ht1 | htm1⟩ := unit_mod_cubes2 u
    · let w' : Zsqrtd 2 := w * (t : Zsqrtd 2)
      have hxw : x2 = w' ^ 3 := by
        rw [← hw, ht0, Units.val_pow_eq_pow_val]; dsimp [w']; ring
      have him := congrArg Zsqrtd.im hxw
      simp only [x2, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at him
      have him' : 2 = w'.im * (3 * w'.re ^ 2 + 2 * w'.im ^ 2) := by linarith
      have hnorm : w'.norm ^ 3 = c ^ 3 := by
        have h1 := congrArg Sqrt2Ring.normHom2 hxw
        rw [map_pow] at h1
        have hx2n : Sqrt2Ring.normHom2 x2 = c ^ 3 := by simp [Sqrt2Ring.normHom2, x2, Zsqrtd.norm_def]; linarith
        rw [hx2n] at h1
        exact h1.symm
      have hwn : w'.norm = c := by
        rcases lt_trichotomy w'.norm c with hlt | heq' | hgt
        · exfalso
          have : w'.norm ^ 3 < c ^ 3 := (by decide : Odd 3).strictMono_pow hlt
          omega
        · exact heq'
        · exfalso
          have : c ^ 3 < w'.norm ^ 3 := (by decide : Odd 3).strictMono_pow hgt
          omega
      have hwre_odd : Odd w'.re := by
        have hn' : w'.re ^ 2 - 2 * w'.im ^ 2 = c := by
          have := hwn; rw [Zsqrtd.norm_def] at this; ring_nf at this ⊢; linarith
        obtain ⟨m, hm⟩ := hcodd
        rw [Int.odd_iff]
        have : w'.re ^ 2 % 2 = 1 := by omega
        rcases Int.emod_two_eq_zero_or_one w'.re with h0 | h1
        · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
          rw [hk] at this; ring_nf at this; omega
        · exact h1
      have hge3 : 3 ≤ 3 * w'.re ^ 2 + 2 * w'.im ^ 2 := by
        have : 1 ≤ w'.re ^ 2 := by
          obtain ⟨m, hm⟩ := hwre_odd
          rw [hm]
          have hmne : (2 * m + 1 : ℤ) ≠ 0 := by omega
          have hpos2 : 0 < (2 * m + 1) ^ 2 := sq_pos_of_ne_zero hmne
          linarith only [hpos2]
        nlinarith only [this, sq_nonneg w'.im]
      have hdvd2 : 3 * w'.re ^ 2 + 2 * w'.im ^ 2 ∣ 2 := ⟨w'.im, by linarith⟩
      have hle2 : 3 * w'.re ^ 2 + 2 * w'.im ^ 2 ≤ 2 := Int.le_of_dvd (by decide) hdvd2
      omega
    · let w' : Zsqrtd 2 := w * (t : Zsqrtd 2)
      have hxw : x2 = (eps2 : Zsqrtd 2) * w' ^ 3 := by
        rw [← hw, ht1, Units.val_mul, Units.val_pow_eq_pow_val]; dsimp [w']; ring
      have hc_eq : c = 2 * w'.im ^ 2 - w'.re ^ 2 := by
        have h1 := congrArg Sqrt2Ring.normHom2 hxw
        rw [map_mul, map_pow] at h1
        have heps : Sqrt2Ring.normHom2 (eps2 : Zsqrtd 2) = -1 := by decide
        have hx2n : Sqrt2Ring.normHom2 x2 = c ^ 3 := by simp [Sqrt2Ring.normHom2, x2, Zsqrtd.norm_def]; linarith
        rw [heps, hx2n] at h1
        have hcub : c ^ 3 = (-w'.norm) ^ 3 := by change c ^ 3 = (-Sqrt2Ring.normHom2 w') ^ 3; linarith
        have hnw : c = -w'.norm := by
          rcases lt_trichotomy c (-w'.norm) with hlt | heq' | hgt
          · exfalso; have hlt3 : c ^ 3 < (-w'.norm) ^ 3 := (by decide : Odd 3).strictMono_pow hlt
            linarith only [hcub, hlt3]
          · exact heq'
          · exfalso; have hgt3 : (-w'.norm) ^ 3 < c ^ 3 := (by decide : Odd 3).strictMono_pow hgt
            linarith only [hcub, hgt3]
        rw [Zsqrtd.norm_def] at hnw
        linarith only [hnw]
      have him : 2 = (w'.re ^ 3 + 6 * w'.re * w'.im ^ 2) + (3 * w'.re ^ 2 * w'.im + 2 * w'.im ^ 3) := by
        have h1 := congrArg Zsqrtd.im hxw
        simp only [x2, eps2, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at h1
        linarith
      let z : ℤ := w'.re + w'.im
      let b' : ℤ := w'.im
      have hthue : z ^ 3 + 3 * z * b' ^ 2 - 2 * b' ^ 3 = 2 := by
        dsimp [z, b']; linarith
      have hwre_odd : Odd w'.re := by
        obtain ⟨m, hm⟩ := hcodd
        rw [Int.odd_iff]
        have : w'.re ^ 2 % 2 = 1 := by omega
        rcases Int.emod_two_eq_zero_or_one w'.re with h0 | h1
        · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
          rw [hk] at this; ring_nf at this; omega
        · exact h1
      have hz_even : (2 : ℤ) ∣ z := by
        rcases Int.emod_two_eq_zero_or_one z with hz0 | hz1
        · exact Int.dvd_of_emod_eq_zero hz0
        · exfalso
          have hb'0 : b' % 2 = 0 := by
            have : w'.re = z - b' := by dsimp [z, b']; ring
            obtain ⟨m, hm⟩ := hwre_odd
            omega
          have hz_eq : z = 2 * (z / 2) + 1 := by omega
          have hb_eq : b' = 2 * (b' / 2) := by omega
          rw [hz_eq, hb_eq] at hthue
          ring_nf at hthue
          omega
      obtain ⟨k0, hk0⟩ := hz_even
      let u0 : Thue := ⟨3 * k0 - b', 0, k0⟩
      have hfac : w0 * u0 = ⟨2 * k0, -b', 0⟩ := by
        apply ThueRing.ext <;> simp [w0, u0, ThueRing.mul_a, ThueRing.mul_b, ThueRing.mul_c]
      have hnorm2 : ThueRing.norm ⟨2 * k0, -b', 0⟩ = 2 := by
        rw [← hk0, ← hthue]
        simp [ThueRing.norm]
        ring
      have hnorm_u0 : ThueRing.norm u0 = 1 := by
        have hn := congrArg ThueRing.norm hfac
        rw [ThueRing.norm_mul, norm_w0, hnorm2] at hn
        omega
      have hu0_inv : u0 * ThueRing.adj u0 = 1 := by
        rw [ThueRing.mul_adj, hnorm_u0]
        rfl
      let uUnit : Thueˣ := ⟨u0, ThueRing.adj u0, hu0_inv, by rw [mul_comm, hu0_inv]⟩
      obtain ⟨n, hn⟩ := ThueRing.all_norm_one_units uUnit hnorm_u0
      have hwn : w0 * ((etaUnit ^ n : Thueˣ) : Thue) = ⟨2 * k0, -b', 0⟩ := by
        rw [← hn]
        exact hfac
      have hn0 := skolem_3adic hwn
      rw [hn0, zpow_zero, Units.val_one, mul_one] at hwn
      have hk0_eq : 2 * k0 = 0 := (congrArg Thue.a hwn).symm
      have hb'_eq : -b' = 1 := (congrArg Thue.b hwn).symm
      have hvre : w'.re = 1 := by dsimp [z, b'] at hk0 hk0_eq hb'_eq; omega
      have hvim : w'.im = -1 := by dsimp [b'] at hb'_eq; omega
      have hc1 : c = 1 := by rw [hc_eq, hvre, hvim]; norm_num
      have ha_neg : a = -1 := by dsimp [c] at hc1; omega
      have hb2 : b ^ 2 = 9 := by rw [ha_neg] at heq; linarith
      have hbn : b.natAbs = 3 := by
        have hbn2 : b.natAbs ^ 2 = 3 ^ 2 := by
          exact_mod_cast (by rw [Int.natCast_natAbs, sq_abs, hb2]; norm_num : (b.natAbs : ℤ) ^ 2 = 3 ^ 2)
        by_contra hne
        rcases (by omega : b.natAbs ≤ 2 ∨ 4 ≤ b.natAbs) with h1 | h1
        · have hle := Nat.pow_le_pow_left h1 2; linarith only [hbn2, hle]
        · have hge := Nat.pow_le_pow_left h1 2; linarith only [hbn2, hge]
      exact ⟨ha_neg, hbn⟩
    · -- r = -1: conjugate! star x2 = y2 = ⟨b, -2⟩, star (eps2⁻¹) = -eps2
      let w' : Zsqrtd 2 := star (w * (t : Zsqrtd 2))
      have hxw : (⟨-b, 2⟩ : Zsqrtd 2) = (eps2 : Zsqrtd 2) * w' ^ 3 := by
        have h1 := congrArg star (show x2 = (eps2⁻¹ : (Zsqrtd 2)ˣ) * (w * (t : Zsqrtd 2)) ^ 3 by
          rw [← hw, htm1, Units.val_mul, Units.val_pow_eq_pow_val]; ring)
        rw [star_mul, star_pow, mul_comm] at h1
        have hst_x2 : star x2 = -⟨-b, 2⟩ := by ext <;> simp [x2]
        have hst_eps : star ((eps2⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2) = -(eps2 : Zsqrtd 2) := by decide
        rw [hst_x2, hst_eps] at h1
        change -⟨-b, 2⟩ = -(eps2 : Zsqrtd 2) * w' ^ 3 at h1
        linear_combination -h1
      have hc_eq : c = 2 * w'.im ^ 2 - w'.re ^ 2 := by
        have h1 := congrArg Sqrt2Ring.normHom2 hxw
        rw [map_mul, map_pow] at h1
        have heps : Sqrt2Ring.normHom2 (eps2 : Zsqrtd 2) = -1 := by decide
        have hxn : Sqrt2Ring.normHom2 (⟨-b, 2⟩ : Zsqrtd 2) = c ^ 3 := by simp [Sqrt2Ring.normHom2, Zsqrtd.norm_def]; linarith
        rw [heps, hxn] at h1
        have hcub : c ^ 3 = (-w'.norm) ^ 3 := by change c ^ 3 = (-Sqrt2Ring.normHom2 w') ^ 3; linarith
        have hnw : c = -w'.norm := by
          rcases lt_trichotomy c (-w'.norm) with hlt | heq' | hgt
          · exfalso; have hlt3 : c ^ 3 < (-w'.norm) ^ 3 := (by decide : Odd 3).strictMono_pow hlt
            linarith only [hcub, hlt3]
          · exact heq'
          · exfalso; have hgt3 : (-w'.norm) ^ 3 < c ^ 3 := (by decide : Odd 3).strictMono_pow hgt
            linarith only [hcub, hgt3]
        rw [Zsqrtd.norm_def] at hnw
        linarith only [hnw]
      have him : 2 = (w'.re ^ 3 + 6 * w'.re * w'.im ^ 2) + (3 * w'.re ^ 2 * w'.im + 2 * w'.im ^ 3) := by
        have h1 := congrArg Zsqrtd.im hxw
        simp only [eps2, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at h1
        linarith
      let z : ℤ := w'.re + w'.im
      let b' : ℤ := w'.im
      have hthue : z ^ 3 + 3 * z * b' ^ 2 - 2 * b' ^ 3 = 2 := by
        dsimp [z, b']; linarith
      have hwre_odd : Odd w'.re := by
        obtain ⟨m, hm⟩ := hcodd
        rw [Int.odd_iff]
        have : w'.re ^ 2 % 2 = 1 := by omega
        rcases Int.emod_two_eq_zero_or_one w'.re with h0 | h1
        · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
          rw [hk] at this; ring_nf at this; omega
        · exact h1
      have hz_even : (2 : ℤ) ∣ z := by
        rcases Int.emod_two_eq_zero_or_one z with hz0 | hz1
        · exact Int.dvd_of_emod_eq_zero hz0
        · exfalso
          have hb'0 : b' % 2 = 0 := by
            have : w'.re = z - b' := by dsimp [z, b']; ring
            obtain ⟨m, hm⟩ := hwre_odd
            omega
          have hz_eq : z = 2 * (z / 2) + 1 := by omega
          have hb_eq : b' = 2 * (b' / 2) := by omega
          rw [hz_eq, hb_eq] at hthue
          ring_nf at hthue
          omega
      obtain ⟨k0, hk0⟩ := hz_even
      let u0 : Thue := ⟨3 * k0 - b', 0, k0⟩
      have hfac : w0 * u0 = ⟨2 * k0, -b', 0⟩ := by
        apply ThueRing.ext <;> simp [w0, u0, ThueRing.mul_a, ThueRing.mul_b, ThueRing.mul_c]
      have hnorm2 : ThueRing.norm ⟨2 * k0, -b', 0⟩ = 2 := by
        rw [← hk0, ← hthue]
        simp [ThueRing.norm]
        ring
      have hnorm_u0 : ThueRing.norm u0 = 1 := by
        have hn := congrArg ThueRing.norm hfac
        rw [ThueRing.norm_mul, norm_w0, hnorm2] at hn
        omega
      have hu0_inv : u0 * ThueRing.adj u0 = 1 := by
        rw [ThueRing.mul_adj, hnorm_u0]
        rfl
      let uUnit : Thueˣ := ⟨u0, ThueRing.adj u0, hu0_inv, by rw [mul_comm, hu0_inv]⟩
      obtain ⟨n, hn⟩ := ThueRing.all_norm_one_units uUnit hnorm_u0
      have hwn : w0 * ((etaUnit ^ n : Thueˣ) : Thue) = ⟨2 * k0, -b', 0⟩ := by
        rw [← hn]
        exact hfac
      have hn0 := skolem_3adic hwn
      rw [hn0, zpow_zero, Units.val_one, mul_one] at hwn
      have hk0_eq : 2 * k0 = 0 := (congrArg Thue.a hwn).symm
      have hb'_eq : -b' = 1 := (congrArg Thue.b hwn).symm
      have hvre : w'.re = 1 := by dsimp [z, b'] at hk0 hk0_eq hb'_eq; omega
      have hvim : w'.im = -1 := by dsimp [b'] at hb'_eq; omega
      have hc1 : c = 1 := by rw [hc_eq, hvre, hvim]; norm_num
      have ha_neg : a = -1 := by dsimp [c] at hc1; omega
      have hb2 : b ^ 2 = 9 := by rw [ha_neg] at heq; linarith
      have hbn : b.natAbs = 3 := by
        have hbn2 : b.natAbs ^ 2 = 3 ^ 2 := by
          exact_mod_cast (by rw [Int.natCast_natAbs, sq_abs, hb2]; norm_num : (b.natAbs : ℤ) ^ 2 = 3 ^ 2)
        by_contra hne
        rcases (by omega : b.natAbs ≤ 2 ∨ 4 ≤ b.natAbs) with h1 | h1
        · have hle := Nat.pow_le_pow_left h1 2; linarith only [hbn2, hle]
        · have hge := Nat.pow_le_pow_left h1 2; linarith only [hbn2, hge]
      exact ⟨ha_neg, hbn⟩

theorem solve_part2_three {a b : ℤ} {t : ℕ} (ha : Odd a) (hb : Odd b) (ht : 0 < t)
    (heq : a ^ 3 + b ^ 2 = (2 : ℤ) ^ (3 * t)) :
    (a = 7 ∧ b.natAbs = 13 ∧ 3 * t = 9) ∨ (a = -1 ∧ b.natAbs = 3 ∧ 3 * t = 3) := by
  by_cases ht1 : t = 1
  · subst ht1
    norm_num at heq
    obtain ⟨ha', hb'⟩ := solve_k3 ha hb heq
    exact Or.inr ⟨ha', hb', rfl⟩
  · have ht2 : 2 ≤ t := by omega
    let d : ℤ := (2 : ℤ) ^ t - a
    let q : ℤ := (2 : ℤ) ^ (2 * t) + (2 : ℤ) ^ t * a + a ^ 2
    have h22 : (2 : ℤ) ^ (2 * t) = ((2 : ℤ) ^ t) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
    have h3 : (2 : ℤ) ^ (3 * t) = ((2 : ℤ) ^ t) ^ 3 := by rw [← pow_mul, Nat.mul_comm]
    have hmul : d * q = b ^ 2 := by
      dsimp [d, q]; rw [h22]; linear_combination -heq - h3
    have hdo : Odd d := odd_of_mul_odd (hmul ▸ hb.pow)
    let g := Nat.gcd d.natAbs q.natAbs
    have hgd : (g : ℤ) ∣ d := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hgq : (g : ℤ) ∣ q := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hrel : q = d ^ 2 - 3 * (2 : ℤ) ^ t * d + 3 * (2 : ℤ) ^ (2 * t) := by
      dsimp [d, q]; rw [h22]; ring
    have hg3p : (g : ℤ) ∣ 3 * (2 : ℤ) ^ (2 * t) := by
      have : 3 * (2 : ℤ) ^ (2 * t) = q - (d ^ 2 - 3 * (2 : ℤ) ^ t * d) := by linarith only [hrel]
      rw [this]
      exact dvd_sub hgq (dvd_sub (dvd_pow hgd (by decide)) (dvd_mul_of_dvd_right hgd _))
    have hgo : g % 2 = 1 := by
      have hgnd : g ∣ d.natAbs := Nat.gcd_dvd_left _ _
      obtain ⟨m, hm⟩ := hdo
      have hdn : d.natAbs % 2 = 1 := by omega
      rcases Nat.mod_two_eq_zero_or_one g with h0 | h1
      · exfalso; have : 2 ∣ d.natAbs := (Nat.dvd_of_mod_eq_zero h0).trans hgnd; omega
      · exact h1
    have hg3 : g ∣ 3 := by
      have hcop : Nat.Coprime g (2 ^ (2 * t)) :=
        (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hgo)).pow_right _
      exact hcop.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.mp hg3p)
    have : g = 1 ∨ g = 3 := by
      have : g ≤ 3 := Nat.le_of_dvd (by decide) hg3
      interval_cases g <;> simp_all
    rcases this with hg1 | hg3eq
    · left
      exact solve_g1 ht ha hb hg1 heq
    · exfalso
      have ha_ne : a ≠ 0 := fun h => by obtain ⟨m, hm⟩ := ha; omega
      have h4q : 4 * q = ((2 : ℤ) ^ (t + 1) + a) ^ 2 + 3 * a ^ 2 := by
        dsimp [q]; rw [pow_succ, h22]; ring
      have hqpos : 0 < q := by nlinarith only [h4q, sq_nonneg ((2 : ℤ) ^ (t + 1) + a), sq_pos_of_ne_zero ha_ne]
      have hb2pos : 0 < b ^ 2 := sq_pos_of_ne_zero (fun h => by obtain ⟨m, hm⟩ := hb; omega)
      have hdpos : 0 < d := by nlinarith only [hb2pos, hqpos, hmul]
      rw [hg3eq] at hgd hgq
      have h3d : (3 : ℤ) ∣ d := hgd
      have h3q : (3 : ℤ) ∣ q := hgq
      have h3b : (3 : ℤ) ∣ b := (show Prime (3 : ℤ) by norm_num).dvd_of_dvd_pow
        (hmul ▸ dvd_mul_of_dvd_left h3d q)
      let d1 := d.natAbs / 3
      let q1 := q.natAbs / 3
      let b1 := b.natAbs / 3
      have hd_nat : d.natAbs = 3 * d1 := (Nat.mul_div_cancel' (Int.natCast_dvd.mp h3d)).symm
      have hq_nat : q.natAbs = 3 * q1 := (Nat.mul_div_cancel' (Int.natCast_dvd.mp h3q)).symm
      have hb_nat : b.natAbs = 3 * b1 := (Nat.mul_div_cancel' (Int.natCast_dvd.mp h3b)).symm
      have hcop1 : d1.Coprime q1 := by
        have hgcd : Nat.gcd (3 * d1) (3 * q1) = 3 := by rw [← hd_nat, ← hq_nat]; exact hg3eq
        rw [Nat.gcd_mul_left] at hgcd
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hgcd
      have hprod1 : d1 * q1 = b1 ^ 2 := by
        have hnat_mul : d.natAbs * q.natAbs = b.natAbs ^ 2 := by
          zify; rw [abs_of_nonneg hdpos.le, abs_of_nonneg hqpos.le, sq_abs, hmul]
        rw [hd_nat, hq_nat, hb_nat] at hnat_mul
        nlinarith only [hnat_mul]
      have get {u v : ℕ} (c : u.Coprime v) (prod : u * v = b1 ^ 2) : ∃ w : ℕ, u = w ^ 2 :=
        exists_eq_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr (Nat.coprime_iff_isRelPrime.mp c)) prod
      obtain ⟨x, hx⟩ := get hcop1 hprod1
      obtain ⟨y, hy⟩ := get hcop1.symm ((Nat.mul_comm _ _).trans hprod1)
      have hxodd : x % 2 = 1 := by
        have hdn : d.natAbs % 2 = 1 := by obtain ⟨m, hm⟩ := hdo; omega
        rw [hd_nat, hx] at hdn
        rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
        · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
          have hk : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
          rw [hk] at hdn
          omega
        · exact h1
      have hyodd : y % 2 = 1 := by
        have hqo : Odd q := odd_of_mul_odd ((mul_comm d q).symm ▸ (hmul ▸ hb.pow))
        have hqn : q.natAbs % 2 = 1 := by obtain ⟨m, hm⟩ := hqo; omega
        rw [hq_nat, hy] at hqn
        rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
        · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
          have hk : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
          rw [hk] at hqn
          omega
        · exact h1
      have hd4 : d % 4 = 3 := by
        have hd3x : d = 3 * (x : ℤ) ^ 2 := by
          have h1 : (d.natAbs : ℤ) = d := by rw [Int.natCast_natAbs, abs_of_nonneg hdpos.le]
          rw [← h1, hd_nat, hx]; push_cast; rfl
        have hxm : ∃ m : ℤ, (x : ℤ) = 2 * m + 1 := ⟨(x / 2 : ℕ), by omega⟩
        obtain ⟨m, hm⟩ := hxm
        rw [hm] at hd3x
        have : d = 4 * (3 * m * (m + 1)) + 3 := by linarith only [hd3x]
        omega
      have hq4 : q % 4 = 3 := by
        have hq3y : q = 3 * (y : ℤ) ^ 2 := by
          have h1 : (q.natAbs : ℤ) = q := by rw [Int.natCast_natAbs, abs_of_nonneg hqpos.le]
          rw [← h1, hq_nat, hy]; push_cast; rfl
        have hym : ∃ m : ℤ, (y : ℤ) = 2 * m + 1 := ⟨(y / 2 : ℕ), by omega⟩
        obtain ⟨m, hm⟩ := hym
        rw [hm] at hq3y
        have : q = 4 * (3 * m * (m + 1)) + 3 := by linarith
        omega
      have h2t4 : (4 : ℤ) ∣ (2 : ℤ) ^ t := by
        simpa only [show (2 : ℤ) ^ 2 = 4 by norm_num] using pow_dvd_pow (2 : ℤ) ht2
      have h22t4 : (4 : ℤ) ∣ (2 : ℤ) ^ (2 * t) := by
        simpa only [show (2 : ℤ) ^ 2 = 4 by norm_num] using pow_dvd_pow (2 : ℤ) (by omega : 2 ≤ 2 * t)
      have ha4 : a % 4 = 1 := by
        obtain ⟨u, hu⟩ := h2t4
        dsimp [d] at hd4
        omega
      have hq1 : q % 4 = 1 := by
        obtain ⟨u, hu⟩ := h2t4
        obtain ⟨v, hv⟩ := h22t4
        have ha_eq4 : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
        obtain ⟨k, hk⟩ := ha_eq4
        dsimp [q]
        rw [hu, hv, hk]
        ring_nf
        omega
      omega

end Part2Three

end BealH4

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H2_R1.H4 := by
  intro a b k
  constructor
  · exact BealH4.Part1.solve_part1
  · intro ha hb hk heq
    by_cases hk3 : 3 ∣ k
    · obtain ⟨t, rfl⟩ := hk3
      have ht : 0 < t := by omega
      rcases BealH4.Part2Three.solve_part2_three ha hb ht heq with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (BealH4.Part2NotThree.solve_part2_not_three ha hb hk hk3 heq))
