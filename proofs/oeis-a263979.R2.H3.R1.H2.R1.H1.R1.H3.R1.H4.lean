import OMAReductions.R_oeis_a263979_R2_H3_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
Certified sign changes of `V(t) = (mellin T (1/2 + i t + 2 j)).re` for the degree-twelve
(`j = 3`) Hecke theta function on the first two isolating intervals (`i = 0, 1`).

We split the lattice sum at `a^2 + b^2 ≤ M` with an exponential tail bound, split the Mellin
integral over `[1, ∞)` into geometric intervals `[q^k, q^(k+1)]` (`q = 9/8`) plus an `x`-tail,
expand `(1 + w)^(s - 1)` by its exact integral-remainder Taylor series on `[0, 1/8]`, evaluate
`∫_0^(1/8) w^r e^(-A w) dw` via its positive backward integration-by-parts recurrence, and
enclose every arithmetic and transcendental step in 96-bit fixed-point integer intervals.
-/

namespace OMA.A263979ThetaCert

open Complex Real Finset MeasureTheory Filter Topology

/-! ### Part 1: 112-bit fixed-point interval arithmetic over `ℤ` -/

abbrev PREC : ℕ := 112
def SCALE : ℤ := (2 : ℤ) ^ PREC

private lemma scale_pos_int : (0 : ℤ) < SCALE := by decide
private lemma scale_pos_real : (0 : ℝ) < (SCALE : ℝ) := by
  have : (0 : ℤ) < SCALE := scale_pos_int
  exact_mod_cast this

private lemma scale_cast : ((SCALE : ℤ) : ℝ) = (2 : ℝ) ^ PREC := by
  simp [SCALE]

private def fdiv (a b : ℤ) : ℤ := a / b
private def cdiv (a b : ℤ) : ℤ := -((-a) / b)

private lemma fdiv_le {a b : ℤ} (hb : 0 < b) : ((fdiv a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hb']
  have h1 : fdiv a b * b ≤ a := Int.ediv_mul_le a hb.ne'
  exact_mod_cast h1

private lemma le_cdiv {a b : ℤ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : ℤ) : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h1 : (-a) / b * b ≤ -a := Int.ediv_mul_le (-a) hb.ne'
  have h2 : a ≤ -((-a) / b) * b := by nlinarith
  exact_mod_cast h2

structure Iv where
  lo : ℤ
  hi : ℤ
deriving DecidableEq

structure Iv.mem (I : Iv) (x : ℝ) : Prop where
  lo_le : (I.lo : ℝ) ≤ x * (SCALE : ℝ)
  le_hi : x * (SCALE : ℝ) ≤ (I.hi : ℝ)

private lemma Iv.mem_iff (I : Iv) (x : ℝ) :
    I.mem x ↔ (I.lo : ℝ) / (SCALE : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (SCALE : ℝ) := by
  constructor
  · intro h
    exact ⟨(div_le_iff₀ scale_pos_real).mpr h.1, (le_div_iff₀ scale_pos_real).mpr h.2⟩
  · intro h
    exact ⟨(div_le_iff₀ scale_pos_real).mp h.1, (le_div_iff₀ scale_pos_real).mp h.2⟩

def Iv.ofInt (n : ℤ) : Iv := ⟨n * SCALE, n * SCALE⟩

private lemma Iv.ofInt_mem (n : ℤ) : (Iv.ofInt n).mem (n : ℝ) :=
  ⟨by simp [Iv.ofInt], by simp [Iv.ofInt]⟩

def Iv.ofRat (p : ℤ) (q : ℕ) : Iv := ⟨fdiv (p * SCALE) (q : ℤ), cdiv (p * SCALE) (q : ℤ)⟩

private lemma Iv.ofRat_mem (p : ℤ) {q : ℕ} (hq : 0 < q) :
    (Iv.ofRat p q).mem ((p : ℝ) / (q : ℝ)) := by
  have hqz : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  constructor
  · have h := fdiv_le (a := p * SCALE) hqz
    push_cast at h
    calc ((fdiv (p * SCALE) q : ℤ) : ℝ) ≤ (p : ℝ) * (SCALE : ℝ) / (q : ℝ) := h
      _ = (p : ℝ) / (q : ℝ) * (SCALE : ℝ) := by ring
  · have h := le_cdiv (a := p * SCALE) hqz
    push_cast at h
    calc (p : ℝ) / (q : ℝ) * (SCALE : ℝ) = (p : ℝ) * (SCALE : ℝ) / (q : ℝ) := by ring
      _ ≤ ((cdiv (p * SCALE) q : ℤ) : ℝ) := h

def Iv.add (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩

private lemma Iv.mem.add_mem {a b : Iv} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.add b).mem (x + y) := by
  constructor <;> simp [Iv.add, add_mul] <;> linarith [hx.1, hx.2, hy.1, hy.2]

def Iv.neg (a : Iv) : Iv := ⟨-a.hi, -a.lo⟩

private lemma Iv.mem.neg_mem {a : Iv} {x : ℝ} (hx : a.mem x) : (a.neg).mem (-x) := by
  constructor <;> simp [Iv.neg] <;> linarith [hx.1, hx.2]

def Iv.sub (a b : Iv) : Iv := ⟨a.lo - b.hi, a.hi - b.lo⟩

private lemma Iv.mem.sub_mem {a b : Iv} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.sub b).mem (x - y) := by
  constructor <;> simp [Iv.sub, sub_mul] <;> linarith [hx.1, hx.2, hy.1, hy.2]

def Iv.scaleInt (c : ℤ) (a : Iv) : Iv :=
  if 0 ≤ c then ⟨c * a.lo, c * a.hi⟩ else ⟨c * a.hi, c * a.lo⟩

private lemma Iv.mem.scaleInt_mem (c : ℤ) {a : Iv} {x : ℝ} (hx : a.mem x) :
    (a.scaleInt c).mem ((c : ℝ) * x) := by
  unfold Iv.scaleInt
  split_ifs with hc
  · have hcr : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    constructor
    · push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx.1 hcr
    · push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx.2 hcr
  · have hcr : (c : ℝ) ≤ 0 := by
      have : c ≤ 0 := by omega
      exact_mod_cast this
    constructor
    · push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonpos_left hx.2 hcr
    · push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonpos_left hx.1 hcr

def Iv.divNat (a : Iv) (n : ℕ) : Iv := ⟨fdiv a.lo (n : ℤ), cdiv a.hi (n : ℤ)⟩

private lemma Iv.mem.divNat_mem {a : Iv} {x : ℝ} (hx : a.mem x) {n : ℕ} (hn : 0 < n) :
    (a.divNat n).mem (x / (n : ℝ)) := by
  have hnz : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  constructor
  · have h := fdiv_le (a := a.lo) hnz
    have h2 : (a.lo : ℝ) / (n : ℝ) ≤ x * (SCALE : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hx.1 hnr.le
    calc ((fdiv a.lo n : ℤ) : ℝ) ≤ (a.lo : ℝ) / (n : ℝ) := by exact_mod_cast h
      _ ≤ x * (SCALE : ℝ) / (n : ℝ) := h2
      _ = x / (n : ℝ) * (SCALE : ℝ) := by ring
  · have h := le_cdiv (a := a.hi) hnz
    have h2 : x * (SCALE : ℝ) / (n : ℝ) ≤ (a.hi : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hx.2 hnr.le
    calc x / (n : ℝ) * (SCALE : ℝ) = x * (SCALE : ℝ) / (n : ℝ) := by ring
      _ ≤ (a.hi : ℝ) / (n : ℝ) := h2
      _ ≤ ((cdiv a.hi n : ℤ) : ℝ) := by exact_mod_cast h

def Iv.mul (a b : Iv) : Iv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨fdiv (min (min p1 p2) (min p3 p4)) SCALE, cdiv (max (max p1 p2) (max p3 p4)) SCALE⟩

private lemma mul_between_corners {x y a1 a2 b1 b2 : ℝ}
    (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (hy1 : b1 ≤ y) (hy2 : y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y ∧
    x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  have hx_nonneg_or : 0 ≤ x ∨ x ≤ 0 := le_total 0 x
  have hy_nonneg_or : 0 ≤ y ∨ y ≤ 0 := le_total 0 y
  constructor
  · by_cases hx0 : 0 ≤ x
    · have h1 : x * b1 ≤ x * y := mul_le_mul_of_nonneg_left hy1 hx0
      by_cases hb1 : 0 ≤ b1
      · exact le_trans (min_le_of_left_le (min_le_left _ _))
          (le_trans (mul_le_mul_of_nonneg_right hx1 hb1) h1)
      · exact le_trans (min_le_of_right_le (min_le_left _ _))
          (le_trans (mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hb1)) h1)
    · have h1 : x * b2 ≤ x * y := mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hx0)
      by_cases hb2 : 0 ≤ b2
      · exact le_trans (min_le_of_left_le (min_le_right _ _))
          (le_trans (mul_le_mul_of_nonneg_right hx1 hb2) h1)
      · exact le_trans (min_le_of_right_le (min_le_right _ _))
          (le_trans (mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hb2)) h1)
  · by_cases hx0 : 0 ≤ x
    · have h1 : x * y ≤ x * b2 := mul_le_mul_of_nonneg_left hy2 hx0
      by_cases hb2 : 0 ≤ b2
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hx2 hb2)
          (le_max_of_le_right (le_max_right _ _)))
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hb2))
          (le_max_of_le_left (le_max_right _ _)))
    · have h1 : x * y ≤ x * b1 := mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hx0)
      by_cases hb1 : 0 ≤ b1
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hx2 hb1)
          (le_max_of_le_right (le_max_left _ _)))
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hb1))
          (le_max_of_le_left (le_max_left _ _)))

private lemma Iv.mem.mul_mem {a b : Iv} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.mul b).mem (x * y) := by
  have hcor := mul_between_corners hx.1 hx.2 hy.1 hy.2
  have hprod : (x * (SCALE : ℝ)) * (y * (SCALE : ℝ)) / (SCALE : ℝ) = x * y * (SCALE : ℝ) := by
    field_simp [scale_pos_real.ne']
  constructor
  · have h := fdiv_le (a := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) scale_pos_int
    calc ((fdiv _ SCALE : ℤ) : ℝ)
        ≤ ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) / (SCALE : ℝ) := h
      _ = min (min ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
              (min ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ))) / (SCALE : ℝ) := by
          push_cast; rfl
      _ ≤ (x * (SCALE : ℝ)) * (y * (SCALE : ℝ)) / (SCALE : ℝ) :=
          div_le_div_of_nonneg_right hcor.1 scale_pos_real.le
      _ = x * y * (SCALE : ℝ) := hprod
  · have h := le_cdiv (a := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) scale_pos_int
    calc x * y * (SCALE : ℝ) = (x * (SCALE : ℝ)) * (y * (SCALE : ℝ)) / (SCALE : ℝ) := hprod.symm
      _ ≤ max (max ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
              (max ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ))) / (SCALE : ℝ) :=
          div_le_div_of_nonneg_right hcor.2 scale_pos_real.le
      _ = ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) / (SCALE : ℝ) := by
          push_cast; rfl
      _ ≤ ((cdiv _ SCALE : ℤ) : ℝ) := h

def Iv.pow (a : Iv) : ℕ → Iv
  | 0 => Iv.ofInt 1
  | n + 1 => (a.pow n).mul a

private lemma Iv.mem.pow_mem {a : Iv} {x : ℝ} (hx : a.mem x) : ∀ n : ℕ, (a.pow n).mem (x ^ n)
  | 0 => by simpa [Iv.pow] using Iv.ofInt_mem 1
  | n + 1 => by rw [pow_succ]; exact (Iv.mem.pow_mem hx n).mul_mem hx

def Iv.absUb (a : Iv) : ℤ := max (|a.lo|) (|a.hi|)

private lemma Iv.mem.absUb_mem {a : Iv} {x : ℝ} (hx : a.mem x) :
    |x| * (SCALE : ℝ) ≤ (a.absUb : ℝ) := by
  have h1 : |x * (SCALE : ℝ)| ≤ max (|(a.lo : ℝ)|) (|(a.hi : ℝ)|) := by
    rw [abs_le]
    constructor
    · exact le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) hx.1)
    · exact le_trans hx.2 (le_trans (le_abs_self _) (le_max_right _ _))
  rw [abs_mul, abs_of_pos scale_pos_real] at h1
  simpa [Iv.absUb] using h1

def Iv.widen (a : Iv) (e : ℤ) : Iv := ⟨a.lo - e, a.hi + e⟩

private lemma Iv.widen_mem {a : Iv} {x y : ℝ} {e : ℤ}
    (hx : a.mem x) (hxy : |y - x| * (SCALE : ℝ) ≤ (e : ℝ)) :
    (a.widen e).mem y := by
  have hab : -(e : ℝ) ≤ (y - x) * (SCALE : ℝ) ∧ (y - x) * (SCALE : ℝ) ≤ (e : ℝ) := by
    rw [← abs_le, abs_mul, abs_of_pos scale_pos_real]
    exact hxy
  constructor <;> simp [Iv.widen] <;> linarith [hx.1, hx.2, hab.1, hab.2]

abbrev CIv := Iv × Iv

def CIv.mem (z : CIv) (w : ℂ) : Prop := z.1.mem w.re ∧ z.2.mem w.im

def CIv.ofReal (a : Iv) : CIv := (a, Iv.ofInt 0)

def CIv.add (a b : CIv) : CIv := (a.1.add b.1, a.2.add b.2)

private lemma CIv.add_mem {a b : CIv} {x y : ℂ} (hx : a.mem x) (hy : b.mem y) :
    (CIv.add a b).mem (x + y) :=
  ⟨hx.1.add_mem hy.1, hx.2.add_mem hy.2⟩

def CIv.mul (a b : CIv) : CIv :=
  ((a.1.mul b.1).sub (a.2.mul b.2), (a.1.mul b.2).add (a.2.mul b.1))

private lemma CIv.mul_mem {a b : CIv} {x y : ℂ} (hx : a.mem x) (hy : b.mem y) :
    (CIv.mul a b).mem (x * y) := by
  exact ⟨(hx.1.mul_mem hy.1).sub_mem (hx.2.mul_mem hy.2),
         (hx.1.mul_mem hy.2).add_mem (hx.2.mul_mem hy.1)⟩

def CIv.scaleIv (r : Iv) (a : CIv) : CIv := (r.mul a.1, r.mul a.2)

private lemma CIv.scaleIv_mem {r : Iv} {t : ℝ} {a : CIv} {z : ℂ}
    (hr : r.mem t) (hz : a.mem z) : (CIv.scaleIv r a).mem ((t : ℂ) * z) :=
  ⟨by rw [Complex.re_ofReal_mul]; exact hr.mul_mem hz.1,
   by rw [Complex.im_ofReal_mul]; exact hr.mul_mem hz.2⟩

def CIv.normUb (a : CIv) : ℤ := a.1.absUb + a.2.absUb

private lemma CIv.normUb_mem {a : CIv} {z : ℂ} (hz : a.mem z) :
    ‖z‖ * (SCALE : ℝ) ≤ (CIv.normUb a : ℝ) := by
  have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  have h2 := mul_le_mul_of_nonneg_right h1 scale_pos_real.le
  rw [add_mul] at h2
  have hre := hz.1.absUb_mem
  have him := hz.2.absUb_mem
  push_cast [CIv.normUb]
  linarith

/-! ### Part 2: Certified elementary functions (`π`, `log`, `exp`, `cos`, `sin`) -/

private lemma arctan_alt_bounds {x : ℝ} (hx0 : 0 ≤ x) (n : ℕ) :
    (∑ k ∈ range (2 * n), (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1 : ℕ)) ≤ Real.arctan x ∧
    Real.arctan x ≤
      ∑ k ∈ range (2 * n + 1), (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1 : ℕ) := by
  have hgeom : ∀ m : ℕ, ∀ t : ℝ, 0 ≤ t →
      (∑ k ∈ range m, (-t ^ 2) ^ k) = (1 - (-t ^ 2) ^ m) / (1 + t ^ 2) := by
    intro m t _
    have hne : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    have := geom_sum_mul (-t ^ 2) m
    have h1 : -t ^ 2 - 1 = -(1 + t ^ 2) := by ring
    rw [h1] at this
    field_simp [hne]
    linarith
  have hint_fn : ∀ m : ℕ,
      ∫ t in (0 : ℝ)..x, ∑ k ∈ range m, (-1 : ℝ) ^ k * t ^ (2 * k) =
      ∑ k ∈ range m, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1 : ℕ) := by
    intro m
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
      push_cast; ring
    · intro k _; exact (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  have hatan : Real.arctan x = ∫ t in (0 : ℝ)..x, 1 / (1 + t ^ 2) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
      (fun t _ => Real.hasDerivAt_arctan t)
      ((continuous_const.div (continuous_const.add (continuous_pow 2))
        (fun t => ne_of_gt (by dsimp; nlinarith [sq_nonneg t]))).intervalIntegrable _ _)
    simp only [Real.arctan_zero, sub_zero, one_div] at h ⊢
    exact h.symm
  rw [hatan, ← hint_fn (2 * n), ← hint_fn (2 * n + 1)]
  constructor
  · refine intervalIntegral.integral_mono_on hx0
      ((continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_pow _)).intervalIntegrable _ _)
      ((continuous_const.div (continuous_const.add (continuous_pow 2))
        (fun t => ne_of_gt (by dsimp; nlinarith [sq_nonneg t]))).intervalIntegrable _ _)
      (fun t ht => ?_)
    have heq : ∑ k ∈ range (2 * n), (-1 : ℝ) ^ k * t ^ (2 * k) =
        (1 - (-t ^ 2) ^ (2 * n)) / (1 + t ^ 2) := by
      rw [← hgeom (2 * n) t ht.1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (-t ^ 2 : ℝ) = (-1) * t ^ 2 by ring, mul_pow, ← pow_mul]
    rw [heq]
    have hnn : 0 ≤ (-t ^ 2) ^ (2 * n) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · refine intervalIntegral.integral_mono_on hx0
      ((continuous_const.div (continuous_const.add (continuous_pow 2))
        (fun t => ne_of_gt (by dsimp; nlinarith [sq_nonneg t]))).intervalIntegrable _ _)
      ((continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_pow _)).intervalIntegrable _ _)
      (fun t ht => ?_)
    have heq : ∑ k ∈ range (2 * n + 1), (-1 : ℝ) ^ k * t ^ (2 * k) =
        (1 - (-t ^ 2) ^ (2 * n + 1)) / (1 + t ^ 2) := by
      rw [← hgeom (2 * n + 1) t ht.1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (-t ^ 2 : ℝ) = (-1) * t ^ 2 by ring, mul_pow, ← pow_mul]
    rw [heq]
    have hnp : (-t ^ 2) ^ (2 * n + 1) ≤ 0 := by
      rw [pow_succ, pow_mul]
      have h1 : 0 ≤ ((-t ^ 2) ^ 2) ^ n := pow_nonneg (sq_nonneg _) n
      nlinarith [sq_nonneg t]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma machin_pi :
    Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
  have ha : |Real.arctan (1 / 5)| < Real.pi / 4 := by
    rw [abs_of_pos (Real.arctan_pos.mpr (by norm_num))]
    have h1 : Real.arctan (1 / 5) < Real.arctan 1 := Real.arctan_strictMono (by norm_num)
    rwa [Real.arctan_one] at h1
  have hb : |Real.arctan (1 / 239)| < Real.pi / 4 := by
    rw [abs_of_pos (Real.arctan_pos.mpr (by norm_num))]
    have h1 : Real.arctan (1 / 239) < Real.arctan 1 := Real.arctan_strictMono (by norm_num)
    rwa [Real.arctan_one] at h1
  have ha_pos : 0 < Real.arctan (1 / 5) := Real.arctan_pos.mpr (by norm_num)
  have hb_pos : 0 < Real.arctan (1 / 239) := Real.arctan_pos.mpr (by norm_num)
  have ha_ub : Real.arctan (1 / 5) ≤ 1 / 5 := by
    have h := (arctan_alt_bounds (x := 1 / 5) (by norm_num) 0).2
    simpa using h
  have hb_ub : Real.arctan (1 / 239) ≤ 1 / 239 := by
    have h := (arctan_alt_bounds (x := 1 / 239) (by norm_num) 0).2
    simpa using h
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hne_pi2 : ∀ y : ℝ, |y| < Real.pi / 2 → ∀ k : ℤ, y ≠ (2 * (k : ℝ) + 1) * Real.pi / 2 := by
    intro y hy k hEq
    rw [abs_lt] at hy
    have hpi := Real.pi_pos
    rcases le_or_gt 0 k with hk | hk
    · have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      nlinarith
  have h2a_bnd : |2 * Real.arctan (1 / 5)| < Real.pi / 2 := by
    rw [abs_of_pos (by linarith)]; linarith
  have h4a_bnd : |4 * Real.arctan (1 / 5)| < Real.pi / 2 := by
    rw [abs_of_pos (by linarith)]; linarith
  have hdiff_bnd : |4 * Real.arctan (1 / 5) - Real.arctan (1 / 239)| < Real.pi / 2 := by
    rw [abs_lt]; constructor <;> linarith
  have htan2a : Real.tan (2 * Real.arctan (1 / 5)) = 5 / 12 := by
    rw [two_mul, Real.tan_add' ⟨hne_pi2 _ (by rw [abs_of_pos ha_pos]; linarith),
      hne_pi2 _ (by rw [abs_of_pos ha_pos]; linarith)⟩, Real.tan_arctan]
    norm_num
  have htan4a : Real.tan (4 * Real.arctan (1 / 5)) = 120 / 119 := by
    rw [show 4 * Real.arctan (1 / 5) = 2 * Real.arctan (1 / 5) + 2 * Real.arctan (1 / 5) by ring,
      Real.tan_add' ⟨hne_pi2 _ h2a_bnd, hne_pi2 _ h2a_bnd⟩, htan2a]
    norm_num
  have htandiff : Real.tan (4 * Real.arctan (1 / 5) - Real.arctan (1 / 239)) = 1 := by
    rw [Real.tan_sub' ⟨hne_pi2 _ h4a_bnd, hne_pi2 _ (by rw [abs_of_pos hb_pos]; linarith)⟩,
      htan4a, Real.tan_arctan]
    norm_num
  have heq : 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) = Real.pi / 4 := by
    have h1 : Real.arctan (Real.tan (4 * Real.arctan (1 / 5) - Real.arctan (1 / 239))) =
        4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) :=
      Real.arctan_tan (by linarith [(abs_lt.mp hdiff_bnd).1]) (by linarith [(abs_lt.mp hdiff_bnd).2])
    rw [htandiff, Real.arctan_one] at h1
    exact h1.symm
  linarith

def ivArctanRecipGo (q n : ℕ) : ℕ → ℕ → Iv → Iv
  | 0, _, acc => acc
  | k' + 1, qpow, acc =>
    let idx := 2 * n - (k' + 1)
    let den := (2 * idx + 1) * qpow
    let term := Iv.ofRat 1 den
    let acc' := if idx % 2 = 0 then acc.add term else acc.sub term
    ivArctanRecipGo q n k' (qpow * q * q) acc'

def ivArctanRecip (q n : ℕ) : Iv :=
  let base := ivArctanRecipGo q n (2 * n) q (Iv.ofInt 0)
  let topDen := (4 * n + 1) * q ^ (4 * n + 1)
  ⟨base.lo, base.hi + cdiv SCALE (topDen : ℤ)⟩

private lemma ivArctanRecip_go_mem (q n : ℕ) (hq : 0 < q) :
    ∀ (rem : ℕ) (hrem : rem ≤ 2 * n) (acc : Iv) (x : ℝ),
      acc.mem x →
      (ivArctanRecipGo q n rem (q ^ (2 * (2 * n - rem) + 1)) acc).mem
        (x + ∑ j ∈ Finset.Ico (2 * n - rem) (2 * n),
          (-1 : ℝ) ^ j * ((1 : ℝ) / (q : ℝ)) ^ (2 * j + 1) / (2 * j + 1 : ℕ)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ acc x hx
    simp [ivArctanRecipGo, hx]
  | succ r ih =>
    intro hrem acc x hx
    unfold ivArctanRecipGo
    set idx := 2 * n - (r + 1)
    have hidx_lt : idx < 2 * n := by omega
    have hidx_succ : 2 * n - r = idx + 1 := by omega
    have hden_pos : 0 < (2 * idx + 1) * q ^ (2 * idx + 1) := by positivity
    have hterm_eq : (1 : ℝ) / (((2 * idx + 1) * q ^ (2 * idx + 1) : ℕ) : ℝ) =
        ((1 : ℝ) / (q : ℝ)) ^ (2 * idx + 1) / (2 * idx + 1 : ℕ) := by
      rw [one_div_pow, div_div, mul_comm]; push_cast; ring
    have hterm_mem : (Iv.ofRat 1 ((2 * idx + 1) * q ^ (2 * idx + 1))).mem
        (((1 : ℝ) / (q : ℝ)) ^ (2 * idx + 1) / (2 * idx + 1 : ℕ)) := by
      rw [← hterm_eq]
      simpa using Iv.ofRat_mem 1 hden_pos
    have hstep_mem : (if idx % 2 = 0 then acc.add (Iv.ofRat 1 ((2 * idx + 1) * q ^ (2 * idx + 1)))
        else acc.sub (Iv.ofRat 1 ((2 * idx + 1) * q ^ (2 * idx + 1)))).mem
        (x + (-1 : ℝ) ^ idx * ((1 : ℝ) / (q : ℝ)) ^ (2 * idx + 1) / (2 * idx + 1 : ℕ)) := by
      split_ifs with hev
      · have : (-1 : ℝ) ^ idx = 1 := by
          obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hev
          rw [hm, pow_mul]; norm_num
        rw [this, one_mul]
        exact hx.add_mem hterm_mem
      · have : (-1 : ℝ) ^ idx = -1 := by
          have hodd : Odd idx := Nat.odd_iff.mpr (by omega)
          exact hodd.neg_one_pow
        rw [this, neg_one_mul, neg_div, ← sub_eq_add_neg]
        exact hx.sub_mem hterm_mem
    have hpow : q ^ (2 * idx + 1) * q * q = q ^ (2 * (2 * n - r) + 1) := by
      rw [hidx_succ]; ring
    rw [hpow]
    have hrec := ih (by omega) _ _ hstep_mem
    have hsum_split : Finset.Ico idx (2 * n) = insert idx (Finset.Ico (2 * n - r) (2 * n)) := by
      ext k; simp; omega
    have hnotmem : idx ∉ Finset.Ico (2 * n - r) (2 * n) := by simp; omega
    rw [hsum_split, Finset.sum_insert hnotmem, ← add_assoc]
    exact hrec

private lemma ivArctanRecip_mem {q : ℕ} (hq : 0 < q) (n : ℕ) :
    (ivArctanRecip q n).mem (Real.arctan (1 / (q : ℝ))) := by
  have hbase := ivArctanRecip_go_mem q n hq (2 * n) le_rfl (Iv.ofInt 0) 0 (by simpa using Iv.ofInt_mem 0)
  simp only [Nat.sub_self, mul_zero, zero_add, pow_one] at hbase
  have hIco : Finset.Ico 0 (2 * n) = range (2 * n) := by ext k; simp
  rw [hIco] at hbase
  have hbnd := arctan_alt_bounds (x := 1 / (q : ℝ)) (by positivity) n
  have htop_pos : (0 : ℤ) < (((4 * n + 1) * q ^ (4 * n + 1) : ℕ) : ℤ) := by positivity
  have htop_le : (1 : ℝ) / (q : ℝ) ^ (2 * (2 * n) + 1) / ((2 * (2 * n) + 1 : ℕ) : ℝ) * (SCALE : ℝ) ≤
      (cdiv SCALE (((4 * n + 1) * q ^ (4 * n + 1) : ℕ) : ℤ) : ℝ) := by
    have h := le_cdiv (a := SCALE) htop_pos
    calc (1 : ℝ) / (q : ℝ) ^ (2 * (2 * n) + 1) / ((2 * (2 * n) + 1 : ℕ) : ℝ) * (SCALE : ℝ)
        = (SCALE : ℝ) / ((((4 * n + 1) * q ^ (4 * n + 1) : ℕ) : ℤ) : ℝ) := by
          rw [show 2 * (2 * n) + 1 = 4 * n + 1 by omega, div_div, one_div_mul_eq_div, mul_comm ((q : ℝ) ^ _)]
          push_cast; ring
      _ ≤ _ := h
  unfold ivArctanRecip
  constructor
  · exact le_trans hbase.1 (mul_le_mul_of_nonneg_right hbnd.1 scale_pos_real.le)
  · have hsum_top : ∑ k ∈ range (2 * n + 1), (-1 : ℝ) ^ k * (1 / (q : ℝ)) ^ (2 * k + 1) / (2 * k + 1 : ℕ) =
        (∑ k ∈ range (2 * n), (-1 : ℝ) ^ k * (1 / (q : ℝ)) ^ (2 * k + 1) / (2 * k + 1 : ℕ)) +
        (1 : ℝ) / (q : ℝ) ^ (2 * (2 * n) + 1) / ((2 * (2 * n) + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul, one_div_pow]
    have h1 := mul_le_mul_of_nonneg_right hbnd.2 scale_pos_real.le
    rw [hsum_top, add_mul] at h1
    simp only [Int.cast_add]
    linarith [hbase.2, htop_le]

def IV_PI : Iv :=
  ((ivArctanRecip 5 24).scaleInt 16).sub ((ivArctanRecip 239 9).scaleInt 4)

private lemma IV_PI_mem : IV_PI.mem Real.pi := by
  rw [machin_pi]
  have h1 := (ivArctanRecip_mem (q := 5) (by norm_num) 24).scaleInt_mem 16
  have h2 := (ivArctanRecip_mem (q := 239) (by norm_num) 9).scaleInt_mem 4
  simpa [IV_PI] using h1.sub_mem h2

private lemma log_one_add_alt_bounds {x : ℝ} (hx0 : 0 ≤ x) (n : ℕ) :
    (∑ k ∈ range (2 * n), (-1 : ℝ) ^ k * x ^ (k + 1) / (k + 1 : ℕ)) ≤ Real.log (1 + x) ∧
    Real.log (1 + x) ≤
      ∑ k ∈ range (2 * n + 1), (-1 : ℝ) ^ k * x ^ (k + 1) / (k + 1 : ℕ) := by
  have hgeom : ∀ m : ℕ, ∀ t : ℝ, 0 ≤ t →
      (∑ k ∈ range m, (-t) ^ k) = (1 - (-t) ^ m) / (1 + t) := by
    intro m t ht
    have hne : (1 : ℝ) + t ≠ 0 := by linarith
    have := geom_sum_mul (-t) m
    have h1 : -t - 1 = -(1 + t) := by ring
    rw [h1] at this
    field_simp [hne]
    linarith
  have hint_fn : ∀ m : ℕ,
      ∫ t in (0 : ℝ)..x, ∑ k ∈ range m, (-1 : ℝ) ^ k * t ^ k =
      ∑ k ∈ range m, (-1 : ℝ) ^ k * x ^ (k + 1) / (k + 1 : ℕ) := by
    intro m
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
      push_cast; ring
    · intro k _; exact (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  have hlog : Real.log (1 + x) = ∫ t in (0 : ℝ)..x, 1 / (1 + t) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx0] at ht
      have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
      simpa using h1.log (by linarith [ht.1])
    have hc : ContinuousOn (fun t : ℝ => 1 / (1 + t)) (Set.uIcc 0 x) := by
      rw [Set.uIcc_of_le hx0]
      exact continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun t ht => by linarith [ht.1])
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)
    simp only [add_zero, Real.log_one, sub_zero] at h
    exact h.symm
  rw [hlog, ← hint_fn (2 * n), ← hint_fn (2 * n + 1)]
  constructor
  · refine intervalIntegral.integral_mono_on hx0
      ((continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_pow _)).intervalIntegrable _ _)
      ((continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun t ht => ne_of_gt (by rw [Set.uIcc_of_le hx0] at ht; dsimp; linarith [ht.1]))).intervalIntegrable)
      (fun t ht => ?_)
    have heq : ∑ k ∈ range (2 * n), (-1 : ℝ) ^ k * t ^ k = (1 - (-t) ^ (2 * n)) / (1 + t) := by
      rw [← hgeom (2 * n) t ht.1]
      refine Finset.sum_congr rfl fun k _ => by rw [show (-t : ℝ) = (-1) * t by ring, mul_pow]
    rw [heq]
    have hnn : 0 ≤ (-t) ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
    exact div_le_div_of_nonneg_right (by linarith) (by linarith [ht.1])
  · refine intervalIntegral.integral_mono_on hx0
      ((continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun t ht => ne_of_gt (by rw [Set.uIcc_of_le hx0] at ht; dsimp; linarith [ht.1]))).intervalIntegrable)
      ((continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_pow _)).intervalIntegrable _ _)
      (fun t ht => ?_)
    have heq : ∑ k ∈ range (2 * n + 1), (-1 : ℝ) ^ k * t ^ k = (1 - (-t) ^ (2 * n + 1)) / (1 + t) := by
      rw [← hgeom (2 * n + 1) t ht.1]
      refine Finset.sum_congr rfl fun k _ => by rw [show (-t : ℝ) = (-1) * t by ring, mul_pow]
    rw [heq]
    have hnp : (-t) ^ (2 * n + 1) ≤ 0 := by
      rw [pow_succ, pow_mul]
      have h1 : 0 ≤ ((-t) ^ 2) ^ n := pow_nonneg (sq_nonneg _) n
      nlinarith [ht.1]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith [ht.1])

def ivLogOneAddRecipGo (q n : ℕ) : ℕ → ℕ → Iv → Iv
  | 0, _, acc => acc
  | k' + 1, qpow, acc =>
    let idx := 2 * n - (k' + 1)
    let den := (idx + 1) * qpow
    let term := Iv.ofRat 1 den
    let acc' := if idx % 2 = 0 then acc.add term else acc.sub term
    ivLogOneAddRecipGo q n k' (qpow * q) acc'

def ivLogOneAddRecip (q n : ℕ) : Iv :=
  let base := ivLogOneAddRecipGo q n (2 * n) q (Iv.ofInt 0)
  let topDen := (2 * n + 1) * q ^ (2 * n + 1)
  ⟨base.lo, base.hi + cdiv SCALE (topDen : ℤ)⟩

private lemma ivLogOneAddRecip_go_mem (q n : ℕ) (hq : 0 < q) :
    ∀ (rem : ℕ) (hrem : rem ≤ 2 * n) (acc : Iv) (x : ℝ),
      acc.mem x →
      (ivLogOneAddRecipGo q n rem (q ^ (2 * n - rem + 1)) acc).mem
        (x + ∑ j ∈ Finset.Ico (2 * n - rem) (2 * n),
          (-1 : ℝ) ^ j * ((1 : ℝ) / (q : ℝ)) ^ (j + 1) / (j + 1 : ℕ)) := by
  intro rem
  induction rem with
  | zero => intro _ acc x hx; simp [ivLogOneAddRecipGo, hx]
  | succ r ih =>
    intro hrem acc x hx
    unfold ivLogOneAddRecipGo
    set idx := 2 * n - (r + 1)
    have hidx_succ : 2 * n - r = idx + 1 := by omega
    have hden_pos : 0 < (idx + 1) * q ^ (idx + 1) := by positivity
    have hterm_eq : (1 : ℝ) / (((idx + 1) * q ^ (idx + 1) : ℕ) : ℝ) =
        ((1 : ℝ) / (q : ℝ)) ^ (idx + 1) / (idx + 1 : ℕ) := by
      rw [one_div_pow, div_div, mul_comm]; push_cast; ring
    have hterm_mem : (Iv.ofRat 1 ((idx + 1) * q ^ (idx + 1))).mem
        (((1 : ℝ) / (q : ℝ)) ^ (idx + 1) / (idx + 1 : ℕ)) := by
      rw [← hterm_eq]; simpa using Iv.ofRat_mem 1 hden_pos
    have hstep_mem : (if idx % 2 = 0 then acc.add (Iv.ofRat 1 ((idx + 1) * q ^ (idx + 1)))
        else acc.sub (Iv.ofRat 1 ((idx + 1) * q ^ (idx + 1)))).mem
        (x + (-1 : ℝ) ^ idx * ((1 : ℝ) / (q : ℝ)) ^ (idx + 1) / (idx + 1 : ℕ)) := by
      split_ifs with hev
      · have : (-1 : ℝ) ^ idx = 1 := by
          obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hev; rw [hm, pow_mul]; norm_num
        rw [this, one_mul]; exact hx.add_mem hterm_mem
      · have : (-1 : ℝ) ^ idx = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
        rw [this, neg_one_mul, neg_div, ← sub_eq_add_neg]; exact hx.sub_mem hterm_mem
    have hpow : q ^ (idx + 1) * q = q ^ (2 * n - r + 1) := by rw [hidx_succ]; ring
    rw [hpow]
    have hrec := ih (by omega) _ _ hstep_mem
    have hsum_split : Finset.Ico idx (2 * n) = insert idx (Finset.Ico (2 * n - r) (2 * n)) := by
      ext k; simp; omega
    rw [hsum_split, Finset.sum_insert (by simp; omega), ← add_assoc]
    exact hrec

private lemma ivLogOneAddRecip_mem {q : ℕ} (hq : 0 < q) (n : ℕ) :
    (ivLogOneAddRecip q n).mem (Real.log (1 + 1 / (q : ℝ))) := by
  have hbase := ivLogOneAddRecip_go_mem q n hq (2 * n) le_rfl (Iv.ofInt 0) 0 (by simpa using Iv.ofInt_mem 0)
  simp only [Nat.sub_self, zero_add, pow_one] at hbase
  have hIco : Finset.Ico 0 (2 * n) = range (2 * n) := by ext k; simp
  rw [hIco] at hbase
  have hbnd := log_one_add_alt_bounds (x := 1 / (q : ℝ)) (by positivity) n
  have htop_pos : (0 : ℤ) < (((2 * n + 1) * q ^ (2 * n + 1) : ℕ) : ℤ) := by positivity
  have htop_le : (1 : ℝ) / (q : ℝ) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) * (SCALE : ℝ) ≤
      (cdiv SCALE (((2 * n + 1) * q ^ (2 * n + 1) : ℕ) : ℤ) : ℝ) := by
    have h := le_cdiv (a := SCALE) htop_pos
    calc (1 : ℝ) / (q : ℝ) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) * (SCALE : ℝ)
        = (SCALE : ℝ) / ((((2 * n + 1) * q ^ (2 * n + 1) : ℕ) : ℤ) : ℝ) := by
          rw [div_div, one_div_mul_eq_div, mul_comm ((q : ℝ) ^ _)]; push_cast; ring
      _ ≤ _ := h
  unfold ivLogOneAddRecip
  constructor
  · exact le_trans hbase.1 (mul_le_mul_of_nonneg_right hbnd.1 scale_pos_real.le)
  · have hsum_top : ∑ k ∈ range (2 * n + 1), (-1 : ℝ) ^ k * (1 / (q : ℝ)) ^ (k + 1) / (k + 1 : ℕ) =
        (∑ k ∈ range (2 * n), (-1 : ℝ) ^ k * (1 / (q : ℝ)) ^ (k + 1) / (k + 1 : ℕ)) +
        (1 : ℝ) / (q : ℝ) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul, one_div_pow]
    have h1 := mul_le_mul_of_nonneg_right hbnd.2 scale_pos_real.le
    rw [hsum_top, add_mul] at h1
    simp only [Int.cast_add]; linarith [hbase.2, htop_le]

def IV_LN_Q : Iv := ivLogOneAddRecip 8 22

private lemma IV_LN_Q_mem : IV_LN_Q.mem (Real.log (9 / 8 : ℝ)) := by
  have h := ivLogOneAddRecip_mem (q := 8) (by norm_num) 22
  have heq : (1 : ℝ) + 1 / ((8 : ℕ) : ℝ) = 9 / 8 := by norm_num
  rw [heq] at h
  exact h

private lemma exp_neg_alt_bounds {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ,
      (∑ k ∈ range (2 * n), (-x) ^ k / (k.factorial : ℝ)) ≤ Real.exp (-x) ∧
      Real.exp (-x) ≤ ∑ k ∈ range (2 * n + 1), (-x) ^ k / (k.factorial : ℝ) := by
  have hboth : ∀ m : ℕ, ∀ y : ℝ, 0 ≤ y →
      (Even m → Real.exp (-y) ≤ ∑ k ∈ range (m + 1), (-y) ^ k / (k.factorial : ℝ)) ∧
      (Odd m → ∑ k ∈ range (m + 1), (-y) ^ k / (k.factorial : ℝ) ≤ Real.exp (-y)) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      refine ⟨fun _ => ?_, fun h => by rcases h with ⟨r, hr⟩; omega⟩
      simp only [Nat.zero_add, range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      exact Real.exp_le_one_iff.mpr (by linarith)
    | succ m ih =>
      intro y hy
      have hd : ∀ t : ℝ, HasDerivAt
          (fun u => (∑ k ∈ range (m + 2), (-u) ^ k / (k.factorial : ℝ)) - Real.exp (-u))
          (-(∑ k ∈ range (m + 1), (-t) ^ k / (k.factorial : ℝ) - Real.exp (-t))) t := by
        intro t
        have hs : HasDerivAt (fun u : ℝ => ∑ k ∈ range (m + 2), (-u) ^ k / (k.factorial : ℝ))
            (-(∑ k ∈ range (m + 1), (-t) ^ k / (k.factorial : ℝ))) t := by
          have h1 : HasDerivAt (fun u : ℝ => ∑ k ∈ range (m + 2), (-u) ^ k / (k.factorial : ℝ))
              (∑ k ∈ range (m + 2), if k = 0 then (0 : ℝ) else -((-t) ^ (k - 1) / ((k - 1).factorial : ℝ))) t := by
            refine HasDerivAt.fun_sum fun k _ => ?_
            cases k with
            | zero => simp [hasDerivAt_const]
            | succ k =>
              have hpow : HasDerivAt (fun u : ℝ => (-u) ^ (k + 1)) (-(↑(k + 1) * (-t) ^ k)) t := by
                have hneg : HasDerivAt (fun u : ℝ => -u) (-1) t := hasDerivAt_neg t
                refine (hneg.fun_pow (k + 1)).congr_deriv ?_
                simp only [Nat.add_sub_cancel]; ring
              have hdiv := hpow.div_const (((k + 1).factorial : ℕ) : ℝ)
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              refine hdiv.congr_deriv ?_
              rw [Nat.factorial_succ, Nat.cast_mul]
              have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
              push_cast; field_simp [hk]
          refine h1.congr_deriv ?_
          rw [Finset.sum_range_succ']
          simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel, Finset.sum_neg_distrib]
        have he : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_neg t).exp
        refine (hs.sub he).congr_deriv ?_
        ring
      have h0 : (∑ k ∈ range (m + 2), (-(0 : ℝ)) ^ k / (k.factorial : ℝ)) - Real.exp (-(0 : ℝ)) = 0 := by
        rw [Finset.sum_range_succ']; simp
      constructor
      · intro hev
        have hodd : Odd m := by rcases hev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        have hmono : MonotoneOn
            (fun u => (∑ k ∈ range (m + 2), (-u) ^ k / (k.factorial : ℝ)) - Real.exp (-u))
            (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun u _ => (hd u).continuousAt.continuousWithinAt)
            (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
            (fun u hu => by rw [interior_Ici] at hu; rw [(hd u).deriv]; linarith [(ih u (le_of_lt hu)).2 hodd])
        have := hmono Set.self_mem_Ici hy hy
        linarith
      · intro hodd
        have hev : Even m := by rcases hodd with ⟨r, hr⟩; exact ⟨r, by omega⟩
        have hanti : AntitoneOn
            (fun u => (∑ k ∈ range (m + 2), (-u) ^ k / (k.factorial : ℝ)) - Real.exp (-u))
            (Set.Ici 0) :=
          antitoneOn_of_deriv_nonpos (convex_Ici 0)
            (fun u _ => (hd u).continuousAt.continuousWithinAt)
            (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
            (fun u hu => by rw [interior_Ici] at hu; rw [(hd u).deriv]; linarith [(ih u (le_of_lt hu)).1 hev])
        have := hanti Set.self_mem_Ici hy hy
        linarith
  intro n
  constructor
  · cases n with
    | zero => simp [Real.exp_nonneg]
    | succ n =>
      exact (hboth (2 * n + 1) x hx).2 ⟨n, by omega⟩
  · exact (hboth (2 * n) x hx).1 ⟨n, by omega⟩

private lemma exp_pos_taylor_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (n : ℕ) :
    (∑ k ∈ range n, x ^ k / (k.factorial : ℝ)) ≤ Real.exp x ∧
    Real.exp x ≤ (∑ k ∈ range n, x ^ k / (k.factorial : ℝ)) + 8 * x ^ n / (n.factorial : ℝ) := by
  have he2 : Real.exp 2 ≤ 8 := by
    have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have h1 : ∀ m : ℕ, ∀ y : ℝ, 0 ≤ y → y ≤ 2 →
      (∑ k ∈ range m, y ^ k / (k.factorial : ℝ)) ≤ Real.exp y ∧
      Real.exp y ≤ (∑ k ∈ range m, y ^ k / (k.factorial : ℝ)) + 8 * y ^ m / (m.factorial : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro y hy0 hy2
      simp only [range_zero, sum_empty, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        div_one, zero_add]
      exact ⟨Real.exp_nonneg y, (Real.exp_le_exp.mpr hy2).trans he2⟩
    | succ m ih =>
      intro y hy0 hy2
      have hfl : ∀ t : ℝ, HasDerivAt
          (fun u => Real.exp u - ∑ k ∈ range (m + 1), u ^ k / (k.factorial : ℝ))
          (Real.exp t - ∑ k ∈ range m, t ^ k / (k.factorial : ℝ)) t := by
        intro t
        have hs : HasDerivAt (fun u : ℝ => ∑ k ∈ range (m + 1), u ^ k / (k.factorial : ℝ))
            (∑ k ∈ range m, t ^ k / (k.factorial : ℝ)) t := by
          have h : HasDerivAt (fun u : ℝ => ∑ k ∈ range (m + 1), u ^ k / (k.factorial : ℝ))
              (∑ k ∈ range (m + 1), if k = 0 then (0 : ℝ) else t ^ (k - 1) / ((k - 1).factorial : ℝ)) t := by
            refine HasDerivAt.fun_sum fun k _ => ?_
            cases k with
            | zero => simp [hasDerivAt_const]
            | succ k =>
              have hp := (hasDerivAt_pow (k + 1) t).div_const (((k + 1).factorial : ℕ) : ℝ)
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              refine hp.congr_deriv ?_
              rw [Nat.factorial_succ, Nat.cast_mul]
              have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              push_cast at hk ⊢; field_simp [hk]
          refine h.congr_deriv ?_
          rw [Finset.sum_range_succ']
          simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        exact (Real.hasDerivAt_exp t).sub hs
      have hfu : ∀ t : ℝ, HasDerivAt
          (fun u => (∑ k ∈ range (m + 1), u ^ k / (k.factorial : ℝ)) +
            8 * u ^ (m + 1) / ((m + 1).factorial : ℝ) - Real.exp u)
          ((∑ k ∈ range m, t ^ k / (k.factorial : ℝ)) +
            8 * t ^ m / (m.factorial : ℝ) - Real.exp t) t := by
        intro t
        have hrem : HasDerivAt (fun u : ℝ => 8 * u ^ (m + 1) / ((m + 1).factorial : ℝ))
            (8 * t ^ m / (m.factorial : ℝ)) t := by
          have hp := ((hasDerivAt_pow (m + 1) t).const_mul 8).div_const (((m + 1).factorial : ℕ) : ℝ)
          refine hp.congr_deriv ?_
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast at hm ⊢; field_simp [hm]
        have hcomb : HasDerivAt
            (fun u => -(Real.exp u - ∑ k ∈ range (m + 1), u ^ k / (k.factorial : ℝ)) +
              8 * u ^ (m + 1) / ((m + 1).factorial : ℝ))
            (-(Real.exp t - ∑ k ∈ range m, t ^ k / (k.factorial : ℝ)) +
              8 * t ^ m / (m.factorial : ℝ)) t := (hfl t).neg.add hrem
        have heq_fn : (fun u : ℝ => -(Real.exp u - ∑ k ∈ range (m + 1), u ^ k / (k.factorial : ℝ)) +
              8 * u ^ (m + 1) / ((m + 1).factorial : ℝ)) =
            (fun u : ℝ => (∑ k ∈ range (m + 1), u ^ k / (k.factorial : ℝ)) +
              8 * u ^ (m + 1) / ((m + 1).factorial : ℝ) - Real.exp u) := by
          ext u; ring
        rw [heq_fn] at hcomb
        refine hcomb.congr_deriv ?_
        ring
      constructor
      · have hmono : MonotoneOn
            (fun u => Real.exp u - ∑ k ∈ range (m + 1), u ^ k / (k.factorial : ℝ))
            (Set.Icc 0 2) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
            (fun u _ => (hfl u).continuousAt.continuousWithinAt)
            (fun u _ => (hfl u).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              rw [interior_Icc] at hu
              rw [(hfl u).deriv]; linarith [(ih u hu.1.le hu.2.le).1])
        have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hy0, hy2⟩ hy0
        dsimp only at h0
        rw [Finset.sum_range_succ'] at h0
        simp only [Real.exp_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          zero_pow (Nat.succ_ne_zero _), zero_div, sum_const_zero, zero_add, sub_self] at h0
        linarith
      · have hmono : MonotoneOn
            (fun u => (∑ k ∈ range (m + 1), u ^ k / (k.factorial : ℝ)) +
              8 * u ^ (m + 1) / ((m + 1).factorial : ℝ) - Real.exp u)
            (Set.Icc 0 2) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
            (fun u _ => (hfu u).continuousAt.continuousWithinAt)
            (fun u _ => (hfu u).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              rw [interior_Icc] at hu
              rw [(hfu u).deriv]; linarith [(ih u hu.1.le hu.2.le).2])
        have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hy0, hy2⟩ hy0
        dsimp only at h0
        rw [Finset.sum_range_succ'] at h0
        simp only [Real.exp_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div, sum_const_zero, zero_add, add_zero, sub_self] at h0
        linarith
  exact h1 n x hx0 hx2

private lemma cos_sin_alt_bounds_pos {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (∑ k ∈ range (2 * (n + 1)), (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) ≤ Real.cos x ∧
    Real.cos x ≤ (∑ k ∈ range (2 * (n + 1) + 1), (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) ∧
    (∑ k ∈ range (2 * (n + 1)), (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) ≤ Real.sin x ∧
    Real.sin x ≤ (∑ k ∈ range (2 * (n + 1) + 1), (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
  let C (m : ℕ) (u : ℝ) : ℝ := ∑ k ∈ range m, (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k).factorial : ℝ)
  let S (m : ℕ) (u : ℝ) : ℝ := ∑ k ∈ range m, (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)
  have hdS : ∀ m : ℕ, ∀ t : ℝ, HasDerivAt (S m) (C m t) t := by
    intro m t
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hp := ((hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k)).div_const (((2 * k + 1).factorial : ℕ) : ℝ)
    refine hp.congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hk : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hk ⊢; field_simp [hk]
  have hdC : ∀ m : ℕ, ∀ t : ℝ, HasDerivAt (C (m + 1)) (-S m t) t := by
    intro m t
    have h1 : HasDerivAt (C (m + 1))
        (∑ k ∈ range (m + 1), if k = 0 then (0 : ℝ) else
          (-1 : ℝ) ^ k * (↑(2 * k) * t ^ (2 * k - 1)) / ((2 * k).factorial : ℝ)) t := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      cases k with
      | zero => simp [hasDerivAt_const]
      | succ k =>
        have hp := ((hasDerivAt_pow (2 * (k + 1)) t).const_mul ((-1 : ℝ) ^ (k + 1))).div_const
          (((2 * (k + 1)).factorial : ℕ) : ℝ)
        simpa using hp
    refine h1.congr_deriv ?_
    rw [Finset.sum_range_succ', show (-S m t) = ∑ k ∈ range m, -((-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) by
      simp [S, Finset.sum_neg_distrib]]
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hk2, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hne' : (((2 * k + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hne' ⊢; field_simp [hne']
  have hmain : ∀ m : ℕ, ∀ y : ℝ, 0 ≤ y →
      (Even m → C (m + 1) y ≥ Real.cos y ∧ S (m + 1) y ≥ Real.sin y) ∧
      (Odd m → C (m + 1) y ≤ Real.cos y ∧ S (m + 1) y ≤ Real.sin y) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      refine ⟨fun _ => ?_, fun h => by rcases h with ⟨r, hr⟩; omega⟩
      simp only [C, S, range_one, sum_singleton, pow_zero, mul_zero, one_mul, Nat.factorial_zero,
        Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one]
      exact ⟨Real.cos_le_one y, Real.sin_le hy⟩
    | succ m ih =>
      intro y hy
      have hC0 : C (m + 2) 0 - Real.cos 0 = 0 := by
        simp only [C, Finset.sum_range_succ', mul_zero, pow_zero, one_mul, Nat.factorial_zero,
          Nat.cast_one, div_one, Real.cos_zero]
        have hzero : ∑ k ∈ range (m + 1),
            (-1 : ℝ) ^ (k + 1) * (0 : ℝ) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [zero_pow (by omega : 2 * (k + 1) ≠ 0)]
        have hzero' : ∑ k ∈ range (m + 1),
            (-1 : ℝ) ^ (k + 1) * (0 : ℝ) ^ (2 * (k + 1)) / ↑(2 * (k + 1)).factorial = 0 := hzero
        rw [Finset.sum_range_succ'] at hzero'
        linarith
      have hS0 : S (m + 2) 0 - Real.sin 0 = 0 := by
        simp only [S, Real.sin_zero, sub_zero]
        exact Finset.sum_eq_zero fun k _ => by simp [zero_pow (by omega : 2 * k + 1 ≠ 0)]
      have hdCf : ∀ t : ℝ, HasDerivAt (fun u => C (m + 2) u - Real.cos u) (-(S (m + 1) t - Real.sin t)) t := by
        intro t
        refine ((hdC (m + 1) t).sub (Real.hasDerivAt_cos t)).congr_deriv ?_
        ring
      have hdSf : ∀ t : ℝ, HasDerivAt (fun u => S (m + 2) u - Real.sin u) (C (m + 2) t - Real.cos t) t := by
        intro t
        exact (hdS (m + 2) t).sub (Real.hasDerivAt_sin t)
      constructor
      · intro hev
        have hodd : Odd m := by rcases hev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        have hC_mono : MonotoneOn (fun u => C (m + 2) u - Real.cos u) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun u _ => (hdCf u).continuousAt.continuousWithinAt)
            (fun u _ => (hdCf u).differentiableAt.differentiableWithinAt)
            (fun u hu => by rw [interior_Ici] at hu; rw [(hdCf u).deriv]; linarith [(ih u (le_of_lt hu)).2 hodd |>.2])
        have hCge : ∀ u : ℝ, 0 ≤ u → Real.cos u ≤ C (m + 2) u := fun u hu => by
          have := hC_mono Set.self_mem_Ici hu hu; linarith
        have hS_mono : MonotoneOn (fun u => S (m + 2) u - Real.sin u) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun u _ => (hdSf u).continuousAt.continuousWithinAt)
            (fun u _ => (hdSf u).differentiableAt.differentiableWithinAt)
            (fun u hu => by rw [interior_Ici] at hu; rw [(hdSf u).deriv]; linarith [hCge u (le_of_lt hu)])
        have hSge := hS_mono Set.self_mem_Ici hy hy
        exact ⟨hCge y hy, by linarith⟩
      · intro hodd
        have hev : Even m := by rcases hodd with ⟨r, hr⟩; exact ⟨r, by omega⟩
        have hC_anti : AntitoneOn (fun u => C (m + 2) u - Real.cos u) (Set.Ici 0) :=
          antitoneOn_of_deriv_nonpos (convex_Ici 0)
            (fun u _ => (hdCf u).continuousAt.continuousWithinAt)
            (fun u _ => (hdCf u).differentiableAt.differentiableWithinAt)
            (fun u hu => by rw [interior_Ici] at hu; rw [(hdCf u).deriv]; linarith [(ih u (le_of_lt hu)).1 hev |>.2])
        have hCle : ∀ u : ℝ, 0 ≤ u → C (m + 2) u ≤ Real.cos u := fun u hu => by
          have := hC_anti Set.self_mem_Ici hu hu; linarith
        have hS_anti : AntitoneOn (fun u => S (m + 2) u - Real.sin u) (Set.Ici 0) :=
          antitoneOn_of_deriv_nonpos (convex_Ici 0)
            (fun u _ => (hdSf u).continuousAt.continuousWithinAt)
            (fun u _ => (hdSf u).differentiableAt.differentiableWithinAt)
            (fun u hu => by rw [interior_Ici] at hu; rw [(hdSf u).deriv]; linarith [hCle u (le_of_lt hu)])
        have hSle := hS_anti Set.self_mem_Ici hy hy
        exact ⟨hCle y hy, by linarith⟩
  have hev : Even (2 * (n + 1)) := ⟨n + 1, by omega⟩
  have hodd : Odd (2 * n + 1) := ⟨n, by omega⟩
  have h1 := (hmain (2 * n + 1) x hx).2 hodd
  have h2 := (hmain (2 * (n + 1)) x hx).1 hev
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega] at h1
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

def ivExpNegPolyGo (v : Iv) (m : ℕ) : ℕ → Iv → Iv → Iv
  | 0, _, acc => acc
  | k' + 1, term, acc =>
    let idx := m - (k' + 1)
    if idx = 0 then
      ivExpNegPolyGo v m k' (Iv.ofInt 1) (Iv.ofInt 1)
    else
      let term' := (term.mul v).divNat idx
      let acc' := if idx % 2 = 0 then acc.add term' else acc.sub term'
      ivExpNegPolyGo v m k' term' acc'

def ivExpNegPoly (v : Iv) (m : ℕ) : Iv :=
  ivExpNegPolyGo v m m (Iv.ofInt 1) (Iv.ofInt 0)

private lemma ivExpNegPoly_go_mem {v : Iv} {x : ℝ} (hx : v.mem x) (m : ℕ) :
    ∀ (rem : ℕ) (hrem : rem ≤ m) (term acc : Iv) (y : ℝ),
      (rem < m → term.mem (x ^ (m - rem - 1) / ((m - rem - 1).factorial : ℝ))) →
      (rem = m → acc.mem 0 ∧ y = 0) →
      (rem < m → acc.mem y) →
      (ivExpNegPolyGo v m rem term acc).mem
        (y + ∑ j ∈ Finset.Ico (m - rem) m, (-x) ^ j / (j.factorial : ℝ)) := by
  intro rem
  induction rem with
  | zero =>
    intro hrem term acc y _ hEq hLt
    unfold ivExpNegPolyGo
    simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, add_zero]
    by_cases hm : m = 0
    · subst hm; rcases hEq rfl with ⟨h0, hy0⟩; rwa [hy0]
    · exact hLt (by omega)
  | succ r ih =>
    intro hrem term acc y hterm hEq hLt
    unfold ivExpNegPolyGo
    set idx := m - (r + 1)
    have hidx_succ : m - r = idx + 1 := by omega
    have hsplit : Finset.Ico idx m = insert idx (Finset.Ico (m - r) m) := by
      ext k; simp; omega
    have hnotmem : idx ∉ Finset.Ico (m - r) m := by simp; omega
    dsimp only
    by_cases h0 : idx = 0
    · simp only [h0, ↓reduceIte]
      have hrem_eq : r + 1 = m := by omega
      have hy0 : y = 0 := (hEq hrem_eq).2
      have hterm1 : (Iv.ofInt 1).mem (x ^ (m - r - 1) / ((m - r - 1).factorial : ℝ)) := by
        rw [show m - r - 1 = 0 by omega]; simpa using Iv.ofInt_mem 1
      have hrec := ih (by omega) (Iv.ofInt 1) (Iv.ofInt 1) 1 (fun _ => hterm1)
        (fun h => by omega) (fun _ => by simpa using Iv.ofInt_mem 1)
      rw [h0] at hsplit hnotmem
      rw [hsplit, Finset.sum_insert hnotmem, hy0]
      simpa using hrec
    · simp only [h0, ↓reduceIte]
      have hlt : r + 1 < m := by omega
      have ht_prev := hterm hlt
      have hprev_eq : m - (r + 1) - 1 = idx - 1 := rfl
      have hterm_mem : ((term.mul v).divNat idx).mem (x ^ idx / (idx.factorial : ℝ)) := by
        have h1 := (ht_prev.mul_mem hx).divNat_mem (by omega : 0 < idx)
        convert h1 using 1
        obtain ⟨k, hk⟩ : ∃ k, idx = k + 1 := ⟨idx - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hk0]
      have hacc_mem : (if idx % 2 = 0 then acc.add ((term.mul v).divNat idx)
          else acc.sub ((term.mul v).divNat idx)).mem (y + (-x) ^ idx / (idx.factorial : ℝ)) := by
        have hacc := hLt hlt
        split_ifs with hev
        · have : (-x) ^ idx = x ^ idx := by
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hev
            rw [hk, pow_mul, neg_sq, ← pow_mul]
          rw [this]; exact hacc.add_mem hterm_mem
        · have : (-x) ^ idx = -(x ^ idx) := (Nat.odd_iff.mpr (by omega)).neg_pow x
          rw [this, neg_div, ← sub_eq_add_neg]; exact hacc.sub_mem hterm_mem
      have hrec := ih (by omega) _ _ (y + (-x) ^ idx / (idx.factorial : ℝ))
        (fun _ => by rw [show m - r - 1 = idx by omega]; exact hterm_mem)
        (fun h => by omega)
        (fun _ => hacc_mem)
      rw [hsplit, Finset.sum_insert hnotmem, ← add_assoc]
      exact hrec

private lemma ivExpNegPoly_mem {v : Iv} {x : ℝ} (hx : v.mem x) (m : ℕ) :
    (ivExpNegPoly v m).mem (∑ j ∈ range m, (-x) ^ j / (j.factorial : ℝ)) := by
  have h := ivExpNegPoly_go_mem hx m m le_rfl (Iv.ofInt 1) (Iv.ofInt 0) 0
    (fun h => by omega) (fun _ => ⟨by simpa using Iv.ofInt_mem 0, rfl⟩) (fun h => by omega)
  simp only [Nat.sub_self, zero_add] at h
  have hIco : Finset.Ico 0 m = range m := by ext k; simp
  rwa [hIco] at h

def ivExpNegSmall (x : Iv) (n : ℕ) : Iv :=
  let lo := max 0 (ivExpNegPoly ⟨x.hi, x.hi⟩ (2 * n)).lo
  let hi := (ivExpNegPoly ⟨x.lo, x.lo⟩ (2 * n + 1)).hi
  ⟨lo, hi⟩

private lemma ivExpNegSmall_mem {x : Iv} {u : ℝ} (hu : x.mem u) (h0 : 0 ≤ x.lo) (n : ℕ) :
    (ivExpNegSmall x n).mem (Real.exp (-u)) := by
  have hlo_le_u : (x.lo : ℝ) / (SCALE : ℝ) ≤ u := (Iv.mem_iff x u).mp hu |>.1
  have hu_le_hi : u ≤ (x.hi : ℝ) / (SCALE : ℝ) := (Iv.mem_iff x u).mp hu |>.2
  have hlo0 : 0 ≤ (x.lo : ℝ) / (SCALE : ℝ) := div_nonneg (by exact_mod_cast h0) scale_pos_real.le
  have hhi0 : 0 ≤ (x.hi : ℝ) / (SCALE : ℝ) := le_trans hlo0 (hlo_le_u.trans hu_le_hi)
  have hmem_hi : (⟨x.hi, x.hi⟩ : Iv).mem ((x.hi : ℝ) / (SCALE : ℝ)) := by
    rw [Iv.mem_iff]; exact ⟨le_rfl, le_rfl⟩
  have hmem_lo : (⟨x.lo, x.lo⟩ : Iv).mem ((x.lo : ℝ) / (SCALE : ℝ)) := by
    rw [Iv.mem_iff]; exact ⟨le_rfl, le_rfl⟩
  have h1 := ivExpNegPoly_mem hmem_hi (2 * n)
  have h2 := ivExpNegPoly_mem hmem_lo (2 * n + 1)
  have hb1 := (exp_neg_alt_bounds hhi0 n).1
  have hb2 := (exp_neg_alt_bounds hlo0 n).2
  have hexp_le1 : Real.exp (-((x.hi : ℝ) / (SCALE : ℝ))) ≤ Real.exp (-u) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_le2 : Real.exp (-u) ≤ Real.exp (-((x.lo : ℝ) / (SCALE : ℝ))) :=
    Real.exp_le_exp.mpr (by linarith)
  unfold ivExpNegSmall
  constructor
  · push_cast
    exact max_le (mul_nonneg (Real.exp_nonneg _) scale_pos_real.le)
      (h1.1.trans (mul_le_mul_of_nonneg_right (hb1.trans hexp_le1) scale_pos_real.le))
  · exact (mul_le_mul_of_nonneg_right (hexp_le2.trans hb2) scale_pos_real.le).trans h2.2

def ivExpNegSqIter : ℕ → Iv → Iv
  | 0, r => r
  | k + 1, r => ivExpNegSqIter k (r.mul r)

def ivExpNeg (x : Iv) (s_pow n : ℕ) : Iv :=
  let d := (2 : ℕ) ^ s_pow
  let xs : Iv := ⟨max 0 (fdiv x.lo d), max 0 (cdiv x.hi d)⟩
  let base := ivExpNegSmall xs n
  ivExpNegSqIter s_pow base

private lemma ivExpNeg_sqIter_mem {r : Iv} {y : ℝ} (hy : r.mem y) :
    ∀ k : ℕ, (ivExpNegSqIter k r).mem (y ^ (2 ^ k))
  | 0 => by simpa [ivExpNegSqIter] using hy
  | k + 1 => by
    unfold ivExpNegSqIter
    have h := ivExpNeg_sqIter_mem (hy.mul_mem hy) k
    convert h using 1
    rw [← sq, ← pow_mul, mul_comm 2, ← pow_succ]

private lemma ivExpNeg_mem {x : Iv} {u : ℝ} (hu : x.mem u) (hu0 : 0 ≤ u) (s_pow n : ℕ) :
    (ivExpNeg x s_pow n).mem (Real.exp (-u)) := by
  have hd_pos : 0 < (2 : ℕ) ^ s_pow := by positivity
  have hxs : (⟨max 0 (fdiv x.lo ((2 : ℕ) ^ s_pow)), max 0 (cdiv x.hi ((2 : ℕ) ^ s_pow))⟩ : Iv).mem
      (u / (((2 : ℕ) ^ s_pow : ℕ) : ℝ)) := by
    have hd_mem := hu.divNat_mem hd_pos
    have hnn : 0 ≤ u / (((2 : ℕ) ^ s_pow : ℕ) : ℝ) * (SCALE : ℝ) := by
      have := scale_pos_real; positivity
    constructor
    · rw [Int.cast_max, Int.cast_zero]; exact max_le hnn hd_mem.1
    · rw [Int.cast_max, Int.cast_zero]; exact le_max_of_le_right hd_mem.2
  have hbase := ivExpNegSmall_mem hxs (le_max_left _ _) n
  have hsq := ivExpNeg_sqIter_mem hbase s_pow
  have hexp_eq : (Real.exp (-(u / (((2 : ℕ) ^ s_pow : ℕ) : ℝ)))) ^ (2 ^ s_pow) = Real.exp (-u) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hne : (((2 : ℕ) ^ s_pow : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  rw [hexp_eq] at hsq
  exact hsq

def ivExpPosSmallGo (n : ℕ) : ℕ → Iv → Iv → Iv → Iv × Iv
  | 0, term, acc, _ => (term, acc)
  | k' + 1, term, acc, v =>
    let idx := n - (k' + 1)
    if idx = 0 then
      ivExpPosSmallGo n k' (Iv.ofInt 1) (Iv.ofInt 1) v
    else
      let term' := (term.mul v).divNat idx
      ivExpPosSmallGo n k' term' (acc.add term') v

def ivExpPosSmall (x : Iv) (n : ℕ) : Iv :=
  let p_lo := (ivExpPosSmallGo n n (Iv.ofInt 1) (Iv.ofInt 0) ⟨x.lo, x.lo⟩).2
  let (t_hi, p_hi) := ivExpPosSmallGo n n (Iv.ofInt 1) (Iv.ofInt 0) ⟨x.hi, x.hi⟩
  let rem := ((t_hi.mul ⟨x.hi, x.hi⟩).divNat n).scaleInt 8
  ⟨p_lo.lo, (p_hi.add rem).hi⟩

private lemma ivExpPosSmall_go_mem {v : Iv} {x : ℝ} (hx : v.mem x) {n : ℕ} (hn : 0 < n) :
    ∀ (rem : ℕ) (hrem : rem ≤ n) (term acc : Iv) (y : ℝ),
      (rem < n → term.mem (x ^ (n - rem - 1) / ((n - rem - 1).factorial : ℝ))) →
      (rem = n → acc.mem 0 ∧ y = 0) →
      (rem < n → acc.mem y) →
      (ivExpPosSmallGo n rem term acc v).1.mem (x ^ (n - 1) / ((n - 1).factorial : ℝ)) ∧
      (ivExpPosSmallGo n rem term acc v).2.mem
        (y + ∑ j ∈ Finset.Ico (n - rem) n, x ^ j / (j.factorial : ℝ)) := by
  intro rem
  induction rem with
  | zero =>
    intro hrem term acc y hterm _ hLt
    unfold ivExpPosSmallGo
    simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, add_zero]
    exact ⟨hterm hn, hLt hn⟩
  | succ r ih =>
    intro hrem term acc y hterm hEq hLt
    unfold ivExpPosSmallGo
    set idx := n - (r + 1)
    have hidx_succ : n - r = idx + 1 := by omega
    have hsplit : Finset.Ico idx n = insert idx (Finset.Ico (n - r) n) := by
      ext k; simp; omega
    have hnotmem : idx ∉ Finset.Ico (n - r) n := by simp; omega
    dsimp only
    split_ifs with h0
    · have hrem_eq : r + 1 = n := by omega
      have hy0 : y = 0 := (hEq hrem_eq).2
      have hterm1 : (Iv.ofInt 1).mem (x ^ (n - r - 1) / ((n - r - 1).factorial : ℝ)) := by
        rw [show n - r - 1 = 0 by omega]; simpa using Iv.ofInt_mem 1
      have hrec := ih (by omega) (Iv.ofInt 1) (Iv.ofInt 1) 1 (fun _ => hterm1)
        (fun h => by omega) (fun _ => by simpa using Iv.ofInt_mem 1)
      rw [hsplit, Finset.sum_insert hnotmem, h0, hy0]
      simpa using hrec
    · have hlt : r + 1 < n := by omega
      have ht_prev := hterm hlt
      have hterm_mem : ((term.mul v).divNat idx).mem (x ^ idx / (idx.factorial : ℝ)) := by
        have h1 := (ht_prev.mul_mem hx).divNat_mem (by omega : 0 < idx)
        convert h1 using 1
        obtain ⟨k, hk⟩ : ∃ k, idx = k + 1 := ⟨idx - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hk0]
      have hacc_mem := (hLt hlt).add_mem hterm_mem
      have hrec := ih (by omega) _ _ (y + x ^ idx / (idx.factorial : ℝ))
        (fun _ => by rw [show n - r - 1 = idx by omega]; exact hterm_mem)
        (fun h => by omega) (fun _ => hacc_mem)
      rw [hsplit, Finset.sum_insert hnotmem, ← add_assoc]
      exact hrec

private lemma ivExpPosSmall_mem {x : Iv} {u : ℝ} (hu : x.mem u)
    (hlo : 0 ≤ x.lo) (hhi : x.hi ≤ 2 * SCALE) {n : ℕ} (hn : 0 < n) :
    (ivExpPosSmall x n).mem (Real.exp u) := by
  have hlo_le_u : (x.lo : ℝ) / (SCALE : ℝ) ≤ u := (Iv.mem_iff x u).mp hu |>.1
  have hu_le_hi : u ≤ (x.hi : ℝ) / (SCALE : ℝ) := (Iv.mem_iff x u).mp hu |>.2
  have hlo0 : 0 ≤ (x.lo : ℝ) / (SCALE : ℝ) := div_nonneg (by exact_mod_cast hlo) scale_pos_real.le
  have hhi0 : 0 ≤ (x.hi : ℝ) / (SCALE : ℝ) := le_trans hlo0 (hlo_le_u.trans hu_le_hi)
  have hhi2 : (x.hi : ℝ) / (SCALE : ℝ) ≤ 2 := by
    rw [div_le_iff₀ scale_pos_real]; exact_mod_cast hhi
  have hlo2 : (x.lo : ℝ) / (SCALE : ℝ) ≤ 2 := (hlo_le_u.trans hu_le_hi).trans hhi2
  have hmem_lo : (⟨x.lo, x.lo⟩ : Iv).mem ((x.lo : ℝ) / (SCALE : ℝ)) := by
    rw [Iv.mem_iff]; exact ⟨le_rfl, le_rfl⟩
  have hmem_hi : (⟨x.hi, x.hi⟩ : Iv).mem ((x.hi : ℝ) / (SCALE : ℝ)) := by
    rw [Iv.mem_iff]; exact ⟨le_rfl, le_rfl⟩
  have g_lo := ivExpPosSmall_go_mem hmem_lo hn n le_rfl (Iv.ofInt 1) (Iv.ofInt 0) 0
    (fun h => by omega) (fun _ => ⟨by simpa using Iv.ofInt_mem 0, rfl⟩) (fun h => by omega)
  have g_hi := ivExpPosSmall_go_mem hmem_hi hn n le_rfl (Iv.ofInt 1) (Iv.ofInt 0) 0
    (fun h => by omega) (fun _ => ⟨by simpa using Iv.ofInt_mem 0, rfl⟩) (fun h => by omega)
  have hIco : Finset.Ico 0 n = range n := by ext k; simp
  simp only [Nat.sub_self, zero_add, hIco] at g_lo g_hi
  have hrem : (((ivExpPosSmallGo n n (Iv.ofInt 1) (Iv.ofInt 0) ⟨x.hi, x.hi⟩).1.mul
      ⟨x.hi, x.hi⟩).divNat n |>.scaleInt 8).mem
      (8 * ((x.hi : ℝ) / (SCALE : ℝ)) ^ n / (n.factorial : ℝ)) := by
    have h1 := ((g_hi.1.mul_mem hmem_hi).divNat_mem hn).scaleInt_mem 8
    convert h1 using 1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ, Nat.factorial_succ, Nat.cast_mul, Int.cast_ofNat]
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm0]
  have hsum_hi := g_hi.2.add_mem hrem
  have hb_lo := (exp_pos_taylor_bounds hlo0 hlo2 n).1
  have hb_hi := (exp_pos_taylor_bounds hhi0 hhi2 n).2
  unfold ivExpPosSmall
  constructor
  · exact g_lo.2.1.trans (mul_le_mul_of_nonneg_right (hb_lo.trans (Real.exp_le_exp.mpr hlo_le_u)) scale_pos_real.le)
  · exact (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hu_le_hi).trans hb_hi) scale_pos_real.le).trans hsum_hi.2

def ivCosPolyGo (v2 : Iv) (m : ℕ) : ℕ → Iv → Iv → Iv
  | 0, _, acc => acc
  | k' + 1, term, acc =>
    let idx := m - (k' + 1)
    if idx = 0 then
      ivCosPolyGo v2 m k' (Iv.ofInt 1) (Iv.ofInt 1)
    else
      let term' := (term.mul v2).divNat ((2 * idx - 1) * (2 * idx))
      let acc' := if idx % 2 = 0 then acc.add term' else acc.sub term'
      ivCosPolyGo v2 m k' term' acc'

def ivCosPoly (v : Iv) (m : ℕ) : Iv :=
  ivCosPolyGo (v.mul v) m m (Iv.ofInt 1) (Iv.ofInt 0)

private lemma ivCosPoly_go_mem {v : Iv} {x : ℝ} (hx : v.mem x) (m : ℕ) :
    ∀ (rem : ℕ) (hrem : rem ≤ m) (term acc : Iv) (y : ℝ),
      (rem < m → term.mem (x ^ (2 * (m - rem - 1)) / ((2 * (m - rem - 1)).factorial : ℝ))) →
      (rem = m → acc.mem 0 ∧ y = 0) →
      (rem < m → acc.mem y) →
      (ivCosPolyGo (v.mul v) m rem term acc).mem
        (y + ∑ j ∈ Finset.Ico (m - rem) m, (-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ term acc y _ hEq hLt
    unfold ivCosPolyGo
    simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, add_zero]
    by_cases hm : m = 0
    · subst hm; rcases hEq rfl with ⟨h0, hy0⟩; rwa [hy0]
    · exact hLt (by omega)
  | succ r ih =>
    intro hrem term acc y hterm hEq hLt
    unfold ivCosPolyGo
    set idx := m - (r + 1)
    have hidx_succ : m - r = idx + 1 := by omega
    have hsplit : Finset.Ico idx m = insert idx (Finset.Ico (m - r) m) := by ext k; simp; omega
    have hnotmem : idx ∉ Finset.Ico (m - r) m := by simp; omega
    dsimp only
    by_cases h0 : idx = 0
    · simp only [h0, ↓reduceIte]
      have hrem_eq : r + 1 = m := by omega
      have hy0 : y = 0 := (hEq hrem_eq).2
      have hterm1 : (Iv.ofInt 1).mem (x ^ (2 * (m - r - 1)) / ((2 * (m - r - 1)).factorial : ℝ)) := by
        rw [show m - r - 1 = 0 by omega]; simpa using Iv.ofInt_mem 1
      have hrec := ih (by omega) (Iv.ofInt 1) (Iv.ofInt 1) 1 (fun _ => hterm1)
        (fun h => by omega) (fun _ => by simpa using Iv.ofInt_mem 1)
      rw [h0] at hsplit hnotmem
      rw [hsplit, Finset.sum_insert hnotmem, hy0]; simpa using hrec
    · simp only [h0, ↓reduceIte]
      have hlt : r + 1 < m := by omega
      have hden_pos : 0 < (2 * idx - 1) * (2 * idx) := by
        have h1 : 1 ≤ 2 * idx - 1 := by omega
        have h2 : 1 ≤ 2 * idx := by omega
        positivity
      have hterm_mem : ((term.mul (v.mul v)).divNat ((2 * idx - 1) * (2 * idx))).mem
          (x ^ (2 * idx) / ((2 * idx).factorial : ℝ)) := by
        have h1 := ((hterm hlt).mul_mem (hx.mul_mem hx)).divNat_mem hden_pos
        convert h1 using 1
        obtain ⟨k, hk⟩ : ∃ k, idx = k + 1 := ⟨idx - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
          show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega,
          Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
        push_cast
        have h1' : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        have h2' : (2 * (k : ℝ) + 1 + 1) ≠ 0 := by positivity
        field_simp [h1', h2']
      have hacc_mem : (if idx % 2 = 0 then acc.add ((term.mul (v.mul v)).divNat ((2 * idx - 1) * (2 * idx)))
          else acc.sub ((term.mul (v.mul v)).divNat ((2 * idx - 1) * (2 * idx)))).mem
          (y + (-1 : ℝ) ^ idx * x ^ (2 * idx) / ((2 * idx).factorial : ℝ)) := by
        have hacc := hLt hlt
        split_ifs with hev
        · have : (-1 : ℝ) ^ idx = 1 := by
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hev; rw [hk, pow_mul]; norm_num
          rw [this, one_mul]; exact hacc.add_mem hterm_mem
        · have : (-1 : ℝ) ^ idx = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
          rw [this, neg_one_mul, neg_div, ← sub_eq_add_neg]; exact hacc.sub_mem hterm_mem
      have hrec := ih (by omega) _ _ (y + (-1 : ℝ) ^ idx * x ^ (2 * idx) / ((2 * idx).factorial : ℝ))
        (fun _ => by rw [show m - r - 1 = idx by omega]; exact hterm_mem)
        (fun h => by omega) (fun _ => hacc_mem)
      rw [hsplit, Finset.sum_insert hnotmem, ← add_assoc]; exact hrec

private lemma ivCosPoly_mem {v : Iv} {x : ℝ} (hx : v.mem x) (m : ℕ) :
    (ivCosPoly v m).mem (∑ j ∈ range m, (-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
  have h := ivCosPoly_go_mem hx m m le_rfl (Iv.ofInt 1) (Iv.ofInt 0) 0
    (fun h => by omega) (fun _ => ⟨by simpa using Iv.ofInt_mem 0, rfl⟩) (fun h => by omega)
  simp only [Nat.sub_self, zero_add] at h
  have hIco : Finset.Ico 0 m = range m := by ext k; simp
  rwa [hIco] at h

def ivSinPolyGo (v v2 : Iv) (m : ℕ) : ℕ → Iv → Iv → Iv
  | 0, _, acc => acc
  | k' + 1, term, acc =>
    let idx := m - (k' + 1)
    if idx = 0 then
      ivSinPolyGo v v2 m k' v v
    else
      let term' := (term.mul v2).divNat ((2 * idx) * (2 * idx + 1))
      let acc' := if idx % 2 = 0 then acc.add term' else acc.sub term'
      ivSinPolyGo v v2 m k' term' acc'

def ivSinPoly (v : Iv) (m : ℕ) : Iv :=
  ivSinPolyGo v (v.mul v) m m v (Iv.ofInt 0)

private lemma ivSinPoly_go_mem {v : Iv} {x : ℝ} (hx : v.mem x) (m : ℕ) :
    ∀ (rem : ℕ) (hrem : rem ≤ m) (term acc : Iv) (y : ℝ),
      (rem < m → term.mem (x ^ (2 * (m - rem - 1) + 1) / ((2 * (m - rem - 1) + 1).factorial : ℝ))) →
      (rem = m → acc.mem 0 ∧ y = 0) →
      (rem < m → acc.mem y) →
      (ivSinPolyGo v (v.mul v) m rem term acc).mem
        (y + ∑ j ∈ Finset.Ico (m - rem) m, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ term acc y _ hEq hLt
    unfold ivSinPolyGo
    simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, add_zero]
    by_cases hm : m = 0
    · subst hm; rcases hEq rfl with ⟨h0, hy0⟩; rwa [hy0]
    · exact hLt (by omega)
  | succ r ih =>
    intro hrem term acc y hterm hEq hLt
    unfold ivSinPolyGo
    set idx := m - (r + 1)
    have hidx_succ : m - r = idx + 1 := by omega
    have hsplit : Finset.Ico idx m = insert idx (Finset.Ico (m - r) m) := by ext k; simp; omega
    have hnotmem : idx ∉ Finset.Ico (m - r) m := by simp; omega
    dsimp only
    by_cases h0 : idx = 0
    · simp only [h0, ↓reduceIte]
      have hrem_eq : r + 1 = m := by omega
      have hy0 : y = 0 := (hEq hrem_eq).2
      have hterm1 : v.mem (x ^ (2 * (m - r - 1) + 1) / ((2 * (m - r - 1) + 1).factorial : ℝ)) := by
        rw [show m - r - 1 = 0 by omega]; simpa using hx
      have hrec := ih (by omega) v v x (fun _ => hterm1) (fun h => by omega) (fun _ => hx)
      rw [h0] at hsplit hnotmem
      rw [hsplit, Finset.sum_insert hnotmem, hy0]; simpa using hrec
    · simp only [h0, ↓reduceIte]
      have hlt : r + 1 < m := by omega
      have hden_pos : 0 < (2 * idx) * (2 * idx + 1) := by
        have h1 : 1 ≤ 2 * idx := by omega
        have h2 : 1 ≤ 2 * idx + 1 := by omega
        positivity
      have hterm_mem : ((term.mul (v.mul v)).divNat ((2 * idx) * (2 * idx + 1))).mem
          (x ^ (2 * idx + 1) / ((2 * idx + 1).factorial : ℝ)) := by
        have h1 := ((hterm hlt).mul_mem (hx.mul_mem hx)).divNat_mem hden_pos
        convert h1 using 1
        obtain ⟨k, hk⟩ : ∃ k, idx = k + 1 := ⟨idx - 1, by omega⟩
        rw [hk]
        simp only [Nat.add_sub_cancel]
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
          show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
          Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
        push_cast
        have h1' : (2 * (k : ℝ) + 1 + 1) ≠ 0 := by positivity
        have h2' : (2 * (k : ℝ) + 1 + 1 + 1) ≠ 0 := by positivity
        field_simp [h1', h2']; ring
      have hacc_mem : (if idx % 2 = 0 then acc.add ((term.mul (v.mul v)).divNat ((2 * idx) * (2 * idx + 1)))
          else acc.sub ((term.mul (v.mul v)).divNat ((2 * idx) * (2 * idx + 1)))).mem
          (y + (-1 : ℝ) ^ idx * x ^ (2 * idx + 1) / ((2 * idx + 1).factorial : ℝ)) := by
        have hacc := hLt hlt
        split_ifs with hev
        · have : (-1 : ℝ) ^ idx = 1 := by
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hev; rw [hk, pow_mul]; norm_num
          rw [this, one_mul]; exact hacc.add_mem hterm_mem
        · have : (-1 : ℝ) ^ idx = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
          rw [this, neg_one_mul, neg_div, ← sub_eq_add_neg]; exact hacc.sub_mem hterm_mem
      have hrec := ih (by omega) _ _ (y + (-1 : ℝ) ^ idx * x ^ (2 * idx + 1) / ((2 * idx + 1).factorial : ℝ))
        (fun _ => by rw [show m - r - 1 = idx by omega]; exact hterm_mem)
        (fun h => by omega) (fun _ => hacc_mem)
      rw [hsplit, Finset.sum_insert hnotmem, ← add_assoc]; exact hrec

private lemma ivSinPoly_mem {v : Iv} {x : ℝ} (hx : v.mem x) (m : ℕ) :
    (ivSinPoly v m).mem (∑ j ∈ range m, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) := by
  have h := ivSinPoly_go_mem hx m m le_rfl v (Iv.ofInt 0) 0
    (fun h => by omega) (fun _ => ⟨by simpa using Iv.ofInt_mem 0, rfl⟩) (fun h => by omega)
  simp only [Nat.sub_self, zero_add] at h
  have hIco : Finset.Ico 0 m = range m := by ext k; simp
  rwa [hIco] at h

def ivCosSinSmall (x : Iv) (n : ℕ) : CIv :=
  let c : Iv := ⟨(ivCosPoly ⟨x.hi, x.hi⟩ (2 * (n + 1))).lo,
                 (ivCosPoly ⟨x.lo, x.lo⟩ (2 * (n + 1) + 1)).hi⟩
  let s : Iv := ⟨(ivSinPoly ⟨x.lo, x.lo⟩ (2 * (n + 1))).lo,
                 (ivSinPoly ⟨x.hi, x.hi⟩ (2 * (n + 1) + 1)).hi⟩
  (c, s)

private lemma ivCosSinSmall_mem {x : Iv} {u : ℝ} (hu : x.mem u)
    (hlo : 0 ≤ x.lo) (hhi : x.hi ≤ SCALE) (n : ℕ) :
    (ivCosSinSmall x n).1.mem (Real.cos u) ∧ (ivCosSinSmall x n).2.mem (Real.sin u) := by
  have hlo_le_u : (x.lo : ℝ) / (SCALE : ℝ) ≤ u := (Iv.mem_iff x u).mp hu |>.1
  have hu_le_hi : u ≤ (x.hi : ℝ) / (SCALE : ℝ) := (Iv.mem_iff x u).mp hu |>.2
  have hlo0 : 0 ≤ (x.lo : ℝ) / (SCALE : ℝ) := div_nonneg (by exact_mod_cast hlo) scale_pos_real.le
  have hhi0 : 0 ≤ (x.hi : ℝ) / (SCALE : ℝ) := le_trans hlo0 (hlo_le_u.trans hu_le_hi)
  have hhi1 : (x.hi : ℝ) / (SCALE : ℝ) ≤ 1 := by
    rw [div_le_iff₀ scale_pos_real]; simpa using (show (x.hi : ℝ) ≤ (SCALE : ℝ) by exact_mod_cast hhi)
  have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_d2]
  have hcos_anti : Real.cos ((x.hi : ℝ) / (SCALE : ℝ)) ≤ Real.cos u ∧
      Real.cos u ≤ Real.cos ((x.lo : ℝ) / (SCALE : ℝ)) := by
    have h1 := Real.strictAntiOn_cos.antitoneOn
    exact ⟨h1 ⟨le_trans hlo0 hlo_le_u, by linarith⟩ ⟨hhi0, by linarith⟩ hu_le_hi,
           h1 ⟨hlo0, by linarith⟩ ⟨le_trans hlo0 hlo_le_u, by linarith⟩ hlo_le_u⟩
  have hsin_mono : Real.sin ((x.lo : ℝ) / (SCALE : ℝ)) ≤ Real.sin u ∧
      Real.sin u ≤ Real.sin ((x.hi : ℝ) / (SCALE : ℝ)) := by
    have h1 := Real.strictMonoOn_sin.monotoneOn
    exact ⟨h1 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlo_le_u,
           h1 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hu_le_hi⟩
  have hmem_lo : (⟨x.lo, x.lo⟩ : Iv).mem ((x.lo : ℝ) / (SCALE : ℝ)) := by
    rw [Iv.mem_iff]; exact ⟨le_rfl, le_rfl⟩
  have hmem_hi : (⟨x.hi, x.hi⟩ : Iv).mem ((x.hi : ℝ) / (SCALE : ℝ)) := by
    rw [Iv.mem_iff]; exact ⟨le_rfl, le_rfl⟩
  have hc1 := ivCosPoly_mem hmem_hi (2 * (n + 1))
  have hc2 := ivCosPoly_mem hmem_lo (2 * (n + 1) + 1)
  have hs1 := ivSinPoly_mem hmem_lo (2 * (n + 1))
  have hs2 := ivSinPoly_mem hmem_hi (2 * (n + 1) + 1)
  have b_lo := cos_sin_alt_bounds_pos hlo0 n
  have b_hi := cos_sin_alt_bounds_pos hhi0 n
  unfold ivCosSinSmall
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact hc1.1.trans (mul_le_mul_of_nonneg_right (b_hi.1.trans hcos_anti.1) scale_pos_real.le)
  · exact (mul_le_mul_of_nonneg_right (hcos_anti.2.trans b_lo.2.1) scale_pos_real.le).trans hc2.2
  · exact hs1.1.trans (mul_le_mul_of_nonneg_right (b_lo.2.2.1.trans hsin_mono.1) scale_pos_real.le)
  · exact (mul_le_mul_of_nonneg_right (hsin_mono.2.trans b_hi.2.2.2) scale_pos_real.le).trans hs2.2

def ivCosSinDbl : ℕ → CIv → CIv
  | 0, cs => cs
  | k + 1, (c, s) =>
    let nc := (c.mul c).sub (s.mul s)
    let ns := (s.mul c).scaleInt 2
    ivCosSinDbl k (nc, ns)

def ivCosSin (x : Iv) (s_pow n : ℕ) : CIv :=
  let d := (2 : ℕ) ^ s_pow
  let xs : Iv := ⟨max 0 (fdiv x.lo d), min SCALE (max 0 (cdiv x.hi d))⟩
  let base := ivCosSinSmall xs n
  ivCosSinDbl s_pow base

private lemma ivCosSin_dbl_mem {cs : CIv} {θ : ℝ}
    (hc : cs.1.mem (Real.cos θ)) (hs : cs.2.mem (Real.sin θ)) :
    ∀ k : ℕ, (ivCosSinDbl k cs).1.mem (Real.cos ((2 ^ k : ℕ) * θ)) ∧
             (ivCosSinDbl k cs).2.mem (Real.sin ((2 ^ k : ℕ) * θ))
  | 0 => by simpa [ivCosSinDbl] using ⟨hc, hs⟩
  | k + 1 => by
    rcases cs with ⟨c, s⟩
    unfold ivCosSinDbl
    have hc2 : ((c.mul c).sub (s.mul s)).mem (Real.cos (2 * θ)) := by
      rw [Real.cos_two_mul', sq, sq]
      exact (hc.mul_mem hc).sub_mem (hs.mul_mem hs)
    have hs2 : ((s.mul c).scaleInt 2).mem (Real.sin (2 * θ)) := by
      rw [Real.sin_two_mul]
      simpa [mul_assoc] using (hs.mul_mem hc).scaleInt_mem 2
    have h := ivCosSin_dbl_mem (cs := ((c.mul c).sub (s.mul s), (s.mul c).scaleInt 2)) hc2 hs2 k
    have heq : ((2 ^ k : ℕ) : ℝ) * (2 * θ) = ((2 ^ (k + 1) : ℕ) : ℝ) * θ := by push_cast; ring
    rw [heq] at h
    exact h

private lemma ivCosSin_mem {x : Iv} {u : ℝ} (hu : x.mem u)
    (hu0 : 0 ≤ u) (s_pow n : ℕ) (hsmall : cdiv x.hi (((2 : ℕ) ^ s_pow : ℕ) : ℤ) ≤ SCALE) :
    (ivCosSin x s_pow n).1.mem (Real.cos u) ∧ (ivCosSin x s_pow n).2.mem (Real.sin u) := by
  have hd_pos : 0 < (2 : ℕ) ^ s_pow := by positivity
  have hxs : (⟨max 0 (fdiv x.lo (((2 : ℕ) ^ s_pow : ℕ) : ℤ)),
      min SCALE (max 0 (cdiv x.hi (((2 : ℕ) ^ s_pow : ℕ) : ℤ)))⟩ : Iv).mem
      (u / (((2 : ℕ) ^ s_pow : ℕ) : ℝ)) := by
    have hd_mem := hu.divNat_mem hd_pos
    have hnn : 0 ≤ u / (((2 : ℕ) ^ s_pow : ℕ) : ℝ) * (SCALE : ℝ) := by
      have := scale_pos_real; positivity
    constructor
    · rw [Int.cast_max, Int.cast_zero]; exact max_le hnn hd_mem.1
    · have hmin : min SCALE (max 0 (cdiv x.hi (((2 : ℕ) ^ s_pow : ℕ) : ℤ))) =
          max 0 (cdiv x.hi (((2 : ℕ) ^ s_pow : ℕ) : ℤ)) :=
        min_eq_right (max_le scale_pos_int.le hsmall)
      change u / (((2 : ℕ) ^ s_pow : ℕ) : ℝ) * (SCALE : ℝ) ≤
        ((min SCALE (max 0 (cdiv x.hi (((2 : ℕ) ^ s_pow : ℕ) : ℤ))) : ℤ) : ℝ)
      rw [hmin, Int.cast_max, Int.cast_zero]
      exact le_max_of_le_right hd_mem.2
  have hbase := ivCosSinSmall_mem hxs (le_max_left _ _) (min_le_left _ _) n
  have hdbl := ivCosSin_dbl_mem hbase.1 hbase.2 s_pow
  have heq : (((2 : ℕ) ^ s_pow : ℕ) : ℝ) * (u / (((2 : ℕ) ^ s_pow : ℕ) : ℝ)) = u := by
    have hne : (((2 : ℕ) ^ s_pow : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  rw [heq] at hdbl
  exact hdbl

/-! ### Part 3: Analytic reduction of `V(t)` via geometric binomial expansion & backward recurrence -/

private noncomputable def binomCoeff (s : ℂ) : ℕ → ℂ
  | 0 => 1
  | r + 1 => binomCoeff s r * (s - (r : ℂ)) / ((r + 1 : ℕ) : ℂ)

private lemma hasDerivAt_one_add_cpow (c : ℂ) {w : ℝ} (hw : -1 < w) :
    HasDerivAt (fun u : ℝ => ((1 + u : ℝ) : ℂ) ^ c)
      (c * ((1 + w : ℝ) : ℂ) ^ (c - 1)) w := by
  have hwpos : 0 < 1 + w := by linarith
  have hev : (fun u : ℝ => ((1 + u : ℝ) : ℂ) ^ c) =ᶠ[𝓝 w]
      (fun u : ℝ => Complex.exp (c * ((Real.log (1 + u) : ℝ) : ℂ))) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds hwpos] with u hu
    have hu' : (0 : ℝ) < 1 + u := hu
    have hne : ((1 + u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu')
    rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (le_of_lt hu'), mul_comm]
  have hd_log : HasDerivAt (fun u : ℝ => Real.log (1 + u)) ((1 + w)⁻¹) w := by
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 w := (hasDerivAt_id w).const_add 1
    simpa using h1.log hwpos.ne'
  have hd_clog : HasDerivAt (fun u : ℝ => ((Real.log (1 + u) : ℝ) : ℂ))
      ((((1 + w)⁻¹ : ℝ) : ℂ)) w := hd_log.ofReal_comp
  have hd_exp := (hd_clog.const_mul c).cexp
  refine (hd_exp.congr_of_eventuallyEq hev).congr_deriv ?_
  have hne : ((1 + w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwpos.ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hwpos.le,
    mul_sub, mul_one, Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hwpos]
  push_cast
  field_simp [hne]

private lemma falling_factorial_prod (c : ℂ) :
    ∀ D : ℕ, binomCoeff c D * (D.factorial : ℂ) = ∏ i ∈ range D, (c - (i : ℂ))
  | 0 => by simp [binomCoeff]
  | D + 1 => by
    rw [binomCoeff, Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ,
      ← falling_factorial_prod c D]
    have hD : ((D + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero D)
    field_simp [hD]

private lemma cpow_one_add_taylor_exact (c : ℂ) {w : ℝ} (hw : 0 ≤ w) :
    ∀ D : ℕ, ((1 + w : ℝ) : ℂ) ^ c =
      (∑ r ∈ range (D + 1), binomCoeff c r * (w : ℂ) ^ r) +
        ((D + 1 : ℕ) : ℂ) * binomCoeff c (D + 1) *
          ∫ u in (0 : ℝ)..w, ((w - u : ℝ) : ℂ) ^ D * ((1 + u : ℝ) : ℂ) ^ (c - ((D + 1 : ℕ) : ℂ)) := by
  intro D
  induction D with
  | zero =>
    simp only [Finset.sum_range_one, binomCoeff, pow_zero, mul_one, Nat.zero_add, Nat.cast_one,
      one_mul, Nat.cast_zero, sub_zero, div_one]
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) w,
        HasDerivAt (fun t : ℝ => ((1 + t : ℝ) : ℂ) ^ c)
          (c * ((1 + u : ℝ) : ℂ) ^ (c - 1)) u := fun u hu => by
      rw [Set.uIcc_of_le hw] at hu
      exact hasDerivAt_one_add_cpow c (by linarith [hu.1])
    have hc : ContinuousOn (fun u : ℝ => c * ((1 + u : ℝ) : ℂ) ^ (c - 1)) (Set.uIcc 0 w) := by
      rw [Set.uIcc_of_le hw]
      refine continuousOn_const.mul (ContinuousOn.cpow ?_ continuousOn_const fun u hu => Or.inl ?_)
      · exact Complex.continuous_ofReal.continuousOn.comp (continuousOn_const.add continuousOn_id) (Set.mapsTo_univ _ _)
      · simp; linarith [hu.1]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    have h0 : ((1 + (0 : ℝ) : ℝ) : ℂ) ^ c = 1 := by simp
    rw [h0] at hftc
    rw [← intervalIntegral.integral_const_mul]
    linear_combination -hftc
  | succ D ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    set n := D + 1
    have hu_deriv : ∀ u ∈ Set.Ioo (min (0 : ℝ) w) (max (0 : ℝ) w),
        HasDerivAt (fun t : ℝ => ((1 + t : ℝ) : ℂ) ^ (c - (n : ℂ)))
          ((c - (n : ℂ)) * ((1 + u : ℝ) : ℂ) ^ (c - ((n + 1 : ℕ) : ℂ))) u := by
      intro u hu
      rw [min_eq_left hw] at hu
      have h := hasDerivAt_one_add_cpow (c - (n : ℂ)) (w := u) (by linarith [hu.1])
      refine h.congr_deriv ?_
      congr 2; push_cast; ring
    have hv_deriv : ∀ u ∈ Set.Ioo (min (0 : ℝ) w) (max (0 : ℝ) w),
        HasDerivAt (fun t : ℝ => -(((w - t : ℝ) : ℂ) ^ n) / (n : ℂ))
          (((w - u : ℝ) : ℂ) ^ D) u := by
      intro u _
      have hsub : HasDerivAt (fun t : ℝ => ((w - t : ℝ) : ℂ)) (-1 : ℂ) u := by
        have := ((hasDerivAt_id u).const_sub w).ofReal_comp
        simpa using this
      have hpow := (hsub.pow n).neg.div_const (n : ℂ)
      refine hpow.congr_deriv ?_
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero D)
      have hsub1 : n - 1 = D := Nat.add_sub_cancel D 1
      rw [hsub1]
      field_simp [hn0]
    have hu_cont : ContinuousOn (fun t : ℝ => ((1 + t : ℝ) : ℂ) ^ (c - (n : ℂ))) (Set.uIcc 0 w) := by
      rw [Set.uIcc_of_le hw]
      refine ContinuousOn.cpow ?_ continuousOn_const fun u hu => Or.inl ?_
      · exact Complex.continuous_ofReal.continuousOn.comp (continuousOn_const.add continuousOn_id) (Set.mapsTo_univ _ _)
      · simp; linarith [hu.1]
    have hv_cont : ContinuousOn (fun t : ℝ => -(((w - t : ℝ) : ℂ) ^ n) / (n : ℂ)) (Set.uIcc 0 w) := by
      fun_prop
    have hu'_int : IntervalIntegrable (fun u : ℝ => (c - (n : ℂ)) * ((1 + u : ℝ) : ℂ) ^ (c - ((n + 1 : ℕ) : ℂ))) volume 0 w := by
      refine (ContinuousOn.intervalIntegrable ?_)
      rw [Set.uIcc_of_le hw]
      refine continuousOn_const.mul (ContinuousOn.cpow ?_ continuousOn_const fun u hu => Or.inl ?_)
      · exact Complex.continuous_ofReal.continuousOn.comp (continuousOn_const.add continuousOn_id) (Set.mapsTo_univ _ _)
      · simp; linarith [hu.1]
    have hv'_int : IntervalIntegrable (fun u : ℝ => ((w - u : ℝ) : ℂ) ^ D) volume 0 w :=
      (by fun_prop : Continuous fun u : ℝ => ((w - u : ℝ) : ℂ) ^ D).intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
    have hcomm : (∫ u in (0 : ℝ)..w, ((w - u : ℝ) : ℂ) ^ D * ((1 + u : ℝ) : ℂ) ^ (c - (n : ℂ))) =
        ∫ u in (0 : ℝ)..w, ((1 + u : ℝ) : ℂ) ^ (c - (n : ℂ)) * ((w - u : ℝ) : ℂ) ^ D :=
      intervalIntegral.integral_congr fun u _ => mul_comm _ _
    rw [hcomm, hibp]
    have hw0 : ((w - w : ℝ) : ℂ) ^ n = 0 := by simp [zero_pow (Nat.succ_ne_zero D)]
    have h10 : ((1 + (0 : ℝ) : ℝ) : ℂ) ^ (c - (n : ℂ)) = 1 := by simp
    rw [hw0, h10]
    simp only [zero_div, neg_zero, mul_zero, sub_zero, zero_sub, one_mul, neg_neg]
    have hpull : (∫ x in (0 : ℝ)..w,
        ((c - (n : ℂ)) * ((1 + x : ℝ) : ℂ) ^ (c - ((n + 1 : ℕ) : ℂ))) *
          (-((w - x : ℝ) : ℂ) ^ n / (n : ℂ))) =
        -((c - (n : ℂ)) / (n : ℂ)) *
          ∫ x in (0 : ℝ)..w, ((w - x : ℝ) : ℂ) ^ n * ((1 + x : ℝ) : ℂ) ^ (c - ((n + 1 : ℕ) : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => by ring
    rw [hpull]
    have hbin : binomCoeff c (n + 1) = binomCoeff c n * (c - (n : ℂ)) / ((n + 1 : ℕ) : ℂ) := rfl
    rw [hbin]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero D)
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hn0, hn1]
    ring

private lemma cpow_one_add_taylor_bound (c : ℂ) {D : ℕ} (hD : c.re ≤ (D : ℝ))
    {w : ℝ} (hw : 0 ≤ w) :
    ‖((1 + w : ℝ) : ℂ) ^ c - ∑ r ∈ range D, binomCoeff c r * (w : ℂ) ^ r‖ ≤
      ‖binomCoeff c D‖ * w ^ D := by
  cases D with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, binomCoeff, norm_one, pow_zero,
      mul_one]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simpa using hD)
  | succ D =>
    have hex := cpow_one_add_taylor_exact c hw D
    rw [show ((1 + w : ℝ) : ℂ) ^ c - ∑ r ∈ range (D + 1), binomCoeff c r * (w : ℂ) ^ r =
        ((D + 1 : ℕ) : ℂ) * binomCoeff c (D + 1) *
          ∫ u in (0 : ℝ)..w, ((w - u : ℝ) : ℂ) ^ D * ((1 + u : ℝ) : ℂ) ^ (c - ((D + 1 : ℕ) : ℂ)) by
        linear_combination hex]
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hbound : ‖∫ u in (0 : ℝ)..w, ((w - u : ℝ) : ℂ) ^ D * ((1 + u : ℝ) : ℂ) ^ (c - ((D + 1 : ℕ) : ℂ))‖ ≤
        w ^ (D + 1) / ((D + 1 : ℕ) : ℝ) := by
      have hmono := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := w) hw
        (f := fun u : ℝ => ((w - u : ℝ) : ℂ) ^ D * ((1 + u : ℝ) : ℂ) ^ (c - ((D + 1 : ℕ) : ℂ)))
        (g := fun u : ℝ => (w - u) ^ D)
        (Filter.Eventually.of_forall fun u hu => by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [hu.2]),
            Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1])]
          have hexp : (c - ((D + 1 : ℕ) : ℂ)).re ≤ 0 := by simp; push_cast at hD; linarith
          have hrpow : (1 + u) ^ (c - ((D + 1 : ℕ) : ℂ)).re ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hu.1]) hexp
          nlinarith [pow_nonneg (by linarith [hu.2] : 0 ≤ w - u) D])
        ((by fun_prop : Continuous fun u : ℝ => (w - u) ^ D).intervalIntegrable _ _)
      refine hmono.trans_eq ?_
      have hsub := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ D) w (a := 0) (b := w)
      simp only [sub_self, sub_zero] at hsub
      rw [hsub, integral_pow, zero_pow (by omega), sub_zero]
      push_cast; ring
    have h1 := mul_le_mul_of_nonneg_left hbound
      (mul_nonneg (Nat.cast_nonneg (D + 1)) (norm_nonneg (binomCoeff c (D + 1))))
    refine h1.trans_eq ?_
    have hne : ((D + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]

/-! ### Backward integration-by-parts recurrence for `J r A h = ∫_0^h w^r e^(-A w) dw` -/

private noncomputable def Jval (r : ℕ) (A h : ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..h, w ^ r * Real.exp (-A * w)

private lemma Jval_bounds (r : ℕ) {A h : ℝ} (hA : 0 ≤ A) (hh : 0 ≤ h) :
    0 ≤ Jval r A h ∧ Jval r A h ≤ h ^ (r + 1) / ((r + 1 : ℕ) : ℝ) := by
  unfold Jval
  constructor
  · exact intervalIntegral.integral_nonneg hh fun w hw =>
      mul_nonneg (pow_nonneg hw.1 r) (Real.exp_nonneg _)
  · have hle : ∫ w in (0 : ℝ)..h, w ^ r * Real.exp (-A * w) ≤ ∫ w in (0 : ℝ)..h, w ^ r := by
      refine intervalIntegral.integral_mono_on hh
        ((by fun_prop : Continuous fun w : ℝ => w ^ r * Real.exp (-A * w)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun w : ℝ => w ^ r).intervalIntegrable _ _) fun w hw => ?_
      have he : Real.exp (-A * w) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hw.1])
      nlinarith [pow_nonneg hw.1 r]
    refine hle.trans_eq ?_
    rw [integral_pow, zero_pow (by omega), sub_zero]
    push_cast; rfl

private lemma Jval_recurrence (r : ℕ) (A h : ℝ) :
    Jval r A h = (h ^ (r + 1) * Real.exp (-A * h) + A * Jval (r + 1) A h) / ((r + 1 : ℕ) : ℝ) := by
  have hu : ContinuousOn (fun w : ℝ => Real.exp (-A * w)) (Set.uIcc 0 h) := by fun_prop
  have hv : ContinuousOn (fun w : ℝ => w ^ (r + 1) / ((r + 1 : ℕ) : ℝ)) (Set.uIcc 0 h) := by fun_prop
  have hu' : ∀ w ∈ Set.Ioo (min (0 : ℝ) h) (max (0 : ℝ) h),
      HasDerivAt (fun t : ℝ => Real.exp (-A * t)) (-A * Real.exp (-A * w)) w := fun w _ => by
    have h1 : HasDerivAt (fun t : ℝ => -A * t) (-A) w := by simpa using (hasDerivAt_id w).const_mul (-A)
    simpa [mul_comm] using h1.exp
  have hv' : ∀ w ∈ Set.Ioo (min (0 : ℝ) h) (max (0 : ℝ) h),
      HasDerivAt (fun t : ℝ => t ^ (r + 1) / ((r + 1 : ℕ) : ℝ)) (w ^ r) w := fun w _ => by
    have h1 := (hasDerivAt_pow (r + 1) w).div_const ((r + 1 : ℕ) : ℝ)
    refine h1.congr_deriv ?_
    have hr : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hr ⊢; field_simp [hr]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu hv hu' hv'
    ((by fun_prop : Continuous fun w : ℝ => -A * Real.exp (-A * w)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun w : ℝ => w ^ r).intervalIntegrable _ _)
  have hcomm : Jval r A h = ∫ w in (0 : ℝ)..h, Real.exp (-A * w) * w ^ r :=
    intervalIntegral.integral_congr fun w _ => mul_comm _ _
  rw [hcomm, hibp, zero_pow (by omega), zero_div, mul_zero, sub_zero]
  have hpull : (∫ w in (0 : ℝ)..h, (-A * Real.exp (-A * w)) * (w ^ (r + 1) / ((r + 1 : ℕ) : ℝ))) =
      -(A / ((r + 1 : ℕ) : ℝ)) * Jval (r + 1) A h := by
    unfold Jval
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w _ => by ring
  rw [hpull]
  ring

def evalJListGo (A e_neg_Ah : Iv) (D : ℕ) : ℕ → Iv → List Iv → List Iv
  | 0, _, acc => acc
  | r + 1, cur, acc =>
    let hr1_e := e_neg_Ah.divNat (8 ^ (r + 1))
    let cur' := (hr1_e.add (A.mul cur)).divNat (r + 1)
    let acc' := if r < D then cur' :: acc else acc
    evalJListGo A e_neg_Ah D r cur' acc'

def evalJList (A e_neg_Ah : Iv) (D D_J : ℕ) : List Iv :=
  let top : Iv := ⟨0, cdiv SCALE ((8 ^ (D_J + 1) * (D_J + 1) : ℕ) : ℤ)⟩
  evalJListGo A e_neg_Ah D D_J top []

private lemma evalJList_go_mem {A e_neg_Ah : Iv} {a : ℝ} (ha : A.mem a) (ha0 : 0 ≤ a)
    (he : e_neg_Ah.mem (Real.exp (-a * (1 / 8 : ℝ)))) (D : ℕ) :
    ∀ (rem : ℕ) (cur : Iv) (acc : List Iv),
      cur.mem (Jval rem a (1 / 8)) →
      (∀ i (hi : i < acc.length), (acc[i]).mem (Jval (rem + i) a (1 / 8))) →
      (rem ≤ D → acc.length = D - rem) →
      (D ≤ rem → acc = []) →
      ∃ hlen : (evalJListGo A e_neg_Ah D rem cur acc).length = D,
      ∀ i (hi : i < D),
        ((evalJListGo A e_neg_Ah D rem cur acc)[i]'(by omega)).mem (Jval i a (1 / 8)) := by
  intro rem
  induction rem with
  | zero =>
    intro cur acc _ hacc hlen _
    unfold evalJListGo
    have hl : acc.length = D := by simpa using hlen (Nat.zero_le D)
    refine ⟨hl, fun i hi => by simpa using hacc i (by omega)⟩
  | succ r ih =>
    intro cur acc hcur hacc hlen hgt
    unfold evalJListGo
    have hr1_pos : 0 < 8 ^ (r + 1) := by positivity
    have hstep_e : (e_neg_Ah.divNat (8 ^ (r + 1))).mem
        ((1 / 8 : ℝ) ^ (r + 1) * Real.exp (-a * (1 / 8))) := by
      have h1 := he.divNat_mem hr1_pos
      convert h1 using 1
      push_cast; rw [one_div_pow]; ring
    have hcur' : (((e_neg_Ah.divNat (8 ^ (r + 1))).add (A.mul cur)).divNat (r + 1)).mem
        (Jval r a (1 / 8)) := by
      rw [Jval_recurrence r a (1 / 8)]
      exact (hstep_e.add_mem (ha.mul_mem hcur)).divNat_mem (Nat.succ_pos r)
    dsimp only
    split_ifs with hrD
    · refine ih _ _ hcur' (fun i hi => ?_) (fun _ => ?_) (fun h => by omega)
      · cases i with
        | zero => simpa using hcur'
        | succ i =>
          simp only [List.getElem_cons_succ]
          have h1 := hacc i (by simpa using hi)
          rwa [show r + (i + 1) = (r + 1) + i by omega]
      · simp only [List.length_cons]
        by_cases h1 : r + 1 ≤ D
        · rw [hlen h1]; omega
        · have hge : D ≤ r + 1 := by omega
          rw [hgt hge]; simp; omega
    · refine ih _ _ hcur' (fun i hi => by
        rw [hgt (by omega)] at hi; simp at hi)
        (fun h => by rw [hgt (by omega)]; simp; omega) (fun _ => hgt (by omega))

private lemma evalJList_mem {A e_neg_Ah : Iv} {a : ℝ} (ha : A.mem a) (ha0 : 0 ≤ a)
    (he : e_neg_Ah.mem (Real.exp (-a * (1 / 8 : ℝ)))) (D D_J : ℕ) (hDD : D ≤ D_J) :
    ∃ hlen : (evalJList A e_neg_Ah D D_J).length = D,
    ∀ i (hi : i < D),
      ((evalJList A e_neg_Ah D D_J)[i]'(by omega)).mem (Jval i a (1 / 8)) := by
  have htop : (⟨0, cdiv SCALE ((8 ^ (D_J + 1) * (D_J + 1) : ℕ) : ℤ)⟩ : Iv).mem
      (Jval D_J a (1 / 8)) := by
    have hb := Jval_bounds D_J ha0 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    constructor
    · simp only [Int.cast_zero]; exact mul_nonneg hb.1 scale_pos_real.le
    · have hpos : (0 : ℤ) < ((8 ^ (D_J + 1) * (D_J + 1) : ℕ) : ℤ) := by positivity
      have hcd := le_cdiv (a := SCALE) hpos
      have h1 := mul_le_mul_of_nonneg_right hb.2 scale_pos_real.le
      refine h1.trans (le_trans ?_ hcd)
      rw [one_div_pow, div_div, one_div_mul_eq_div]
      push_cast; ring_nf; exact le_rfl
  exact evalJList_go_mem ha ha0 he D D_J _ [] htop (fun i hi => by simp at hi)
    (fun h => by simp; omega) (fun _ => rfl)

/-! ### Geometric interval change of variables and tail bounds -/

private lemma integral_geom_step (s : ℂ) (a : ℝ) (k : ℕ) :
    ∫ x in ((9 / 8 : ℝ) ^ k)..((9 / 8 : ℝ) ^ (k + 1)),
      (x : ℂ) ^ (s - 1) * Complex.exp (-(a : ℂ) * (x : ℂ)) =
    ((9 / 8 : ℝ) : ℂ) ^ ((k : ℂ) * s) * Complex.exp (-(a * (9 / 8 : ℝ) ^ k : ℝ)) *
      ∫ w in (0 : ℝ)..(1 / 8 : ℝ),
        ((1 + w : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-((a * (9 / 8 : ℝ) ^ k : ℝ) : ℂ) * (w : ℂ)) := by
  set q : ℝ := 9 / 8
  have hq : 0 < q := by norm_num [q]
  have hqk : 0 < q ^ k := pow_pos hq k
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun x : ℝ => (x : ℂ) ^ (s - 1) * Complex.exp (-(a : ℂ) * (x : ℂ)))
    (a := 1) (b := q) (c := q ^ k) hqk.ne'
  have hsub2 := intervalIntegral.integral_comp_add_left
    (f := fun u : ℝ => ((q ^ k * u : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(a : ℂ) * ((q ^ k * u : ℝ) : ℂ)))
    (a := 0) (b := 1 / 8) (d := 1)
  have h1 : q ^ k * 1 = q ^ k := mul_one _
  have h2 : q ^ k * q = q ^ (k + 1) := by rw [pow_succ]
  have h3 : (1 : ℝ) + 0 = 1 := add_zero 1
  have h4 : (1 : ℝ) + 1 / 8 = q := by norm_num [q]
  rw [h1, h2] at hsub
  rw [h3, h4] at hsub2
  have hcomb : ∫ x in (q ^ k)..(q ^ (k + 1)), (x : ℂ) ^ (s - 1) * Complex.exp (-(a : ℂ) * (x : ℂ)) =
      (q ^ k : ℂ) * ∫ w in (0 : ℝ)..(1 / 8 : ℝ),
        ((q ^ k * (1 + w) : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(a : ℂ) * ((q ^ k * (1 + w) : ℝ) : ℂ)) := by
    have hsm : ((q ^ k)⁻¹ : ℝ) • ∫ x in (q ^ k)..(q ^ (k + 1)),
        (x : ℂ) ^ (s - 1) * Complex.exp (-(a : ℂ) * (x : ℂ)) =
        ∫ w in (0 : ℝ)..(1 / 8 : ℝ), ((q ^ k * (1 + w) : ℝ) : ℂ) ^ (s - 1) *
          Complex.exp (-(a : ℂ) * ((q ^ k * (1 + w) : ℝ) : ℂ)) := by
      have hadd : ∫ u in (1 : ℝ)..q, ((q ^ k * u : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(a : ℂ) * ((q ^ k * u : ℝ) : ℂ)) =
          ∫ w in (0 : ℝ)..(1 / 8 : ℝ), ((q ^ k * (1 + w) : ℝ) : ℂ) ^ (s - 1) *
            Complex.exp (-(a : ℂ) * ((q ^ k * (1 + w) : ℝ) : ℂ)) := hsub2.symm
      exact hsub.symm.trans hadd
    rw [← hsm, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, ← mul_assoc]
    have hne : ((q : ℂ) ^ k) ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hq.ne')
    rw [mul_inv_cancel₀ hne, one_mul]
  rw [hcomb, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun w hw => ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)] at hw
  have h1w : 0 < 1 + w := by linarith [hw.1]
  have hpow : ((q ^ k * (1 + w) : ℝ) : ℂ) ^ (s - 1) =
      ((q ^ k : ℝ) : ℂ) ^ (s - 1) * ((1 + w : ℝ) : ℂ) ^ (s - 1) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hqk.le h1w.le]
  have hqk_pow : (q ^ k : ℂ) * ((q ^ k : ℝ) : ℂ) ^ (s - 1) = ((q : ℝ) : ℂ) ^ ((k : ℂ) * s) := by
    have hne : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    have hne_k : ((q ^ k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqk.ne'
    rw [Complex.cpow_def_of_ne_zero hne_k, Complex.cpow_def_of_ne_zero hne,
      ← Complex.ofReal_log hqk.le, ← Complex.ofReal_log hq.le, Real.log_pow,
      show (q ^ k : ℂ) = Complex.exp ((k : ℂ) * ((Real.log q : ℝ) : ℂ)) by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
          ← Real.log_pow, Real.exp_log hqk]; push_cast; rfl,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  have hexp : Complex.exp (-(a : ℂ) * ((q ^ k * (1 + w) : ℝ) : ℂ)) =
      Complex.exp (-(a * q ^ k : ℝ)) * Complex.exp (-((a * q ^ k : ℝ) : ℂ) * (w : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hpow, hexp]
  calc (q ^ k : ℂ) * (((q ^ k : ℝ) : ℂ) ^ (s - 1) * ((1 + w : ℝ) : ℂ) ^ (s - 1) *
        (Complex.exp (-(a * q ^ k : ℝ)) * Complex.exp (-((a * q ^ k : ℝ) : ℂ) * (w : ℂ))))
      = ((q ^ k : ℂ) * ((q ^ k : ℝ) : ℂ) ^ (s - 1)) * Complex.exp (-(a * q ^ k : ℝ)) *
        (((1 + w : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-((a * q ^ k : ℝ) : ℂ) * (w : ℂ))) := by ring
    _ = _ := by rw [hqk_pow]

private lemma integral_Ioi_exp_neg {α X : ℝ} (hα : 0 < α) :
    ∫ x in Set.Ioi X, Real.exp (-α * x) = Real.exp (-α * X) / α := by
  have hd : ∀ x ∈ Set.Ici X, HasDerivAt (fun t : ℝ => -Real.exp (-α * t) / α) (Real.exp (-α * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -α * t) (-α) x := by simpa using (hasDerivAt_id x).const_mul (-α)
    refine h1.exp.neg.div_const α |>.congr_deriv ?_
    field_simp [hα.ne']
  have hlim : Tendsto (fun t : ℝ => -Real.exp (-α * t) / α) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -α * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have h2 : Tendsto (fun t : ℝ => Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using (h2.neg.div_const α)
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrableOn_Ioi_deriv_of_nonneg' hd (fun x _ => Real.exp_nonneg _) hlim) hlim
  rw [hres]; ring

private lemma integrable_cpow_exp_Ioi (σ t : ℝ) (hσ : 0 ≤ σ) {a : ℝ} (ha : 1 < a) (X : ℝ) (hX : 1 ≤ X) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ ((⟨σ, t⟩ : ℂ) - 1) * Complex.exp (-(a : ℂ) * (x : ℂ))) (Set.Ioi X) := by
  let N : ℕ := Nat.ceil σ
  have hN : σ ≤ (N : ℝ) := Nat.le_ceil σ
  have hdom : IntegrableOn (fun x : ℝ => (N.factorial : ℝ) * Real.exp (-(a - 1) * x)) (Set.Ioi X) := by
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-(a - 1) * x)) (Set.Ioi X) := by
      have hd : ∀ x ∈ Set.Ici X, HasDerivAt (fun u : ℝ => -Real.exp (-(a - 1) * u) / (a - 1))
          (Real.exp (-(a - 1) * x)) x := fun x _ => by
        have h' : HasDerivAt (fun u : ℝ => -(a - 1) * u) (-(a - 1)) x := by
          simpa using (hasDerivAt_id x).const_mul (-(a - 1))
        refine h'.exp.neg.div_const (a - 1) |>.congr_deriv ?_
        field_simp [(by linarith : a - 1 ≠ 0)]
      have hlim : Tendsto (fun u : ℝ => -Real.exp (-(a - 1) * u) / (a - 1)) atTop (𝓝 0) := by
        simpa using ((Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (by linarith : -(a - 1) < 0) tendsto_id)).neg.div_const (a - 1))
      exact integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => Real.exp_nonneg _) hlim
    exact h1.const_mul _
  refine hdom.mono' ?_ ?_
  · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
    refine (ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const
      fun x hx => Or.inl (by simp; linarith [hx.out])).mul (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := lt_of_le_of_lt hX hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_exp]
    have hre1 : ((⟨σ, t⟩ : ℂ) - 1).re = σ - 1 := by simp
    have hre2 : (-(a : ℂ) * (x : ℂ)).re = -a * x := by simp
    rw [hre1, hre2]
    have hpow : x ^ (σ - 1) ≤ x ^ N := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    have hfac : x ^ N ≤ (N.factorial : ℝ) * Real.exp x := by
      have h1 := Real.pow_div_factorial_le_exp x (by linarith : 0 ≤ x) N
      have h2 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))).mp h1
      linarith
    calc x ^ (σ - 1) * Real.exp (-a * x)
        ≤ ((N.factorial : ℝ) * Real.exp x) * Real.exp (-a * x) :=
          mul_le_mul_of_nonneg_right (hpow.trans hfac) (Real.exp_nonneg _)
      _ = (N.factorial : ℝ) * Real.exp (-(a - 1) * x) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma x_tail_bound (j m : ℕ) (hm : 1 ≤ m) (t : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    ‖∫ x in Set.Ioi X,
        (x : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)) - 1) *
          Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))‖ ≤
      (((2 * j).factorial : ℕ) : ℝ) * Real.exp (-2 * (m : ℝ) * X) / 2 := by
  set a : ℝ := Real.pi * (m : ℝ)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ha1 : 1 < a := by nlinarith [Real.pi_gt_three]
  have ha_ge : 2 * (m : ℝ) ≤ a - 1 := by nlinarith [Real.pi_gt_three]
  have h2m_pos : 0 < 2 * (m : ℝ) := by positivity
  have hnorm := norm_integral_le_integral_norm
    (μ := volume.restrict (Set.Ioi X))
    (f := fun x : ℝ => (x : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)) - 1) *
      Complex.exp (-(a : ℂ) * (x : ℂ)))
  have hdom : IntegrableOn (fun x : ℝ => (((2 * j).factorial : ℕ) : ℝ) * Real.exp (-(2 * (m : ℝ)) * x)) (Set.Ioi X) := by
    have hd : ∀ x ∈ Set.Ici X, HasDerivAt (fun u : ℝ => -Real.exp (-(2 * (m : ℝ)) * u) / (2 * (m : ℝ)))
        (Real.exp (-(2 * (m : ℝ)) * x)) x := fun x _ => by
      have h' : HasDerivAt (fun u : ℝ => -(2 * (m : ℝ)) * u) (-(2 * (m : ℝ))) x := by
        simpa using (hasDerivAt_id x).const_mul (-(2 * (m : ℝ)))
      refine h'.exp.neg.div_const (2 * (m : ℝ)) |>.congr_deriv ?_
      field_simp [h2m_pos.ne']
    have hlim : Tendsto (fun u : ℝ => -Real.exp (-(2 * (m : ℝ)) * u) / (2 * (m : ℝ))) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith : -(2 * (m : ℝ)) < 0) tendsto_id)).neg.div_const (2 * (m : ℝ)))
    exact (integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => Real.exp_nonneg _) hlim).const_mul _
  have hint_eq : ∀ x : ℝ, (x : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)) - 1) *
      Complex.exp (-(a : ℂ) * (x : ℂ)) =
      (x : ℂ) ^ ((⟨2 * (j : ℝ) + 1 / 2, t⟩ : ℂ) - 1) *
        Complex.exp (-(a : ℂ) * (x : ℂ)) := by
    intro x; congr 2; apply Complex.ext
    · simp; ring
    · simp
  have hint_f : IntegrableOn (fun x : ℝ => ‖(x : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)) - 1) *
      Complex.exp (-(a : ℂ) * (x : ℂ))‖) (Set.Ioi X) := by
    simp only [hint_eq]
    exact (integrable_cpow_exp_Ioi (2 * (j : ℝ) + 1 / 2) t (by positivity) ha1 X hX).norm
  refine hnorm.trans ?_
  have hmono : (∫ x in Set.Ioi X, ‖(x : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)) - 1) *
      Complex.exp (-(a : ℂ) * (x : ℂ))‖) ≤
      ∫ x in Set.Ioi X, (((2 * j).factorial : ℕ) : ℝ) * Real.exp (-(2 * (m : ℝ)) * x) := by
    refine setIntegral_mono_on hint_f hdom measurableSet_Ioi fun x hx => ?_
    have hx1 : 1 < x := lt_of_le_of_lt hX hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_exp]
    have hre1 : (((1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)) - 1).re = 2 * (j : ℝ) - 1 / 2 := by
      simp; ring
    have hre2 : (-(a : ℂ) * (x : ℂ)).re = -a * x := by simp
    rw [hre1, hre2]
    have hpow : x ^ (2 * (j : ℝ) - 1 / 2) ≤ x ^ (2 * j) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1.le (by push_cast; linarith)
    have hfac : x ^ (2 * j) ≤ (((2 * j).factorial : ℕ) : ℝ) * Real.exp x := by
      have h1 := Real.pow_div_factorial_le_exp x (by linarith : 0 ≤ x) (2 * j)
      have h2 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * j)))).mp h1
      linarith
    have hexp_le : Real.exp x * Real.exp (-a * x) ≤ Real.exp (-(2 * (m : ℝ)) * x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc x ^ (2 * (j : ℝ) - 1 / 2) * Real.exp (-a * x)
        ≤ ((((2 * j).factorial : ℕ) : ℝ) * Real.exp x) * Real.exp (-a * x) :=
          mul_le_mul_of_nonneg_right (hpow.trans hfac) (Real.exp_nonneg _)
      _ = (((2 * j).factorial : ℕ) : ℝ) * (Real.exp x * Real.exp (-a * x)) := by ring
      _ ≤ (((2 * j).factorial : ℕ) : ℝ) * Real.exp (-(2 * (m : ℝ)) * x) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
  refine hmono.trans ?_
  rw [integral_const_mul, integral_Ioi_exp_neg h2m_pos]
  have hdiv : Real.exp (-(2 * (m : ℝ)) * X) / (2 * (m : ℝ)) ≤ Real.exp (-2 * (m : ℝ) * X) / 2 := by
    rw [show -(2 * (m : ℝ)) * X = -2 * (m : ℝ) * X by ring]
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ (((2 * j).factorial : ℕ) : ℝ))
  linarith

private lemma integral_Ioi_split_geom (f : ℝ → ℂ) (K : ℕ)
    (hf : IntegrableOn f (Set.Ioi 1)) :
    ∫ x in Set.Ioi (1 : ℝ), f x =
      (∑ k ∈ range K, ∫ x in ((9 / 8 : ℝ) ^ k)..((9 / 8 : ℝ) ^ (k + 1)), f x) +
      ∫ x in Set.Ioi ((9 / 8 : ℝ) ^ K), f x := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    set a : ℝ := (9 / 8 : ℝ) ^ K
    set b : ℝ := (9 / 8 : ℝ) ^ (K + 1)
    have ha1 : 1 ≤ a := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 9 / 8)
    have hab : a ≤ b := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9 / 8) (Nat.le_succ K)
    have hfa : IntegrableOn f (Set.Ioi a) := hf.mono_set (Set.Ioi_subset_Ioi ha1)
    have hfb : IntegrableOn f (Set.Ioi b) := hf.mono_set (Set.Ioi_subset_Ioi (ha1.trans hab))
    have hfab : IntegrableOn f (Set.Ioc a b) := hf.mono_set (fun x hx => lt_of_le_of_lt ha1 hx.1)
    have hunion : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx; by_cases h : x ≤ b
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr (lt_of_not_ge h)
      · rintro (⟨hx, _⟩ | hx); exact hx; exact lt_of_le_of_lt hab hx
    have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hfab hfb,
      intervalIntegral.integral_of_le hab]

/-! ### Lattice sum decomposition & exponential `m`-tail bound -/

def gMul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def gPow (a : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => gMul (gPow a n) a

private lemma gPow_eq (a : ℤ × ℤ) :
    ∀ n : ℕ, ((a.1 : ℂ) + I * (a.2 : ℂ)) ^ n =
      ((gPow a n).1 : ℂ) + I * ((gPow a n).2 : ℂ)
  | 0 => by simp [gPow]
  | n + 1 => by
    rw [pow_succ, gPow_eq a n, gPow, gMul]
    push_cast; ring_nf; rw [Complex.I_sq]; ring

def box5List : List (ℤ × ℤ) :=
  (List.range 11).flatMap (fun a : ℕ => (List.range 11).map (fun b : ℕ => ((a : ℤ) - 5, (b : ℤ) - 5)))

def latticeCoeff (j m : ℕ) : ℤ :=
  ((box5List.filter fun z => decide (z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m)).map
    fun z => (gPow z (4 * j)).1).sum

private noncomputable def box5 : Finset (ℤ × ℤ) :=
  Finset.Icc (-5 : ℤ) 5 ×ˢ Finset.Icc (-5 : ℤ) 5

private lemma box5List_nodup : box5List.Nodup := by decide

private lemma mem_box5List_iff (z : ℤ × ℤ) : z ∈ box5List ↔ z ∈ box5 := by
  rcases z with ⟨x, y⟩
  simp only [box5List, box5, Finset.mem_product, Finset.mem_Icc]
  constructor
  · intro hz
    rw [List.mem_flatMap] at hz
    rcases hz with ⟨a, ha, hz⟩
    rw [List.mem_map] at hz
    rcases hz with ⟨b, hb, hEq⟩
    rw [List.mem_range] at ha hb
    have hx : x = (a : ℤ) - 5 := (Prod.mk.inj hEq).1.symm
    have hy : y = (b : ℤ) - 5 := (Prod.mk.inj hEq).2.symm
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rw [List.mem_flatMap]
    refine ⟨(x + 5).toNat, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_map]
    refine ⟨(y + 5).toNat, List.mem_range.mpr (by omega), ?_⟩
    apply Prod.ext <;> dsimp <;> rw [Int.toNat_of_nonneg (by omega)] <;> omega

private lemma latticeCoeff_eq_finset (j m : ℕ) :
    latticeCoeff j m =
      ∑ z ∈ box5.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m), (gPow z (4 * j)).1 := by
  unfold latticeCoeff
  have hnd : (box5List.filter fun z => decide (z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m)).Nodup :=
    box5List_nodup.filter _
  rw [← List.sum_toFinset _ hnd]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext z
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
    mem_box5List_iff]

private lemma lattice_sum_eq (j m : ℕ) :
    ∑ z ∈ box5.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m),
      ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j) = (latticeCoeff j m : ℂ) := by
  let S := box5.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m)
  have hconj : starRingEnd ℂ (∑ z ∈ S, ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j)) =
      ∑ z ∈ S, ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j) := by
    rw [map_sum]
    refine Finset.sum_equiv (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)) ?_ ?_
    · rintro ⟨a, b⟩
      simp only [S, box5, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.neg_apply, Prod.map_apply,
        Int.natAbs_neg]
      constructor <;> rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hm⟩ <;> exact ⟨⟨⟨h1, h2⟩, ⟨by omega, by omega⟩⟩, hm⟩
    · rintro ⟨a, b⟩ _
      simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.neg_apply, Prod.map_apply,
        map_pow, map_add, map_mul, map_intCast, Complex.conj_I, Int.cast_neg]
      congr 1; ring
  have him : (∑ z ∈ S, ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j)).im = 0 :=
    Complex.conj_eq_iff_im.mp hconj
  have hre : (∑ z ∈ S, ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j)).re = (latticeCoeff j m : ℝ) := by
    rw [Complex.re_sum, latticeCoeff_eq_finset]
    push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [gPow_eq z (4 * j)]
    simp
  apply Complex.ext
  · simpa using hre
  · simpa using him

private lemma mem_box5_of_sq_le {z : ℤ × ℤ} {M : ℕ} (hM : M ≤ 25)
    (hz : z.1.natAbs ^ 2 + z.2.natAbs ^ 2 ≤ M) : z ∈ box5 := by
  have h1 : z.1.natAbs ≤ 5 := by nlinarith
  have h2 : z.2.natAbs ≤ 5 := by nlinarith
  simp only [box5, Finset.mem_product, Finset.mem_Icc]
  constructor <;> constructor <;> omega

private lemma tsum_exp_neg_sq_int :
    Summable (fun a : ℤ => Real.exp (-(Real.pi / 16) * (a : ℝ) ^ 2)) ∧
    ∑' a : ℤ, Real.exp (-(Real.pi / 16) * (a : ℝ) ^ 2) ≤ 13 := by
  set r : ℝ := Real.exp (-(Real.pi / 16))
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr_lt : r ≤ 16 / 19 := by
    have h1 : (19 / 16 : ℝ) ≤ Real.exp (Real.pi / 16) := by
      have := Real.add_one_le_exp (Real.pi / 16)
      linarith [Real.pi_gt_d2]
    have h2 : r = (Real.exp (Real.pi / 16))⁻¹ := by dsimp only [r]; rw [Real.exp_neg]
    rw [h2, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hr1 : r < 1 := lt_of_le_of_lt hr_lt (by norm_num)
  have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hdom : ∀ a : ℤ, Real.exp (-(Real.pi / 16) * (a : ℝ) ^ 2) ≤ r ^ a.natAbs := by
    intro a
    rw [show r ^ a.natAbs = Real.exp (-(Real.pi / 16) * (a.natAbs : ℝ)) by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring]
    refine Real.exp_le_exp.mpr ?_
    have hsq : (a.natAbs : ℝ) ≤ (a : ℝ) ^ 2 := by
      have hnat : a.natAbs ≤ a.natAbs ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
      have hcast : ((a.natAbs : ℝ) ^ 2) = (a : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← sq_abs (a : ℝ)]; simp
      rw [← hcast]
      exact_mod_cast hnat
    nlinarith [Real.pi_pos]
  have hsum_nat : Summable (fun n : ℕ => Real.exp (-(Real.pi / 16) * (n : ℝ) ^ 2)) :=
    hgeom.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => by simpa using hdom (n : ℤ))
  have hsum_neg : Summable (fun n : ℕ => Real.exp (-(Real.pi / 16) * ((-(n + 1 : ℕ) : ℤ) : ℝ) ^ 2)) := by
    have hshift : Summable (fun n : ℕ => Real.exp (-(Real.pi / 16) * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff 1).mpr hsum_nat
    refine hshift.congr fun n => ?_
    push_cast; rw [neg_sq]
  have hsum_int : Summable (fun a : ℤ => Real.exp (-(Real.pi / 16) * (a : ℝ) ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hsum_nat, hsum_nat.congr fun n => ?_⟩
    push_cast; rw [neg_sq]
  refine ⟨hsum_int, ?_⟩
  have hsplit : ∑' a : ℤ, Real.exp (-(Real.pi / 16) * (a : ℝ) ^ 2) =
      Real.exp 0 + ∑' n : ℕ, Real.exp (-(Real.pi / 16) * ((n + 1 : ℕ) : ℝ) ^ 2) +
      ∑' n : ℕ, Real.exp (-(Real.pi / 16) * ((-(n + 1 : ℕ) : ℤ) : ℝ) ^ 2) := by
    let F : ℤ → ℝ := fun a => Real.exp (-(Real.pi / 16) * (a : ℝ) ^ 2)
    have hFn : Summable (fun n : ℕ => F (n : ℤ)) :=
      hsum_nat.congr fun n => by simp [F]
    have hFm : Summable (fun n : ℕ => F (-(n + 1 : ℕ))) :=
      hsum_neg.congr fun n => by simp [F]
    have h1 := tsum_of_nat_of_neg_add_one (f := F) hFn hFm
    have h2 := hFn.tsum_eq_zero_add
    have h0 : F ((0 : ℕ) : ℤ) = Real.exp 0 := by simp [F]
    have hsum1 : (∑' n : ℕ, F ((n + 1 : ℕ) : ℤ)) =
        ∑' n : ℕ, Real.exp (-(Real.pi / 16) * ((n + 1 : ℕ) : ℝ) ^ 2) :=
      tsum_congr fun n => by simp [F]
    have hsum2 : (∑' n : ℕ, F (-((n : ℤ) + 1))) =
        ∑' n : ℕ, Real.exp (-(Real.pi / 16) * ((-(n + 1 : ℕ) : ℤ) : ℝ) ^ 2) :=
      tsum_congr fun n => by simp [F]
    change ∑' a : ℤ, F a = _
    rw [h1, h2, h0, hsum1, hsum2]
  have hneg_eq : (∑' n : ℕ, Real.exp (-(Real.pi / 16) * ((-(n + 1 : ℕ) : ℤ) : ℝ) ^ 2)) =
      ∑' n : ℕ, Real.exp (-(Real.pi / 16) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    congr 1; ext n; push_cast; rw [neg_sq]
  have htail_le : ∑' n : ℕ, Real.exp (-(Real.pi / 16) * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ r / (1 - r) := by
    have h1 : Summable (fun n : ℕ => r * r ^ n) := hgeom.mul_left r
    have h2 : ∑' n : ℕ, Real.exp (-(Real.pi / 16) * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
        ∑' n : ℕ, r * r ^ n := by
      refine Summable.tsum_le_tsum (fun n => ?_)
        ((summable_nat_add_iff 1).mpr hsum_nat) h1
      have h := hdom ((n + 1 : ℕ) : ℤ)
      rw [Int.natAbs_natCast, Int.cast_natCast, pow_succ' r n] at h
      exact h
    refine h2.trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hr_frac : r / (1 - r) ≤ 16 / 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [hsplit, hneg_eq, Real.exp_zero]
  linarith

private lemma tsum_exp_neg_sq_prod :
    Summable (fun z : ℤ × ℤ => Real.exp (-(Real.pi / 16) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2))) ∧
    ∑' z : ℤ × ℤ, Real.exp (-(Real.pi / 16) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) ≤ 169 := by
  have h1 := tsum_exp_neg_sq_int
  have hmul := h1.1.mul_of_nonneg h1.1 (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have heq : (fun z : ℤ × ℤ => Real.exp (-(Real.pi / 16) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2))) =
      (fun z : ℤ × ℤ => Real.exp (-(Real.pi / 16) * (z.1 : ℝ) ^ 2) *
        Real.exp (-(Real.pi / 16) * (z.2 : ℝ) ^ 2)) := by
    ext z; rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  refine ⟨hmul, ?_⟩
  rw [← tsum_mul_tsum_of_summable_norm (h1.1.norm) (h1.1.norm)]
  have hnn : 0 ≤ ∑' a : ℤ, Real.exp (-(Real.pi / 16) * (a : ℝ) ^ 2) :=
    tsum_nonneg fun _ => Real.exp_nonneg _
  nlinarith [h1.2]

private lemma lattice_term_norm (j : ℕ) (x : ℝ) (z : ℤ × ℤ) :
    ‖((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j) *
      Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2))‖ =
    ((z.1.natAbs ^ 2 + z.2.natAbs ^ 2 : ℕ) : ℝ) ^ (2 * j) *
      Real.exp (-Real.pi * x * ((z.1.natAbs ^ 2 + z.2.natAbs ^ 2 : ℕ) : ℝ)) := by
  have hsq : ((z.1.natAbs ^ 2 + z.2.natAbs ^ 2 : ℕ) : ℝ) = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
    push_cast
    rw [← sq_abs (z.1 : ℝ), ← sq_abs (z.2 : ℝ)]
    simp
  rw [norm_mul, norm_pow, Complex.norm_exp]
  have hre : (-(Real.pi : ℂ) * (x : ℂ) * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2)).re =
      -Real.pi * x * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) := by
    simp [sq]
  rw [hre, ← hsq]
  congr 1
  have hz_norm : ‖(z.1 : ℂ) + I * (z.2 : ℂ)‖ ^ 2 = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [show 4 * j = 2 * (2 * j) by ring, pow_mul, hz_norm, ← hsq]

private lemma lattice_tail_pointwise (j M : ℕ) (hj : 0 < j) (hM : M ≤ 25) {x : ℝ} (hx : 1 ≤ x) :
    let S_M := box5.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 ≤ M)
    let f := fun z : ℤ × ℤ =>
      ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2))
    Summable f ∧
    ‖(∑' z : ℤ × ℤ, f z) - ∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * (m : ℂ))‖ ≤
      169 * (((2 * j).factorial : ℕ) : ℝ) * (6 : ℝ) ^ (2 * j) *
        Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) *
        Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) * (x - 1)) := by
  intro S_M f
  have hprod := tsum_exp_neg_sq_prod
  have hC : ∀ n : ℕ, (n : ℝ) ^ (2 * j) * Real.exp (-(Real.pi / 16) * (n : ℝ)) ≤
      (((2 * j).factorial : ℕ) : ℝ) * (6 : ℝ) ^ (2 * j) := by
    intro n
    have h1 := Real.pow_div_factorial_le_exp ((Real.pi / 16) * (n : ℝ)) (by positivity) (2 * j)
    rw [div_le_iff₀ (by positivity)] at h1
    have hpi : (16 : ℝ) / Real.pi ≤ 6 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d2]
    have h2 : (n : ℝ) ^ (2 * j) = ((16 : ℝ) / Real.pi) ^ (2 * j) * ((Real.pi / 16) * (n : ℝ)) ^ (2 * j) := by
      rw [← mul_pow]; congr 1; field_simp [Real.pi_pos.ne']
    rw [h2, mul_assoc]
    have h3 : ((Real.pi / 16) * (n : ℝ)) ^ (2 * j) * Real.exp (-(Real.pi / 16) * (n : ℝ)) ≤
        (((2 * j).factorial : ℕ) : ℝ) := by
      have he : Real.exp ((Real.pi / 16) * (n : ℝ)) * Real.exp (-(Real.pi / 16) * (n : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-(Real.pi / 16) * (n : ℝ))]
    have h4 : ((16 : ℝ) / Real.pi) ^ (2 * j) ≤ (6 : ℝ) ^ (2 * j) :=
      pow_le_pow_left₀ (by positivity) hpi _
    calc ((16 : ℝ) / Real.pi) ^ (2 * j) * (((Real.pi / 16) * (n : ℝ)) ^ (2 * j) *
            Real.exp (-(Real.pi / 16) * (n : ℝ)))
        ≤ (6 : ℝ) ^ (2 * j) * (((2 * j).factorial : ℕ) : ℝ) :=
          mul_le_mul h4 h3 (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  have hfnorm_le : ∀ z : ℤ × ℤ, ‖f z‖ ≤
      (((2 * j).factorial : ℕ) : ℝ) * (6 : ℝ) ^ (2 * j) *
        Real.exp (-(Real.pi / 16) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) := by
    intro z
    rw [lattice_term_norm]
    have hsq : ((z.1.natAbs ^ 2 + z.2.natAbs ^ 2 : ℕ) : ℝ) = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
      push_cast; rw [← sq_abs (z.1 : ℝ), ← sq_abs (z.2 : ℝ)]; simp
    set n := z.1.natAbs ^ 2 + z.2.natAbs ^ 2
    have hexp : Real.exp (-Real.pi * x * (n : ℝ)) ≤
        Real.exp (-(Real.pi / 16) * (n : ℝ)) * Real.exp (-(Real.pi / 16) * (n : ℝ)) := by
      rw [← Real.exp_add]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hpx : Real.pi ≤ Real.pi * x := by nlinarith [hx, Real.pi_pos]
      exact Real.exp_le_exp.mpr (by nlinarith [hpx, Real.pi_pos, hn0])
    calc (n : ℝ) ^ (2 * j) * Real.exp (-Real.pi * x * (n : ℝ))
        ≤ (n : ℝ) ^ (2 * j) * (Real.exp (-(Real.pi / 16) * (n : ℝ)) *
            Real.exp (-(Real.pi / 16) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = ((n : ℝ) ^ (2 * j) * Real.exp (-(Real.pi / 16) * (n : ℝ))) *
            Real.exp (-(Real.pi / 16) * (n : ℝ)) := by ring
      _ ≤ (((2 * j).factorial : ℕ) : ℝ) * (6 : ℝ) ^ (2 * j) *
            Real.exp (-(Real.pi / 16) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) := by
          rw [← hsq]; exact mul_le_mul_of_nonneg_right (hC n) (Real.exp_nonneg _)
  have hsum_norm : Summable (fun z => ‖f z‖) :=
    (hprod.1.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hfnorm_le
  have hsum_f : Summable f := hsum_norm.of_norm
  refine ⟨hsum_f, ?_⟩
  have hSM_eq : ∑ z ∈ S_M, f z =
      ∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * (m : ℂ)) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := S_M) (t := Finset.Icc 0 M) (g := fun z : ℤ × ℤ => z.1.natAbs ^ 2 + z.2.natAbs ^ 2)
      (f := f) (fun z hz => by
        simp only [Finset.mem_Icc, Nat.zero_le, true_and]
        exact (Finset.mem_filter.mp hz).2)
    rw [← hfib]
    have hsplit0 : Finset.Icc 0 M = insert 0 (Finset.Icc 1 M) := by ext k; simp; omega
    rw [hsplit0, Finset.sum_insert (by simp)]
    have h0 : ∑ z ∈ S_M.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = 0), f z = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hn0 : z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = 0 := (Finset.mem_filter.mp hz).2
      have hz1 : z.1 = 0 := Int.natAbs_eq_zero.mp (by nlinarith)
      have hz2 : z.2 = 0 := Int.natAbs_eq_zero.mp (by nlinarith)
      have hj0 : 4 * j ≠ 0 := by omega
      simp [f, hz1, hz2, zero_pow hj0]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hfilt : S_M.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m) =
        box5.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m) := by
      ext z
      simp only [S_M, Finset.mem_filter]
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
      constructor
      · rintro ⟨⟨hb, _⟩, rfl⟩; exact ⟨hb, rfl⟩
      · rintro ⟨hb, rfl⟩; exact ⟨⟨hb, hmM⟩, rfl⟩
    rw [hfilt]
    have hfac : ∑ z ∈ box5.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m), f z =
        (∑ z ∈ box5.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m),
          ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j)) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * (m : ℂ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hm_eq : z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m := (Finset.mem_filter.mp hz).2
      have hsq : ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2) = (m : ℂ) := by
        have h1 : (z.1 : ℤ) ^ 2 + (z.2 : ℤ) ^ 2 = (m : ℤ) := by
          have : (z.1.natAbs : ℤ) ^ 2 + (z.2.natAbs : ℤ) ^ 2 = (m : ℤ) := by exact_mod_cast hm_eq
          simpa [sq_abs] using this
        exact_mod_cast h1
      simp [f, hsq]
    rw [hfac, lattice_sum_eq]
  rw [← hSM_eq, ← hsum_f.sum_add_tsum_compl (s := S_M), add_sub_cancel_left]
  have hcompl_norm : Summable (fun z : {z : ℤ × ℤ // z ∉ S_M} => ‖f z.1‖) :=
    hsum_norm.subtype _
  refine (norm_tsum_le_tsum_norm hcompl_norm).trans ?_
  have hle_ind : ∑' z : {z : ℤ × ℤ // z ∉ S_M}, ‖f z.1‖ ≤
      ∑' z : ℤ × ℤ, ((((2 * j).factorial : ℕ) : ℝ) * (6 : ℝ) ^ (2 * j) *
        Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) *
        Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) * (x - 1))) *
        Real.exp (-(Real.pi / 16) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) := by
    have h1 : ∑' z : {z : ℤ × ℤ // z ∉ S_M}, ‖f z.1‖ =
        ∑' z : ℤ × ℤ, if z ∈ S_M then (0 : ℝ) else ‖f z‖ := by
      have hsub := tsum_subtype_eq_of_support_subset
        (s := (S_M : Set (ℤ × ℤ))ᶜ)
        (f := fun z : ℤ × ℤ => if z ∈ S_M then (0 : ℝ) else ‖f z‖)
        (fun z hz => by
          simp only [Function.mem_support, ne_eq, Set.mem_compl_iff, Finset.mem_coe] at hz ⊢
          intro hmem; exact hz (by simp [hmem]))
      rw [← hsub]
      congr 1; ext z
      have hz' : z.1 ∉ S_M := z.2
      simp [hz']
    rw [h1]
    refine Summable.tsum_le_tsum (fun z => ?_) ?_ (hprod.1.mul_left _)
    · split_ifs with hz
      · positivity
      · have hn_gt : M + 1 ≤ z.1.natAbs ^ 2 + z.2.natAbs ^ 2 := by
          by_contra hlt
          push_neg at hlt
          have hle : z.1.natAbs ^ 2 + z.2.natAbs ^ 2 ≤ M := Nat.lt_succ_iff.mp hlt
          exact hz (Finset.mem_filter.mpr ⟨mem_box5_of_sq_le hM hle, hle⟩)
        set n := z.1.natAbs ^ 2 + z.2.natAbs ^ 2
        have hnr : ((M + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_gt
        have hsq : ((n : ℕ) : ℝ) = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
          dsimp only [n]; push_cast; rw [← sq_abs (z.1 : ℝ), ← sq_abs (z.2 : ℝ)]; simp
        rw [lattice_term_norm]
        have hexp_split : Real.exp (-Real.pi * x * (n : ℝ)) =
            Real.exp (-(Real.pi / 16) * (n : ℝ)) * Real.exp (-(Real.pi / 16) * (n : ℝ)) *
            Real.exp (-(7 * Real.pi / 8) * (n : ℝ)) * Real.exp (-Real.pi * (n : ℝ) * (x - 1)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hexp_split]
        have he1 : Real.exp (-(7 * Real.pi / 8) * (n : ℝ)) ≤
            Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hnr])
        have he2 : Real.exp (-Real.pi * (n : ℝ) * (x - 1)) ≤
            Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) * (x - 1)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : 0 ≤ Real.pi * (x - 1) := mul_nonneg Real.pi_pos.le (by linarith)
          nlinarith [hnr]
        calc (n : ℝ) ^ (2 * j) * (Real.exp (-(Real.pi / 16) * (n : ℝ)) *
                Real.exp (-(Real.pi / 16) * (n : ℝ)) *
                Real.exp (-(7 * Real.pi / 8) * (n : ℝ)) *
                Real.exp (-Real.pi * (n : ℝ) * (x - 1)))
            = ((n : ℝ) ^ (2 * j) * Real.exp (-(Real.pi / 16) * (n : ℝ))) *
                Real.exp (-(7 * Real.pi / 8) * (n : ℝ)) *
                Real.exp (-Real.pi * (n : ℝ) * (x - 1)) *
                Real.exp (-(Real.pi / 16) * (n : ℝ)) := by ring
          _ ≤ ((((2 * j).factorial : ℕ) : ℝ) * (6 : ℝ) ^ (2 * j)) *
                Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) *
                Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) * (x - 1)) *
                Real.exp (-(Real.pi / 16) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) := by
              rw [← hsq]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul (hC n) he1 (Real.exp_nonneg _) (by positivity)) he2
                  (Real.exp_nonneg _) (by positivity))
                (Real.exp_nonneg _)
    · refine hsum_norm.of_nonneg_of_le (fun z => by split_ifs <;> positivity)
        (fun z => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
  refine hle_ind.trans ?_
  rw [tsum_mul_left]
  have hnn : 0 ≤ (((2 * j).factorial : ℕ) : ℝ) * (6 : ℝ) ^ (2 * j) *
      Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) *
      Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) * (x - 1)) := by positivity
  nlinarith [hprod.2]

/-! ### Part 4: Full Mellin decomposition, computable certifier `certV`, and soundness -/

private lemma continuousOn_lattice_sum (j : ℕ) :
    ContinuousOn (fun x : ℝ => ∑' z : ℤ × ℤ,
      ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2))) (Set.Ici 1) := by
  have hprod := tsum_exp_neg_sq_prod
  let u : ℤ × ℤ → ℝ := fun z =>
    (((2 * j).factorial : ℕ) : ℝ) * (6 : ℝ) ^ (2 * j) *
      Real.exp (-(Real.pi / 16) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2))
  refine continuousOn_tsum (u := u) (fun z => by fun_prop) (hprod.1.mul_left _) (fun z x hx => ?_)
  rw [lattice_term_norm]
  have hsq : ((z.1.natAbs ^ 2 + z.2.natAbs ^ 2 : ℕ) : ℝ) = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
    push_cast; rw [← sq_abs (z.1 : ℝ), ← sq_abs (z.2 : ℝ)]; simp
  set n := z.1.natAbs ^ 2 + z.2.natAbs ^ 2
  have hC : (n : ℝ) ^ (2 * j) * Real.exp (-(Real.pi / 16) * (n : ℝ)) ≤
      (((2 * j).factorial : ℕ) : ℝ) * (6 : ℝ) ^ (2 * j) := by
    have h1 := Real.pow_div_factorial_le_exp ((Real.pi / 16) * (n : ℝ)) (by positivity) (2 * j)
    rw [div_le_iff₀ (by positivity)] at h1
    have hpi : (16 : ℝ) / Real.pi ≤ 6 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d2]
    have h2 : (n : ℝ) ^ (2 * j) = ((16 : ℝ) / Real.pi) ^ (2 * j) * ((Real.pi / 16) * (n : ℝ)) ^ (2 * j) := by
      rw [← mul_pow]; congr 1; field_simp [Real.pi_pos.ne']
    rw [h2, mul_assoc]
    have h3 : ((Real.pi / 16) * (n : ℝ)) ^ (2 * j) * Real.exp (-(Real.pi / 16) * (n : ℝ)) ≤
        (((2 * j).factorial : ℕ) : ℝ) := by
      have he : Real.exp ((Real.pi / 16) * (n : ℝ)) * Real.exp (-(Real.pi / 16) * (n : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-(Real.pi / 16) * (n : ℝ))]
    have h4 : ((16 : ℝ) / Real.pi) ^ (2 * j) ≤ (6 : ℝ) ^ (2 * j) :=
      pow_le_pow_left₀ (by positivity) hpi _
    calc ((16 : ℝ) / Real.pi) ^ (2 * j) * (((Real.pi / 16) * (n : ℝ)) ^ (2 * j) *
            Real.exp (-(Real.pi / 16) * (n : ℝ)))
        ≤ (6 : ℝ) ^ (2 * j) * (((2 * j).factorial : ℕ) : ℝ) :=
          mul_le_mul h4 h3 (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  have hx1 : (1 : ℝ) ≤ x := hx
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpx : Real.pi ≤ Real.pi * x := by nlinarith [hx1, Real.pi_pos]
  have hexp : Real.exp (-Real.pi * x * (n : ℝ)) ≤
      Real.exp (-(Real.pi / 16) * (n : ℝ)) * Real.exp (-(Real.pi / 16) * (n : ℝ)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [hpx, Real.pi_pos, hn0])
  calc (n : ℝ) ^ (2 * j) * Real.exp (-Real.pi * x * (n : ℝ))
      ≤ (n : ℝ) ^ (2 * j) * (Real.exp (-(Real.pi / 16) * (n : ℝ)) *
          Real.exp (-(Real.pi / 16) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = ((n : ℝ) ^ (2 * j) * Real.exp (-(Real.pi / 16) * (n : ℝ))) *
          Real.exp (-(Real.pi / 16) * (n : ℝ)) := by ring
    _ ≤ u z := by
        dsimp only [u]; rw [← hsq]
        exact mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)

private lemma mellin_T_decompose (j M K : ℕ) (hj : 0 < j) (hM : M ≤ 25) (t : ℝ) :
    let T := (Set.Ioi (1 : ℝ)).indicator fun x : ℝ => ∑' z : ℤ × ℤ,
      ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2))
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)
    ‖mellin T s -
      ∑ k ∈ range K, ∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
        ∫ x in ((9 / 8 : ℝ) ^ k)..((9 / 8 : ℝ) ^ (k + 1)),
          (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))‖ ≤
      (∑ m ∈ Finset.Icc 1 M, ((latticeCoeff j m).natAbs : ℝ) *
        (((2 * j).factorial : ℕ) : ℝ) * Real.exp (-2 * (m : ℝ) * (9 / 8 : ℝ) ^ K) / 2) +
      169 * ((((2 * j).factorial : ℕ) : ℝ) ^ 2) * (6 : ℝ) ^ (2 * j) * 2 *
        Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) := by
  intro T s
  let g : ℝ → ℂ := fun x => ∑' z : ℤ × ℤ,
    ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j) *
      Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2))
  let S_main : ℝ → ℂ := fun x => ∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
    Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))
  have hmellin : mellin T s = ∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) * g x := by
    unfold mellin T
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) • (Set.Ioi (1 : ℝ)).indicator g x =
        ∫ x in Set.Ioi (0 : ℝ), (Set.Ioi (1 : ℝ)).indicator (fun x => (x : ℂ) ^ (s - 1) * g x) x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      by_cases hx : x ∈ Set.Ioi (1 : ℝ)
      · simp [Set.indicator_of_mem hx, smul_eq_mul]
      · simp [Set.indicator_of_notMem hx]
    rw [hcongr, setIntegral_indicator measurableSet_Ioi]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioi (1 : ℝ) = Set.Ioi (1 : ℝ) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi]; exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩
    rw [hinter]
  have hs_eq : s = (⟨2 * (j : ℝ) + 1 / 2, t⟩ : ℂ) := by
    apply Complex.ext
    · simp [s]; ring
    · simp [s]
  have hint_fm : ∀ m ∈ Finset.Icc 1 M,
      IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) *
        Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))) (Set.Ioi 1) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    rw [hs_eq]
    exact integrable_cpow_exp_Ioi (2 * (j : ℝ) + 1 / 2) t (by positivity)
      (by nlinarith [Real.pi_gt_three]) 1 le_rfl
  have hint_main : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * S_main x) (Set.Ioi 1) := by
    have heq : (fun x : ℝ => (x : ℂ) ^ (s - 1) * S_main x) =
        fun x : ℝ => ∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
          ((x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))) := by
      ext x; simp only [S_main, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [heq]
    exact integrable_finset_sum _ fun m hm => (hint_fm m hm).const_mul _
  let C_lat : ℝ := 169 * ((((2 * j).factorial : ℕ) : ℝ) ^ 2) * (6 : ℝ) ^ (2 * j) *
    Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) * Real.exp 1
  have hint_exp2 : IntegrableOn (fun x : ℝ => Real.exp (-2 * (x - 1))) (Set.Ioi 1) := by
    have hd : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt (fun u : ℝ => -Real.exp (-2 * (u - 1)) / 2)
        (Real.exp (-2 * (x - 1))) x := fun x _ => by
      have h1 : HasDerivAt (fun u : ℝ => -2 * (u - 1)) (-2) x := by
        simpa using ((hasDerivAt_id x).sub_const 1).const_mul (-2)
      refine h1.exp.neg.div_const 2 |>.congr_deriv ?_; ring
    have hlim : Tendsto (fun u : ℝ => -Real.exp (-2 * (u - 1)) / 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => -2 * (u - 1)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)
          (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
      simpa using (Real.tendsto_exp_atBot.comp h1).neg.div_const 2
    exact integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => Real.exp_nonneg _) hlim
  have hrem_norm_le : ∀ x ∈ Set.Ioi (1 : ℝ),
      ‖(x : ℂ) ^ (s - 1) * (g x - S_main x)‖ ≤ C_lat * Real.exp (-2 * (x - 1)) := by
    intro x hx
    have hx1 : (1 : ℝ) < x := hx
    have hlat := (lattice_tail_pointwise j M hj hM hx1.le).2
    have hS_eq : S_main x = ∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * (m : ℂ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 2; push_cast; ring
    rw [hS_eq, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    have hre : (s - 1).re = 2 * (j : ℝ) - 1 / 2 := by simp [s]; ring
    rw [hre]
    have hpow : x ^ (2 * (j : ℝ) - 1 / 2) ≤ x ^ (2 * j) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1.le (by push_cast; linarith)
    have hfac : x ^ (2 * j) ≤ (((2 * j).factorial : ℕ) : ℝ) * Real.exp x := by
      have h1 := Real.pow_div_factorial_le_exp x (by linarith : 0 ≤ x) (2 * j)
      have h2 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * j)))).mp h1
      linarith
    have hexp_le : Real.exp x * Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) * (x - 1)) ≤
        Real.exp 1 * Real.exp (-2 * (x - 1)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hM1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
      have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
      have hpiM : (3 : ℝ) ≤ Real.pi * ((M + 1 : ℕ) : ℝ) := by nlinarith
      nlinarith [hx1]
    have h1 := mul_le_mul (hpow.trans hfac) hlat (norm_nonneg _) (by positivity)
    refine h1.trans ?_
    have h2 : (((2 * j).factorial : ℕ) : ℝ) * Real.exp x *
        (169 * (((2 * j).factorial : ℕ) : ℝ) * (6 : ℝ) ^ (2 * j) *
          Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) *
          Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) * (x - 1))) =
        169 * ((((2 * j).factorial : ℕ) : ℝ) ^ 2) * (6 : ℝ) ^ (2 * j) *
          Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) *
          (Real.exp x * Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) * (x - 1))) := by ring
    rw [h2]
    have h3 : C_lat * Real.exp (-2 * (x - 1)) =
        169 * ((((2 * j).factorial : ℕ) : ℝ) ^ 2) * (6 : ℝ) ^ (2 * j) *
          Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) *
          (Real.exp 1 * Real.exp (-2 * (x - 1))) := by dsimp only [C_lat]; ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hint_rem : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * (g x - S_main x)) (Set.Ioi 1) := by
    refine (hint_exp2.const_mul C_lat).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hg_cont : ContinuousOn g (Set.Ioi 1) :=
        (continuousOn_lattice_sum j).mono Set.Ioi_subset_Ici_self
      have hS_cont : ContinuousOn S_main (Set.Ioi 1) := by
        refine continuousOn_finset_sum _ fun m _ => continuousOn_const.mul (by fun_prop)
      have hcp_cont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Set.Ioi 1) :=
        ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const
          fun x hx => Or.inl (by simp; linarith [hx.out])
      exact hcp_cont.mul (hg_cont.sub hS_cont)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact hrem_norm_le x hx
  have hsplit_int : ∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) * g x =
      (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) * S_main x) +
      (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) * (g x - S_main x)) := by
    rw [← integral_add hint_main hint_rem]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  have hmain_eq : ∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) * S_main x =
      (∑ k ∈ range K, ∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
        ∫ x in ((9 / 8 : ℝ) ^ k)..((9 / 8 : ℝ) ^ (k + 1)),
          (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))) +
      (∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
        ∫ x in Set.Ioi ((9 / 8 : ℝ) ^ K),
          (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))) := by
    have heq : (fun x : ℝ => (x : ℂ) ^ (s - 1) * S_main x) =
        fun x : ℝ => ∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
          ((x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))) := by
      ext x; simp only [S_main, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [heq, integral_finset_sum _ fun m hm => (hint_fm m hm).const_mul _]
    have heach : ∀ m ∈ Finset.Icc 1 M,
        ∫ x in Set.Ioi (1 : ℝ), (latticeCoeff j m : ℂ) *
          ((x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))) =
        (latticeCoeff j m : ℂ) *
          (∑ k ∈ range K, ∫ x in ((9 / 8 : ℝ) ^ k)..((9 / 8 : ℝ) ^ (k + 1)),
            (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))) +
        (latticeCoeff j m : ℂ) *
          ∫ x in Set.Ioi ((9 / 8 : ℝ) ^ K),
            (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ)) := by
      intro m hm
      rw [integral_const_mul, integral_Ioi_split_geom _ K (hint_fm m hm), mul_add]
    rw [Finset.sum_congr rfl heach, Finset.sum_add_distrib]
    congr 1
    have hmul_sum : ∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
        ∑ k ∈ range K, ∫ x in ((9 / 8 : ℝ) ^ k)..((9 / 8 : ℝ) ^ (k + 1)),
          (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ)) =
        ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ range K, (latticeCoeff j m : ℂ) *
          ∫ x in ((9 / 8 : ℝ) ^ k)..((9 / 8 : ℝ) ^ (k + 1)),
            (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ)) :=
      Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
    rw [hmul_sum, Finset.sum_comm]
  rw [hmellin, hsplit_int, hmain_eq]
  have hsub : (∑ k ∈ range K, ∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
        ∫ x in ((9 / 8 : ℝ) ^ k)..((9 / 8 : ℝ) ^ (k + 1)),
          (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))) +
      (∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
        ∫ x in Set.Ioi ((9 / 8 : ℝ) ^ K),
          (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))) +
      (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) * (g x - S_main x)) -
      (∑ k ∈ range K, ∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
        ∫ x in ((9 / 8 : ℝ) ^ k)..((9 / 8 : ℝ) ^ (k + 1)),
          (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))) =
      (∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
        ∫ x in Set.Ioi ((9 / 8 : ℝ) ^ K),
          (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))) +
      (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) * (g x - S_main x)) := by ring
  rw [hsub]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [norm_mul, Complex.norm_intCast, show |(latticeCoeff j m : ℝ)| = ((latticeCoeff j m).natAbs : ℝ) by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp]
    have hxb := x_tail_bound j m (Finset.mem_Icc.mp hm).1 t (one_le_pow₀ (n := K) (by norm_num : (1 : ℝ) ≤ 9 / 8))
    have hmul := mul_le_mul_of_nonneg_left hxb (Nat.cast_nonneg (latticeCoeff j m).natAbs)
    calc ((latticeCoeff j m).natAbs : ℝ) *
          ‖∫ x in Set.Ioi ((9 / 8 : ℝ) ^ K),
            (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))‖
        ≤ ((latticeCoeff j m).natAbs : ℝ) *
          ((((2 * j).factorial : ℕ) : ℝ) * Real.exp (-2 * (m : ℝ) * (9 / 8 : ℝ) ^ K) / 2) := hmul
      _ = _ := by ring
  · refine (norm_integral_le_integral_norm _).trans ?_
    have hmono := setIntegral_mono_on hint_rem.norm (hint_exp2.const_mul C_lat) measurableSet_Ioi
      fun x hx => hrem_norm_le x hx
    refine hmono.trans ?_
    rw [integral_const_mul]
    have hint_val : ∫ x in Set.Ioi (1 : ℝ), Real.exp (-2 * (x - 1)) = 1 / 2 := by
      have heq : (fun x : ℝ => Real.exp (-2 * (x - 1))) = fun x => Real.exp 2 * Real.exp (-2 * x) := by
        ext x; rw [← Real.exp_add]; congr 1; ring
      rw [heq, integral_const_mul, integral_Ioi_exp_neg (by norm_num : (0 : ℝ) < 2)]
      have h1 : Real.exp 2 * Real.exp (-2 * 1) = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp 2 * (Real.exp (-2 * 1) / 2) = (Real.exp 2 * Real.exp (-2 * 1)) / 2 := by ring
        _ = 1 / 2 := by rw [h1]
    rw [hint_val]
    have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have hnn : 0 ≤ 169 * ((((2 * j).factorial : ℕ) : ℝ) ^ 2) * (6 : ℝ) ^ (2 * j) *
        Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) := by positivity
    dsimp only [C_lat]
    nlinarith

private lemma geom_step_direct_bound (j m k : ℕ) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)
    ‖∫ x in ((9 / 8 : ℝ) ^ k)..((9 / 8 : ℝ) ^ (k + 1)),
        (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))‖ ≤
      ((9 / 8 : ℝ) ^ (2 * j) * Real.exp (Real.log (9 / 8) / 2)) ^ k *
        Real.exp (-(Real.pi * (m : ℝ) * (9 / 8 : ℝ) ^ k)) * (9 / 8 : ℝ) ^ (2 * j) / 8 := by
  intro s
  set a : ℝ := Real.pi * (m : ℝ)
  set A : ℝ := a * (9 / 8 : ℝ) ^ k
  rw [integral_geom_step s a k, norm_mul, norm_mul]
  have hq_norm : ‖((9 / 8 : ℝ) : ℂ) ^ ((k : ℂ) * s)‖ =
      ((9 / 8 : ℝ) ^ (2 * j) * Real.exp (Real.log (9 / 8) / 2)) ^ k := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
    have hre : ((k : ℂ) * s).re = (k : ℝ) * (2 * (j : ℝ) + 1 / 2) := by
      have hsre : s.re = 2 * (j : ℝ) + 1 / 2 := by simp [s]; ring
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, hsre]
    rw [hre, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
    rw [show ((9 / 8 : ℝ) ^ (2 * j) * Real.exp (Real.log (9 / 8) / 2)) ^ k =
        ((9 / 8 : ℝ) ^ (2 * j)) ^ k * (Real.exp (Real.log (9 / 8) / 2)) ^ k by rw [mul_pow]]
    rw [← pow_mul, ← Real.exp_nat_mul,
      show (9 / 8 : ℝ) ^ (2 * j * k) = Real.exp ((2 * j * k : ℕ) * Real.log (9 / 8)) by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)],
      ← Real.exp_add]
    congr 1; push_cast; ring
  have hexp_norm : ‖Complex.exp (-(A : ℝ))‖ = Real.exp (-A) := by
    rw [Complex.norm_exp]; simp
  have hint_norm : ‖∫ w in (0 : ℝ)..(1 / 8 : ℝ),
      ((1 + w : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(A : ℂ) * (w : ℂ))‖ ≤
      (9 / 8 : ℝ) ^ (2 * j) / 8 := by
    have hmono := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := 1 / 8) (by norm_num)
      (f := fun w : ℝ => ((1 + w : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(A : ℂ) * (w : ℂ)))
      (g := fun _ => (9 / 8 : ℝ) ^ (2 * j))
      (Filter.Eventually.of_forall fun w hw => by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hw.1]), Complex.norm_exp]
        have hre1 : (s - 1).re = 2 * (j : ℝ) - 1 / 2 := by simp [s]; ring
        have hre2 : (-(A : ℂ) * (w : ℂ)).re = -A * w := by simp
        rw [hre1, hre2]
        have h1w : 1 ≤ 1 + w := by linarith [hw.1]
        have h1w_le : 1 + w ≤ 9 / 8 := by linarith [hw.2]
        have hp1 : (1 + w) ^ (2 * (j : ℝ) - 1 / 2) ≤ (1 + w) ^ (2 * j) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le h1w (by push_cast; linarith)
        have hp2 : (1 + w) ^ (2 * j) ≤ (9 / 8 : ℝ) ^ (2 * j) :=
          pow_le_pow_left₀ (by linarith) h1w_le _
        have he : Real.exp (-A * w) ≤ 1 := Real.exp_le_one_iff.mpr (by
          have hAw : 0 ≤ A * w := mul_nonneg (by positivity) hw.1.le
          have hneg : -A * w = -(A * w) := by ring
          linarith)
        calc (1 + w) ^ (2 * (j : ℝ) - 1 / 2) * Real.exp (-A * w)
            ≤ (9 / 8 : ℝ) ^ (2 * j) * 1 := mul_le_mul (hp1.trans hp2) he (Real.exp_nonneg _) (by positivity)
          _ = (9 / 8 : ℝ) ^ (2 * j) := mul_one _)
      ((continuous_const : Continuous fun _ : ℝ => (9 / 8 : ℝ) ^ (2 * j)).intervalIntegrable _ _)
    refine hmono.trans_eq ?_
    simp [intervalIntegral.integral_const]; ring
  rw [hq_norm, hexp_norm]
  have hmul := mul_le_mul_of_nonneg_left hint_norm (by positivity : 0 ≤
    ((9 / 8 : ℝ) ^ (2 * j) * Real.exp (Real.log (9 / 8) / 2)) ^ k * Real.exp (-A))
  calc ((9 / 8 : ℝ) ^ (2 * j) * Real.exp (Real.log (9 / 8) / 2)) ^ k * Real.exp (-A) *
        ‖∫ w in (0 : ℝ)..(1 / 8 : ℝ), ((1 + w : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(A : ℂ) * (w : ℂ))‖
      ≤ ((9 / 8 : ℝ) ^ (2 * j) * Real.exp (Real.log (9 / 8) / 2)) ^ k * Real.exp (-A) *
        ((9 / 8 : ℝ) ^ (2 * j) / 8) := hmul
    _ = _ := by ring

private lemma geom_step_taylor_bound (j m k D : ℕ) (hD : 2 * j ≤ D) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)
    let A : ℝ := Real.pi * (m : ℝ) * (9 / 8 : ℝ) ^ k
    ‖(∫ x in ((9 / 8 : ℝ) ^ k)..((9 / 8 : ℝ) ^ (k + 1)),
        (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))) -
      ((9 / 8 : ℝ) : ℂ) ^ ((k : ℂ) * s) * Complex.exp (-(A : ℝ)) *
        ∑ r ∈ range D, binomCoeff (s - 1) r * (Jval r A (1 / 8) : ℂ)‖ ≤
      ‖((9 / 8 : ℝ) : ℂ) ^ ((k : ℂ) * s)‖ * Real.exp (-A) *
        (‖binomCoeff (s - 1) D‖ / (((8 ^ (D + 1) * (D + 1) : ℕ) : ℝ))) := by
  intro s A
  rw [integral_geom_step s (Real.pi * (m : ℝ)) k]
  have hsum_int : ∑ r ∈ range D, binomCoeff (s - 1) r * (Jval r A (1 / 8) : ℂ) =
      ∫ w in (0 : ℝ)..(1 / 8 : ℝ),
        (∑ r ∈ range D, binomCoeff (s - 1) r * (w : ℂ) ^ r) * Complex.exp (-(A : ℂ) * (w : ℂ)) := by
    have heq : (fun w : ℝ => (∑ r ∈ range D, binomCoeff (s - 1) r * (w : ℂ) ^ r) *
        Complex.exp (-(A : ℂ) * (w : ℂ))) =
        fun w => ∑ r ∈ range D, binomCoeff (s - 1) r * ((w ^ r * Real.exp (-A * w) : ℝ) : ℂ) := by
      ext w; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_assoc]
      congr 1
      rw [Complex.ofReal_mul (w ^ r) (Real.exp (-A * w)), Complex.ofReal_pow, Complex.ofReal_exp]
      congr 2
      dsimp only [A]; push_cast; ring
    rw [heq, intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      rfl
    · intro r _; exact (continuous_const.mul (by fun_prop)).intervalIntegrable _ _
  rw [hsum_int, ← mul_sub, norm_mul, norm_mul, Complex.norm_exp, show (-(A : ℂ)).re = -A by simp]
  have hsub_int : (∫ w in (0 : ℝ)..(1 / 8 : ℝ), ((1 + w : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(A : ℂ) * (w : ℂ))) -
      (∫ w in (0 : ℝ)..(1 / 8 : ℝ), (∑ r ∈ range D, binomCoeff (s - 1) r * (w : ℂ) ^ r) * Complex.exp (-(A : ℂ) * (w : ℂ))) =
      ∫ w in (0 : ℝ)..(1 / 8 : ℝ),
        (((1 + w : ℝ) : ℂ) ^ (s - 1) - ∑ r ∈ range D, binomCoeff (s - 1) r * (w : ℂ) ^ r) *
          Complex.exp (-(A : ℂ) * (w : ℂ)) := by
    have hi1 : IntervalIntegrable (fun w : ℝ => ((1 + w : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(A : ℂ) * (w : ℂ))) volume 0 (1 / 8) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num)]
      refine (ContinuousOn.cpow ?_ continuousOn_const fun w hw => Or.inl (by simp; linarith [hw.1])).mul (by fun_prop)
      exact Complex.continuous_ofReal.continuousOn.comp (continuousOn_const.add continuousOn_id) (Set.mapsTo_univ _ _)
    have hi2 : IntervalIntegrable (fun w : ℝ => (∑ r ∈ range D, binomCoeff (s - 1) r * (w : ℂ) ^ r) * Complex.exp (-(A : ℂ) * (w : ℂ))) volume 0 (1 / 8) := by
      refine (Continuous.intervalIntegrable ?_ _ _)
      exact (continuous_finset_sum _ fun r _ => continuous_const.mul (by fun_prop)).mul (by fun_prop)
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun w _ => by ring
  rw [hsub_int]
  have hbound : ‖∫ w in (0 : ℝ)..(1 / 8 : ℝ),
      (((1 + w : ℝ) : ℂ) ^ (s - 1) - ∑ r ∈ range D, binomCoeff (s - 1) r * (w : ℂ) ^ r) *
        Complex.exp (-(A : ℂ) * (w : ℂ))‖ ≤
      ‖binomCoeff (s - 1) D‖ / (((8 ^ (D + 1) * (D + 1) : ℕ) : ℝ)) := by
    have hreD : (s - 1).re ≤ (D : ℝ) := by
      have hD' : (2 * (j : ℝ)) ≤ (D : ℝ) := by exact_mod_cast hD
      simp only [s, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        Complex.natCast_re, Nat.cast_mul, Nat.cast_ofNat]
      norm_num; linarith
    have hmono := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := 1 / 8) (by norm_num)
      (f := fun w : ℝ => (((1 + w : ℝ) : ℂ) ^ (s - 1) - ∑ r ∈ range D, binomCoeff (s - 1) r * (w : ℂ) ^ r) *
        Complex.exp (-(A : ℂ) * (w : ℂ)))
      (g := fun w : ℝ => ‖binomCoeff (s - 1) D‖ * w ^ D)
      (Filter.Eventually.of_forall fun w hw => by
        rw [norm_mul, Complex.norm_exp, show (-(A : ℂ) * (w : ℂ)).re = -A * w by simp]
        have htb := cpow_one_add_taylor_bound (s - 1) hreD hw.1.le
        have he : Real.exp (-A * w) ≤ 1 := Real.exp_le_one_iff.mpr (by
          have hAw : 0 ≤ A * w := mul_nonneg (by positivity) hw.1.le
          have hneg : -A * w = -(A * w) := by ring
          linarith)
        calc ‖((1 + w : ℝ) : ℂ) ^ (s - 1) - ∑ r ∈ range D, binomCoeff (s - 1) r * (w : ℂ) ^ r‖ *
              Real.exp (-A * w)
            ≤ (‖binomCoeff (s - 1) D‖ * w ^ D) * 1 :=
              mul_le_mul htb he (Real.exp_nonneg _) (mul_nonneg (norm_nonneg _) (pow_nonneg hw.1.le D))
          _ = ‖binomCoeff (s - 1) D‖ * w ^ D := mul_one _)
      ((by fun_prop : Continuous fun w : ℝ => ‖binomCoeff (s - 1) D‖ * w ^ D).intervalIntegrable _ _)
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
    rw [one_div_pow, div_div, mul_one_div]; push_cast; ring
  exact mul_le_mul_of_nonneg_left hbound (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))

/-! ### Computable `certV` and its soundness theorem -/

def evalBinomGo (c : CIv) : ℕ → ℕ → CIv → List CIv → List CIv × CIv
  | 0, _, cur, acc => (acc.reverse, cur)
  | rem + 1, r, cur, acc =>
    let diff : CIv := (cur.1, cur.2)
    let fac : CIv := (c.1.sub (Iv.ofInt (r : ℤ)), c.2)
    let prod := CIv.mul diff fac
    let next : CIv := (prod.1.divNat (r + 1), prod.2.divNat (r + 1))
    evalBinomGo c rem (r + 1) next (cur :: acc)

def evalBinomList (c : CIv) (D : ℕ) : List CIv × CIv :=
  evalBinomGo c D 0 (Iv.ofInt 1, Iv.ofInt 0) []

private lemma evalBinomGo_mem {c : CIv} {s : ℂ} (hs : c.mem s) :
    ∀ (rem r : ℕ) (cur : CIv) (acc : List CIv),
      cur.mem (binomCoeff s r) →
      ∀ (hlen : acc.length = r),
      (∀ i (hi : i < r), (acc.reverse[i]'(by simp [hi, hlen])).mem (binomCoeff s i)) →
      ∃ hlen' : (evalBinomGo c rem r cur acc).1.length = r + rem,
      (∀ i (hi : i < r + rem),
        ((evalBinomGo c rem r cur acc).1[i]'(by omega)).mem (binomCoeff s i)) ∧
      (evalBinomGo c rem r cur acc).2.mem (binomCoeff s (r + rem)) := by
  intro rem
  induction rem with
  | zero =>
    intro r cur acc hcur hlen hacc
    exact ⟨by simp [evalBinomGo, hlen], by simpa [evalBinomGo] using hacc, by simpa [evalBinomGo] using hcur⟩
  | succ rem ih =>
    intro r cur acc hcur hlen hacc
    unfold evalBinomGo
    have hfac : CIv.mem (c.1.sub (Iv.ofInt (r : ℤ)), c.2) (s - (r : ℂ)) :=
      ⟨by simpa using hs.1.sub_mem (Iv.ofInt_mem (r : ℤ)), by simpa using hs.2⟩
    have hprod := CIv.mul_mem hcur hfac
    have hnext : CIv.mem ((CIv.mul cur (c.1.sub (Iv.ofInt (r : ℤ)), c.2)).1.divNat (r + 1),
        (CIv.mul cur (c.1.sub (Iv.ofInt (r : ℤ)), c.2)).2.divNat (r + 1))
        (binomCoeff s (r + 1)) := by
      rw [binomCoeff]
      have hr1 : 0 < r + 1 := Nat.succ_pos r
      have hre : (binomCoeff s r * (s - (r : ℂ)) / ((r + 1 : ℕ) : ℂ)).re =
          (binomCoeff s r * (s - (r : ℂ))).re / ((r + 1 : ℕ) : ℝ) := by
        rw [show ((r + 1 : ℕ) : ℂ) = (((r + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
      have him : (binomCoeff s r * (s - (r : ℂ)) / ((r + 1 : ℕ) : ℂ)).im =
          (binomCoeff s r * (s - (r : ℂ))).im / ((r + 1 : ℕ) : ℝ) := by
        rw [show ((r + 1 : ℕ) : ℂ) = (((r + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im]
      exact ⟨by rw [hre]; exact hprod.1.divNat_mem hr1, by rw [him]; exact hprod.2.divNat_mem hr1⟩
    rcases ih (r + 1) _ (cur :: acc) hnext (by simp [hlen]) (fun i hi => by
      have hrev : (cur :: acc).reverse = acc.reverse ++ [cur] := List.reverse_cons
      simp only [hrev]
      by_cases hir : i < r
      · rw [List.getElem_append_left (by simp [hlen, hir])]
        exact hacc i hir
      · have hieq : i = r := by omega
        subst hieq
        simp [hlen, hcur]) with ⟨hl', hget, hlast⟩
    refine ⟨by rw [hl']; omega, fun i hi => ?_, by rwa [show r + (rem + 1) = r + 1 + rem by omega]⟩
    exact hget i (by omega)

private lemma evalBinomList_mem {c : CIv} {s : ℂ} (hs : c.mem s) (D : ℕ) :
    ∃ hlen : (evalBinomList c D).1.length = D,
    (∀ i (hi : i < D), ((evalBinomList c D).1[i]'(by omega)).mem (binomCoeff s i)) ∧
    (evalBinomList c D).2.mem (binomCoeff s D) := by
  have h0 : CIv.mem (Iv.ofInt 1, Iv.ofInt 0) (binomCoeff s 0) := by
    simp only [binomCoeff, CIv.mem, Complex.one_re, Complex.one_im]
    exact ⟨by simpa using Iv.ofInt_mem 1, by simpa using Iv.ofInt_mem 0⟩
  rcases evalBinomGo_mem hs D 0 _ [] h0 rfl (fun i hi => by omega) with ⟨hl, hget, hlast⟩
  exact ⟨by simpa [evalBinomList] using hl, fun i hi => by simpa [evalBinomList] using hget i (by omega),
    by simpa [evalBinomList] using hlast⟩

def evalDotJ : List CIv → List Iv → CIv → CIv
  | [], _, acc => acc
  | _, [], acc => acc
  | b :: bs, j :: js, acc =>
    evalDotJ bs js (CIv.add acc (b.1.mul j, b.2.mul j))

private lemma evalDotJ_mem :
    ∀ (bs : List CIv) (js : List Iv) (acc : CIv) (f : ℕ → ℂ) (g : ℕ → ℝ) (z : ℂ),
      bs.length = js.length →
      acc.mem z →
      (∀ i (hi : i < bs.length), (bs[i]).mem (f i)) →
      (∀ i (hi : i < js.length), (js[i]).mem (g i)) →
      (evalDotJ bs js acc).mem (z + ∑ i ∈ range bs.length, f i * (g i : ℂ)) := by
  intro bs
  induction bs with
  | nil =>
    intro js acc f g z hlen hacc _ _
    simp [evalDotJ, hacc]
  | cons b bs ih =>
    intro js acc f g z hlen hacc hbs hjs
    cases js with
    | nil => simp at hlen
    | cons j js =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      unfold evalDotJ
      have hb0 : b.mem (f 0) := hbs 0 (by simp)
      have hj0 : j.mem (g 0) := hjs 0 (by simp)
      have hterm : CIv.mem (b.1.mul j, b.2.mul j) (f 0 * (g 0 : ℂ)) :=
        ⟨by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; exact hb0.1.mul_mem hj0,
         by rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]; exact hb0.2.mul_mem hj0⟩
      have hrec := ih js (CIv.add acc (b.1.mul j, b.2.mul j))
        (fun i => f (i + 1)) (fun i => g (i + 1)) (z + f 0 * (g 0 : ℂ))
        hlen (CIv.add_mem hacc hterm)
        (fun i hi => by
          have := hbs (i + 1) (by simp; omega)
          simpa using this)
        (fun i hi => by
          have := hjs (i + 1) (by simp; omega)
          simpa using this)
      simpa [Finset.sum_range_succ', add_assoc, add_comm, add_left_comm] using hrec

def latticeCoeffList (j M : ℕ) : List (ℕ × ℤ) :=
  (List.range M).map (fun idx => (idx + 1, latticeCoeff j (idx + 1)))

private lemma sum_latticeCoeffList {α : Type*} [AddCommMonoid α] (j M : ℕ) (f : ℕ → ℤ → α) :
    ((latticeCoeffList j M).map (fun p => f p.1 p.2)).sum =
      ∑ m ∈ Finset.Icc 1 M, f m (latticeCoeff j m) := by
  induction M with
  | zero => simp [latticeCoeffList]
  | succ M ih =>
    unfold latticeCoeffList at ih ⊢
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih]
    have hsplit : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp; omega
    rw [hsplit, Finset.sum_insert (by simp), add_comm]

def evalMLoop (bList : List CIv) (taylor_unit : ℤ) (q_2j q_mag pi_qk e_base e_base_h : Iv)
    (qks : CIv) (qks_norm : ℤ) (D : ℕ) : List (ℕ × ℤ) → Iv → Iv
  | [], acc => acc
  | (m, cm) :: rest, acc =>
    if cm = 0 then
      evalMLoop bList taylor_unit q_2j q_mag pi_qk e_base e_base_h qks qks_norm D rest acc
    else
      let A := pi_qk.scaleInt (m : ℤ)
      let e_A := e_base.pow m
      let acc' :=
        if A.hi ≤ 80 * SCALE then
          let e_Ah := e_base_h.pow m
          let jList := evalJList A e_Ah D (D + 36)
          let dot := evalDotJ bList jList (Iv.ofInt 0, Iv.ofInt 0)
          let prod := CIv.mul qks dot
          let term_re := (prod.1.mul e_A).scaleInt cm
          let err := cdiv (cm.natAbs * qks_norm * e_A.hi * taylor_unit) (SCALE * SCALE)
          (acc.add term_re).widen err
        else
          let err := cdiv (cm.natAbs * q_mag.hi * e_A.hi * q_2j.hi) (8 * SCALE * SCALE)
          acc.widen err
      evalMLoop bList taylor_unit q_2j q_mag pi_qk e_base e_base_h qks qks_norm D rest acc'

private lemma evalMLoop_mem {j k D : ℕ} {t : ℝ} (hD : 2 * j ≤ D)
    {bList : List CIv} {taylor_unit : ℤ} {q_2j q_mag pi_qk e_base e_base_h : Iv}
    {qks : CIv} {qks_norm : ℤ}
    (hb_len : bList.length = D)
    (hb_mem : ∀ r (hr : r < D), (bList[r]'(by omega)).mem
      (binomCoeff (((1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)) - 1) r))
    (htay : ‖binomCoeff (((1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)) - 1) D‖ /
      (((8 ^ (D + 1) * (D + 1) : ℕ) : ℝ)) * (SCALE : ℝ) ≤ (taylor_unit : ℝ))
    (hq2j : q_2j.mem ((9 / 8 : ℝ) ^ (2 * j)))
    (hqmag : q_mag.mem (((9 / 8 : ℝ) ^ (2 * j) * Real.exp (Real.log (9 / 8) / 2)) ^ k))
    (hpiqk : pi_qk.mem (Real.pi * (9 / 8 : ℝ) ^ k))
    (hebase : e_base.mem (Real.exp (-(Real.pi * (9 / 8 : ℝ) ^ k))))
    (hebaseh : e_base_h.mem (Real.exp (-(Real.pi * (9 / 8 : ℝ) ^ k) * (1 / 8 : ℝ))))
    (hqks : qks.mem (((9 / 8 : ℝ) : ℂ) ^ ((k : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)))))
    (hqks_n : ‖((9 / 8 : ℝ) : ℂ) ^ ((k : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)))‖ *
      (SCALE : ℝ) ≤ (qks_norm : ℝ)) :
    ∀ (l : List (ℕ × ℤ)) (acc : Iv) (y : ℝ),
      acc.mem y →
      (evalMLoop bList taylor_unit q_2j q_mag pi_qk e_base e_base_h qks qks_norm D l acc).mem
        (y + (l.map (fun p => ((p.2 : ℂ) * ∫ x in ((9 / 8 : ℝ) ^ k)..((9 / 8 : ℝ) ^ (k + 1)),
          (x : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)) - 1) *
            Complex.exp (-((Real.pi * (p.1 : ℝ) : ℝ) : ℂ) * (x : ℂ))).re)).sum) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)
  intro l
  induction l with
  | nil => intro acc y hy; simpa [evalMLoop] using hy
  | cons p rest ih =>
    rcases p with ⟨m, cm⟩
    intro acc y hy
    unfold evalMLoop
    simp only [List.map_cons, List.sum_cons]
    by_cases hcm : cm = 0
    · simp only [hcm, ↓reduceIte, Int.cast_zero, zero_mul, Complex.zero_re, zero_add]
      exact ih acc y hy
    · simp only [hcm, ↓reduceIte]
      set I_km : ℂ := ∫ x in ((9 / 8 : ℝ) ^ k)..((9 / 8 : ℝ) ^ (k + 1)),
        (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))
      set A_val : ℝ := Real.pi * (m : ℝ) * (9 / 8 : ℝ) ^ k
      have hA_mem : (pi_qk.scaleInt (m : ℤ)).mem A_val := by
        have h := hpiqk.scaleInt_mem (m : ℤ)
        convert h using 1; push_cast; ring
      have heA_mem : (e_base.pow m).mem (Real.exp (-A_val)) := by
        have h := hebase.pow_mem m
        convert h using 1; rw [← Real.exp_nat_mul]; congr 1; ring
      have heA_hi : Real.exp (-A_val) * (SCALE : ℝ) ≤ ((e_base.pow m).hi : ℝ) := heA_mem.2
      have hstep : (if (pi_qk.scaleInt (m : ℤ)).hi ≤ 80 * SCALE then
            let e_Ah := e_base_h.pow m
            let jList := evalJList (pi_qk.scaleInt (m : ℤ)) e_Ah D (D + 36)
            let dot := evalDotJ bList jList (Iv.ofInt 0, Iv.ofInt 0)
            let prod := CIv.mul qks dot
            let term_re := (prod.1.mul (e_base.pow m)).scaleInt cm
            let err := cdiv (cm.natAbs * qks_norm * (e_base.pow m).hi * taylor_unit) (SCALE * SCALE)
            (acc.add term_re).widen err
          else
            let err := cdiv (cm.natAbs * q_mag.hi * (e_base.pow m).hi * q_2j.hi) (8 * SCALE * SCALE)
            acc.widen err).mem (y + ((cm : ℂ) * I_km).re) := by
        split_ifs with hA80
        · have heAh_mem : (e_base_h.pow m).mem (Real.exp (-A_val * (1 / 8 : ℝ))) := by
            have h := hebaseh.pow_mem m
            convert h using 1; rw [← Real.exp_nat_mul]; congr 1; ring
          rcases evalJList_mem hA_mem (by positivity) heAh_mem D (D + 36) (by omega) with ⟨hjL_len, hjL_mem⟩
          have hdot := evalDotJ_mem bList (evalJList (pi_qk.scaleInt (m : ℤ)) (e_base_h.pow m) D (D + 36))
            (Iv.ofInt 0, Iv.ofInt 0) (fun r => binomCoeff (s - 1) r) (fun r => Jval r A_val (1 / 8)) 0
            (by omega) ⟨by simpa using Iv.ofInt_mem 0, by simpa using Iv.ofInt_mem 0⟩
            (fun i hi => hb_mem i (by omega)) (fun i hi => hjL_mem i (by omega))
          rw [zero_add, hb_len] at hdot
          have hprod := CIv.mul_mem hqks hdot
          set approx : ℂ := ((9 / 8 : ℝ) : ℂ) ^ ((k : ℂ) * s) * Complex.exp (-(A_val : ℝ)) *
            ∑ r ∈ range D, binomCoeff (s - 1) r * (Jval r A_val (1 / 8) : ℂ)
          have hterm_mem : (((CIv.mul qks (evalDotJ bList
              (evalJList (pi_qk.scaleInt (m : ℤ)) (e_base_h.pow m) D (D + 36))
              (Iv.ofInt 0, Iv.ofInt 0))).1.mul (e_base.pow m)).scaleInt cm).mem ((cm : ℂ) * approx).re := by
            have hre : ((cm : ℂ) * approx).re = (cm : ℝ) *
                ((((9 / 8 : ℝ) : ℂ) ^ ((k : ℂ) * s) *
                  ∑ r ∈ range D, binomCoeff (s - 1) r * (Jval r A_val (1 / 8) : ℂ)).re *
                  Real.exp (-A_val)) := by
              have : (cm : ℂ) * approx =
                  ((cm : ℝ) : ℂ) * ((((9 / 8 : ℝ) : ℂ) ^ ((k : ℂ) * s) *
                    ∑ r ∈ range D, binomCoeff (s - 1) r * (Jval r A_val (1 / 8) : ℂ)) *
                    ((Real.exp (-A_val) : ℝ) : ℂ)) := by
                dsimp only [approx]; rw [Complex.ofReal_exp]; push_cast; ring
              rw [this, Complex.re_ofReal_mul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, mul_zero, sub_zero]
            rw [hre]
            exact (hprod.1.mul_mem heA_mem).scaleInt_mem cm
          have hacc_mem := hy.add_mem hterm_mem
          refine Iv.widen_mem hacc_mem ?_
          have hdiff : |(y + ((cm : ℂ) * I_km).re) - (y + ((cm : ℂ) * approx).re)| ≤
              (cm.natAbs : ℝ) * ‖I_km - approx‖ := by
            rw [show (y + ((cm : ℂ) * I_km).re) - (y + ((cm : ℂ) * approx).re) =
                ((cm : ℂ) * (I_km - approx)).re by simp [mul_sub]]
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul, Complex.norm_intCast, show |(cm : ℝ)| = (cm.natAbs : ℝ) by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp]
          have htb := geom_step_taylor_bound j m k D hD t
          have hSpos := scale_pos_real
          have hS2 : (0 : ℤ) < SCALE * SCALE := mul_pos scale_pos_int scale_pos_int
          have hcd := le_cdiv (a := (cm.natAbs : ℤ) * qks_norm * (e_base.pow m).hi * taylor_unit) hS2
          have hqks_n_nn : (0 : ℝ) ≤ (qks_norm : ℝ) := le_trans (by positivity) hqks_n
          have heA_hi_nn : (0 : ℝ) ≤ ((e_base.pow m).hi : ℝ) := le_trans (by positivity) heA_hi
          have htay_nn : (0 : ℝ) ≤ (taylor_unit : ℝ) := le_trans (by positivity) htay
          have hchain : (cm.natAbs : ℝ) * ‖I_km - approx‖ * (SCALE : ℝ) ≤
              (((cm.natAbs : ℤ) * qks_norm * (e_base.pow m).hi * taylor_unit : ℤ) : ℝ) /
                ((SCALE * SCALE : ℤ) : ℝ) := by
            have h1 : ‖I_km - approx‖ * ((SCALE : ℝ) * (SCALE : ℝ) * (SCALE : ℝ)) ≤
                (qks_norm : ℝ) * ((e_base.pow m).hi : ℝ) * (taylor_unit : ℝ) := by
              have hprod3 := mul_le_mul (mul_le_mul hqks_n heA_hi (by positivity) hqks_n_nn) htay
                (by positivity) (mul_nonneg hqks_n_nn heA_hi_nn)
              have htb' := mul_le_mul_of_nonneg_right htb (by positivity : (0 : ℝ) ≤ (SCALE : ℝ) * (SCALE : ℝ) * (SCALE : ℝ))
              have hreg : (‖((9 / 8 : ℝ) : ℂ) ^ ((k : ℂ) * s)‖ * (SCALE : ℝ)) *
                  (Real.exp (-A_val) * (SCALE : ℝ)) *
                  (‖binomCoeff (s - 1) D‖ / ((8 ^ (D + 1) * (D + 1) : ℕ) : ℝ) * (SCALE : ℝ)) =
                  (‖((9 / 8 : ℝ) : ℂ) ^ ((k : ℂ) * s)‖ * Real.exp (-A_val) *
                    (‖binomCoeff (s - 1) D‖ / ((8 ^ (D + 1) * (D + 1) : ℕ) : ℝ))) *
                    ((SCALE : ℝ) * (SCALE : ℝ) * (SCALE : ℝ)) := by ring
              linarith
            have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg cm.natAbs)
            rw [le_div_iff₀ (by exact_mod_cast hS2)]
            have h2' : (cm.natAbs : ℝ) * ‖I_km - approx‖ * (SCALE : ℝ) * ((SCALE * SCALE : ℤ) : ℝ) =
                (cm.natAbs : ℝ) * (‖I_km - approx‖ * ((SCALE : ℝ) * (SCALE : ℝ) * (SCALE : ℝ))) := by
              push_cast; ring
            have h2'' : (((cm.natAbs : ℤ) * qks_norm * (e_base.pow m).hi * taylor_unit : ℤ) : ℝ) =
                (cm.natAbs : ℝ) * ((qks_norm : ℝ) * ((e_base.pow m).hi : ℝ) * (taylor_unit : ℝ)) := by
              simp only [Int.cast_mul, Int.cast_natCast]; ring
            rw [h2', h2'']; exact h2
          exact (mul_le_mul_of_nonneg_right hdiff scale_pos_real.le).trans (hchain.trans hcd)
        · refine Iv.widen_mem hy ?_
          have hdiff : |(y + ((cm : ℂ) * I_km).re) - y| ≤ (cm.natAbs : ℝ) * ‖I_km‖ := by
            rw [add_sub_cancel_left]
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul, Complex.norm_intCast, show |(cm : ℝ)| = (cm.natAbs : ℝ) by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp]
          have hdb := geom_step_direct_bound j m k t
          have hSpos := scale_pos_real
          have h8S2 : (0 : ℤ) < 8 * SCALE * SCALE := by
            have := scale_pos_int; positivity
          have hcd := le_cdiv (a := (cm.natAbs : ℤ) * q_mag.hi * (e_base.pow m).hi * q_2j.hi) h8S2
          have hqm_hi : ((9 / 8 : ℝ) ^ (2 * j) * Real.exp (Real.log (9 / 8) / 2)) ^ k * (SCALE : ℝ) ≤ (q_mag.hi : ℝ) := hqmag.2
          have hq2j_hi : (9 / 8 : ℝ) ^ (2 * j) * (SCALE : ℝ) ≤ (q_2j.hi : ℝ) := hq2j.2
          have hqm_nn : (0 : ℝ) ≤ (q_mag.hi : ℝ) := le_trans (by positivity) hqm_hi
          have heA_nn : (0 : ℝ) ≤ ((e_base.pow m).hi : ℝ) := le_trans (by positivity) heA_hi
          have hchain : (cm.natAbs : ℝ) * ‖I_km‖ * (SCALE : ℝ) ≤
              (((cm.natAbs : ℤ) * q_mag.hi * (e_base.pow m).hi * q_2j.hi : ℤ) : ℝ) /
                ((8 * SCALE * SCALE : ℤ) : ℝ) := by
            have h1 : 8 * ‖I_km‖ * ((SCALE : ℝ) * (SCALE : ℝ) * (SCALE : ℝ)) ≤
                (q_mag.hi : ℝ) * ((e_base.pow m).hi : ℝ) * (q_2j.hi : ℝ) := by
              have hprod3 := mul_le_mul (mul_le_mul hqm_hi heA_hi (by positivity) hqm_nn) hq2j_hi
                (by positivity) (mul_nonneg hqm_nn heA_nn)
              have hdb' := mul_le_mul_of_nonneg_right hdb (by positivity : (0 : ℝ) ≤ 8 * ((SCALE : ℝ) * (SCALE : ℝ) * (SCALE : ℝ)))
              have hreg : (((9 / 8 : ℝ) ^ (2 * j) * Real.exp (Real.log (9 / 8) / 2)) ^ k * (SCALE : ℝ)) *
                  (Real.exp (-A_val) * (SCALE : ℝ)) * ((9 / 8 : ℝ) ^ (2 * j) * (SCALE : ℝ)) =
                  (((9 / 8 : ℝ) ^ (2 * j) * Real.exp (Real.log (9 / 8) / 2)) ^ k *
                    Real.exp (-A_val) * (9 / 8 : ℝ) ^ (2 * j) / 8) *
                    (8 * ((SCALE : ℝ) * (SCALE : ℝ) * (SCALE : ℝ))) := by ring
              have hreg2 : ‖I_km‖ * (8 * ((SCALE : ℝ) * (SCALE : ℝ) * (SCALE : ℝ))) =
                  8 * ‖I_km‖ * ((SCALE : ℝ) * (SCALE : ℝ) * (SCALE : ℝ)) := by ring
              have hA_eq : -(Real.pi * (m : ℝ) * (9 / 8 : ℝ) ^ k) = -A_val := rfl
              rw [hA_eq] at hdb'
              linarith
            have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg cm.natAbs)
            rw [le_div_iff₀ (by exact_mod_cast h8S2)]
            have h2' : (cm.natAbs : ℝ) * ‖I_km‖ * (SCALE : ℝ) * ((8 * SCALE * SCALE : ℤ) : ℝ) =
                (cm.natAbs : ℝ) * (8 * ‖I_km‖ * ((SCALE : ℝ) * (SCALE : ℝ) * (SCALE : ℝ))) := by
              push_cast; ring
            have h2'' : (((cm.natAbs : ℤ) * q_mag.hi * (e_base.pow m).hi * q_2j.hi : ℤ) : ℝ) =
                (cm.natAbs : ℝ) * ((q_mag.hi : ℝ) * ((e_base.pow m).hi : ℝ) * (q_2j.hi : ℝ)) := by
              simp only [Int.cast_mul, Int.cast_natCast]; ring
            rw [h2', h2'']; exact h2
          exact (mul_le_mul_of_nonneg_right hdiff scale_pos_real.le).trans (hchain.trans hcd)
      have hrec := ih _ (y + ((cm : ℂ) * I_km).re) hstep
      simpa [add_assoc] using hrec

def IV_PI_VAL : Iv :=
  ⟨16312081666030376401667486162747888, 16312081666030376401667486162748748⟩

def IV_LN_Q_VAL : Iv :=
  ⟨611564486027335400286192947822220, 611564486027335400286192947822259⟩

def Q_HALF_VAL : Iv :=
  ⟨5507262477905376698571024455512032, 5507262477905376698571024455512083⟩

private lemma IV_PI_eq : IV_PI = IV_PI_VAL := by decide
private lemma IV_LN_Q_eq : IV_LN_Q = IV_LN_Q_VAL := by decide
private lemma Q_HALF_eq : ivExpPosSmall (IV_LN_Q_VAL.divNat 2) 24 = Q_HALF_VAL := by decide

private lemma IV_PI_VAL_mem : IV_PI_VAL.mem Real.pi := IV_PI_eq ▸ IV_PI_mem
private lemma IV_LN_Q_VAL_mem : IV_LN_Q_VAL.mem (Real.log (9 / 8 : ℝ)) := IV_LN_Q_eq ▸ IV_LN_Q_mem

private lemma iv_ln_q_half_bounds :
    0 ≤ (IV_LN_Q_VAL.divNat 2).lo ∧ (IV_LN_Q_VAL.divNat 2).hi ≤ 2 * SCALE := by decide

private lemma Q_HALF_VAL_mem : Q_HALF_VAL.mem (Real.exp (Real.log (9 / 8 : ℝ) / 2)) := by
  rw [← Q_HALF_eq]
  exact ivExpPosSmall_mem (by simpa using IV_LN_Q_VAL_mem.divNat_mem (by norm_num : 0 < 2))
    iv_ln_q_half_bounds.1 iv_ln_q_half_bounds.2 (by norm_num)

def evalKLoop (coeffs : List (ℕ × ℤ)) (bList : List CIv) (taylor_unit : ℤ)
    (q_iv q_step q_2j t_lnq : Iv) (D : ℕ) : ℕ → ℕ → Iv → Iv → Iv → Iv × Iv
  | 0, _, qk, _, acc => (acc, qk)
  | rem + 1, k, qk, q_mag, acc =>
    let rot_k := ivCosSin (t_lnq.scaleInt (k : ℤ)) 8 12
    let qks := CIv.scaleIv q_mag rot_k
    let qks_norm := CIv.normUb qks
    let pi_qk := IV_PI_VAL.mul qk
    let e_base := ivExpNeg pi_qk 9 12
    let e_base_h := ivExpNeg (pi_qk.divNat 8) 6 12
    let acc' := evalMLoop bList taylor_unit q_2j q_mag pi_qk e_base e_base_h qks qks_norm D coeffs acc
    evalKLoop coeffs bList taylor_unit q_iv q_step q_2j t_lnq D rem (k + 1)
      (qk.mul q_iv) (q_mag.mul q_step) acc'

private lemma evalKLoop_mem {j M D : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (hD : 2 * j ≤ D)
    {bList : List CIv} {taylor_unit : ℤ} {q_iv q_step q_2j t_lnq : Iv}
    (hb_len : bList.length = D)
    (hb_mem : ∀ r (hr : r < D), (bList[r]'(by omega)).mem
      (binomCoeff (((1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)) - 1) r))
    (htay : ‖binomCoeff (((1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)) - 1) D‖ /
      (((8 ^ (D + 1) * (D + 1) : ℕ) : ℝ)) * (SCALE : ℝ) ≤ (taylor_unit : ℝ))
    (hqiv : q_iv.mem (9 / 8 : ℝ))
    (hqstep : q_step.mem ((9 / 8 : ℝ) ^ (2 * j) * Real.exp (Real.log (9 / 8) / 2)))
    (hq2j : q_2j.mem ((9 / 8 : ℝ) ^ (2 * j)))
    (htlnq : t_lnq.mem (Real.log (9 / 8 : ℝ) * t)) :
    ∀ (rem k : ℕ) (qk q_mag acc : Iv) (y : ℝ),
      (∀ r, k ≤ r → r < k + rem → cdiv (t_lnq.scaleInt (r : ℤ)).hi ((2 : ℕ) ^ 8) ≤ SCALE) →
      qk.mem ((9 / 8 : ℝ) ^ k) →
      q_mag.mem (((9 / 8 : ℝ) ^ (2 * j) * Real.exp (Real.log (9 / 8) / 2)) ^ k) →
      acc.mem y →
      (evalKLoop (latticeCoeffList j M) bList taylor_unit q_iv q_step q_2j t_lnq D rem k qk q_mag acc).1.mem
        (y + ∑ r ∈ Finset.Ico k (k + rem),
          (∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
            ∫ x in ((9 / 8 : ℝ) ^ r)..((9 / 8 : ℝ) ^ (r + 1)),
              (x : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)) - 1) *
                Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))).re) ∧
      (evalKLoop (latticeCoeffList j M) bList taylor_unit q_iv q_step q_2j t_lnq D rem k qk q_mag acc).2.mem
        ((9 / 8 : ℝ) ^ (k + rem)) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)
  intro rem
  induction rem with
  | zero =>
    intro k qk q_mag acc y _ hqk _ hacc
    simpa [evalKLoop] using ⟨hacc, hqk⟩
  | succ rem ih =>
    intro k qk q_mag acc y hcos hqk hqmag hacc
    unfold evalKLoop
    have hlog_nn : 0 ≤ Real.log (9 / 8 : ℝ) := Real.log_nonneg (by norm_num)
    have harg_mem : (t_lnq.scaleInt (k : ℤ)).mem ((k : ℝ) * (Real.log (9 / 8 : ℝ) * t)) := by
      simpa using htlnq.scaleInt_mem (k : ℤ)
    have hrot := ivCosSin_mem harg_mem (by positivity) 8 12 (hcos k le_rfl (by omega))
    have hqks_eq : (((9 / 8 : ℝ) : ℂ) ^ ((k : ℂ) * s)) =
        ((((9 / 8 : ℝ) ^ (2 * j) * Real.exp (Real.log (9 / 8) / 2)) ^ k : ℝ) : ℂ) *
        (⟨Real.cos ((k : ℝ) * (Real.log (9 / 8 : ℝ) * t)),
          Real.sin ((k : ℝ) * (Real.log (9 / 8 : ℝ) * t))⟩ : ℂ) := by
      have hne : ((9 / 8 : ℝ) : ℂ) ≠ 0 := by norm_num
      rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 9 / 8)]
      have hexp_split : Complex.exp (((Real.log (9 / 8 : ℝ) : ℝ) : ℂ) * ((k : ℂ) * s)) =
          Complex.exp (((k : ℝ) * (2 * (j : ℝ) + 1 / 2) * Real.log (9 / 8 : ℝ) : ℝ) : ℂ) *
          Complex.exp (((k : ℝ) * (Real.log (9 / 8 : ℝ) * t) : ℝ) * I) := by
        rw [← Complex.exp_add]; congr 1; apply Complex.ext <;> simp [s] <;> ring
      rw [hexp_split, Complex.exp_mul_I, ← Complex.ofReal_exp]
      congr 1
      · congr 1
        rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul,
          show (9 / 8 : ℝ) ^ (2 * j * k) = Real.exp ((2 * j * k : ℕ) * Real.log (9 / 8)) by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)],
          ← Real.exp_add]
        congr 1; push_cast; ring
      · rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]; ring
        · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]; ring
    have hqks : (CIv.scaleIv q_mag (ivCosSin (t_lnq.scaleInt (k : ℤ)) 8 12)).mem
        (((9 / 8 : ℝ) : ℂ) ^ ((k : ℂ) * s)) := by
      rw [hqks_eq]
      exact CIv.scaleIv_mem hqmag ⟨hrot.1, hrot.2⟩
    have hqks_n := CIv.normUb_mem hqks
    have hpiqk : (IV_PI_VAL.mul qk).mem (Real.pi * (9 / 8 : ℝ) ^ k) := IV_PI_VAL_mem.mul_mem hqk
    have hebase : (ivExpNeg (IV_PI_VAL.mul qk) 9 12).mem (Real.exp (-(Real.pi * (9 / 8 : ℝ) ^ k))) :=
      ivExpNeg_mem hpiqk (by positivity) 9 12
    have hebaseh : (ivExpNeg ((IV_PI_VAL.mul qk).divNat 8) 6 12).mem
        (Real.exp (-(Real.pi * (9 / 8 : ℝ) ^ k) * (1 / 8 : ℝ))) := by
      have hdiv := hpiqk.divNat_mem (by norm_num : 0 < 8)
      have h := ivExpNeg_mem hdiv (by positivity) 6 12
      convert h using 2; push_cast; ring
    have hml := evalMLoop_mem hD hb_len hb_mem htay hq2j hqmag hpiqk hebase hebaseh hqks hqks_n
      (latticeCoeffList j M) acc y hacc
    rw [sum_latticeCoeffList (f := fun m cm => ((cm : ℂ) * ∫ x in ((9 / 8 : ℝ) ^ k)..((9 / 8 : ℝ) ^ (k + 1)),
      (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))).re),
      ← Complex.re_sum] at hml
    have hqk' : (qk.mul q_iv).mem ((9 / 8 : ℝ) ^ (k + 1)) := by
      rw [pow_succ]; exact hqk.mul_mem hqiv
    have hqmag' : (q_mag.mul q_step).mem (((9 / 8 : ℝ) ^ (2 * j) * Real.exp (Real.log (9 / 8) / 2)) ^ (k + 1)) := by
      rw [pow_succ]; exact hqmag.mul_mem hqstep
    have hrec := ih (k + 1) (qk.mul q_iv) (q_mag.mul q_step) _ _
      (fun r hr1 hr2 => hcos r (by omega) (by omega)) hqk' hqmag' hml
    have hsplit : Finset.Ico k (k + (rem + 1)) = insert k (Finset.Ico (k + 1) (k + 1 + rem)) := by
      ext r; simp; omega
    rw [hsplit, Finset.sum_insert (by simp), ← add_assoc, show k + (rem + 1) = k + 1 + rem by omega]
    exact hrec

def evalXTail (fac : ℕ) (e_x : Iv) : List (ℕ × ℤ) → ℤ → ℤ
  | [], acc => acc
  | (m, cm) :: rest, acc =>
    if cm = 0 then evalXTail fac e_x rest acc
    else
      let em := e_x.pow m
      evalXTail fac e_x rest (acc + cdiv (cm.natAbs * fac * em.hi) 2)

private lemma evalXTail_mem {fac : ℕ} {e_x : Iv} {X : ℝ}
    (hex : e_x.mem (Real.exp (-2 * X))) :
    ∀ (l : List (ℕ × ℤ)) (acc : ℤ) (y : ℝ),
      y * (SCALE : ℝ) ≤ (acc : ℝ) →
      (y + (l.map (fun p => (p.2.natAbs : ℝ) * (fac : ℝ) * Real.exp (-2 * (p.1 : ℝ) * X) / 2)).sum) *
        (SCALE : ℝ) ≤ (evalXTail fac e_x l acc : ℝ) := by
  intro l
  induction l with
  | nil => intro acc y hy; simpa [evalXTail] using hy
  | cons p rest ih =>
    rcases p with ⟨m, cm⟩
    intro acc y hy
    unfold evalXTail
    simp only [List.map_cons, List.sum_cons]
    by_cases hcm : cm = 0
    · simp only [hcm, ↓reduceIte, Int.natAbs_zero, Nat.cast_zero, zero_mul, zero_div, zero_add]
      exact ih acc y hy
    · simp only [hcm, ↓reduceIte]
      have hem : (e_x.pow m).mem (Real.exp (-2 * (m : ℝ) * X)) := by
        have h := hex.pow_mem m
        have heq : Real.exp (-2 * X) ^ m = Real.exp (-2 * (m : ℝ) * X) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rwa [heq] at h
      have hcd := le_cdiv (a := (cm.natAbs : ℤ) * (fac : ℤ) * (e_x.pow m).hi) (by norm_num : (0 : ℤ) < 2)
      have hstep : ((cm.natAbs : ℝ) * (fac : ℝ) * Real.exp (-2 * (m : ℝ) * X) / 2) * (SCALE : ℝ) ≤
          (cdiv (cm.natAbs * fac * (e_x.pow m).hi) 2 : ℝ) := by
        have h1 : (cm.natAbs : ℝ) * (fac : ℝ) * (Real.exp (-2 * (m : ℝ) * X) * (SCALE : ℝ)) ≤
            (cm.natAbs : ℝ) * (fac : ℝ) * ((e_x.pow m).hi : ℝ) :=
          mul_le_mul_of_nonneg_left hem.2 (by positivity)
        have h2 : ((cm.natAbs : ℝ) * (fac : ℝ) * Real.exp (-2 * (m : ℝ) * X) / 2) * (SCALE : ℝ) ≤
            (((cm.natAbs : ℤ) * (fac : ℤ) * (e_x.pow m).hi : ℤ) : ℝ) / (2 : ℝ) := by
          have hlhs : ((cm.natAbs : ℝ) * (fac : ℝ) * Real.exp (-2 * (m : ℝ) * X) / 2) * (SCALE : ℝ) =
              ((cm.natAbs : ℝ) * (fac : ℝ) * (Real.exp (-2 * (m : ℝ) * X) * (SCALE : ℝ))) / 2 := by ring
          have hrhs : (((cm.natAbs : ℤ) * (fac : ℤ) * (e_x.pow m).hi : ℤ) : ℝ) / (2 : ℝ) =
              ((cm.natAbs : ℝ) * (fac : ℝ) * ((e_x.pow m).hi : ℝ)) / 2 := by
            simp only [Int.cast_mul, Int.cast_natCast]
          rw [hlhs, hrhs]; linarith
        exact h2.trans (by simpa using hcd)
      have hcomb : (y + (cm.natAbs : ℝ) * (fac : ℝ) * Real.exp (-2 * (m : ℝ) * X) / 2) * (SCALE : ℝ) ≤
          ((acc + cdiv (cm.natAbs * fac * (e_x.pow m).hi) 2 : ℤ) : ℝ) := by
        rw [add_mul, Int.cast_add]; linarith
      simpa [add_assoc] using ih _ _ hcomb

def certV (coeffs : List (ℕ × ℤ)) (j t_num M K D : ℕ) : Iv :=
  let iv_t := Iv.ofRat (t_num : ℤ) 1000
  let c_iv : CIv := (Iv.ofRat (4 * (j : ℤ) - 1) 2, iv_t)
  let (bList, bD) := evalBinomList c_iv D
  let taylor_unit := cdiv (CIv.normUb bD) ((8 ^ (D + 1) * (D + 1) : ℕ) : ℤ)
  let q_iv := Iv.ofRat 9 8
  let q_2j := q_iv.pow (2 * j)
  let q_step := q_2j.mul Q_HALF_VAL
  let t_lnq := IV_LN_Q_VAL.mul iv_t
  let (acc_main, qK) := evalKLoop coeffs bList taylor_unit q_iv q_step q_2j t_lnq D K 0
    (Iv.ofInt 1) (Iv.ofInt 1) (Iv.ofInt 0)
  let fac := (2 * j).factorial
  let e_x := ivExpNeg (qK.scaleInt 2) 8 12
  let x_err := evalXTail fac e_x coeffs 0
  let arg_m := (IV_PI_VAL.scaleInt (7 * ((M + 1 : ℕ) : ℤ))).divNat 8
  let e_m := ivExpNeg arg_m 8 12
  let m_err := 169 * (fac : ℤ) * (fac : ℤ) * ((6 : ℤ) ^ (2 * j)) * 2 * e_m.hi
  (acc_main.widen x_err).widen m_err

private lemma certV_mem (coeffs : List (ℕ × ℤ)) (j t_num M K D : ℕ)
    (hcoeffs : coeffs = latticeCoeffList j M) (hj : 0 < j) (hM : M ≤ 25) (hD : 2 * j ≤ D)
    (hcos : ∀ r, r < K →
      cdiv (((IV_LN_Q_VAL.mul (Iv.ofRat (t_num : ℤ) 1000)).scaleInt (r : ℤ)).hi) (((2 : ℕ) ^ 8 : ℕ) : ℤ) ≤ SCALE) :
    let T := (Set.Ioi (1 : ℝ)).indicator fun x : ℝ => ∑' z : ℤ × ℤ,
      ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2))
    let V (t : ℝ) := (mellin T ((1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ))).re
    (certV coeffs j t_num M K D).mem (V ((t_num : ℝ) / 1000)) := by
  subst hcoeffs
  intro T V
  set t : ℝ := (t_num : ℝ) / 1000
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ)
  have ht0 : 0 ≤ t := by positivity
  have hiv_t : (Iv.ofRat (t_num : ℤ) 1000).mem t := by
    simpa [t] using Iv.ofRat_mem (t_num : ℤ) (by norm_num : 0 < 1000)
  have hc_iv : CIv.mem (Iv.ofRat (4 * (j : ℤ) - 1) 2, Iv.ofRat (t_num : ℤ) 1000) (s - 1) := by
    refine ⟨?_, by simpa [s] using hiv_t⟩
    have h := Iv.ofRat_mem (4 * (j : ℤ) - 1) (by norm_num : 0 < 2)
    have hre : (s - 1).re = ((4 * (j : ℤ) - 1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := by
      simp only [s, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        Complex.natCast_re, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        Int.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      norm_num; ring
    rwa [hre]
  set c_iv : CIv := (Iv.ofRat (4 * (j : ℤ) - 1) 2, Iv.ofRat (t_num : ℤ) 1000)
  rcases evalBinomList_mem hc_iv D with ⟨hbin_len, hbin_get, hbin_last⟩
  have htay : ‖binomCoeff (s - 1) D‖ / (((8 ^ (D + 1) * (D + 1) : ℕ) : ℝ)) * (SCALE : ℝ) ≤
      (cdiv (CIv.normUb (evalBinomList c_iv D).2)
        ((8 ^ (D + 1) * (D + 1) : ℕ) : ℤ) : ℝ) := by
    have hden_pos : (0 : ℤ) < ((8 ^ (D + 1) * (D + 1) : ℕ) : ℤ) := by positivity
    have hcd := le_cdiv (a := CIv.normUb (evalBinomList c_iv D).2) hden_pos
    have hnu := CIv.normUb_mem hbin_last
    have h1 : ‖binomCoeff (s - 1) D‖ * (SCALE : ℝ) / (((8 ^ (D + 1) * (D + 1) : ℕ) : ℝ)) ≤
        (CIv.normUb (evalBinomList c_iv D).2 : ℝ) / (((8 ^ (D + 1) * (D + 1) : ℕ) : ℤ) : ℝ) := by
      push_cast; exact div_le_div_of_nonneg_right hnu (by positivity)
    calc ‖binomCoeff (s - 1) D‖ / (((8 ^ (D + 1) * (D + 1) : ℕ) : ℝ)) * (SCALE : ℝ)
        = ‖binomCoeff (s - 1) D‖ * (SCALE : ℝ) / (((8 ^ (D + 1) * (D + 1) : ℕ) : ℝ)) := by ring
      _ ≤ _ := h1.trans hcd
  have hqiv : (Iv.ofRat 9 8).mem (9 / 8 : ℝ) := by simpa using Iv.ofRat_mem 9 (by norm_num : 0 < 8)
  have hq2j : ((Iv.ofRat 9 8).pow (2 * j)).mem ((9 / 8 : ℝ) ^ (2 * j)) := hqiv.pow_mem (2 * j)
  have hqstep := hq2j.mul_mem Q_HALF_VAL_mem
  have htlnq := IV_LN_Q_VAL_mem.mul_mem hiv_t
  have hK := evalKLoop_mem (M := M) ht0 hD hbin_len hbin_get htay hqiv hqstep hq2j htlnq
    K 0 (Iv.ofInt 1) (Iv.ofInt 1) (Iv.ofInt 0) 0
    (fun r _ hr => hcos r (by omega))
    (by simpa using Iv.ofInt_mem 1)
    (by simpa using Iv.ofInt_mem 1)
    (by simpa using Iv.ofInt_mem 0)
  simp only [zero_add] at hK
  have hIco : Finset.Ico 0 K = range K := by ext k; simp
  rw [hIco] at hK
  set main_re : ℝ := (∑ k ∈ range K, ∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
    ∫ x in ((9 / 8 : ℝ) ^ k)..((9 / 8 : ℝ) ^ (k + 1)),
      (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))).re
  set kres := evalKLoop (latticeCoeffList j M) (evalBinomList c_iv D).1
      (cdiv (CIv.normUb (evalBinomList c_iv D).2) ((8 ^ (D + 1) * (D + 1) : ℕ) : ℤ))
      (Iv.ofRat 9 8) (((Iv.ofRat 9 8).pow (2 * j)).mul Q_HALF_VAL)
      ((Iv.ofRat 9 8).pow (2 * j)) (IV_LN_Q_VAL.mul (Iv.ofRat (t_num : ℤ) 1000)) D K 0
      (Iv.ofInt 1) (Iv.ofInt 1) (Iv.ofInt 0)
  have hmain_mem : kres.1.mem main_re := by
    have hre : main_re = ∑ r ∈ range K, (∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
        ∫ x in ((9 / 8 : ℝ) ^ r)..((9 / 8 : ℝ) ^ (r + 1)),
          (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))).re := by
      dsimp only [main_re]; exact Complex.re_sum _ _
    rw [hre]
    exact hK.1
  have he_x : (ivExpNeg (kres.2.scaleInt 2) 8 12).mem (Real.exp (-2 * (9 / 8 : ℝ) ^ K)) := by
    have h2q : (kres.2.scaleInt 2).mem (2 * (9 / 8 : ℝ) ^ K) := by simpa using hK.2.scaleInt_mem 2
    have h := ivExpNeg_mem h2q (by positivity) 8 12
    have heq : -(2 * (9 / 8 : ℝ) ^ K) = -2 * (9 / 8 : ℝ) ^ K := by ring
    rwa [heq] at h
  have hx_err := evalXTail_mem (fac := (2 * j).factorial) he_x (latticeCoeffList j M) 0 0 (by simp)
  rw [zero_add, sum_latticeCoeffList (f := fun m cm =>
    (cm.natAbs : ℝ) * ((2 * j).factorial : ℝ) * Real.exp (-2 * (m : ℝ) * (9 / 8 : ℝ) ^ K) / 2)] at hx_err
  have he_m : (ivExpNeg ((IV_PI_VAL.scaleInt (7 * ((M + 1 : ℕ) : ℤ))).divNat 8) 8 12).mem
      (Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ))) := by
    have harg : ((IV_PI_VAL.scaleInt (7 * ((M + 1 : ℕ) : ℤ))).divNat 8).mem
        ((7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) := by
      have h := (IV_PI_VAL_mem.scaleInt_mem (7 * ((M + 1 : ℕ) : ℤ))).divNat_mem (by norm_num : 0 < 8)
      convert h using 1; push_cast; ring
    have h := ivExpNeg_mem harg (by positivity) 8 12
    have heq : -((7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) = -(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ) := by ring
    rwa [heq] at h
  have hm_err : (169 * ((((2 * j).factorial : ℕ) : ℝ) ^ 2) * (6 : ℝ) ^ (2 * j) * 2 *
      Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ))) * (SCALE : ℝ) ≤
      ((169 * ((2 * j).factorial : ℤ) * ((2 * j).factorial : ℤ) * ((6 : ℤ) ^ (2 * j)) * 2 *
        (ivExpNeg ((IV_PI_VAL.scaleInt (7 * ((M + 1 : ℕ) : ℤ))).divNat 8) 8 12).hi : ℤ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left he_m.2 (by positivity : (0 : ℝ) ≤
      169 * ((((2 * j).factorial : ℕ) : ℝ) ^ 2) * (6 : ℝ) ^ (2 * j) * 2)
    have hlhs : (169 * ((((2 * j).factorial : ℕ) : ℝ) ^ 2) * (6 : ℝ) ^ (2 * j) * 2 *
        Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ))) * (SCALE : ℝ) =
        169 * ((((2 * j).factorial : ℕ) : ℝ) ^ 2) * (6 : ℝ) ^ (2 * j) * 2 *
          (Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) * (SCALE : ℝ)) := by ring
    have hrhs : ((169 * ((2 * j).factorial : ℤ) * ((2 * j).factorial : ℤ) * ((6 : ℤ) ^ (2 * j)) * 2 *
        (ivExpNeg ((IV_PI_VAL.scaleInt (7 * ((M + 1 : ℕ) : ℤ))).divNat 8) 8 12).hi : ℤ) : ℝ) =
        169 * ((((2 * j).factorial : ℕ) : ℝ) ^ 2) * (6 : ℝ) ^ (2 * j) * 2 *
          ((ivExpNeg ((IV_PI_VAL.scaleInt (7 * ((M + 1 : ℕ) : ℤ))).divNat 8) 8 12).hi : ℝ) := by
      push_cast; ring
    rw [hlhs, hrhs]; exact h
  have hdec := mellin_T_decompose j M K hj hM t
  have hre_diff : |V t - main_re| ≤
      (∑ m ∈ Finset.Icc 1 M, ((latticeCoeff j m).natAbs : ℝ) *
        (((2 * j).factorial : ℕ) : ℝ) * Real.exp (-2 * (m : ℝ) * (9 / 8 : ℝ) ^ K) / 2) +
      169 * ((((2 * j).factorial : ℕ) : ℝ) ^ 2) * (6 : ℝ) ^ (2 * j) * 2 *
        Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) := by
    have h1 : V t - main_re = (mellin T s -
        ∑ k ∈ range K, ∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
          ∫ x in ((9 / 8 : ℝ) ^ k)..((9 / 8 : ℝ) ^ (k + 1)),
            (x : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))).re := by
      dsimp only [V, main_re]
      rw [Complex.sub_re]
    rw [h1]
    exact (Complex.abs_re_le_norm _).trans hdec
  unfold certV
  have hwid : (kres.1.widen
      (evalXTail (2 * j).factorial (ivExpNeg (kres.2.scaleInt 2) 8 12) (latticeCoeffList j M) 0)).widen
      (169 * ((2 * j).factorial : ℤ) * ((2 * j).factorial : ℤ) * ((6 : ℤ) ^ (2 * j)) * 2 *
        (ivExpNeg ((IV_PI_VAL.scaleInt (7 * ((M + 1 : ℕ) : ℤ))).divNat 8) 8 12).hi) =
      kres.1.widen
      (evalXTail (2 * j).factorial (ivExpNeg (kres.2.scaleInt 2) 8 12) (latticeCoeffList j M) 0 +
       169 * ((2 * j).factorial : ℤ) * ((2 * j).factorial : ℤ) * ((6 : ℤ) ^ (2 * j)) * 2 *
        (ivExpNeg ((IV_PI_VAL.scaleInt (7 * ((M + 1 : ℕ) : ℤ))).divNat 8) 8 12).hi) := by
    simp [Iv.widen]; constructor <;> ring
  change ((kres.1.widen
      (evalXTail (2 * j).factorial (ivExpNeg (kres.2.scaleInt 2) 8 12) (latticeCoeffList j M) 0)).widen
      (169 * ((2 * j).factorial : ℤ) * ((2 * j).factorial : ℤ) * ((6 : ℤ) ^ (2 * j)) * 2 *
        (ivExpNeg ((IV_PI_VAL.scaleInt (7 * ((M + 1 : ℕ) : ℤ))).divNat 8) 8 12).hi)).mem (V t)
  rw [hwid]
  refine Iv.widen_mem hmain_mem ?_
  have h1 := mul_le_mul_of_nonneg_right hre_diff scale_pos_real.le
  rw [add_mul] at h1
  rw [Int.cast_add]
  linarith [h1, hx_err, hm_err]

def certSignChange (coeffs : List (ℕ × ℤ)) (j b M K D : ℕ) : Bool :=
  decide (1 ≤ b) &&
  decide (0 < j) &&
  decide (M ≤ 25) &&
  decide (2 * j ≤ D) &&
  (List.range K).all (fun r =>
    decide (cdiv (((IV_LN_Q_VAL.mul (Iv.ofRat ((b - 1 : ℕ) : ℤ) 1000)).scaleInt (r : ℤ)).hi) (((2 : ℕ) ^ 8 : ℕ) : ℤ) ≤ SCALE) &&
    decide (cdiv (((IV_LN_Q_VAL.mul (Iv.ofRat (b : ℤ) 1000)).scaleInt (r : ℤ)).hi) (((2 : ℕ) ^ 8 : ℕ) : ℤ) ≤ SCALE)) &&
  let a := certV coeffs j (b - 1) M K D
  let c := certV coeffs j b M K D
  (decide (a.hi < 0) && decide (0 < c.lo)) || (decide (0 < a.lo) && decide (c.hi < 0))

private lemma cert_sign_change (coeffs : List (ℕ × ℤ)) (j b M K D : ℕ)
    (hcoeffs : coeffs = latticeCoeffList j M) (h : certSignChange coeffs j b M K D = true) :
    let T := (Set.Ioi (1 : ℝ)).indicator fun x : ℝ => ∑' z : ℤ × ℤ,
      ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2))
    let V (t : ℝ) := (mellin T ((1 / 2 : ℂ) + (t : ℂ) * I + (2 * j : ℕ))).re
    V (((b : ℝ) - 1) / 1000) * V ((b : ℝ) / 1000) < 0 := by
  intro T V
  unfold certSignChange at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨hb, hj⟩, hM⟩, hD⟩, hcos⟩, hsign⟩
  have ha := certV_mem coeffs j (b - 1) M K D hcoeffs hj hM hD (fun r hr => (hcos r hr).1)
  have hc := certV_mem coeffs j b M K D hcoeffs hj hM hD (fun r hr => (hcos r hr).2)
  have hb_cast : (((b - 1 : ℕ) : ℝ) / 1000) = ((b : ℝ) - 1) / 1000 := by
    rw [Nat.cast_sub hb]; simp
  rw [hb_cast] at ha
  rcases hsign with ⟨ha_neg, hc_pos⟩ | ⟨ha_pos, hc_neg⟩
  · have h1 : V (((b : ℝ) - 1) / 1000) < 0 := by
      have hhi : ((certV coeffs j (b - 1) M K D).hi : ℝ) < 0 := by exact_mod_cast ha_neg
      have hle := ha.2
      nlinarith [scale_pos_real]
    have h2 : 0 < V ((b : ℝ) / 1000) := by
      have hlo : (0 : ℝ) < ((certV coeffs j b M K D).lo : ℝ) := by exact_mod_cast hc_pos
      have hle := hc.1
      nlinarith [scale_pos_real]
    exact mul_neg_of_neg_of_pos h1 h2
  · have h1 : 0 < V (((b : ℝ) - 1) / 1000) := by
      have hlo : (0 : ℝ) < ((certV coeffs j (b - 1) M K D).lo : ℝ) := by exact_mod_cast ha_pos
      have hle := ha.1
      nlinarith [scale_pos_real]
    have h2 : V ((b : ℝ) / 1000) < 0 := by
      have hhi : ((certV coeffs j b M K D).hi : ℝ) < 0 := by exact_mod_cast hc_neg
      have hle := hc.2
      nlinarith [scale_pos_real]
    exact mul_neg_of_pos_of_neg h1 h2

end OMA.A263979ThetaCert

private def COEFFS_VAL : List (ℕ × ℤ) :=
  [(1, 4), (2, -256), (3, 0), (4, 16384), (5, 94024), (6, 0), (7, 0), (8, -1048576), (9, 2125764), (10, -6017536), (11, 0), (12, 0), (13, 27645128), (14, 0), (15, 0), (16, 67108864), (17, -189180152), (18, -136048896), (19, 0), (20, 385122304), (21, 0), (22, 0), (23, 0), (24, 0), (25, 1233565644)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
private lemma coeffs_val_eq : COEFFS_VAL = OMA.A263979ThetaCert.latticeCoeffList 3 25 := by
  decide

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 100000 in
private lemma cert_idx_6 : OMA.A263979ThetaCert.certSignChange COEFFS_VAL 3 17514 25 32 34 = true := by
  decide

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 100000 in
private lemma cert_idx_7 : OMA.A263979ThetaCert.certSignChange COEFFS_VAL 3 18515 25 32 34 = true := by
  decide

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 100000 in
private lemma cert_idx_8 : OMA.A263979ThetaCert.certSignChange COEFFS_VAL 3 20568 25 32 34 = true := by
  decide

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 100000 in
private lemma cert_idx_9 : OMA.A263979ThetaCert.certSignChange COEFFS_VAL 3 21742 25 32 34 = true := by
  decide

theorem OMA.solution : OMA.R_oeis_a263979_R2_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro i hlo
  fin_cases i
  · simp at hlo
  · simp at hlo
  · simp at hlo
  · simp at hlo
  · simp at hlo
  · simp at hlo
  · exact OMA.A263979ThetaCert.cert_sign_change COEFFS_VAL 3 17514 25 32 34 coeffs_val_eq cert_idx_6
  · exact OMA.A263979ThetaCert.cert_sign_change COEFFS_VAL 3 18515 25 32 34 coeffs_val_eq cert_idx_7
  · exact OMA.A263979ThetaCert.cert_sign_change COEFFS_VAL 3 20568 25 32 34 coeffs_val_eq cert_idx_8
  · exact OMA.A263979ThetaCert.cert_sign_change COEFFS_VAL 3 21742 25 32 34 coeffs_val_eq cert_idx_9
