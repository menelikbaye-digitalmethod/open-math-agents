import OMAReductions.R_oeis_a263979_R1_H2_R1
import Mathlib


section
namespace A263979Fixed

def S : ℤ := 2^220

structure Ball where
  x : ℤ
  y : ℤ
  r : ℤ
  deriving DecidableEq, Repr

def center (a : Ball) : ℂ := ⟨(a.x:ℝ),(a.y:ℝ)⟩

def L1 (z : ℂ) : ℝ := |z.re|+|z.im|

def Valid (a : Ball) (z : ℂ) : Prop := L1 ((S:ℂ)*z-center a) ≤ (a.r:ℝ)

def ceilDiv (a d : ℤ) : ℤ := -((-a)/d)

def add (a b : Ball) : Ball := ⟨a.x+b.x,a.y+b.y,a.r+b.r⟩
def neg (a : Ball) : Ball := ⟨-a.x,-a.y,a.r⟩
def scale (a : Ball) (n : ℤ) : Ball := ⟨a.x*n,a.y*n,a.r*|n|⟩
def divide (a : Ball) (n : ℤ) : Ball := ⟨a.x/n,a.y/n,ceilDiv a.r n+2⟩
def mul (a b : Ball) : Ball :=
  let e := (|a.x|+|a.y|)*b.r+(|b.x|+|b.y|)*a.r+a.r*b.r
  ⟨(a.x*b.x-a.y*b.y)/S,(a.x*b.y+a.y*b.x)/S,ceilDiv e S+2⟩

theorem S_pos : 0<S := by decide
theorem L1_nonneg (z : ℂ) : 0≤L1 z := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem L1_add (z w : ℂ) : L1 (z+w) ≤ L1 z + L1 w := by
  simp only [L1,Complex.add_re,Complex.add_im]
  linarith only [abs_add_le z.re w.re,abs_add_le z.im w.im]
@[simp] theorem L1_neg (z : ℂ) : L1 (-z)=L1 z := by simp [L1]
@[simp] theorem L1_zero : L1 0 = 0 := by simp [L1]
theorem L1_real_mul (t : ℝ) (z : ℂ) : L1 ((t:ℂ)*z) = |t| * L1 z := by
  simp [L1,Complex.mul_re,Complex.mul_im,abs_mul,mul_add]
theorem L1_mul (z w : ℂ) : L1 (z*w) ≤ L1 z*L1 w := by
  simp only [L1,Complex.mul_re,Complex.mul_im]
  have h₀ : |z.re*w.re-z.im*w.im| ≤ |z.re*w.re|+|z.im*w.im| := by
    simpa [sub_eq_add_neg] using abs_add_le (z.re*w.re) (-(z.im*w.im))
  have h := add_le_add h₀
    (abs_add_le (z.re*w.im) (z.im*w.re))
  simp only [abs_mul] at h
  nlinarith only [h]
theorem L1_center (a : Ball) : L1 (center a) = ((|a.x|+|a.y|:ℤ):ℝ) := by
  simp [L1,center]
theorem radius_nonneg {a : Ball} {z : ℂ} (ha : Valid a z) : 0≤a.r := by
  exact_mod_cast ((L1_nonneg _).trans ha)

theorem add_valid {a b : Ball} {z w : ℂ} (ha : Valid a z) (hb : Valid b w) :
    Valid (add a b) (z+w) := by
  have he : center (add a b) = center a + center b := by apply Complex.ext <;> simp [add,center]
  unfold Valid
  rw [he,show (S:ℂ)*(z+w)-(center a+center b) =
    ((S:ℂ)*z-center a)+((S:ℂ)*w-center b) by ring]
  simpa [add] using (L1_add _ _).trans (add_le_add ha hb)

theorem neg_valid {a : Ball} {z : ℂ} (ha : Valid a z) : Valid (neg a) (-z) := by
  have he : center (neg a) = -center a := by apply Complex.ext <;> simp [neg,center]
  unfold Valid
  rw [he,show (S:ℂ)*(-z)-(-center a) = -((S:ℂ)*z-center a) by ring,L1_neg]
  exact ha

theorem scale_valid {a : Ball} {z : ℂ} (ha : Valid a z) (n : ℤ) :
    Valid (scale a n) ((n:ℂ)*z) := by
  have he : center (scale a n) = ((n:ℝ):ℂ)*center a := by
    apply Complex.ext <;> simp [scale,center,Complex.mul_re,Complex.mul_im,mul_comm]
  unfold Valid
  rw [he,show (S:ℂ)*((n:ℂ)*z)-((n:ℝ):ℂ)*center a =
      ((n:ℝ):ℂ)*((S:ℂ)*z-center a) by push_cast; ring,L1_real_mul]
  simpa [scale,mul_comm] using mul_le_mul_of_nonneg_left ha (abs_nonneg (n:ℝ))

private theorem floor_bounds (a d : ℤ) (hd : 0<d) :
    0 ≤ (a:ℝ)/d-((a/d:ℤ):ℝ) ∧ (a:ℝ)/d-((a/d:ℤ):ℝ) ≤ 1 := by
  have h0 := Int.emod_nonneg a hd.ne'
  have h1 := Int.emod_lt_of_pos a hd
  have he := Int.emod_add_mul_ediv a d
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have he' : (a%d:ℤ) + (d:ℝ)*(a/d:ℤ) = (a:ℝ) := by exact_mod_cast he
  have h0' : (0:ℝ) ≤ (a%d:ℤ) := by exact_mod_cast h0
  have h1' : ((a%d:ℤ):ℝ) < d := by exact_mod_cast h1
  constructor
  · apply sub_nonneg.mpr
    apply (le_div_iff₀ hd').mpr
    linarith only [he',h0']
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hd').mpr
    linarith only [he',h1']

theorem ceilDiv_ge (a d : ℤ) (hd : 0<d) : (a:ℝ)/d ≤ (ceilDiv a d:ℝ) := by
  have h := (floor_bounds (-a) d hd).1
  simp only [Int.cast_neg,neg_div,ceilDiv] at h ⊢
  linarith

private theorem rounded_center (a b d : ℤ) (hd : 0<d) :
    L1 ((⟨(a:ℝ),(b:ℝ)⟩:ℂ)/(d:ℂ) - (⟨((a/d:ℤ):ℝ),((b/d:ℤ):ℝ)⟩:ℂ)) ≤ 2 := by
  have ha := floor_bounds a d hd
  have hb := floor_bounds b d hd
  have he : (d:ℂ) = ((d:ℝ):ℂ) := by simp
  rw [he]
  simp only [L1,Complex.sub_re,Complex.sub_im,Complex.div_ofReal_re,Complex.div_ofReal_im,
    abs_of_nonneg ha.1,abs_of_nonneg hb.1]
  linarith only [ha.2,hb.2]

theorem L1_int_div (z : ℂ) (d : ℤ) (hd : 0<d) : L1 (z/(d:ℂ)) = L1 z / (d:ℝ) := by
  have he : (d:ℂ) = ((d:ℝ):ℂ) := by simp
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [he]
  simp [L1,abs_div,abs_of_pos hd',add_div]

theorem divide_valid {a : Ball} {z : ℂ} (ha : Valid a z) (d : ℤ) (hd : 0<d) :
    Valid (divide a d) (z/(d:ℂ)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have herr := (div_le_div_iff_of_pos_right hd').2 ha
  have hrnd := rounded_center a.x a.y d hd
  change L1 (center a/(d:ℂ)-center (divide a d)) ≤ 2 at hrnd
  unfold Valid
  rw [show (S:ℂ)*(z/(d:ℂ))-center (divide a d) =
    ((S:ℂ)*z-center a)/(d:ℂ) + (center a/(d:ℂ)-center (divide a d)) by ring]
  refine (L1_add _ _).trans ?_
  rw [L1_int_div _ d hd]
  simpa [divide] using add_le_add (herr.trans (ceilDiv_ge a.r d hd)) hrnd

theorem mul_valid {a b : Ball} {z w : ℂ} (ha : Valid a z) (hb : Valid b w) :
    Valid (mul a b) (z*w) := by
  let u : ℂ := (S:ℂ)*z-center a
  let v : ℂ := (S:ℂ)*w-center b
  let e : ℤ := (|a.x|+|a.y|)*b.r+(|b.x|+|b.y|)*a.r+a.r*b.r
  have hrnd := rounded_center (a.x*b.x-a.y*b.y) (a.x*b.y+a.y*b.x) S S_pos
  have he : center a * center b = (⟨(a.x*b.x-a.y*b.y:ℤ),(a.x*b.y+a.y*b.x:ℤ)⟩:ℂ) := by
    apply Complex.ext <;> simp [center,Complex.mul_re,Complex.mul_im]
  rw [←he] at hrnd
  change L1 (center a*center b/(S:ℂ)-center (mul a b)) ≤ 2 at hrnd
  have hub : L1 (center a*v+center b*u+u*v) ≤ (e:ℝ) := by
    have h1 := (L1_mul (center a) v).trans (mul_le_mul_of_nonneg_left hb (L1_nonneg _))
    have h2 := (L1_mul (center b) u).trans (mul_le_mul_of_nonneg_left ha (L1_nonneg _))
    have h3 := (L1_mul u v).trans (mul_le_mul ha hb (L1_nonneg v) ((L1_nonneg _).trans ha))
    have h4 := (L1_add _ _).trans (add_le_add ((L1_add _ _).trans (add_le_add h1 h2)) h3)
    simpa [e,L1_center] using h4
  have hS : (0:ℝ)<S := by exact_mod_cast S_pos
  have hS' : (S:ℂ) ≠ 0 := by exact_mod_cast S_pos.ne'
  unfold Valid
  rw [show (S:ℂ)*(z*w)-center (mul a b) = (center a*v+center b*u+u*v)/(S:ℂ)
      +(center a*center b/(S:ℂ)-center (mul a b)) by dsimp [u,v]; field_simp; ring]
  refine (L1_add _ _).trans ?_
  rw [L1_int_div _ S S_pos]
  have h := (div_le_div_iff_of_pos_right hS).2 hub
  simpa [mul,e] using add_le_add (h.trans (ceilDiv_ge e S S_pos)) hrnd

def one : Ball := ⟨S,0,0⟩

theorem one_valid : Valid one 1 := by
  have he : center one = (S:ℂ) := by apply Complex.ext <;> simp [center,one]
  unfold Valid
  rw [he,mul_one,sub_self,L1_zero]
  simp [one]

def rat (q : ℚ) : Ball :=
  let w := (S:ℚ)*q
  let a := ⌊w⌋
  ⟨a,0,if w=(a:ℚ) then 0 else 1⟩

theorem rat_valid (q : ℚ) : Valid (rat q) (q:ℂ) := by
  let w : ℚ := (S:ℚ)*q
  have hlo := Int.floor_le w
  have hhi := Int.lt_floor_add_one w
  have hl : (⌊w⌋:ℝ) ≤ (S:ℝ)*(q:ℝ) := by exact_mod_cast hlo
  have hu : (S:ℝ)*(q:ℝ) < (⌊w⌋:ℝ)+1 := by exact_mod_cast hhi
  simp only [Valid,L1,rat,center,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im,Complex.ratCast_re,Complex.ratCast_im,
    mul_zero,zero_mul,sub_zero,add_zero,Int.cast_zero,abs_zero]
  change |(S:ℝ)*q - (⌊w⌋:ℝ)| ≤ ((if w=(⌊w⌋:ℚ) then 0 else 1 : ℤ):ℝ)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  split_ifs with he
  · have hr : (S:ℝ)*(q:ℝ) = (⌊w⌋:ℝ) := by exact_mod_cast he
    simp [hr]
  · simp only [Int.cast_one]
    linarith

def inflate (a : Ball) (r : ℤ) : Ball := ⟨a.x,a.y,a.r+r⟩

theorem inflate_valid {a : Ball} {z w : ℂ} (ha : Valid a z) (r : ℤ)
    (h : (S:ℝ)*L1 (w-z) ≤ (r:ℝ)) : Valid (inflate a r) w := by
  change L1 ((S:ℂ)*w-center a) ≤ ((a.r+r:ℤ):ℝ)
  have he : (S:ℂ)*w-center a = ((S:ℂ)*z-center a)+((S:ℝ):ℂ)*(w-z) := by push_cast; ring
  rw [he,Int.cast_add]
  refine (L1_add _ _).trans (add_le_add ha ?_)
  rw [L1_real_mul,abs_of_nonneg (by exact_mod_cast S_pos.le)]
  exact h

def withError (q e : ℚ) : Ball := inflate (rat q) ⌈(S:ℚ)*e⌉

theorem withError_valid (q e : ℚ) (z : ℂ) (hz : L1 (z-(q:ℂ)) ≤ (e:ℝ)) :
    Valid (withError q e) z := by
  apply inflate_valid (rat_valid q)
  refine (mul_le_mul_of_nonneg_left hz (by exact_mod_cast S_pos.le)).trans ?_
  exact_mod_cast Int.le_ceil ((S:ℚ)*e)

def powLoop (acc a : Ball) (n : ℕ) : Ball :=
  if hn : n=0 then acc else
    powLoop (if n%2=1 then mul acc a else acc) (mul a a) (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem powLoop_valid (n : ℕ) {acc a : Ball} {u z : ℂ} (hu : Valid acc u) (ha : Valid a z) :
    Valid (powLoop acc a n) (u * z^n) := by
  induction n using Nat.strong_induction_on generalizing acc a u z with
  | h n ih =>
    rw [powLoop]
    split_ifs with hn hp
    · subst n
      simpa using hu
    · have h := ih (n/2) (Nat.div_lt_self (by omega) (by decide))
        (mul_valid hu ha) (mul_valid ha ha)
      have he : u*z^n = (u*z)*(z*z)^(n/2) := by
        rw [← pow_two,← pow_mul]
        calc u*z^n = u*z^(2*(n/2)+1) := by congr 2; omega
             _ = _ := by rw [pow_succ]; ring
      rw [he]
      exact h
    · have h := ih (n/2) (Nat.div_lt_self (by omega) (by decide)) hu (mul_valid ha ha)
      have he : u*z^n = u*(z*z)^(n/2) := by
        rw [← pow_two,← pow_mul,show 2*(n/2)=n by omega]
      rw [he]
      exact h

def powNat (a : Ball) (n : ℕ) : Ball := powLoop one a n

theorem powNat_valid {a : Ball} {z : ℂ} (ha : Valid a z) (n : ℕ) :
    Valid (powNat a n) (z^n) := by simpa [powNat] using powLoop_valid n one_valid ha

/-- The signed endpoints can be certified directly from the integer real center. -/
theorem re_pos_of_valid {a : Ball} {z : ℂ} (ha : Valid a z) (h : a.r<a.x) : 0<z.re := by
  have hh : |(S:ℝ)*z.re-(a.x:ℝ)| ≤ (a.r:ℝ) := by
    have h' := (le_add_of_nonneg_right (abs_nonneg (((S:ℂ)*z-center a).im))).trans ha
    simpa [center,Complex.mul_re] using h'
  have hr : (a.r:ℝ)<a.x := by exact_mod_cast h
  have hS : (0:ℝ)<S := by exact_mod_cast S_pos
  exact pos_of_mul_pos_right (by linarith only [(abs_le.mp hh).1,hr] : 0<(S:ℝ)*z.re) hS.le

end A263979Fixed
end

section
namespace A263979Fixed

open Complex Finset

def oneBall : Ball := ⟨S,0,0⟩

theorem oneBall_valid : Valid oneBall 1 := by
  simp [Valid, L1, oneBall, center,Complex.sub_re,Complex.sub_im]

def expPartial (a : Ball) : ℕ → Ball × Ball
  | 0 => (oneBall,oneBall)
  | n+1 =>
    let old := expPartial a n
    let term := divide (mul old.1 a) ((n:ℤ)+1)
    (term,add old.2 term)

private theorem expPartial_valid {a : Ball} {z : ℂ} (ha : Valid a z) (n : ℕ) :
    Valid (expPartial a n).1 (z^n/n.factorial) ∧
    Valid (expPartial a n).2 (∑ k ∈ range (n+1), z^k/k.factorial) := by
  induction n with
  | zero => simpa [expPartial] using And.intro oneBall_valid oneBall_valid
  | succ n ih =>
    dsimp only [expPartial]
    have ht := divide_valid (mul_valid ih.1 ha) ((n:ℤ)+1) (by positivity)
    have he : (z^n/n.factorial)*z/((n:ℂ)+1) = z^(n+1)/(n+1).factorial := by
      push_cast
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
      field_simp
    push_cast at ht
    rw [he] at ht
    exact ⟨ht, by rw [sum_range_succ]; exact add_valid ih.2 ht⟩

/-- The checked remainder fits in one final radius unit at precision 2^-220. -/
theorem exp_tail_unit {z : ℂ} (hz : L1 z ≤ 1) :
    L1 (Complex.exp z - ∑ k ∈ range 66,z^k/k.factorial) ≤ (S:ℝ)⁻¹ := by
  have hzn : ‖z‖ ≤ 1 := (Complex.norm_le_abs_re_add_abs_im z).trans hz
  have he := Complex.exp_bound hzn (n:=66) (by decide)
  let w := Complex.exp z - ∑ k ∈ range 66,z^k/k.factorial
  have hw : L1 w ≤ 2*‖w‖ := by
    have hr := Complex.abs_re_le_norm w
    have hi := Complex.abs_im_le_norm w
    unfold L1
    linarith only [hr,hi]
  have hp : ‖z‖^(66:ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) hzn
  refine hw.trans ?_
  change ‖w‖ ≤ _ at he
  let K : ℝ := 67*((Nat.factorial 66:ℝ)*66)⁻¹
  change ‖w‖ ≤ ‖z‖^(66:ℕ)*K at he
  have hK : 0≤K := by dsimp [K]; positivity
  calc
    _ ≤ 2*(‖z‖^(66:ℕ)*K) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ ≤ 2*K := mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hK) (by norm_num)
    _ ≤ _ := by norm_num [K, S, Nat.factorial]

def expSmallBall (a : Ball) : Ball := inflate (expPartial a 65).2 1

private theorem L1_le_one_of_test {a : Ball} {z : ℂ} (ha : Valid a z)
    (ht : |a.x|+|a.y|+a.r≤S) : L1 z≤1 := by
  have hS : 0<(S:ℝ) := by exact_mod_cast S_pos
  have hh := (L1_add ((S:ℂ)*z-center a) (center a)).trans (add_le_add ha le_rfl)
  rw [sub_add_cancel,L1_center] at hh
  have hc : L1 ((S:ℂ)*z) = (S:ℝ)*L1 z := by
    rw [show (S:ℂ) = ((S:ℝ):ℂ) by simp,L1_real_mul,abs_of_pos hS]
  rw [hc] at hh
  have ht' : (((|a.x|+|a.y|+a.r:ℤ):ℝ)) ≤ (S:ℝ) := by exact_mod_cast ht
  push_cast at ht' hh
  exact (le_of_mul_le_mul_left (show (S:ℝ)*L1 z ≤ (S:ℝ)*1 by linarith only [hh,ht']) hS)

theorem expSmallBall_valid {a : Ball} {z : ℂ} (ha : Valid a z)
    (ht : |a.x|+|a.y|+a.r≤S) : Valid (expSmallBall a) (Complex.exp z) := by
  have hp := (expPartial_valid ha 65).2
  have htail := exp_tail_unit (L1_le_one_of_test ha ht)
  have hS : 0<(S:ℝ) := by exact_mod_cast S_pos
  have hh := (mul_le_mul_of_nonneg_left htail hS.le).trans_eq (mul_inv_cancel₀ hS.ne')
  exact inflate_valid hp 1 (by rw [Int.cast_one]; exact hh)

end A263979Fixed
end

section
namespace A263979Fixed

open Complex

/-- Rotate a real ball by i; projecting away its imaginary center preserves validity. -/
def imaginaryAxis (a : Ball) : Ball := ⟨0,a.x,a.r⟩

theorem imaginaryAxis_valid {a : Ball} {x : ℝ} (ha : Valid a (x:ℂ)) :
    Valid (imaginaryAxis a) (I*x) := by
  unfold Valid L1 at *
  simp only [imaginaryAxis,center,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,add_zero,zero_add,
    sub_zero,zero_sub,Int.cast_zero,abs_zero,abs_neg] at *
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans ha

def squareLoop (a : Ball) : ℕ → Ball
  | 0 => a
  | k+1 => let x := squareLoop a k; mul x x

theorem squareLoop_valid {a : Ball} {z : ℂ} (ha : Valid a z) (k : ℕ) :
    Valid (squareLoop a k) (z^(2^k:ℕ)) := by
  induction k with
  | zero => simpa [squareLoop] using ha
  | succ k ih =>
    simpa only [squareLoop,pow_succ 2 k,pow_mul,pow_two] using mul_valid ih ih

end A263979Fixed
end

section
namespace A263979IntervalArithmetic

open Finset

/-- A rational enclosure of log x on the dyadic unit interval. -/
def logSeries (n : ℕ) (x : ℚ) : ℚ :=
  2 * ∑ k ∈ range n, ((x-1)/(x+1))^(2*k+1) / (2*k+1)

def logError (n : ℕ) : ℚ := 2*(1/3)^(2*n+1)/(1-(1/3)^2)

theorem logSeries_enclosure (n : ℕ) (x : ℚ) (hx : 1 ≤ x) (hx' : x ≤ 2) :
    0 ≤ Real.log (x:ℝ) - (logSeries n x:ℝ) ∧
    Real.log (x:ℝ) - (logSeries n x:ℝ) ≤ (logError n:ℝ) := by
  have hxR : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hxR' : (x:ℝ) ≤ 2 := by exact_mod_cast hx'
  let u : ℝ := ((x:ℝ)-1)/((x:ℝ)+1)
  have hu₀ : 0 ≤ u := by dsimp [u]; positivity
  have hu : u ≤ 1/3 := by
    dsimp [u]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have h₁ : u < 1 := by linarith
  have hs : (1+u)/(1-u) = (x:ℝ) := by
    dsimp [u]
    field_simp
    ring
  have hlow := Real.sum_range_le_log_div hu₀ h₁ n
  have hhigh := Real.log_div_le_sum_range_add hu₀ h₁ n
  rw [hs] at hlow hhigh
  have he : u^(2*n+1)/(1-u^2) ≤ (logError n:ℝ)/2 := by
    have hsq : u^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hu₀ hu 2
    have hpos : 0 < 1-u^2 := by nlinarith only [hsq]
    simp only [logError]
    push_cast
    have hh : u^(2*n+1)/(1-u^2) ≤ (1/3:ℝ)^(2*n+1)/(1-(1/3:ℝ)^2) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hu₀ hu _) (by norm_num) (by linarith)
    exact hh.trans_eq (by ring)
  have hcast : (logSeries n x:ℝ) = 2 * ∑ k ∈ range n, u^(2*k+1)/(2*k+1) := by
    unfold logSeries u
    push_cast
    rfl
  rw [hcast]
  constructor <;> linarith only [hlow,hhigh,he]

end A263979IntervalArithmetic
end

section
namespace A263979Disks
open Complex Finset
noncomputable section

def center (k : ℕ) : ℂ := ⟨37/40,(2*(k:ℝ)+1)/8⟩
def zWeight (n : ℕ) : ℤ := if n<128 then 2 else if n=128 then 1 else 0
def bWeight (n : ℕ) : ℤ := if n=131 then -1 else if n%2=0 then 0 else if n%4=1 then 2 else -2
def row (k n j : ℕ) : ℂ := Complex.exp (-(center k)*(Real.log n:ℂ)) *
    (-(Real.log n:ℂ))^j / (j.factorial:ℂ)
def coeff (w : ℕ→ℤ) (k j : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 131, (w n:ℂ) * row k n j
def zCombined (k j : ℕ) : ℂ :=
  if j<8 then (center k-1)*coeff zWeight k j + 256*row k 128 j +
    (if j=0 then 0 else coeff zWeight k (j-1)) else coeff zWeight k 7
def dirichletPoly (w : ℕ→ℤ) (s : ℂ) : ℂ :=
  ∑ n ∈ Icc 1 131, (w n:ℂ)*(n:ℂ)^(-s)
def zPoly (s : ℂ) : ℂ := (s-1)*dirichletPoly zWeight s+256*(128:ℂ)^(-s)

theorem row_zero (k n : ℕ) : row k n 0 = Complex.exp (-(center k)*(Real.log n:ℂ)) := by
  simp [row]

theorem row_succ (k n j : ℕ) :
    row k n (j+1) = row k n j * (-(Real.log n:ℂ)) / ((j+1:ℕ):ℂ) := by
  simp only [row,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  ring

end
end A263979Disks
end

section
namespace A263979Disk
open A263979Fixed A263979IntervalArithmetic

def log14 (q : ℚ) : Ball := withError (logSeries 14 q) (logError 14)
def mant (n : ℕ) : ℚ := (n:ℚ)/2^n.log2
def logInput (n : ℕ) : Ball := add (scale (log14 2) n.log2) (log14 (mant n))
def xy (x y : ℚ) : Ball := add (rat x) (imaginaryAxis (rat y))
def preExp (a : Ball) : Ball := divide a 8
def expWide (a : Ball) : Ball := squareLoop (expSmallBall (preExp a)) 3
def expGuard (a : Ball) : Prop := let b := preExp a; |b.x|+|b.y|+b.r≤S
instance (a : Ball) : Decidable (expGuard a) := by unfold expGuard; infer_instance

def seedArg (l : Ball) := mul (xy (-37/40) (-1/8)) l
def stepArg (l : Ball) := mul (xy 0 (-1/4)) l
structure Datum where
  l : Ball
  seed : Ball
  step : Ball
  deriving DecidableEq
def makeDatum (n : ℕ) : Datum :=
  let l := logInput n
  ⟨l, expWide (seedArg l), expWide (stepArg l)⟩

def zero : Ball := ⟨0,0,0⟩
def zWeight (n : ℕ) : ℤ := if n<128 then 2 else if n=128 then 1 else 0
def bWeight (n : ℕ) : ℤ := if n=131 then -1 else if n%2=0 then 0 else if n%4=1 then 2 else -2
def height (k : ℕ) : ℚ := (2*k+1)/8
def atom (v : Datum) (k : ℕ) : ℕ → Ball
  | 0 => mul v.seed (powNat v.step k)
  | j+1 => divide (mul (atom v k j) (neg v.l)) ((j:ℤ)+1)
def termSum (v : ℕ → Datum) (w : ℕ → ℤ) (k j : ℕ) : ℕ → Ball
  | 0 => zero
  | n+1 => add (termSum v w k j n) (scale (atom (v (n+1)) k j) (w (n+1)))
def zCoeff (v : ℕ → Datum) (k j : ℕ) : Ball :=
  let A t := termSum v zWeight k t 131
  if j=8 then A 7 else add (add (mul (xy (-3/40) (height k)) (A j))
    (scale (atom (v 128) k j) 256)) (if j=0 then zero else A (j-1))
def bCoeff (v : ℕ → Datum) (k j : ℕ) : Ball := termSum v bWeight k j 131
def low (a : Ball) : ℤ := max |a.x| |a.y| - a.r
def high (a : Ball) : ℤ := |a.x|+|a.y|+a.r
def totalHigh (f : ℕ → Ball) : ℕ → ℚ
  | 0 => 0
  | j+1 => totalHigh f j + (high (f (j+1)):ℚ)*(3/20)^(j+1)
def guard (f : ℕ → Ball) (j : ℕ) (budget : ℚ) : Prop :=
  totalHigh f j + S*budget < (low (f 0):ℚ)
instance (f : ℕ → Ball) (j : ℕ) (q : ℚ) : Decidable (guard f j q) := by unfold guard; infer_instance

def validDisk (v : ℕ → Datum) (k : ℕ) : Prop :=
  guard (zCoeff v k) 8 (24/1000*(height k+1)+4/100) ∧
  guard (bCoeff v k) 7 (201/1000)
instance (v : ℕ → Datum) (k : ℕ) : Decidable (validDisk v k) := by unfold validDisk; infer_instance

end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed A263979IntervalArithmetic Complex Finset

theorem log14_valid (q : ℚ) (h0 : 1≤q) (h1 : q≤2) :
    Valid (log14 q) (Real.log (q:ℝ):ℂ) := by
  apply withError_valid
  have h := logSeries_enclosure 14 q h0 h1
  simpa [L1,Complex.sub_re,Complex.sub_im, abs_of_nonneg h.1] using h.2

theorem logInput_valid (n : ℕ) (hm0 : 1 ≤ mant n) (hm1 : mant n≤2) :
    Valid (logInput n) (Real.log n:ℂ) := by
  have h := add_valid (scale_valid (log14_valid 2 (by norm_num) (by norm_num)) n.log2)
    (log14_valid (mant n) hm0 hm1)
  have hp : 0<(mant n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ)<1) hm0)
  have he : (n:ℝ)=2^n.log2*(mant n:ℝ) := by
    unfold mant
    push_cast
    field_simp
  nth_rw 1 [he]
  rw [Real.log_mul (by positivity) hp.ne',Real.log_pow]
  simpa [logInput] using h

theorem xy_valid (x y : ℚ) : Valid (xy x y) (⟨(x:ℝ),(y:ℝ)⟩ : ℂ) := by
  have hy : Valid (rat y) ((y:ℝ):ℂ) := by simpa using rat_valid y
  have h := add_valid (rat_valid x) (imaginaryAxis_valid hy)
  unfold xy
  convert h using 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

theorem expWide_valid {a : Ball} {z : ℂ} (ha : Valid a z) (hg : expGuard a) :
    Valid (expWide a) (exp z) := by
  have h := squareLoop_valid (expSmallBall_valid (divide_valid ha 8 (by decide)) hg) 3
  norm_num only [Nat.reducePow,Int.cast_ofNat] at h
  rw [← Complex.exp_nat_mul] at h
  norm_num at h
  rw [show (8:ℂ)*(z/8)=z by ring] at h
  exact h

noncomputable def cc (k : ℕ) : ℂ := ⟨37/40,(2*(k:ℝ)+1)/8⟩
noncomputable def analyticRow (k n j : ℕ) : ℂ := exp (-(cc k)*(Real.log n:ℂ)) * (-(Real.log n:ℂ))^j / j.factorial

def good (v : ℕ→Datum) (n : ℕ) :=
  v n = makeDatum n ∧ expGuard (seedArg (v n).l) ∧ expGuard (stepArg (v n).l) ∧
    1 ≤ mant n ∧ mant n ≤ 2

theorem atom_valid (v : ℕ→Datum) (k n j : ℕ) (hv : good v n) :
    Valid (atom (v n) k j) (analyticRow k n j) := by
  obtain ⟨he,hs,ht,hm0,hm1⟩ := hv
  have hl : Valid (v n).l (Real.log n:ℂ) := by rw [he]; exact logInput_valid n hm0 hm1
  have hs' : Valid (v n).seed (exp ((⟨(-37/40:ℚ),(-1/8:ℚ)⟩ : ℂ)*(Real.log n:ℂ))) := by
    have g := expWide_valid (mul_valid (xy_valid (-37/40) (-1/8)) hl) hs
    rw [he] at g ⊢
    exact g
  have ht' : Valid (v n).step (exp ((⟨(0:ℚ),(-1/4:ℚ)⟩ : ℂ)*(Real.log n:ℂ))) := by
    have g := expWide_valid (mul_valid (xy_valid 0 (-1/4)) hl) ht
    rw [he] at g ⊢
    exact g
  induction j with
  | zero =>
    have g := mul_valid hs' (powNat_valid ht' k)
    rw [←Complex.exp_nat_mul,←Complex.exp_add] at g
    have heq : (⟨(-37/40:ℚ),(-1/8:ℚ)⟩:ℂ) + (k:ℂ)*(⟨(0:ℚ),(-1/4:ℚ)⟩:ℂ) = -(cc k) := by
      apply Complex.ext <;> simp [cc,Complex.mul_re,Complex.mul_im] <;> ring
    rw [show (⟨(-37/40:ℚ),(-1/8:ℚ)⟩:ℂ)*(Real.log n:ℂ) + k*((⟨(0:ℚ),(-1/4:ℚ)⟩:ℂ)*(Real.log n:ℂ)) =
        -(cc k)*(Real.log n:ℂ) by rw [← heq]; ring] at g
    simpa only [atom,analyticRow,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one] using g
  | succ j ih =>
    have h := divide_valid (mul_valid ih (neg_valid hl)) ((j:ℤ)+1) (by positivity)
    simp only [atom,analyticRow,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,
      Int.cast_add,Int.cast_natCast,Int.cast_one] at h ⊢
    convert h using 1 <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring

theorem zero_valid : Valid zero 0 := by simp [zero,Valid,L1,center]

theorem termSum_valid (v : ℕ→Datum) (w : ℕ→ℤ) (k j N : ℕ)
    (h : ∀ n, 1≤n → n≤N → good v n) :
    Valid (termSum v w k j N) (∑ n ∈ Icc 1 N, (w n:ℂ)*analyticRow k n j) := by
  induction N with
  | zero => simpa only [termSum,Finset.Icc_eq_empty_of_lt (by decide : 0<1),sum_empty] using zero_valid
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1≤N+1)]
    exact add_valid (ih (fun n hn hN => h n hn (by omega))) (scale_valid (atom_valid _ _ _ _ (h _ (by omega) (by omega))) _)

end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed Complex Finset

theorem zCoeff_valid (v : ℕ→Datum) (k j : ℕ) (hj : j≤8)
    (h : ∀ n, 1≤n → n≤131 → good v n) :
    Valid (zCoeff v k j) (A263979Disks.zCombined k j) := by
  have hr (j : ℕ) : Valid (termSum v zWeight k j 131) (A263979Disks.coeff A263979Disks.zWeight k j) :=
    termSum_valid v zWeight k j 131 h
  by_cases he : j=8
  · subst j
    simpa [zCoeff,A263979Disks.zCombined] using hr 7
  have hlt : j<8 := by omega
  simp only [zCoeff,A263979Disks.zCombined,if_neg he,if_pos hlt]
  apply add_valid
  · apply add_valid
    · apply mul_valid _ (hr j)
      have hc : ((⟨((-3/40:ℚ):ℝ),((height k:ℚ):ℝ)⟩ : ℂ)) = A263979Disks.center k - 1 := by
        apply Complex.ext <;> simp [height,A263979Disks.center] <;> ring
      rw [← hc]
      exact xy_valid _ _
    · exact_mod_cast scale_valid (atom_valid v k 128 j (h 128 (by decide) (by decide))) 256
  · by_cases hz : j=0
    · simpa only [if_pos hz] using zero_valid
    · simpa only [if_neg hz] using hr (j-1)

theorem bCoeff_valid (v : ℕ→Datum) (k j : ℕ)
    (h : ∀ n, 1≤n → n≤131 → good v n) :
    Valid (bCoeff v k j) (A263979Disks.coeff A263979Disks.bWeight k j) :=
  termSum_valid v bWeight k j 131 h

theorem norm_bounds {a : Ball} {z : ℂ} (ha : Valid a z) :
    (low a:ℝ) ≤ (S:ℝ)*‖z‖ ∧ (S:ℝ)*‖z‖ ≤ (high a:ℝ) := by
  let d := (S:ℂ)*z-A263979Fixed.center a
  have hS : (0:ℝ)<S := by exact_mod_cast S_pos
  have H : ‖d‖ ≤ (a.r:ℝ) := (Complex.norm_le_abs_re_add_abs_im d).trans ha
  have hg : ‖(S:ℂ)*z‖ = (S:ℝ)*‖z‖ := by rw [norm_mul,Complex.norm_intCast,abs_of_pos hS]
  have hA := norm_sub_norm_le (A263979Fixed.center a) ((S:ℂ)*z)
  rw [norm_sub_rev, hg] at hA
  have hB := norm_sub_norm_le ((S:ℂ)*z) (A263979Fixed.center a)
  rw [hg] at hB
  have hx := Complex.abs_re_le_norm (A263979Fixed.center a)
  have hy := Complex.abs_im_le_norm (A263979Fixed.center a)
  have hp : (max |a.x| |a.y|:ℤ) ≤ ((‖A263979Fixed.center a‖:ℝ)) := by
    push_cast
    exact max_le hx hy
  have hAB := Complex.norm_le_abs_re_add_abs_im (A263979Fixed.center a)
  change ‖A263979Fixed.center a‖ ≤ |(a.x:ℝ)|+|(a.y:ℝ)| at hAB
  change ‖(S:ℂ)*z-A263979Fixed.center a‖ ≤ (a.r:ℝ) at H
  constructor
  · simp only [low,Int.cast_sub]
    linarith only [hp,H,hA]
  · simp only [high,Int.cast_add,Int.cast_abs]
    linarith only [H,hB,hAB]

theorem guard_strict (f : ℕ→Ball) (g : ℕ→ℂ) (N : ℕ) (budget : ℚ)
    (hf : ∀ i, i≤N → Valid (f i) (g i)) (hg : guard f N budget) :
    (∑ j ∈ range N, ‖g (j+1)‖*(3/20:ℝ)^(j+1)) + (budget:ℝ) < ‖g 0‖ := by
  have hS : (0:ℝ)<S := by exact_mod_cast S_pos
  have aux : ∀ n ≤ N,
      (S:ℝ)*(∑ j ∈ range n, ‖g (j+1)‖*(3/20:ℝ)^(j+1)) ≤ (totalHigh f n:ℝ) := by
    intro n
    induction n with
    | zero => simp [totalHigh]
    | succ n ih =>
      intro hn
      rw [sum_range_succ,mul_add,totalHigh]
      push_cast
      apply add_le_add (ih (by omega))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (norm_bounds (hf _ hn)).2 (by positivity)
  have hp := aux N (by omega)
  have hlow := (norm_bounds (hf 0 (by omega))).1
  have hgt : (totalHigh f N:ℝ)+(S:ℝ)*(budget:ℝ)<(low (f 0):ℝ) := by exact_mod_cast hg
  apply (mul_lt_mul_iff_right₀ hS).mp
  rw [mul_add]
  linarith only [hp,hgt,hlow]

end A263979Disk
end

section
namespace A263979Disk

def diskTable : Array Datum := #[
⟨⟨0,0,55241463702164825950002297226160470380442650352812610⟩,⟨1684996666696914987166688442938726917102321526408785780068975640576,0,58003536887274065590810125719811399341155496162242072⟩,⟨1684996666696914987166688442938726917102321526408785780068975640576,0,13810365925541263082926181654817606523611907984118980⟩⟩,
⟨⟨1167950688773870628210896865671777206420496271840649630188389601823,0,110482927404329651900004594452320940760885300705625221⟩,⟨884125903790702132786739113967807619865273288938368577936215711055,-76795939473757900834349075328081402800534922036082181762203975400,78021231165580751345837438609891336071489498583916533⟩,⟨1659761106098155959765522788221019504718733380312929612768760609805,-290528548448410301000365937859472920186158058662154459531551068831,32539606827469609308244287498476367410765606689581094⟩⟩,
⟨⟨1851158044398031889836892636362208737360477271128825329227404737555,0,110482927404329651900004594452320940760885300705625222⟩,⟨604162633060120707136900498905606373186974118182260421166787027176,-83493076232695914861261278639342508486416769474443595012026194998,61729467816635208466433213928765373102555079949264874⟩,⟨1621841891155277656406303736922228936045034113088716925683904574301,-456993049042966209744519598571667712957736422586204652666956383504,35524183653546990617700164366798143512541920677692835⟩⟩,
⟨⟨2335901377547741256421793731343554412840992543681299260376779203646,0,165724391106494477850006891678481411141327951058437832⟩,⟨460405063563019303943228780770164221617023909278920496797186255599,-80590402030635154397802053373960986756960858823638568267470605823,78344143369919213805393900940235371160624861642518409⟩,⟨1584810311279367110289427616422462242018525514661167264498094026188,-572354823551186594914502291394744365746492938682495996974131959862,56520307846486471866193951964513089150099909135812386⟩⟩,
⟨⟨2711897517707096698513147009638358775407244645589811848102012202779,0,165724391106494477850006891678481411141327951058437833⟩,⟨372565981232980921575847735070641689223324021581153964845252856071,-75980564503714939993808193147105381090351931439306492002793862091,68783752630628562192297703627911015922007733928346348⟩,⟨1550432170634415350788718854490404190285853397622664523423847636505,-659828652789168877417660698967760580734309656568780475924467474805,59055902027304117007670772007511116059182362773585057⟩⟩,
⟨⟨3019108733171902518047789502033985943780973542969474959415794339378,0,165724391106494477850006891678481411141327951058437833⟩,⟨313201750004964456468762603754370994705996354703329159545809230619,-71344727773822367444005422343277793659780567769541688164857689830,61824688880216012382469446390789848004445202980843542⟩,⟨1518757048349137805405108323741277204867666314108494810148217862481,-729788184934182876444858791373341248817274332385005815535079000183,61142176292977916865900235781364645580972418830388672⟩⟩,
⟨⟨3278852114849896130352595658563439044833439408242295182433496158459,0,165724391106494477850006891678481411141327951058437833⟩,⟨270338001003863011109507147219945203236202241171909870173051286159,-67084959959036569153110991639364708930352634721408549333141097368,56480272202362966454724792977950580115096507663171227⟩,⟨1489512020141997491977041882972102320699620701769080171689910672204,-787761200258187426533673651452944779853533797847620085229543329036,62914528040728924925805117346214343226794648427352614⟩⟩,
⟨⟨3503852066321611884632690597015331619261488815521948890565168805469,0,220965854808659303800009188904641881521770601411250443⟩,⟨237903750920632944770914486600333802448726596858611027290689376048,-63269740251756083692002133507278947511888379334192197935680978858,69622603539690184893494208020767658257532673633121622⟩,⟨1462389301903741536382248016732084692416694316869553205457207316426,-837037213304881628930153109170027275776960514141088392185709764415,85939896617817525925019015840881013318297599158287284⟩⟩,
⟨⟨3702316088796061889931043321638677616478267003275532821634689448825,0,220965854808659303800009188904641881521770601411250444⟩,⟨212487894180351852703783525754548063575939929887004977992160436099,-59873586430196028374711699785419781827876593391611416937427351245,64957589378853467924838621824966685442724355871574727⟩,⟨1437111728997923305604895846760120065937293205158436538129383668635,-879729302203986984460014382736285458880228590466546995502030079164,87755758204773468134141653953578056646693589661237823⟩⟩,
⟨⟨3879848206480967326724043875310135981827740917430461478290401804602,0,220965854808659303800009188904641881521770601411250444⟩,⟨192024258825830336812537281124573933681416926957314867142308079559,-56847554479081696125164065101369701598405964178533330505457359317,61044007301929399624554978124947813631976313416673992⟩,⟨1413443718207205427446474682048250383267702645245029338327690071143,-917273471893908241486055825345163055326429835159692826355600141521,89382732647933275435786888226322186256404930499355852⟩⟩,
⟨⟨4040445541753538341014204971177980787008354908857475122029845540806,0,220965854808659303800009188904641881521770601411250444⟩,⟨175187254388683863286570085821957459238498629525694244625609158354,-54141271869341146607986913435468999233283096997298372963135999734,57702620733022123834386122952654288505517358094711124⟩,⟨1391188187737252755343885379254362657893556532967033450299635068821,-950688799281895820174725925884721078214358019143699313263297550118,90856113425107919659169270788394030569993511627482356⟩⟩,
⟨⟨4187059421945773146258686367705763150201469814810124589604183941201,0,220965854808659303800009188904641881521770601411250444⟩,⟨161086843826321679967692285727298008841229997072796494471866269391,-51709505592666545419449822900848552544973101505773185972930767999,54808509051165762878999035806851687432205583488428681⟩,⟨1370180500679820337043205674590381563406590471097718517325840869267,-980723795131183343057805189065992599081230994659651569214855513370,92202127139102721566278929924177723242939001947533607⟩⟩,
⟨⟨4321931117569077602689610247735568205897814745552331240197681730131,0,220965854808659303800009188904641881521770601411250444⟩,⟨149102954093562497956935596147434395564139528606847668101089220392,-49513536058393990525898660362366170950483555163047660159230648681,52271646852147765769710909742430061048043453385168386⟩,⟨1350282543759717447066848136794257147398986299494784051683097728784,-1007943856966994543058291082330637535061638832245964442724829695143,93440800500575126921467329308471971881536471540975482⟩⟩,
⟨⟨4446802803623766758563492524235216251253935680082944812621885760282,0,220965854808659303800009188904641881521770601411250444⟩,⟨138790171852585451730408319135889427482637721620959835549281932763,-47520813067280971247910480108329084101785789744715724955794917094,50025333037966907979135048010300183694064916734847118⟩,⟨1331377707980898036337106174626341069795479339865335396670657114398,-1032786117969855852287234316627442653033216873924748008831326590019,94587775359400709408708553937310003567964429594849396⟩⟩,
⟨⟨4563055562105128455810776190168285313508691856640619058381916404306,0,220965854808659303800009188904641881521770601411250444⟩,⟨129820193398269731523417905018257567564626388606024154297745446618,-45704124706500343487793498940917791573719486280992262989013458622,48018980016720882909212190737348846219134068572763188⟩,⟨1313366833053640217524139360091977138852353928374329049175338478444,-1055595248480385100100615923954267714030271522873163587756212092575,95655503859630032113816221851890979284993628168017780⟩⟩,
⟨⟨4671802755095482512843587462687108825681985087362598520753558407292,0,276207318510824129750011486130802351902213251764063054⟩,⟨121945647558938667538215704851684756313328014946903991770562961802,-44040715216628851188864749056908751439574938067265430099714829596,57766809670261952017634179551340878491514132248897601⟩,⟨1296164984691891212346868748576013299804210435906177081940976102116,-1076647620736879646296878264504420151154399283322576142325601849481,120817577265313567166372823359077204836296625245087276⟩⟩,
⟨⟨4773955040775936294133329659952113613763660751091479249398132458159,0,276207318510824129750011486130802351902213251764063055⟩,⟨114976563798021304096289855837778756760047328641532486385753691290,-42511494856122090050934692440485122531706369277224524941460039816,55722407826945298146634122875517169268446128716910180⟩,⟨1279698903138677208722070039132123511494384515251870349798998312290,-1096168091163659472193489625840527440741148549420712134974202102664,121989647508766548268924435030642686464141616512534286⟩⟩,
⟨⟨4870266777569932518141940187310454822898763275116182451823079050648,0,276207318510824129750011486130802351902213251764063055⟩,⟨108764608731526609011819087761117962290245904834785785649953427648,-41100375772212293069478927978427005746539013868576008094651111285,53859743468459857578733370911116106522374158880726817⟩,⟨1263904978450880209053678880409349924119929133789183170115363655627,-1114341945825783967466930982480030005838541528871953223874182851532,123094178074758886177211629080665346357047708491647288⟩⟩,
⟨⟨4961369865187911728605441728536437592074730701523751720204737802020,0,276207318510824129750011486130802351902213251764063055⟩,⟨103192252767172617970748524264642306197226668795100348034422215275,-39793728912412829890500481340392266263323796739313160781805878630,52153894334583141338095348320108057476927570734059517⟩,⟨1248727635460110333366550345617394800067006067660746935762530950187,-1131323587316164912174188741465373112854633662035416036558716782886,124138381752665373212590560618603386561403400260953538⟩⟩,
⟨⟨5047798895254837954934940740981913188248237189271111108478791406425,0,276207318510824129750011486130802351902213251764063055⟩,⟨98165155635214459403923465842319090830941730506497248644034077174,-38579945067680049514602962926391133909345277972399322537822065481,50584439359265808645875547895546885937790359225286165⟩,⟨1234118037097312180142505782858388705261004240279004654939295277358,-1147242972212421797989617237721724141334175290133548443921443522456,125128375439576571686574918424841398899040453039822787⟩⟩,
⟨⟨5130010159247926135849798711546297371735064615064596417304747454576,0,276207318510824129750011486130802351902213251764063055⟩,⟨93606706733709640242105527075750156587547986014140620349683295187,-37449081426191781713424368634127575676550676865119487774446668918,49134468610492279365209398991998721070970819475640060⟩,⟨1220033035941698833172395666635697774153098918923777204823343403028,-1162210462003589012322508857428448237979576215049748867335438381565,126069391624271548504886087188340163179259764637953686⟩⟩,
⟨⟨5208396230527408969225101836849757993428851180698124752218235142629,0,276207318510824129750011486130802351902213251764063055⟩,⟨89454040331706338193879398729025321636281069790447647345970173253,-36392576864068418464091684411168982505957694779464596238817963933,47789846406876902191076228416321475235848838527982869⟩,⟨1206434320355597805995032990882220228238202276424728002076708584508,-1176320533463494898600396914282346056637488459099787697143827035560,126965941157510337992011857716435938525291528426699928⟩⟩,
⟨⟨5283297302288066673503617780590336045756657164522180854969881579994,0,276207318510824129750011486130802351902213251764063055⟩,⟨85655080460122888980182099118049971912828879196358896378915799837,-35403021976676886451741555845204183869833849568669013694891855962,46538654604468751913909313486589679273335696519035347⟩,⟨1193287714142113903262685959250704415983689943434389831103918362527,-1189654654955463565047043391510665867735155975950843549544791832909,127821940191585764011346290758782316270783670918198590⟩⟩,
⟨⟨5355010110719643774469583233377540356621966086650774219792573543024,0,276207318510824129750011486130802351902213251764063055⟩,⟨82166317632205355091753569247410099429487085512115981175679629721,-34473972574119110549396809647757736972651682825934166503577457068,45370766283260368549235172670649490657417478728356335⟩,⟨1180562598164472065659105320081739361212322566530782852224315111834,-1202283543343609803863587214054768194058751332599568208305137599591,128640810362239374701433660063364268591288405754193144⟩⟩,
⟨⟨5423795035414193397016576227803803065758372533907817950355508948408,0,276207318510824129750011486130802351902213251764063055⟩,⟨78951114158921719089567228984886105032405261512323086557668508954,-33599797706963837291420469164209318899822387087793311823966301969,44277515264369962346131150391574689951799835695065233⟩,⟨1168231429534720081693245530599722318152436538123225382542629935651,-1214268954485363907436193293481010495043343459820960575131181427288,129425558712393588170706436949663171183972918427145996⟩⟩,
⟨⟨5489881806342948230900507113407345412318311017392980870386071331954,0,276207318510824129750011486130802351902213251764063055⟩,⟨75978396905986445467963481611562254699609348720885028594620337374,-32775555196610139145994683848918177793677454950093095899747853846,43251437037890705930922436177551745488009504968616550⟩,⟨1156269339400417459690314336127646271106195060745345220368258216228,-1225665118024591834784923454077816665030087896448489747165585009248,130178842085802984985571243998448269664210210667990608⟩⟩,
⟨⟨5553474133194093778932062838230479722933121682461458121424923031103,0,276207318510824129750011486130802351902213251764063055⟩,⟨73221637860636071572915627069268078040496206655144773267853619344,-31996889157907671410207800535569241294386498996364066239503217664,42286063583191807784591874137251189850276569623080519⟩,⟨1144653794475255869958973023820488805731460042608501818275738533651,-1236519897766757779497296798489317977925025092587237009813921752745,130903019478728540080743836070033860674409711260418389⟩⟩,
⟨⟨5614753492397637386774389389906993457674431951923594442810275362105,0,276207318510824129750011486130802351902213251764063055⟩,⟨70658051137730056778107208129560950499226904882615155451988663534,-31259945185753193782325057193630875991677060374726575065468256912,41375759336463093276233993472346855865242692825861654⟩,⟨1133364310604216692176704263185734854712730963398674002055584059428,-1246875738086335148096810151029478049402304169140659481026162416538,131600194956174320121077167185379064614070816627243875⟩⟩,
⟨⟨5673882249309622903108526386773247516547377141148078456824208726437,0,276207318510824129750011486130802351902213251764063055⟩,⟨68267954601946806401768011455224237688372594077133895753513335730,-30561299798462873260144727385068128416175510252259001419910570293,40515588912259382189649850550166892200393013940727863⟩,⟨1122382209070558795960184011395200390532812593993854168604750785697,-1256770441863432297620953926775126508591140111630298252385938838925,132272253103548330158357545385093222759477486472628971⟩⟩,
⟨⟨5731006250878999084021673055840062519929188128481268688570306006129,0,276207318510824129750011486130802351902213251764063055⟩,⟨66034258003598460109937144642229076204372647930792815988273514598,-29897901446023601066200762350763564536193346922539376158293972641,39701209573302913880729750252552344411411014213503098⟩,⟨1111690408221224959675376316163155370537779726996844400154093783034,-1266237814570644000871354398325830261044639962769124687883144395665,132920888520227749051969027118333381682190300414301892⟩⟩,
⟨⟨5786256993037320730149467118767223380646487805319900428095900340659,0,276207318510824129750011486130802351902213251764063055⟩,⟨63942049288453811228603035953786671996718100304011163099151539755,-29267020947334320777060192389325911619439711524763702058645572666,38928783165656166599760926290817033999729558176140261⟩,⟨1101273244442646849079196451831913642282368410962424244678404465838,-1275308201124136352250000107530241674386536396343330231664329563363,133547630518164624623145705113962563504381962179437583⟩⟩,
⟨⟨5839753443869353141054484328358886032102481359203248150941948009115,0,331448782212988955700013783356962822282655902116875665⟩,⟨61978257776587353918809996935300715204724531062852642637531376939,-28666209653816292365208013352695854182235147351977942851536658220,45833884193638458349783079172521609114119517179913954⟩,⟨1091116317659454178426888327052537739153078555758989264625099167156,-1284008936151531422815440611797132665758377219033546442508869281379,160984636718371401628667400453205482290943729195919906⟩⟩,
⟨⟨5891603586151568341107708193084503329219219891527159032742256799238,0,331448782212988955700013783356962822282655902116875666⟩,⟨60131378033606191032027048158033217842865720877016526050920095997,-28093263975572449369836041418410945129658673013990400164585263650,44995843256058204735481652052698210067421475779716368⟩,⟨1081206357428087090006166169267801652463414876415456775510881681326,-1292364723844163892882670717662561411370691271755269237265784375072,161689016103670932517436763797876381894604857591650966⟩⟩,
⟨⟨5941905729549806922344226525623890820184157022932128879586522059982,0,331448782212988955700013783356962822282655902116875666⟩,⟨58391242037075612379620947916111251604979718006283888192828668136,-27546195172292927991113822367203836485563184891909359555190539974,44197161185462732619455499207639031676820513408441048⟩,⟨1071531106411126312324862408154186367840527458007498628954961249775,-1300397960154145241704773217777847394361854418542654306993708974522,162371670182876094368537690619297328368858310587148945⟩⟩,
⟨⟨5990749632556990944525404955607696364526069967230680939189401638044,0,331448782212988955700013783356962822282655902116875666⟩,⟨56748830054730260957796388095575122436122469196910442235899465414,-27023203520902527953839628403847356892251090761039925944593744269,43434917074172116160269405736851829262049580994326422⟩,⟨1062079218588016706459587337815017496561994028640182944456149800845,-1308129007484805469607795340871434026824367605865059732196144588071,163033855611486262877338664016666669329487053980669737⟩⟩,
⟨⟨6038217466343803146352837052982232029319259546956832082011468652471,0,331448782212988955700013783356962822282655902116875666⟩,⟨55196112765830562619063253306433272760375719913809192509791639618,-26522656138177730790405982131438914031306113593953036454701690940,42706482085131829337521182051747850727805888106657243⟩,⟨1052840170015456120027063707801252099045946061652489098496887150552,-1315576430003798702951212984762699794607319526143032745488957523053,163676723572646901947787951051040576946326195167417323⟩⟩,
⟨⟨6084384646521690794946167660059695691232457157463140835883804506057,0,331448782212988955700013783356962822282655902116875666⟩,⟨53725918760630734494084707250172135444629666143108352226417240579,-26043067868895344219425431234614745826943209943790171535008121080,42009483118627800584357308912430675026877682439069959⟩,⟨1043804180320196876033521320837810146095571902659507770576377508392,-1322757196134572666061004567413772805609712131913996288161067835073,164301331249148275385941912856304966758417537040477502⟩⟩,
⟨⟨6129320553961782356816338594208214798495226973364401350393127403843,0,331448782212988955700013783356962822282655902116875666⟩,⟨52331822779114897588060488889769944169101071666088620397824585529,-25583084755924654689757054492822021087754596164771720591967329481,41341771839199143106634842677073737456738385077706629⟩,⟨1034962143406943226120653485768956918598804841733941770943889225049,-1329686853546435684347467622049590880849769946808114886990747906819,164908651776949867848388467782310385195527417910193785⟩⟩,
⟨⟨6173089161967107602886548854772487564343737214796924714589114604133,0,331448782212988955700013783356962822282655902116875666⟩,⟨51008050995150761077929438479423897708691826309767747673372442675,-25141469693738303100031771163732706855777126818287290618945055228,40701398154325396724557867533246950771793557763765793⟩,⟨1026305566108756768291167052868929430798603281874070372846800881135,-1336379680986619426130549997551895664525267275727404267845331773453,165499582915262052404888638384750401792985487644067576⟩⟩,
⟨⟨6215749584028708583145837606653690394668733461111760738667181008248,0,331448782212988955700013783356962822282655902116875666⟩,⟨49749400385905188473621788760462783898186429598473137893119511963,-24717089935492197745345293446827403771122664364652947433050418111,40086587409362314360019543848421935959905506048532616⟩,⟨1017826513708049416029685214464252666586979424373472143951867329540,-1342848820520252127167203475871887236072090698344505520955711077981,166074954626828692328274928999997251772186058109935417⟩⟩,
⟨⟨6257356553935522837842892421676371298138105075906555533221938790473,0,331448782212988955700013783356962822282655902116875666⟩,⟨48551169800006066420772885175201437234288138871076064459859133442,-24308906179519922297172920900704499615410568996626689281394877470,39495720699761244807133552804834766374409567576666639⟩,⟨1009517561421558950862789846338529797502547537635318919214003436962,-1349106393121455550107376825022435929741685218000778967491447815862,166635535728794139774387797300329338688922923884933250⟩⟩,
⟨⟨6297960848021796764060695577218074578155560886905246047493137056399,0,331448782212988955700013783356962822282655902116875666⟩,⟨47409100789412761207619622322690913044822445201299642762869417410,-23915963006454865011201931832129199267029682972987707011603934805,38927317810154777530188034330067854211614939870755690⟩,⟨1001371751079509441456277609905020839190909075000371365303277487332,-1355163600057082184754116254716461573588196473122126421374216029463,167182039747652388031826848634336828928555920502048520⟩⟩,
⟨⟨6337609657723694242854354719619475963151617775302519318450657149766,0,331448782212988955700013783356962822282655902116875666⟩,⟨46319326627522525935307618224337186248186922330726038448643908658,-23537380475307189207153445545965639472380805645210956377516712243,38380022376692090024696421128346049740639321159553696⟩,⟨993382552342864785219094042178290395430703807878413914621976321237,-1361030812098128042018698880674064852406045366438964497589882464265,167715130089922277746908907212605972858707272237255228⟩⟩,
⟨⟨6376346919301279597435998702521535199849347452538774382406624744452,0,331448782212988955700013783356962822282655902116875666⟩,⟨45278328220916230795011341963896464335790527049060672744550219765,-23172346717310804008324003635750422390312322858599680883427039458,37852588938815076780473458887754198507935680909273998⟩,⟨985543827897481996458513632979945893073436843723702555362092925540,-1366717648262761258873833890185099046274914339594864021197751745338,168235424622335109720371122595342612301943902534055353⟩⟩,
⟨⟨6414213606503158588444185620484840981781008615278431165669342000531,0,331448782212988955700013783356962822282655902116875666⟩,⟨44282895850396258102714143341011705931111950791431759576266182054,-22820111391501575466073290198259356425281250521261030575453702930,37343871603112527790248665056003771979681728649638792⟩,⟨977849802143488258232587296360560669782346743520504939581304517378,-1372233045523848067333624709232586330114550983557324570307211567046,168743499740655794628486823706583633092934635740693924⟩⟩,
⟨⟨6451247991061937301714514646262113252177153436362830485158271181817,0,331448782212988955700013783356962822282655902116875666⟩,⟨43330095860833630482747951600365257662429800346829900474210016190,-22479979886809086239649947392051330235906136081256439616976012533,36852814087767576549897091151922237174087580195394628⟩,⟨970295032965089989996113410723296728665607686272173247421617385724,-1377585320690878059497348541435610272402112622401340300919303216880,169239893994157624245136312338369367208290729673387518⟩⟩,
⟨⟨6487485875172560735173260978123680883984842987053389732447397819207,0,331448782212988955700013783356962822282655902116875666⟩,⟨42417241568211471684820133271728033321212361262193201150415257354,-22151308172749277155038989184265486832858220568042115093498946100,36378440953585452961588018452375381944408647606670332⟩,⟨962874386222486947124202444881718998379763482384200007141175686360,-1382782225491918685788121806303949669517332595468349274039768077911,169725111322740158755552589644986702872559157545207902⟩⟩,
⟨⟨6522960799493514402680480099049317563042462358491423849980963144847,0,331448782212988955700013783356962822282655902116875666⟩,⟨41541867773377702771172473771551444167913765818112681209472130755,-21833498215240536031644087335043593103566598913606264882130168861,35919849858338057908326913330014166616987644105726191⟩,⟨955583012655401011063829958688795184035184113235241914284574776700,-1387830995728277473658785682424125040403667391465142571139937573007,170199623955329308743001909433455668922133412381341291⟩⟩,
⟨⟨6557704229699790381765921046120489599193990774405751379217373065638,0,331448782212988955700013783356962822282655902116875666⟩,⟨40701708371032197561267473620000718109101526554072832557419774353,-21525993886149633469285104644991672982749410668298667670305106913,35476204696507967751463583792197106379436281847060145⟩,⟨948416326928393679194613305625049918023854768036771881811167137102,-1392738395247064585908319419441548405582551943193502993536620318937,170663875011218250932721611042266085436243147095615459⟩⟩,
⟨⟨6591745724188064025227473093475580272178868805748467580543898550231,0,331448782212988955700013783356962822282655902116875666⟩,⟨39894676623770757268965709951967778869113682421125827753672152796,-21228277305323856286699714779414527989522519933109892222967321978,35046729507496062056236764548343256657627637896684402⟩,⟨941369988582826383597301015105548274628183973664850742956824913533,-1397510755370163060128091655801754687737250516301084325099040512441,171118280840149523987407049262871150401942775608622550⟩⟩,
⟨⟨6625113085173968183937935640581728574446785516871464290342951459913,0,331448782212988955700013783356962822282655902116875666⟩,⟨39118847738044681927558926422796783197814936117979686359268975785,-20939865562419344977332906853734551364536525165383152081558152728,34630703052796677531271360703760999901696835670094290⟩,⟨934439884689987082423359273708946407665119595913255011639734079044,-1402154010328493858211032459458295871815109225835798350009179909582,171563233132003517957742934351792721331220775478119179⟩⟩,
⟨⟨6657832495116818859111403979079122618738807289233630500574460933777,0,331448782212988955700013783356962822282655902116875666⟩,⟨38372443434397832974408276243199854664633252846591545276072277773,-20660307773067008970588781643633598202760112571972585520040143222,34227453977196723605629013070696414130298563404522429⟩,⟨927622114025365718005700437296092899119482778594457725997421228126,-1406673729174902099582009949189761755358243656836266135652358309350,171999100822786068692643936262576437030798008809289295⟩⟩,
⟨⟨6689928640149031996716851139702219065073311350162583066455311386934,0,331448782212988955700013783356962822282655902116875666⟩,⟨37653818250477107139582669761678341752623032207600580165359592010,-20389182430049701323353472723862511209943333880991098599220926017,33836356481244127909111140386041351696376620606975935⟩,⟨920912972605971101101836815800275036233651567908834565992229005609,-1411075144585060124967798938838551670068844294915979785659182630079,172426231820067901643257034128329466776599209611264124⟩⟩,
⟨⟨6721424821967964407142959703902256929353617954302107751613312632926,0,331448782212988955700013783356962822282655902116875666⟩,⟨36961447353802749664403269855589842958275528045507852335231261587,-20126095015380100775070418380954564831457921672100709787629953533,33456826442476979025832698649795332015103663393696052⟩,⟨914308940451490199420570998672402720151740278326425613894631283584,-1415363178901509986819266644816234065923665427002570987681637196748,172844954568015347595441351515128019224206699707195669⟩⟩,
⟨⟨6752343059460635037346359468044231530445810638691462323325855956595,0,331448782212988955700013783356962822282655902116875666⟩,⟨36293915673514116593697170690201404085477045708041789278065703953,-19870675843617729886362914101447104833999593504652725043807066386,33088317931547289411912825216376599279548394848637821⟩,⟨907806669446452987401034533749136506175208954847031293224564467618,-1419542467729744553236104238067822684308106230379461360737960844663,173255579469578525902636250553981902438224811319373524⟩⟩,
⟨⟨6782704181171508014985286255578770664094928223764244072998664963928,0,331448782212988955700013783356962822282655902116875666⟩,⟨35649908187386400618121497058853898554903933997883997041484366973,-19622578110569026946581696902889390323552035493497056999684182368,32730320076687565769195702180165372182594360421968417⟩,⟨901402972194761762157581482749909204856737047365787201680873762390,-1423617381355736317243731899685126325428708974011770008828566129355,173658400181199032459291474927028063357613216635970703⟩⟩,
⟨⟨6812527909585943605664063122231867703941585406592584298882925928241,0,331448782212988955700013783356962822282655902116875666⟩,⟨35028201223242977135186932206666122889451341277802791808322258805,-19381476124778229775691749784687513869491889852078808860555906618,32382354236178272695983634139526301633787490917627049⟩,⟨895094811770291002712112755732694923471242568705101461110462953188,-1427592044220484487230420701891895876895957193088413121981975528347,174053694793505568013146957248678643809520816783265237⟩⟩,
⟨⟨6841832938083493531319423252445024722967873412988728087012598328260,0,331448782212988955700013783356962822282655902116875666⟩,⟨34427654653195361410837549011326595824381083989295421610864462372,-19147063702023416467965922466189203153627151254673281077401029502,32043971443762764452897662775147908848126122742142303⟩,⟨888879292278029284692263979556591364081072369013684143857839490501,-1431470352658071715422047864644414995902991122473425130560876203149,174441726909834516022458598649532165824571966759488241⟩⟩,
⟨⟨6870637001312986736206511932249544601775802793912036317283020128156,0,331448782212988955700013783356962822282655902116875666⟩,⟨33847204875522016002943034972264457614133934760257781732821586377,-18919052705451535596895585226336058761485125535178298431418139172,31714750096473391262689567847486411078277498859151839⟩,⟨882753650149643147949918613156785685351926722079267833607012075680,-1435255991078663237253525528744778067429869970478069014467186784318,174822746633003080351593616780936764753977838545223016⟩⟩,
⟨⟨6898956939652869712232569921511839726349684400321918318758695607952,0,331448782212988955700013783356962822282655902116875666⟩,⟨33285858492933821331161551188904802221639798983215995202416425388,-18697171716077139040853818727241973257795329400167236683982592622,31394293858201777332688826911639864936963635571814222⟩,⟨876715246105583897737185018151826795433612800655252195819793498215,-1438952446756229632160017501881809721374791491635585196094582611392,175196991469541791759909973029809275708289256717911097⟩⟩,
⟨⟨6926808758343486188620435539014071010985468466513682994631813197065,0,331448782212988955700013783356962822282655902116875666⟩,⟨32742686607866231240805496148669102337371608310923640224377578226,-18481164820180717246360648894306550930602266989714700679940443876,31082229755669750584156339745681511786783360673828573⟩,⟨870761557723092795736411776641626452945104832613922767686690665115,-1442563023362018436477188776702767134239919420357806276805046278251,175564687159533059990760141375480634497552408582489740⟩⟩,
⟨⟨6954207681811191358360363984439000587066984077160550058284289942482,0,331448782212988955700013783356962822282655902116875666⟩,⟨32216819665613968930498150253664840015632607304077730169755030877,-18270790501715048077505870325620135740712952346779575553801753447,30778206446319651741744445386045402667640811862356898⟩,⟨864890172555824427994806352379142091611642514920952605439010769167,-1446090853368511788278040864309065233724186744766132084675007098976,175926048439279578503510008247179552416726529827406581⟩⟩,
⟨⟨6981168203645957011009987128269128177107493975427265195437796506596,0,331448782212988955700013783356962822282655902116875666⟩,⟨31707442784854578693334438534774991355632377336827764274683644705,-18065820629196300176966146977126544978717879803081718787951740914,30481892640114093948229906181021810187126591996235234⟩,⟨859098781756418414766686619642325644882261484767665696601760742821,-1449538909434428454980980946948745595079249631452834410880603963447,176281279743221103750352291166787162981075223375175480⟩⟩,
⟨⟨7007704132643223769265381194030663238522977631043897781130337610938,0,386690245915153781650016080583123292663098552469688276⟩,⟨31213791522616886660142579588917234127389273876453757591607644338,-17866039527749864787454177263278055191241291076369683060086388119,35225138269271580886261508152735201841888411045339508⟩,⟨853385174158305239297862747757928779317948436545516543794105563131,-1452910014868957206823103523201581391822846897226173464517851308335,206069005159283727789383959239091769950791819201114613⟩⟩,
⟨⟨7033828635276172411562155091506502417405630341370030059804754600044,0,386690245915153781650016080583123292663098552469688277⟩,⟨30735148027226229488108447814308315461448011217208728830915128798,-17671243128023602875542478394607100339766614829657917140721583320,34896353476417806305219726123683026089042914067141164⟩,⟨847747230777417366851216739793220882759990023714156459735968634403,-1456206853262590121161495167050406038670358924271345894030841941169,206469809564048478587722825457034477511994184740713361⟩⟩,
⟨⟨7059554274925438969318605058756280535639716163367808662930646401061,0,386690245915153781650016080583123292663098552469688277⟩,⟨30270837538356222133944630435119341210930155280994397764619033121,-17481238184594310067540251821328614281504333232042354718918255296,34575527863529518291601300478725865866807754434272360⟩,⟨842182919698367239453550749965782330223311232992948194220417925845,-1459431977362442176733012723656368386331563882126684097341413785637,206864112998792983667714064467579273459221166657915143⟩⟩,
⟨⟨7084893048158886725481723753678576321822242988761207769536359148141,0,386690245915153781650016080583123292663098552469688277⟩,⟨29820225198166563984396225673997660549145211377680575050662090822,-17295841557294156440734498160051376655318778602211205725970620298,34262353078353251901956923351927373499039376649788594⟩,⟨836690291313103989145007029945574229679458699811003946012010800176,-1462587817261619200421598980251299270684612723338751125202538270155,207252112885302088226222519975728302363413656157531460⟩⟩,
⟨⟨7109856418323677550555123391295668026604653294772778509774911661805,0,386690245915153781650016080583123292663098552469688277⟩,⟨29382713141718543879999415035965377332423264788267160068012793870,-17114879549588231335513477124548878798570289942793254250801134397,33956537072566981134321874819328742002597634688901867⟩,⟨831267473883139177759345956104234978157321354480427238674810141450,-1465676687964865920423409328181351678063508814724263904503498762154,207633997867763234571944597806530134267728259820852428⟩⟩,
⟨⟨7134455346686096673597148222095154034898042734247673399900596398182,0,386690245915153781650016080583123292663098552469688277⟩,⟨28957737838525088895797043447131654247907400198959181755430995184,-16938187298754403504548172700781593882929676259842489181664313146,33657803015791324983325927733725324039183904277859746⟩,⟨825912669399168381808251080352836231954031950773751638624416110517,-1468700796386266826705128058676956590072228806738420049042672442833,208009948324028170759062326642903213641027729267810158⟩⟩,
⟨⟨7158700321330861572736301821279473570946566239071330569377791239867,0,386690245915153781650016080583123292663098552469688277⟩,⟨28544767660289129631397892160488217622210521584957150332314094114,-16765608213163945994219144043558932139007653189050813830842734760,33365888296433767512492978934807889721525520564914400⟩,⟨820624149714362886578745889730599883138944956359523880750167613481,-1471662247829063984699371365208690215862418108582465008710108256387,208380136840226122459593074466006001459515398265540454⟩⟩,
⟨⟨7182601384010620582534236236323120812411141101271948029552324923688,0,386690245915153781650016080583123292663098552469688277⟩,⟨28143300652677882497586779186706002107393432066887824016579934956,-16596993452445010408495049198115878415507169513018413501641141447,33080543601296160689893591261592099522944546964861618⟩,⟨815400252929793222780740360369527174837650519586292890396389586825,-1474563051992604233181718949269768257864607806602837758388546023404,208744728651834945904624493751626126016531675184728538⟩⟩,
⟨⟨7206168155117673774563733918654009235739755818797481712199858254294,0,386690245915153781650016080583123292663098552469688277⟩,⟨27752862491427197587993499374522609396495211620849969514699536659,-16432201446739237651521545220867617268042063110226705900230421511,32801532066727556971367995733935998467895588950880334⟩,⟨810239380012405770834427558468281498375739479552265887254427898486,-1477405128546948942149052748122736049979948737774674929047739955829,209103882054013896042849405066200146595308132143437474⟩⟩,
⟨⟨7229409856933336411687077958903034317165054273706033562915297641918,0,386690245915153781650016080583123292663098552469688277⟩,⟨27373004605216704543499362458123769936601519621470415378679804805,-16271097451641543352195564605881505455282864437147714493601691985,32528628494855834815391540149203606420904348001800742⟩,⟨805139991627731464690062762704258020361546193144898423057989394819,-1480190312311700992627204792463713458804731276034002134292239584881,209457748783732045688890764397543397593584862211676468⟩⟩,
⟨⟨7252335335295561423157064525731472897652953429303790466072194107880,0,386690245915153781650016080583123292663098552469688277⟩,⟨27003302449643437654747791018080745639705342700933156735719260855,-16113553135750445711621085051647646736320594147078488067771060493,32261618629095658464967359550214000067861105005555956⟩,⟨800100605171084853353990774017627847034822386890686938042076599487,-1482920358072063896308079512336297330000671539998674175715424629472,209806474375986018833247414993329449868758919785883248⟩⟩,
⟨⟨7274953079812223397119796568035232630091238307516774352170279704458,0,386690245915153781650016080583123292663098552469688277⟩,⟨26643353918283377591116280141612406647899580196905210155626779630,-15959446198056424665559864415531181243264789682738518236977188214,32000298483718235885625669947164298134089450177553341⟩,⟨795119791982432620237074298132907780328131223118896419060727548559,-1485596945061993419719340266414696123696632446147771795204911803389,210150198496186037735650453895455988489279895539419131⟩⟩,
⟨⟨7297271242735652985027235459879992004915723245205050980581517005666,0,386690245915153781650016080583123292663098552469688277⟩,⟨26292777878296391297575447045713796380832954727794006429408022764,-15808660012663229906535036831368030790006446075205622933695839854,31744473722789727849766744310727245602063933668506453⟩,⟨790196174731390804079121378189653955175862940897037367911215529198,-1488221681141486296653789520848966406169711501147440265766112990549,210489055250597276214231098964651273769598571100043329⟩⟩,
⟨⟨7319297656603432587026463590320173356946013321338860550747016145540,0,386690245915153781650016080583123292663098552469688277⟩,⟨25951212819325672721946484390644362211806649870542993083001190539,-15661083298575710686554694662595433954888548097988360349102685746,31493959084248313828457794212511560692435519372917382⟩,⟨785328424959964925759684099073063509578875874915771522601579084784,-1490796106692533308214484177879052803286433958743511564547126311853,210823173476551505503054260717572924611003317655536433⟩⟩,
⟨⟨7341039850740978231097445720444264770764233486637574344777504205956,0,386690245915153781650016080583123292663098552469688277⟩,⟨25618315605589724392956706301986822002990293642350321262205035960,-15516609812501030053992973848072099308988154431880514422349777822,31248577845302005660041845473004109318311793711861098⟩,⟨780515260771690637060076020546727875252776859663561248876547926698,-1493321698256010133691309544974581977914370559515267861094090320332,211152677013989700328862248051224348075083002198489051⟩⟩,
⟨⟨7362505066712913448195090981032090759616712774397102297652608431459,0,386690245915153781650016080583123292663098552469688277⟩,⟨25293760322081899880406665954927067969673602960330170841816760083,-15375138062801018389574102273933271338650093109509156384382402156,31008161325696524725998995849249426593235417093433665⟩,⟨775755444656776371840487751066524680198560601796008494227841329122,-1495799871929758385445413947905786888522786056433909019371631652446,211477684959757621267318477094642502133388698337903464⟩⟩,
⟨⟨7383700272802579211356734472325467601089229732952410368855570610071,0,386690245915153781650016080583123292663098552469688277⟩,⟨24977237206695713354401948156672799176727571768846647254413457219,-15236571042904505607431822601884864324305693169774437500766628750,30772548425730306731055530268565401343511896726552385⟩,⟨771047781443704378559808761055611612635036177564169229308294120701,-1498231986546294472749274175508220348451665892145028459882182986657,211798311905951637970010306467621574998688368333530723⟩⟩,
⟨⟨7404632177592123779862086643158724094939735402741103885788425835354,0,386690245915153781650016080583123292663098552469688277⟩,⟨24668451660897493485799317981279630160685726586482688408547470705,-15100815982642011742518139168621603758517687474065686933068475855,30541585196186649510014483429211191907690539941529731⟩,⟨766391116368521789865707160602543191730832130172421374360236603266,-1500619346646952072562093714629997878932149181202952432451986280684,212114668163499658201090815926726522772002754454959436⟩⟩,
⟨⟨7425307242709393466053789287348148504558601347747205163410328392296,0,386690245915153781650016080583123292663098552469688277⟩,⟨24367123332283626951867948091521331387538954464872697699689724047,-14967784116103153558484094786555599469530940394153128151937502124,30315124437615247865889372145830574902749721279911616⟩,⟨761784333253757304702010034158765563109346231061287147540715819144,-1502963205267794587778877946106253779488294152979121956582448554391,212426859972060620772312834514671236347371258037508776⟩⟩,
⟨⟨7445731694802226014208672282671382551760984881222055402102389279260,0,386690245915153781650016080583123292663098552469688277⟩,⟨24072985262998116168972689339030201559004752909197307756969554520,-14837390464741278033365002456968455311412345732379833335623911538,30093025326630419118763469140964282415790653857166442⟩,⟨757226352789538941742937669281888178021613189493891144526367834185,-1505264766551309114361178177709648144929706759058290995688458110514,212734989697234401542996245079929889559949444602671806⟩⟩,
⟨⟨7465911536795667392271592442889851784576057158745895677681526658222,0,386690245915153781650016080583123292663098552469688277⟩,⟨23785783098556610364946857743109687481556018277341873533287500295,-14709553634561688359521387932704567101992552265184574174657488763,29875153067104319085866891454485735815345903809083060⟩,⟨752716130910070664214143230293105675995789639457077119278939856736,-1507525188196697355133604206830320674964847617233690767625399899788,213039156015991118374692332270445378493245605949790363⟩⟩,
⟨⟨7485852558483032992646476644764904070591593052486901157297375952382,0,386690245915153781650016080583123292663098552469688277⟩,⟨23505274352133424639029414487498651454437132565993759427228938052,-14584195626330726983437533312012645415867655365397135033119359423,29661378564323098567765088268026511109102466534107237⟩,⟨748252657259156244684707522526523303113040965721596185661604001758,-1509745583760497730906700822814223842422973664964442862886227511139,213339454091153775109978212080582149097694912357337477⟩⟩,
⟨⟨7505560346497564871065251585291253169572114047143168948639046751589,0,386690245915153781650016080583123292663098552469688277⟩,⟨23231227719825289913694715948851157058976610813735864053638211061,-14461241657834105964806904127930352977564979607923922554195579269,29451578120344637964524791495387852942680930261627287⟩,⟨743834953738942666866176081963469266740486730480702657113701576799,-1511927024818294409372386690272914731368855830975627658372628991711,213635975735700136274679616578956664342680054730752238⟩⟩,
⟨⟨7525040293707652932158223216083396550007899023836910562055438025065,0,386690245915153781650016080583123292663098552469688277⟩,⟨22963422442815754399070361158435908608198499820385057110129159109,-14340619997295271066141161011559647520051980359978356477590592237,29245633148950314893310823579473135839560548593291995⟩,⟨739462073136497222311570794125771037781659777645073426738520707680,-1514070542997382288498543821755483663719551471678013176383022336822,213928809567587947748591902911211550769482655685653205⟩⟩,
⟨⟨7544297608075150225646895568193312406269843724379424012595014346275,0,386690245915153781650016080583123292663098552469688277⟩,⟨22701647712732604968280367978319983945230107947763094752620816251,-14222261807139174486198536611640112893333396227467739072851428181,29043429908722047039489334053405970810123610717187882⟩,⟨735133097823236332082310748241271911289700400183968378381593603074,-1516177131889452571490564538342524381363807960988448755454052816496,214218041155751471212507525364066376313559255652182649⟩⟩,
⟨⟨7563337321013185560154872303908518206007817438503431863788080899886,0,386690245915153781650016080583123292663098552469688277⟩,⟨22445702116822060662480153487821145111900743509475607847955648720,-14106100997354427794289989974343459839974302226251589055193857094,28844859252901231136849497980065979475357153385107839⟩,⟨730847138522593650348844539106558821518100247630003281025393251265,-1518247748851632983888035971552658746331426126772593524439458642724,214503753157866211258600811096808561388934651883383357⟩⟩,
⟨⟨7582164295277029216655082486156618188201504887119080795857731602354,0,386690245915153781650016080583123292663098552469688277⟩,⟨22195393119861908681625924482666959274990537368725029927193009446,-13992074087768134191238688620944312475857384768350641954172880339,28649816394799599166706551551991017799777130713158905⟩,⟨726603333141653447084816430399510266213540743856451390284734375199,-1520283316703552395337774971827386894754158517930305891076521760287,214786025450432176676215026804376014054571875120298718⟩⟩,
⟨⟨7600783232418971848805292565935149868388627357139719215324256828307,0,386690245915153781650016080583123292663098552469688277⟩,⟨21950536580004810783551301004474111126820129519378048941548678689,-13880120078603398974550349369085739653910167252671120688689780189,28458200687634698203749949914685682671142321229139412⟩,⟨722400845662785538551470679326031113987910525524887985499313092754,-1522284725327494943317858466679119289527290212655671503731529586663,215064935251683580458229576888778285847732903957913359⟩⟩,
⟨⟨7619198679835807929925411511933890458597649708203480115346660783640,0,386690245915153781650016080583123292663098552469688277⟩,⟨21710956295985881014479333863355505145101496810911331525413577568,-13770180328740158699122734114826999260133660434500048686695525111,28269915417755788829701711955761963620585968044331764⟩,⟨718238865091602753461145634787507150261131951468349999967479083119,-1524252833178157775093519784402990117898393727408941021551650338071,215340557237794144519586766472111036935434396330802097⟩⟩,
⟨⟨7637415037435351260574681393546735450720357472168286584522187345243,0,386690245915153781650016080583123292663098552469688277⟩,⟨21476483583348126161535265025138005683277266714424696396650992877,-13662198441146059743400917231393262086625278392578699100669571595,28084867610310439257643507580153335485401236554704074⟩,⟨714116604457823438149941625133636119399905681840912835809703290929,-1526188468708023937752265605290733222708404149497846273361477520553,215612963652811776301905162302628578491037114928967942⟩⟩,
⟨⟨7655436563946431363384157843795458090405339258894039362635787421030,0,386690245915153781650016080583123292663098552469688277⟩,⟨21246956877537923853806733814268973603889157845541745695692616946,-13556120154986107143318288478015330384244528486947757938242464962,27902967846478847125120357394959410430839013169623444⟩,⟨710033299865861926525568347310085217602678388744634671309777900843,-1528092431713903036343889822092119424580175014072636635914405602203,215882224412724004916703737979298561062187355854152779⟩⟩,
⟨⟨7673267382895008427118279757793650692165084753428825725093891845382,0,386690245915153781650016080583123292663098552469688277⟩,⟨21022221361902580074299433298436995659600973039067637608089376857,-13451893243958097114616128336923982430062564354186079720448660284,27724130091472729121388264671232035628416809935568436⟩,⟨705988209592191129151615954965223768929068975425985483697126249287,-1529965494609772833600555963752982046089985152954141959269914366264,216148407204025917615678773337486247174043659408937294⟩⟩,
⟨⟨7690911488267385030891376964721094769462958630332073480169352746670,0,386690245915153781650016080583123292663098552469688277⟩,⟨20802128618785098364014327613293305172540900006887655976562200063,-13349467420435800986445978484981738950518989598860962024981039429,27548271532559174797013545712989708782787985225225601⟩,⟨701980613226725141298365204418346033713694570758694296771829786054,-1531808403630671214047671473194832866775410677086811734026393769186,216411577577135166450483318134452401764436502696431505⟩⟩,
⟨⟨7708372749879971029397788293719655408893602824778414393067816751409,0,386690245915153781650016080583123292663098552469688277⟩,⟨20586536302059328516888496042353649911298010460254093587697534844,-13248794245033805523134278088700976445499940847580284707326369474,27375312426427783742563010611669707124056136986619160⟩,⟨698009810855657574792948076446207930556991635910524302296555506790,-1533621879972036507806862839621904192028597121246208543874547441498,216671799034973689797096670394059935429017806760644926⟩⟩,
⟨⟨7725654918473661009976817911792266805614487046246401009405762667461,0,386690245915153781650016080583123292663098552469688277⟩,⟨20375307829583172041565862584410339252495645746493563183896919837,-13149827041237122273201405345242820113077939243614067027139658188,27205175955272246579467573012062726446409281228562877⟩,⟨694075122283364575653060664997929574546210245566242204408804676726,-1535406620868572042023575041046389837056396485465264464507129983726,216929133117012907308701039189472207406708416898649842⟩⟩,
⟨⟨7742761630549600230940133145096883285475831527219395306223893339066,0,386690245915153781650016080583123292663098552469688277⟩,⟨20168312094169864928586748151929738817271212541063061886741057225,-13052520814765414199797450974263235390635113788735725823209325608,27037788091005782566069004379606176443321765311557879⟩,⟨690175886291141457279546991755873500485948191312863685277581635831,-1537163300616415247906673295262879536663410938752486572852897651587,217183639479058114080125341233145713427024503412614938⟩⟩,
⟨⟨7759696412961934653438369959147357478599365077589117210732288152054,0,386690245915153781650016080583123292663098552469688277⟩,⟨19965423191788746212302669433356992615495445128900854903216979699,-12956832177366182417106655195336518120860405533666196427911254723,26873077467073950548203740038853978862721957178228761⟩,⟨686311459930689695875196809713592843166250117191749143153554078141,-1538892571542120261799442148170391400384296132970601645954622115030,217435375969028453221677299453423058666099623561267122⟩⟩,
⟨⟨7776462687282054343265711582608816506467831562462907503647444285105,0,386690245915153781650016080583123292663098552469688277⟩,⟨19766520165808433056240572573828500323660469939214301503755962423,-12862719274753716805063914704521990513529321846712991284866269779,26710975257368699714619977342436734747961970339763976⟩,⟨682481217850407731673143088197514153227746143158334310892852086821,-1540595064921713527675743191033694814440026898455970111378282154822,217684398698971035096130822406544318263194161424028275⟩⟩,
⟨⟨7793063773947838812148832506253505780867281788712113920531341061736,0,386690245915153781650016080583123292663098552469688277⟩,⟨19571486766187923301082129681062010367709443282193347135510497741,-12770141718431228048154509539265169249802998282478193137869668297,26551415061784475423799546702404112232284690151736673⟩,⟨678684551652665530968564953112379676913022241302820822232913963250,-1542271391852852462520266092968826297343745482484839036119758649125,217930762113531360404070620757013953822991811969367387⟩⟩,
⟨⟨7809502896210490270969446840548115772153900658726882073880311956832,0,386690245915153781650016080583123292663098552469688277⟩,⟨19380211222605695809602778244099540912586681023801025820607302597,-12679060521152513014320629243532135290834243669569459986908995969,26394332797991060167652642064794421245843201295594096⟩,⟨674920869280360037718201192382232776967918460800449938413442052996,-1543922144082906006477856022040498293543325732218521650402551841826,218174519055087070550366406009680129431658218279409915⟩⟩,
⟨⟨7825783183890689487322300844750899825159303561074280130762850535600,0,386690245915153781650016080583123292663098552469688277⟩,⟨19192586030594148042886441586451953583723495720465337268863129897,-12589438035796911477611301012961816193553914467616634618799014003,26239666599028895147837724084326003638152770656219219⟩,⟨671189594431157249626134180997393556708305878409348850005281928301,-1545547894795581241539968328312684922017034233141026651274437287746,218415720825738081535779687184689783987962569838227137⟩⟩,
⟨⟨7841907676955022834184358655060184283907566585463520779920930463792,0,386690245915153781650016080583123292663098552469688277⟩,⟨19008507749817389256000976682763002050561349700652777051421981592,-12501237897447326253070059324051897344119816922116779540664034455,26087356716361149850651573738900356239054110848275766⟩,⟨667490165997927392152037201502851402385709046320581159851033277561,-1547149199358540776322607113612505908492200379662998188049533315870,218654417246333256807778588784207346773052334923904629⟩⟩,
⟨⟨7857879328922902624927748005373996271493807622003232696643700988757,0,386690245915153781650016080583123292663098552469688277⟩,⟨18827876813695115348821723729635633120510428802332162095955479049,-12414424968475823836765524878446370470702460146591277692161450279,25937345428043015718890197583297597221858408508522487⟩,⟨663822037533973171653393304255147365115873223270982571573063697116,-1548726596034289949619158142708883813465680995633234580131519302220,218890656712701849357717584723970188223954721146044849⟩⟩,
⟨⟨7873701010113530914252173658322245897537924797394651437743697633450,0,386690245915153781650016080583123292663098552469688277⟩,⟨18650597349634583244047556996258257449140980852589630562542086483,-12328965286454919734281516628951907152200985085225053472973034316,25789576951692803023796617653796365110761737630878347⟩,⟨660184676741737945920716130479290056481241470579610589956158375015,-1550280606656459915817986541492988549779525453683108859181092755368,219124486249246911645554904212970754640961071255087118⟩⟩,
⟨⟨7889375510741835035353856569574034135774114226142757381801702234749,0,386690245915153781650016080583123292663098552469688277⟩,⟨18476577009187077850160482187979352023625651974843178868698667137,-12244826014725182290542221207436510588979959379678801149400583275,25643997361971604464996546586129721333204977650359934⟩,⟨656577564983761385366388941847459660035199141458804346813602197154,-1551811737273471266522411065441523937876012928292773292752198855984,219355951560047659073242429569543010170758816733892957⟩⟩,
⟨⟨7904905543871727092484886306475524478458807140411180254588668854836,0,386690245915153781650016080583123292663098552469688277⟩,⟨18305726807495172204849281757840260251353424372690791293017499484,-12161975395461351945121454534033359797191906862594854244088616163,25500554512298723803722645632795109393499951191349627⟩,⟨653000196814725293393359299842978189620608164689457639087956275565,-1553320478761432040562043569698361275138619886905157021352722078573,219585097077608310974843454355856654670909920862194117⟩⟩,
⟨⟨7920293748234505665557256333716008736866306910532111953514245558418,0,386690245915153781650016080583123292663098552469688277⟩,⟨18137960971442925578900033497447226725638142503100465080223893167,-12080382705089851821865966482737980771942375248168385578402828730,25359197960548905620619290916735466499037815830950768⟩,⟨649452079533502150379473560041747471018962005043827818701483050025,-1554807307408002894833117005965261813803199566999450837728258915212,219811966009382160875507974249964945901957567581442252⟩⟩,
⟨⟨7935542690919722681329763543927631378685126418180667110173741816003,0,386690245915153781650016080583123292663098552469688277⟩,⟨17973196795963309552223381415025592993026869996304814743508717665,-12000018211920435131930184403731413510742637633134543017510508035,25219878898494781164299882069022460548001237289765447⟩,⟨645932732754184044697626437973573510607680734676039109252255634923,-1556272685468850047822752304475244141905120067753279829170095123600,220036600382191489079605585993365791392112964826725439⟩⟩,
⟨⟨7950654869945378643196183121250547870515424495604893703187054565751,0,386690245915153781650016080583123292663098552469688277⟩,⟨17811354507995927116079345612692115695701028476952480550227074560,-11920853135863842833665841356462782994830500205807807925217924161,25082550084773990234747931165171071055815515798523451⟩,⟨642441687995130324304872489900497241983402913656770420867118295082,-1557717061698202635936837207151548800198231140793598930597321688179,220259041084656374477568765130552144325332051776537918⟩⟩,
⟨⟨7965632716713882345306812623675904439872613436853744942313357322052,0,386690245915153781650016080583123292663098552469688277⟩,⟨17652357137623791604605003082697003118989164083137904103741836659,-11842859610115792947531795377956222568171260759485229515483351492,24947165781175263415823362080500601634184238900470010⟩,⟨638978488285128880559467969568067636573589314629997939528907519857,-1559140871854934675247199479172437196682018165872061635253581578267,220479327907738442329818390932373162185479474256555040⟩⟩,
⟨⟨7980478598359814233874959987903644910362081678433233929071315530064,0,386690245915153781650016080583123292663098552469688277⟩,⟨17496130395950829083876661959280018791220674051530394934391664798,-11766010644695446870350246830552234862447907117712310582698242625,24813681692051455490798193093683328504132352000740802⟩,⟨635542687785818770661833308672379106519635664339071229872642461172,-1560544539185502292656274280479802527385175882748244411021346559380,220697499583499058297478815181799409652728052498584230⟩⟩,
⟨⟨7995194819995163352681968133658199542795328237803922267570152578585,0,386690245915153781650016080583123292663098552469688277⟩,⟨17342602559312102535709463810706314204767572559410016568419296531,-11690280091733748927685431038299663614772862083137240173639624572,24682054906680202831532084543107330140284409147158001⟩,⟨632133851429571179370686505386670213501723054653444662999735407445,-1561928474884983728919510334644394756064674778762087473875351184783,220913593822165407439505744359673753864271669592731749⟩⟩,
⟨⟨8009783626857364159530320118116801929388369684829377717200987930083,0,386690245915153781650016080583123292663098552469688277⟩,⟨17191704359436748646128735482709543766921035832660444813745524566,-11615642612413759651114418278774505058198999745255165192933297581,24552243844404619710305751692912846245446521736752073⟩,⟨628751554572071773971626390506259143197208361811125729553588408109,-1563293078537392318007770842524406817074087623915305514392072286262,221127647347592244922726212667587905814320656672246600⟩⟩,
⟨⟨8024247206365139449782531998651170426596960968348919295763196690867,0,386690245915153781650016080583123292663098552469688277⟩,⟨17043368879209467539270865972548463628128483843814398133514628618,-11542073645471343163192874308916970734704606200400282738038957580,24424208202397327930230697618346391037148109345412986⟩,⟨625395382658890557176816330402830010334986882995923007854770299324,-1564638738536360753226762023206257391652968143000558483375644135860,221339695931201840461060864656607604834063381786234547⟩⟩,
⟨⟨8038587690086857364417408797921321808196299065752685947471409729979,0,386690245915153781650016080583123292663098552469688277⟩,⟨16897531453700293180318094363697008624839956887780016393265211323,-11469549377170363175606021715617820887442825089737147062774878701,24297908905901201069083774446472296912724800694429787⟩,⟨622064930905365589668452980910813447036825941304551169550718121326,-1565965832487228040243788747253412647864747776200956450783683370434,221549774424479731423657224981282533702591755823222570⟩⟩,
⟨⟨8052807155625832338051151128950530939232057907249358339050153869441,0,386690245915153781650016080583123292663098552469688277⟩,⟨16754129576154461557708973217495084709455194780679890648639217590,-11398046712671925672113424633546135070562120706993985465963332508,24173308060809562897461536425898293383955829194630665⟩,⟨618759803989164638691955197141074716228611140641321225100581426989,-1567274727591498226506136514516880727208487273303700607672763908898,221757916790099323030314969752477817071431384835829571⟩⟩,
⟨⟨8066907628426740340443466787183616932770180672162567948947085209775,0,386690245915153781650016080583123292663098552469688277⟩,⟨16613102808654634312574845552344982169976801424471987051976528192,-11327543248722211530112591575584993781714388159231180863406833624,24050368908457267435885021375826149179343971966993396⟩,⟨615479615754924096704546230822144580760651335253953369963780566792,-1568565781014581933829110904909800755731308172368323700552835914709,221964156131744103249962118903848219129197972841129569⟩⟩,
⟨⟨8080891083507076492345601103253824673196284058116776744903835617211,0,386690245915153781650016080583123292663098552469688277⟩,⟨16474392697186662875164694908759150170363649162775385313143972989,-11258017247588098546915388560827043964658054046943673840061035612,23929055782502158824019318536650615468180784177038846⟩,⟨612223988930397575162657332119650752575210331433553821755392995540,-1569839340237677584096899432274502770722173185136392106577043647668,222168524722692252153629292967313883548565037710342174⟩⟩,
⟨⟨8094759447117356816831332404685848217405964738354332624820202798888,0,386690245915153781650016080583123292663098552469688277⟩,⟨16337942690857615875812228468996011336278149670596253964142860252,-11189447612174106490982356501601882002248046182447746161558450518,23809334067783911237323388146652310238835209708508622⟩,⟨608992554853577570253917892504665768064692697045513772678928304779,-1571095743394598701815684809261775243993310112034174960673225940445,222371054033224699637325015177740586745741276742875931⟩⟩,
⟨⟨8108514598333554348362516621738475348363538389051381213668215117369,0,386690245915153781650016080583123292663098552469688277⟩,⟨16203698065031053106258795175980647983525491856479666650003396510,-11121813862258235534986655916005241159570166299993518683513450917,23691170161054226868221091376008825987758877017069684⟩,⟨605784953210282664659542989516162738829686463841858219230120651301,-1572335319594306530856439106382665954579599834527746320407347550980,222571774756914202415231522665454113992479302195681793⟩⟩,
⟨⟨8122158370585061986571260850110777793487480349001199688472679544305,0,386690245915153781650016080583123292663098552469688277⟩,⟨16071605848159615163096245472457893350068596978621792620148540068,-11055096111788030323984210096886827924220880989409111072356020341,23574531433478864064709436452410731188754391377441270⟩,⟨602600831781730005974688096293049492271155933599686983653273796464,-1573558389229863167507918011856044117736612590173192684409551114128,222770716835849753334048218381866176331960862698656039⟩⟩,
⟨⟨8135692553121289359412744846494811466933705127747552108973013488308,0,386690245915153781650016080583123292663098552469688277⟩,⟨15941614752109002668964796123802118459808888408090366649380692865,-10989275047181709689603275925318414597103813417235639387982959192,23459386194818015223835841830384231384750754006182142⟩,⟨599439846201638411660542707375460973817874398767555376973533137408,-1574765264274479259540404290380811900721421030024611799609860615371,222967909484847587134225717619991318896272321231477182⟩⟩,
⟨⟨8149118892419827639220883993940905383527990247267914825626186108419,0,386690245915153781650016080583123292663098552469688277⟩,⟨15813675105780428064757868856821594799104135752285174314610624094,-10924331906582474634741391014598317870974807016357568757265077239,23345703659197188982161350642275699528222770900295448⟩,⟨596301659722431506395004217663596767198938077298787170682733856496,-1575956248565291841405362964290014016373718007258986398794420776262,223163381214697191833453691968135403375017217396172930⟩⟩,
⟨⟨8162439093538953895626451779689858597162750502847686150571658133111,0,386690245915153781650016080583123292663098552469688277⟩,⟨15687738791850714454504929536445526636950414279994165902424523071,-10860248460017162123411939912430870916871643670473702096348486998,23233453912386004803708916920518462223209905059991805⟩,⟨593185942990132905853490690178800020610930986491294846887322835401,-1577131638075471875827792052442419937701979099896744502753040622307,223357159854488060161365552568935688059264044836190509⟩⟩,
⟨⟨8175654821417094397476278059702440444943473902884547411318727212761,0,441931709617318607600018377809283763043541202822500887⟩,⟨15563759186460461240270275751257093246856333719840635293704119682,-10797006990413265441663209026936840036078342626855888809245841859,26425837577723844335029609033051437240648609761743597⟩,⟨590092373827566718806970633033151419733786508291538912972396945090,-1578291721175227374096916636578172965569269659133489586351309815622,255484882940641633172201016482647956536654700419583726⟩⟩,
⟨⟨8188767702121724242947857347336170494014304874077424469169411883345,0,441931709617318607600018377809283763043541202822500888⟩,⟨15441691101691154458276092463664138829602878037671376526683765633,-10734590275431005025549331387297193213378020747239923308168500687,26300728342975931570428933154200031773953554198157612⟩,⟨587020637025496481467351134830253342342724743015959164939818147637,-1579436778882236465448716604877742626841945799883343836333988615219,255702566742424878735798756750970100977380957124883351⟩⟩,
⟨⟨8201779324050043039773051957178279623826126613210679689993144201867,0,441931709617318607600018377809283763043541202822500888⟩,⟨15321490730681878076605681334579411286263770251756835818294743694,-10672981570069644508257283924669156100649705234521431745394957043,26177159645130874595460192490509764198559669466501018⟩,⟨583970424141355343813742296320627124458744471000976202671834354522,-1580567085102014883808223180606481698350825394707646731648676790194,255918406564070803503217016248080582801783721668434628⟩⟩,
⟨⟨8214691239083649650978068072689981103406920227322099116571598256705,0,441931709617318607600018377809283763043541202822500888⟩,⟨15203115595245275793966679048299699772226997961228915190071471713,-10612164590009535974281769510263894187465929661918161354429738440,26055100938665279079655635053358435680240145366543334⟩,⟨580941433305235949689279717460149242796494190156175129661648873879,-1581682906858695399704394738684759651373475319161533383694718750739,256132431329735298367627128907582138007920528600309027⟩⟩
]
def tableValue (n : ℕ) : Datum := diskTable[n-1]?.getD ⟨zero,zero,zero⟩
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed1 : tableValue 1 = makeDatum 1 ∧ expGuard (seedArg (tableValue 1).l) ∧ expGuard (stepArg (tableValue 1).l) ∧ 1 ≤ mant 1 ∧ mant 1 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed2 : tableValue 2 = makeDatum 2 ∧ expGuard (seedArg (tableValue 2).l) ∧ expGuard (stepArg (tableValue 2).l) ∧ 1 ≤ mant 2 ∧ mant 2 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed3 : tableValue 3 = makeDatum 3 ∧ expGuard (seedArg (tableValue 3).l) ∧ expGuard (stepArg (tableValue 3).l) ∧ 1 ≤ mant 3 ∧ mant 3 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed4 : tableValue 4 = makeDatum 4 ∧ expGuard (seedArg (tableValue 4).l) ∧ expGuard (stepArg (tableValue 4).l) ∧ 1 ≤ mant 4 ∧ mant 4 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed5 : tableValue 5 = makeDatum 5 ∧ expGuard (seedArg (tableValue 5).l) ∧ expGuard (stepArg (tableValue 5).l) ∧ 1 ≤ mant 5 ∧ mant 5 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed6 : tableValue 6 = makeDatum 6 ∧ expGuard (seedArg (tableValue 6).l) ∧ expGuard (stepArg (tableValue 6).l) ∧ 1 ≤ mant 6 ∧ mant 6 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed7 : tableValue 7 = makeDatum 7 ∧ expGuard (seedArg (tableValue 7).l) ∧ expGuard (stepArg (tableValue 7).l) ∧ 1 ≤ mant 7 ∧ mant 7 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed8 : tableValue 8 = makeDatum 8 ∧ expGuard (seedArg (tableValue 8).l) ∧ expGuard (stepArg (tableValue 8).l) ∧ 1 ≤ mant 8 ∧ mant 8 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed9 : tableValue 9 = makeDatum 9 ∧ expGuard (seedArg (tableValue 9).l) ∧ expGuard (stepArg (tableValue 9).l) ∧ 1 ≤ mant 9 ∧ mant 9 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed10 : tableValue 10 = makeDatum 10 ∧ expGuard (seedArg (tableValue 10).l) ∧ expGuard (stepArg (tableValue 10).l) ∧ 1 ≤ mant 10 ∧ mant 10 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed11 : tableValue 11 = makeDatum 11 ∧ expGuard (seedArg (tableValue 11).l) ∧ expGuard (stepArg (tableValue 11).l) ∧ 1 ≤ mant 11 ∧ mant 11 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed12 : tableValue 12 = makeDatum 12 ∧ expGuard (seedArg (tableValue 12).l) ∧ expGuard (stepArg (tableValue 12).l) ∧ 1 ≤ mant 12 ∧ mant 12 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed13 : tableValue 13 = makeDatum 13 ∧ expGuard (seedArg (tableValue 13).l) ∧ expGuard (stepArg (tableValue 13).l) ∧ 1 ≤ mant 13 ∧ mant 13 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed14 : tableValue 14 = makeDatum 14 ∧ expGuard (seedArg (tableValue 14).l) ∧ expGuard (stepArg (tableValue 14).l) ∧ 1 ≤ mant 14 ∧ mant 14 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed15 : tableValue 15 = makeDatum 15 ∧ expGuard (seedArg (tableValue 15).l) ∧ expGuard (stepArg (tableValue 15).l) ∧ 1 ≤ mant 15 ∧ mant 15 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed16 : tableValue 16 = makeDatum 16 ∧ expGuard (seedArg (tableValue 16).l) ∧ expGuard (stepArg (tableValue 16).l) ∧ 1 ≤ mant 16 ∧ mant 16 ≤ 2 := by decide +kernel
theorem seeds0 (n : ℕ) (h0 : 1 ≤ n) (h1 : n < 17) : tableValue n = makeDatum n ∧ expGuard (seedArg (tableValue n).l) ∧ expGuard (stepArg (tableValue n).l) ∧ 1 ≤ mant n ∧ mant n ≤ 2 := by
  interval_cases n
  · exact seed1
  · exact seed2
  · exact seed3
  · exact seed4
  · exact seed5
  · exact seed6
  · exact seed7
  · exact seed8
  · exact seed9
  · exact seed10
  · exact seed11
  · exact seed12
  · exact seed13
  · exact seed14
  · exact seed15
  · exact seed16
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed17 : tableValue 17 = makeDatum 17 ∧ expGuard (seedArg (tableValue 17).l) ∧ expGuard (stepArg (tableValue 17).l) ∧ 1 ≤ mant 17 ∧ mant 17 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed18 : tableValue 18 = makeDatum 18 ∧ expGuard (seedArg (tableValue 18).l) ∧ expGuard (stepArg (tableValue 18).l) ∧ 1 ≤ mant 18 ∧ mant 18 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed19 : tableValue 19 = makeDatum 19 ∧ expGuard (seedArg (tableValue 19).l) ∧ expGuard (stepArg (tableValue 19).l) ∧ 1 ≤ mant 19 ∧ mant 19 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed20 : tableValue 20 = makeDatum 20 ∧ expGuard (seedArg (tableValue 20).l) ∧ expGuard (stepArg (tableValue 20).l) ∧ 1 ≤ mant 20 ∧ mant 20 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed21 : tableValue 21 = makeDatum 21 ∧ expGuard (seedArg (tableValue 21).l) ∧ expGuard (stepArg (tableValue 21).l) ∧ 1 ≤ mant 21 ∧ mant 21 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed22 : tableValue 22 = makeDatum 22 ∧ expGuard (seedArg (tableValue 22).l) ∧ expGuard (stepArg (tableValue 22).l) ∧ 1 ≤ mant 22 ∧ mant 22 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed23 : tableValue 23 = makeDatum 23 ∧ expGuard (seedArg (tableValue 23).l) ∧ expGuard (stepArg (tableValue 23).l) ∧ 1 ≤ mant 23 ∧ mant 23 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed24 : tableValue 24 = makeDatum 24 ∧ expGuard (seedArg (tableValue 24).l) ∧ expGuard (stepArg (tableValue 24).l) ∧ 1 ≤ mant 24 ∧ mant 24 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed25 : tableValue 25 = makeDatum 25 ∧ expGuard (seedArg (tableValue 25).l) ∧ expGuard (stepArg (tableValue 25).l) ∧ 1 ≤ mant 25 ∧ mant 25 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed26 : tableValue 26 = makeDatum 26 ∧ expGuard (seedArg (tableValue 26).l) ∧ expGuard (stepArg (tableValue 26).l) ∧ 1 ≤ mant 26 ∧ mant 26 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed27 : tableValue 27 = makeDatum 27 ∧ expGuard (seedArg (tableValue 27).l) ∧ expGuard (stepArg (tableValue 27).l) ∧ 1 ≤ mant 27 ∧ mant 27 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed28 : tableValue 28 = makeDatum 28 ∧ expGuard (seedArg (tableValue 28).l) ∧ expGuard (stepArg (tableValue 28).l) ∧ 1 ≤ mant 28 ∧ mant 28 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed29 : tableValue 29 = makeDatum 29 ∧ expGuard (seedArg (tableValue 29).l) ∧ expGuard (stepArg (tableValue 29).l) ∧ 1 ≤ mant 29 ∧ mant 29 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed30 : tableValue 30 = makeDatum 30 ∧ expGuard (seedArg (tableValue 30).l) ∧ expGuard (stepArg (tableValue 30).l) ∧ 1 ≤ mant 30 ∧ mant 30 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed31 : tableValue 31 = makeDatum 31 ∧ expGuard (seedArg (tableValue 31).l) ∧ expGuard (stepArg (tableValue 31).l) ∧ 1 ≤ mant 31 ∧ mant 31 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed32 : tableValue 32 = makeDatum 32 ∧ expGuard (seedArg (tableValue 32).l) ∧ expGuard (stepArg (tableValue 32).l) ∧ 1 ≤ mant 32 ∧ mant 32 ≤ 2 := by decide +kernel
theorem seeds1 (n : ℕ) (h0 : 17 ≤ n) (h1 : n < 33) : tableValue n = makeDatum n ∧ expGuard (seedArg (tableValue n).l) ∧ expGuard (stepArg (tableValue n).l) ∧ 1 ≤ mant n ∧ mant n ≤ 2 := by
  interval_cases n
  · exact seed17
  · exact seed18
  · exact seed19
  · exact seed20
  · exact seed21
  · exact seed22
  · exact seed23
  · exact seed24
  · exact seed25
  · exact seed26
  · exact seed27
  · exact seed28
  · exact seed29
  · exact seed30
  · exact seed31
  · exact seed32
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed33 : tableValue 33 = makeDatum 33 ∧ expGuard (seedArg (tableValue 33).l) ∧ expGuard (stepArg (tableValue 33).l) ∧ 1 ≤ mant 33 ∧ mant 33 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed34 : tableValue 34 = makeDatum 34 ∧ expGuard (seedArg (tableValue 34).l) ∧ expGuard (stepArg (tableValue 34).l) ∧ 1 ≤ mant 34 ∧ mant 34 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed35 : tableValue 35 = makeDatum 35 ∧ expGuard (seedArg (tableValue 35).l) ∧ expGuard (stepArg (tableValue 35).l) ∧ 1 ≤ mant 35 ∧ mant 35 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed36 : tableValue 36 = makeDatum 36 ∧ expGuard (seedArg (tableValue 36).l) ∧ expGuard (stepArg (tableValue 36).l) ∧ 1 ≤ mant 36 ∧ mant 36 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed37 : tableValue 37 = makeDatum 37 ∧ expGuard (seedArg (tableValue 37).l) ∧ expGuard (stepArg (tableValue 37).l) ∧ 1 ≤ mant 37 ∧ mant 37 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed38 : tableValue 38 = makeDatum 38 ∧ expGuard (seedArg (tableValue 38).l) ∧ expGuard (stepArg (tableValue 38).l) ∧ 1 ≤ mant 38 ∧ mant 38 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed39 : tableValue 39 = makeDatum 39 ∧ expGuard (seedArg (tableValue 39).l) ∧ expGuard (stepArg (tableValue 39).l) ∧ 1 ≤ mant 39 ∧ mant 39 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed40 : tableValue 40 = makeDatum 40 ∧ expGuard (seedArg (tableValue 40).l) ∧ expGuard (stepArg (tableValue 40).l) ∧ 1 ≤ mant 40 ∧ mant 40 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed41 : tableValue 41 = makeDatum 41 ∧ expGuard (seedArg (tableValue 41).l) ∧ expGuard (stepArg (tableValue 41).l) ∧ 1 ≤ mant 41 ∧ mant 41 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed42 : tableValue 42 = makeDatum 42 ∧ expGuard (seedArg (tableValue 42).l) ∧ expGuard (stepArg (tableValue 42).l) ∧ 1 ≤ mant 42 ∧ mant 42 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed43 : tableValue 43 = makeDatum 43 ∧ expGuard (seedArg (tableValue 43).l) ∧ expGuard (stepArg (tableValue 43).l) ∧ 1 ≤ mant 43 ∧ mant 43 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed44 : tableValue 44 = makeDatum 44 ∧ expGuard (seedArg (tableValue 44).l) ∧ expGuard (stepArg (tableValue 44).l) ∧ 1 ≤ mant 44 ∧ mant 44 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed45 : tableValue 45 = makeDatum 45 ∧ expGuard (seedArg (tableValue 45).l) ∧ expGuard (stepArg (tableValue 45).l) ∧ 1 ≤ mant 45 ∧ mant 45 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed46 : tableValue 46 = makeDatum 46 ∧ expGuard (seedArg (tableValue 46).l) ∧ expGuard (stepArg (tableValue 46).l) ∧ 1 ≤ mant 46 ∧ mant 46 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed47 : tableValue 47 = makeDatum 47 ∧ expGuard (seedArg (tableValue 47).l) ∧ expGuard (stepArg (tableValue 47).l) ∧ 1 ≤ mant 47 ∧ mant 47 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed48 : tableValue 48 = makeDatum 48 ∧ expGuard (seedArg (tableValue 48).l) ∧ expGuard (stepArg (tableValue 48).l) ∧ 1 ≤ mant 48 ∧ mant 48 ≤ 2 := by decide +kernel
theorem seeds2 (n : ℕ) (h0 : 33 ≤ n) (h1 : n < 49) : tableValue n = makeDatum n ∧ expGuard (seedArg (tableValue n).l) ∧ expGuard (stepArg (tableValue n).l) ∧ 1 ≤ mant n ∧ mant n ≤ 2 := by
  interval_cases n
  · exact seed33
  · exact seed34
  · exact seed35
  · exact seed36
  · exact seed37
  · exact seed38
  · exact seed39
  · exact seed40
  · exact seed41
  · exact seed42
  · exact seed43
  · exact seed44
  · exact seed45
  · exact seed46
  · exact seed47
  · exact seed48
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed49 : tableValue 49 = makeDatum 49 ∧ expGuard (seedArg (tableValue 49).l) ∧ expGuard (stepArg (tableValue 49).l) ∧ 1 ≤ mant 49 ∧ mant 49 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed50 : tableValue 50 = makeDatum 50 ∧ expGuard (seedArg (tableValue 50).l) ∧ expGuard (stepArg (tableValue 50).l) ∧ 1 ≤ mant 50 ∧ mant 50 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed51 : tableValue 51 = makeDatum 51 ∧ expGuard (seedArg (tableValue 51).l) ∧ expGuard (stepArg (tableValue 51).l) ∧ 1 ≤ mant 51 ∧ mant 51 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed52 : tableValue 52 = makeDatum 52 ∧ expGuard (seedArg (tableValue 52).l) ∧ expGuard (stepArg (tableValue 52).l) ∧ 1 ≤ mant 52 ∧ mant 52 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed53 : tableValue 53 = makeDatum 53 ∧ expGuard (seedArg (tableValue 53).l) ∧ expGuard (stepArg (tableValue 53).l) ∧ 1 ≤ mant 53 ∧ mant 53 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed54 : tableValue 54 = makeDatum 54 ∧ expGuard (seedArg (tableValue 54).l) ∧ expGuard (stepArg (tableValue 54).l) ∧ 1 ≤ mant 54 ∧ mant 54 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed55 : tableValue 55 = makeDatum 55 ∧ expGuard (seedArg (tableValue 55).l) ∧ expGuard (stepArg (tableValue 55).l) ∧ 1 ≤ mant 55 ∧ mant 55 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed56 : tableValue 56 = makeDatum 56 ∧ expGuard (seedArg (tableValue 56).l) ∧ expGuard (stepArg (tableValue 56).l) ∧ 1 ≤ mant 56 ∧ mant 56 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed57 : tableValue 57 = makeDatum 57 ∧ expGuard (seedArg (tableValue 57).l) ∧ expGuard (stepArg (tableValue 57).l) ∧ 1 ≤ mant 57 ∧ mant 57 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed58 : tableValue 58 = makeDatum 58 ∧ expGuard (seedArg (tableValue 58).l) ∧ expGuard (stepArg (tableValue 58).l) ∧ 1 ≤ mant 58 ∧ mant 58 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed59 : tableValue 59 = makeDatum 59 ∧ expGuard (seedArg (tableValue 59).l) ∧ expGuard (stepArg (tableValue 59).l) ∧ 1 ≤ mant 59 ∧ mant 59 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed60 : tableValue 60 = makeDatum 60 ∧ expGuard (seedArg (tableValue 60).l) ∧ expGuard (stepArg (tableValue 60).l) ∧ 1 ≤ mant 60 ∧ mant 60 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed61 : tableValue 61 = makeDatum 61 ∧ expGuard (seedArg (tableValue 61).l) ∧ expGuard (stepArg (tableValue 61).l) ∧ 1 ≤ mant 61 ∧ mant 61 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed62 : tableValue 62 = makeDatum 62 ∧ expGuard (seedArg (tableValue 62).l) ∧ expGuard (stepArg (tableValue 62).l) ∧ 1 ≤ mant 62 ∧ mant 62 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed63 : tableValue 63 = makeDatum 63 ∧ expGuard (seedArg (tableValue 63).l) ∧ expGuard (stepArg (tableValue 63).l) ∧ 1 ≤ mant 63 ∧ mant 63 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed64 : tableValue 64 = makeDatum 64 ∧ expGuard (seedArg (tableValue 64).l) ∧ expGuard (stepArg (tableValue 64).l) ∧ 1 ≤ mant 64 ∧ mant 64 ≤ 2 := by decide +kernel
theorem seeds3 (n : ℕ) (h0 : 49 ≤ n) (h1 : n < 65) : tableValue n = makeDatum n ∧ expGuard (seedArg (tableValue n).l) ∧ expGuard (stepArg (tableValue n).l) ∧ 1 ≤ mant n ∧ mant n ≤ 2 := by
  interval_cases n
  · exact seed49
  · exact seed50
  · exact seed51
  · exact seed52
  · exact seed53
  · exact seed54
  · exact seed55
  · exact seed56
  · exact seed57
  · exact seed58
  · exact seed59
  · exact seed60
  · exact seed61
  · exact seed62
  · exact seed63
  · exact seed64
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed65 : tableValue 65 = makeDatum 65 ∧ expGuard (seedArg (tableValue 65).l) ∧ expGuard (stepArg (tableValue 65).l) ∧ 1 ≤ mant 65 ∧ mant 65 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed66 : tableValue 66 = makeDatum 66 ∧ expGuard (seedArg (tableValue 66).l) ∧ expGuard (stepArg (tableValue 66).l) ∧ 1 ≤ mant 66 ∧ mant 66 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed67 : tableValue 67 = makeDatum 67 ∧ expGuard (seedArg (tableValue 67).l) ∧ expGuard (stepArg (tableValue 67).l) ∧ 1 ≤ mant 67 ∧ mant 67 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed68 : tableValue 68 = makeDatum 68 ∧ expGuard (seedArg (tableValue 68).l) ∧ expGuard (stepArg (tableValue 68).l) ∧ 1 ≤ mant 68 ∧ mant 68 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed69 : tableValue 69 = makeDatum 69 ∧ expGuard (seedArg (tableValue 69).l) ∧ expGuard (stepArg (tableValue 69).l) ∧ 1 ≤ mant 69 ∧ mant 69 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed70 : tableValue 70 = makeDatum 70 ∧ expGuard (seedArg (tableValue 70).l) ∧ expGuard (stepArg (tableValue 70).l) ∧ 1 ≤ mant 70 ∧ mant 70 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed71 : tableValue 71 = makeDatum 71 ∧ expGuard (seedArg (tableValue 71).l) ∧ expGuard (stepArg (tableValue 71).l) ∧ 1 ≤ mant 71 ∧ mant 71 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed72 : tableValue 72 = makeDatum 72 ∧ expGuard (seedArg (tableValue 72).l) ∧ expGuard (stepArg (tableValue 72).l) ∧ 1 ≤ mant 72 ∧ mant 72 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed73 : tableValue 73 = makeDatum 73 ∧ expGuard (seedArg (tableValue 73).l) ∧ expGuard (stepArg (tableValue 73).l) ∧ 1 ≤ mant 73 ∧ mant 73 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed74 : tableValue 74 = makeDatum 74 ∧ expGuard (seedArg (tableValue 74).l) ∧ expGuard (stepArg (tableValue 74).l) ∧ 1 ≤ mant 74 ∧ mant 74 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed75 : tableValue 75 = makeDatum 75 ∧ expGuard (seedArg (tableValue 75).l) ∧ expGuard (stepArg (tableValue 75).l) ∧ 1 ≤ mant 75 ∧ mant 75 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed76 : tableValue 76 = makeDatum 76 ∧ expGuard (seedArg (tableValue 76).l) ∧ expGuard (stepArg (tableValue 76).l) ∧ 1 ≤ mant 76 ∧ mant 76 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed77 : tableValue 77 = makeDatum 77 ∧ expGuard (seedArg (tableValue 77).l) ∧ expGuard (stepArg (tableValue 77).l) ∧ 1 ≤ mant 77 ∧ mant 77 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed78 : tableValue 78 = makeDatum 78 ∧ expGuard (seedArg (tableValue 78).l) ∧ expGuard (stepArg (tableValue 78).l) ∧ 1 ≤ mant 78 ∧ mant 78 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed79 : tableValue 79 = makeDatum 79 ∧ expGuard (seedArg (tableValue 79).l) ∧ expGuard (stepArg (tableValue 79).l) ∧ 1 ≤ mant 79 ∧ mant 79 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed80 : tableValue 80 = makeDatum 80 ∧ expGuard (seedArg (tableValue 80).l) ∧ expGuard (stepArg (tableValue 80).l) ∧ 1 ≤ mant 80 ∧ mant 80 ≤ 2 := by decide +kernel
theorem seeds4 (n : ℕ) (h0 : 65 ≤ n) (h1 : n < 81) : tableValue n = makeDatum n ∧ expGuard (seedArg (tableValue n).l) ∧ expGuard (stepArg (tableValue n).l) ∧ 1 ≤ mant n ∧ mant n ≤ 2 := by
  interval_cases n
  · exact seed65
  · exact seed66
  · exact seed67
  · exact seed68
  · exact seed69
  · exact seed70
  · exact seed71
  · exact seed72
  · exact seed73
  · exact seed74
  · exact seed75
  · exact seed76
  · exact seed77
  · exact seed78
  · exact seed79
  · exact seed80
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed81 : tableValue 81 = makeDatum 81 ∧ expGuard (seedArg (tableValue 81).l) ∧ expGuard (stepArg (tableValue 81).l) ∧ 1 ≤ mant 81 ∧ mant 81 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed82 : tableValue 82 = makeDatum 82 ∧ expGuard (seedArg (tableValue 82).l) ∧ expGuard (stepArg (tableValue 82).l) ∧ 1 ≤ mant 82 ∧ mant 82 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed83 : tableValue 83 = makeDatum 83 ∧ expGuard (seedArg (tableValue 83).l) ∧ expGuard (stepArg (tableValue 83).l) ∧ 1 ≤ mant 83 ∧ mant 83 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed84 : tableValue 84 = makeDatum 84 ∧ expGuard (seedArg (tableValue 84).l) ∧ expGuard (stepArg (tableValue 84).l) ∧ 1 ≤ mant 84 ∧ mant 84 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed85 : tableValue 85 = makeDatum 85 ∧ expGuard (seedArg (tableValue 85).l) ∧ expGuard (stepArg (tableValue 85).l) ∧ 1 ≤ mant 85 ∧ mant 85 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed86 : tableValue 86 = makeDatum 86 ∧ expGuard (seedArg (tableValue 86).l) ∧ expGuard (stepArg (tableValue 86).l) ∧ 1 ≤ mant 86 ∧ mant 86 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed87 : tableValue 87 = makeDatum 87 ∧ expGuard (seedArg (tableValue 87).l) ∧ expGuard (stepArg (tableValue 87).l) ∧ 1 ≤ mant 87 ∧ mant 87 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed88 : tableValue 88 = makeDatum 88 ∧ expGuard (seedArg (tableValue 88).l) ∧ expGuard (stepArg (tableValue 88).l) ∧ 1 ≤ mant 88 ∧ mant 88 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed89 : tableValue 89 = makeDatum 89 ∧ expGuard (seedArg (tableValue 89).l) ∧ expGuard (stepArg (tableValue 89).l) ∧ 1 ≤ mant 89 ∧ mant 89 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed90 : tableValue 90 = makeDatum 90 ∧ expGuard (seedArg (tableValue 90).l) ∧ expGuard (stepArg (tableValue 90).l) ∧ 1 ≤ mant 90 ∧ mant 90 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed91 : tableValue 91 = makeDatum 91 ∧ expGuard (seedArg (tableValue 91).l) ∧ expGuard (stepArg (tableValue 91).l) ∧ 1 ≤ mant 91 ∧ mant 91 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed92 : tableValue 92 = makeDatum 92 ∧ expGuard (seedArg (tableValue 92).l) ∧ expGuard (stepArg (tableValue 92).l) ∧ 1 ≤ mant 92 ∧ mant 92 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed93 : tableValue 93 = makeDatum 93 ∧ expGuard (seedArg (tableValue 93).l) ∧ expGuard (stepArg (tableValue 93).l) ∧ 1 ≤ mant 93 ∧ mant 93 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed94 : tableValue 94 = makeDatum 94 ∧ expGuard (seedArg (tableValue 94).l) ∧ expGuard (stepArg (tableValue 94).l) ∧ 1 ≤ mant 94 ∧ mant 94 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed95 : tableValue 95 = makeDatum 95 ∧ expGuard (seedArg (tableValue 95).l) ∧ expGuard (stepArg (tableValue 95).l) ∧ 1 ≤ mant 95 ∧ mant 95 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed96 : tableValue 96 = makeDatum 96 ∧ expGuard (seedArg (tableValue 96).l) ∧ expGuard (stepArg (tableValue 96).l) ∧ 1 ≤ mant 96 ∧ mant 96 ≤ 2 := by decide +kernel
theorem seeds5 (n : ℕ) (h0 : 81 ≤ n) (h1 : n < 97) : tableValue n = makeDatum n ∧ expGuard (seedArg (tableValue n).l) ∧ expGuard (stepArg (tableValue n).l) ∧ 1 ≤ mant n ∧ mant n ≤ 2 := by
  interval_cases n
  · exact seed81
  · exact seed82
  · exact seed83
  · exact seed84
  · exact seed85
  · exact seed86
  · exact seed87
  · exact seed88
  · exact seed89
  · exact seed90
  · exact seed91
  · exact seed92
  · exact seed93
  · exact seed94
  · exact seed95
  · exact seed96
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed97 : tableValue 97 = makeDatum 97 ∧ expGuard (seedArg (tableValue 97).l) ∧ expGuard (stepArg (tableValue 97).l) ∧ 1 ≤ mant 97 ∧ mant 97 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed98 : tableValue 98 = makeDatum 98 ∧ expGuard (seedArg (tableValue 98).l) ∧ expGuard (stepArg (tableValue 98).l) ∧ 1 ≤ mant 98 ∧ mant 98 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed99 : tableValue 99 = makeDatum 99 ∧ expGuard (seedArg (tableValue 99).l) ∧ expGuard (stepArg (tableValue 99).l) ∧ 1 ≤ mant 99 ∧ mant 99 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed100 : tableValue 100 = makeDatum 100 ∧ expGuard (seedArg (tableValue 100).l) ∧ expGuard (stepArg (tableValue 100).l) ∧ 1 ≤ mant 100 ∧ mant 100 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed101 : tableValue 101 = makeDatum 101 ∧ expGuard (seedArg (tableValue 101).l) ∧ expGuard (stepArg (tableValue 101).l) ∧ 1 ≤ mant 101 ∧ mant 101 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed102 : tableValue 102 = makeDatum 102 ∧ expGuard (seedArg (tableValue 102).l) ∧ expGuard (stepArg (tableValue 102).l) ∧ 1 ≤ mant 102 ∧ mant 102 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed103 : tableValue 103 = makeDatum 103 ∧ expGuard (seedArg (tableValue 103).l) ∧ expGuard (stepArg (tableValue 103).l) ∧ 1 ≤ mant 103 ∧ mant 103 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed104 : tableValue 104 = makeDatum 104 ∧ expGuard (seedArg (tableValue 104).l) ∧ expGuard (stepArg (tableValue 104).l) ∧ 1 ≤ mant 104 ∧ mant 104 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed105 : tableValue 105 = makeDatum 105 ∧ expGuard (seedArg (tableValue 105).l) ∧ expGuard (stepArg (tableValue 105).l) ∧ 1 ≤ mant 105 ∧ mant 105 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed106 : tableValue 106 = makeDatum 106 ∧ expGuard (seedArg (tableValue 106).l) ∧ expGuard (stepArg (tableValue 106).l) ∧ 1 ≤ mant 106 ∧ mant 106 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed107 : tableValue 107 = makeDatum 107 ∧ expGuard (seedArg (tableValue 107).l) ∧ expGuard (stepArg (tableValue 107).l) ∧ 1 ≤ mant 107 ∧ mant 107 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed108 : tableValue 108 = makeDatum 108 ∧ expGuard (seedArg (tableValue 108).l) ∧ expGuard (stepArg (tableValue 108).l) ∧ 1 ≤ mant 108 ∧ mant 108 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed109 : tableValue 109 = makeDatum 109 ∧ expGuard (seedArg (tableValue 109).l) ∧ expGuard (stepArg (tableValue 109).l) ∧ 1 ≤ mant 109 ∧ mant 109 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed110 : tableValue 110 = makeDatum 110 ∧ expGuard (seedArg (tableValue 110).l) ∧ expGuard (stepArg (tableValue 110).l) ∧ 1 ≤ mant 110 ∧ mant 110 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed111 : tableValue 111 = makeDatum 111 ∧ expGuard (seedArg (tableValue 111).l) ∧ expGuard (stepArg (tableValue 111).l) ∧ 1 ≤ mant 111 ∧ mant 111 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed112 : tableValue 112 = makeDatum 112 ∧ expGuard (seedArg (tableValue 112).l) ∧ expGuard (stepArg (tableValue 112).l) ∧ 1 ≤ mant 112 ∧ mant 112 ≤ 2 := by decide +kernel
theorem seeds6 (n : ℕ) (h0 : 97 ≤ n) (h1 : n < 113) : tableValue n = makeDatum n ∧ expGuard (seedArg (tableValue n).l) ∧ expGuard (stepArg (tableValue n).l) ∧ 1 ≤ mant n ∧ mant n ≤ 2 := by
  interval_cases n
  · exact seed97
  · exact seed98
  · exact seed99
  · exact seed100
  · exact seed101
  · exact seed102
  · exact seed103
  · exact seed104
  · exact seed105
  · exact seed106
  · exact seed107
  · exact seed108
  · exact seed109
  · exact seed110
  · exact seed111
  · exact seed112
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed113 : tableValue 113 = makeDatum 113 ∧ expGuard (seedArg (tableValue 113).l) ∧ expGuard (stepArg (tableValue 113).l) ∧ 1 ≤ mant 113 ∧ mant 113 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed114 : tableValue 114 = makeDatum 114 ∧ expGuard (seedArg (tableValue 114).l) ∧ expGuard (stepArg (tableValue 114).l) ∧ 1 ≤ mant 114 ∧ mant 114 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed115 : tableValue 115 = makeDatum 115 ∧ expGuard (seedArg (tableValue 115).l) ∧ expGuard (stepArg (tableValue 115).l) ∧ 1 ≤ mant 115 ∧ mant 115 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed116 : tableValue 116 = makeDatum 116 ∧ expGuard (seedArg (tableValue 116).l) ∧ expGuard (stepArg (tableValue 116).l) ∧ 1 ≤ mant 116 ∧ mant 116 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed117 : tableValue 117 = makeDatum 117 ∧ expGuard (seedArg (tableValue 117).l) ∧ expGuard (stepArg (tableValue 117).l) ∧ 1 ≤ mant 117 ∧ mant 117 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed118 : tableValue 118 = makeDatum 118 ∧ expGuard (seedArg (tableValue 118).l) ∧ expGuard (stepArg (tableValue 118).l) ∧ 1 ≤ mant 118 ∧ mant 118 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed119 : tableValue 119 = makeDatum 119 ∧ expGuard (seedArg (tableValue 119).l) ∧ expGuard (stepArg (tableValue 119).l) ∧ 1 ≤ mant 119 ∧ mant 119 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed120 : tableValue 120 = makeDatum 120 ∧ expGuard (seedArg (tableValue 120).l) ∧ expGuard (stepArg (tableValue 120).l) ∧ 1 ≤ mant 120 ∧ mant 120 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed121 : tableValue 121 = makeDatum 121 ∧ expGuard (seedArg (tableValue 121).l) ∧ expGuard (stepArg (tableValue 121).l) ∧ 1 ≤ mant 121 ∧ mant 121 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed122 : tableValue 122 = makeDatum 122 ∧ expGuard (seedArg (tableValue 122).l) ∧ expGuard (stepArg (tableValue 122).l) ∧ 1 ≤ mant 122 ∧ mant 122 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed123 : tableValue 123 = makeDatum 123 ∧ expGuard (seedArg (tableValue 123).l) ∧ expGuard (stepArg (tableValue 123).l) ∧ 1 ≤ mant 123 ∧ mant 123 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed124 : tableValue 124 = makeDatum 124 ∧ expGuard (seedArg (tableValue 124).l) ∧ expGuard (stepArg (tableValue 124).l) ∧ 1 ≤ mant 124 ∧ mant 124 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed125 : tableValue 125 = makeDatum 125 ∧ expGuard (seedArg (tableValue 125).l) ∧ expGuard (stepArg (tableValue 125).l) ∧ 1 ≤ mant 125 ∧ mant 125 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed126 : tableValue 126 = makeDatum 126 ∧ expGuard (seedArg (tableValue 126).l) ∧ expGuard (stepArg (tableValue 126).l) ∧ 1 ≤ mant 126 ∧ mant 126 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed127 : tableValue 127 = makeDatum 127 ∧ expGuard (seedArg (tableValue 127).l) ∧ expGuard (stepArg (tableValue 127).l) ∧ 1 ≤ mant 127 ∧ mant 127 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed128 : tableValue 128 = makeDatum 128 ∧ expGuard (seedArg (tableValue 128).l) ∧ expGuard (stepArg (tableValue 128).l) ∧ 1 ≤ mant 128 ∧ mant 128 ≤ 2 := by decide +kernel
theorem seeds7 (n : ℕ) (h0 : 113 ≤ n) (h1 : n < 129) : tableValue n = makeDatum n ∧ expGuard (seedArg (tableValue n).l) ∧ expGuard (stepArg (tableValue n).l) ∧ 1 ≤ mant n ∧ mant n ≤ 2 := by
  interval_cases n
  · exact seed113
  · exact seed114
  · exact seed115
  · exact seed116
  · exact seed117
  · exact seed118
  · exact seed119
  · exact seed120
  · exact seed121
  · exact seed122
  · exact seed123
  · exact seed124
  · exact seed125
  · exact seed126
  · exact seed127
  · exact seed128
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed129 : tableValue 129 = makeDatum 129 ∧ expGuard (seedArg (tableValue 129).l) ∧ expGuard (stepArg (tableValue 129).l) ∧ 1 ≤ mant 129 ∧ mant 129 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed130 : tableValue 130 = makeDatum 130 ∧ expGuard (seedArg (tableValue 130).l) ∧ expGuard (stepArg (tableValue 130).l) ∧ 1 ≤ mant 130 ∧ mant 130 ≤ 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def seed131 : tableValue 131 = makeDatum 131 ∧ expGuard (seedArg (tableValue 131).l) ∧ expGuard (stepArg (tableValue 131).l) ∧ 1 ≤ mant 131 ∧ mant 131 ≤ 2 := by decide +kernel
theorem seeds8 (n : ℕ) (h0 : 129 ≤ n) (h1 : n < 132) : tableValue n = makeDatum n ∧ expGuard (seedArg (tableValue n).l) ∧ expGuard (stepArg (tableValue n).l) ∧ 1 ≤ mant n ∧ mant n ≤ 2 := by
  interval_cases n
  · exact seed129
  · exact seed130
  · exact seed131
end A263979Disk
end

section
namespace A263979Disk
theorem seeds_certified (n : ℕ) (lo : 1 ≤ n) (hi : n < 132) : good tableValue n := by
  by_cases b0 : n < 17
  · exact seeds0 n (by omega) b0
  by_cases b1 : n < 33
  · exact seeds1 n (by omega) b1
  by_cases b2 : n < 49
  · exact seeds2 n (by omega) b2
  by_cases b3 : n < 65
  · exact seeds3 n (by omega) b3
  by_cases b4 : n < 81
  · exact seeds4 n (by omega) b4
  by_cases b5 : n < 97
  · exact seeds5 n (by omega) b5
  by_cases b6 : n < 113
  · exact seeds6 n (by omega) b6
  by_cases b7 : n < 129
  · exact seeds7 n (by omega) b7
  exact seeds8 n (by omega) hi
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass0 : validDisk tableValue 0 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass1 : validDisk tableValue 1 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass2 : validDisk tableValue 2 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass3 : validDisk tableValue 3 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass4 : validDisk tableValue 4 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass5 : validDisk tableValue 5 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass6 : validDisk tableValue 6 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass7 : validDisk tableValue 7 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass8 : validDisk tableValue 8 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass9 : validDisk tableValue 9 := by decide +kernel
theorem guards0 (n : ℕ) (h0 : 0 ≤ n) (h1 : n < 10) : validDisk tableValue n := by
  interval_cases n
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass10 : validDisk tableValue 10 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass11 : validDisk tableValue 11 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass12 : validDisk tableValue 12 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass13 : validDisk tableValue 13 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass14 : validDisk tableValue 14 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass15 : validDisk tableValue 15 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass16 : validDisk tableValue 16 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass17 : validDisk tableValue 17 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass18 : validDisk tableValue 18 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass19 : validDisk tableValue 19 := by decide +kernel
theorem guards1 (n : ℕ) (h0 : 10 ≤ n) (h1 : n < 20) : validDisk tableValue n := by
  interval_cases n
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
  · exact pass16
  · exact pass17
  · exact pass18
  · exact pass19
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass20 : validDisk tableValue 20 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass21 : validDisk tableValue 21 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass22 : validDisk tableValue 22 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass23 : validDisk tableValue 23 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass24 : validDisk tableValue 24 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass25 : validDisk tableValue 25 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass26 : validDisk tableValue 26 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass27 : validDisk tableValue 27 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass28 : validDisk tableValue 28 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass29 : validDisk tableValue 29 := by decide +kernel
theorem guards2 (n : ℕ) (h0 : 20 ≤ n) (h1 : n < 30) : validDisk tableValue n := by
  interval_cases n
  · exact pass20
  · exact pass21
  · exact pass22
  · exact pass23
  · exact pass24
  · exact pass25
  · exact pass26
  · exact pass27
  · exact pass28
  · exact pass29
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass30 : validDisk tableValue 30 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass31 : validDisk tableValue 31 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass32 : validDisk tableValue 32 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass33 : validDisk tableValue 33 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass34 : validDisk tableValue 34 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass35 : validDisk tableValue 35 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass36 : validDisk tableValue 36 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass37 : validDisk tableValue 37 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass38 : validDisk tableValue 38 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass39 : validDisk tableValue 39 := by decide +kernel
theorem guards3 (n : ℕ) (h0 : 30 ≤ n) (h1 : n < 40) : validDisk tableValue n := by
  interval_cases n
  · exact pass30
  · exact pass31
  · exact pass32
  · exact pass33
  · exact pass34
  · exact pass35
  · exact pass36
  · exact pass37
  · exact pass38
  · exact pass39
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass40 : validDisk tableValue 40 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass41 : validDisk tableValue 41 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass42 : validDisk tableValue 42 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass43 : validDisk tableValue 43 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass44 : validDisk tableValue 44 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass45 : validDisk tableValue 45 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass46 : validDisk tableValue 46 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass47 : validDisk tableValue 47 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass48 : validDisk tableValue 48 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass49 : validDisk tableValue 49 := by decide +kernel
theorem guards4 (n : ℕ) (h0 : 40 ≤ n) (h1 : n < 50) : validDisk tableValue n := by
  interval_cases n
  · exact pass40
  · exact pass41
  · exact pass42
  · exact pass43
  · exact pass44
  · exact pass45
  · exact pass46
  · exact pass47
  · exact pass48
  · exact pass49
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass50 : validDisk tableValue 50 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass51 : validDisk tableValue 51 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass52 : validDisk tableValue 52 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass53 : validDisk tableValue 53 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass54 : validDisk tableValue 54 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass55 : validDisk tableValue 55 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass56 : validDisk tableValue 56 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass57 : validDisk tableValue 57 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass58 : validDisk tableValue 58 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass59 : validDisk tableValue 59 := by decide +kernel
theorem guards5 (n : ℕ) (h0 : 50 ≤ n) (h1 : n < 60) : validDisk tableValue n := by
  interval_cases n
  · exact pass50
  · exact pass51
  · exact pass52
  · exact pass53
  · exact pass54
  · exact pass55
  · exact pass56
  · exact pass57
  · exact pass58
  · exact pass59
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass60 : validDisk tableValue 60 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass61 : validDisk tableValue 61 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass62 : validDisk tableValue 62 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass63 : validDisk tableValue 63 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass64 : validDisk tableValue 64 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass65 : validDisk tableValue 65 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass66 : validDisk tableValue 66 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass67 : validDisk tableValue 67 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass68 : validDisk tableValue 68 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass69 : validDisk tableValue 69 := by decide +kernel
theorem guards6 (n : ℕ) (h0 : 60 ≤ n) (h1 : n < 70) : validDisk tableValue n := by
  interval_cases n
  · exact pass60
  · exact pass61
  · exact pass62
  · exact pass63
  · exact pass64
  · exact pass65
  · exact pass66
  · exact pass67
  · exact pass68
  · exact pass69
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass70 : validDisk tableValue 70 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass71 : validDisk tableValue 71 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass72 : validDisk tableValue 72 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass73 : validDisk tableValue 73 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass74 : validDisk tableValue 74 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass75 : validDisk tableValue 75 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass76 : validDisk tableValue 76 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass77 : validDisk tableValue 77 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass78 : validDisk tableValue 78 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass79 : validDisk tableValue 79 := by decide +kernel
theorem guards7 (n : ℕ) (h0 : 70 ≤ n) (h1 : n < 80) : validDisk tableValue n := by
  interval_cases n
  · exact pass70
  · exact pass71
  · exact pass72
  · exact pass73
  · exact pass74
  · exact pass75
  · exact pass76
  · exact pass77
  · exact pass78
  · exact pass79
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass80 : validDisk tableValue 80 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass81 : validDisk tableValue 81 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass82 : validDisk tableValue 82 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass83 : validDisk tableValue 83 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass84 : validDisk tableValue 84 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass85 : validDisk tableValue 85 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass86 : validDisk tableValue 86 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass87 : validDisk tableValue 87 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass88 : validDisk tableValue 88 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass89 : validDisk tableValue 89 := by decide +kernel
theorem guards8 (n : ℕ) (h0 : 80 ≤ n) (h1 : n < 90) : validDisk tableValue n := by
  interval_cases n
  · exact pass80
  · exact pass81
  · exact pass82
  · exact pass83
  · exact pass84
  · exact pass85
  · exact pass86
  · exact pass87
  · exact pass88
  · exact pass89
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass90 : validDisk tableValue 90 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass91 : validDisk tableValue 91 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass92 : validDisk tableValue 92 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass93 : validDisk tableValue 93 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass94 : validDisk tableValue 94 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass95 : validDisk tableValue 95 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass96 : validDisk tableValue 96 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass97 : validDisk tableValue 97 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass98 : validDisk tableValue 98 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass99 : validDisk tableValue 99 := by decide +kernel
theorem guards9 (n : ℕ) (h0 : 90 ≤ n) (h1 : n < 100) : validDisk tableValue n := by
  interval_cases n
  · exact pass90
  · exact pass91
  · exact pass92
  · exact pass93
  · exact pass94
  · exact pass95
  · exact pass96
  · exact pass97
  · exact pass98
  · exact pass99
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass100 : validDisk tableValue 100 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass101 : validDisk tableValue 101 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass102 : validDisk tableValue 102 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass103 : validDisk tableValue 103 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass104 : validDisk tableValue 104 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass105 : validDisk tableValue 105 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass106 : validDisk tableValue 106 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass107 : validDisk tableValue 107 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass108 : validDisk tableValue 108 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass109 : validDisk tableValue 109 := by decide +kernel
theorem guards10 (n : ℕ) (h0 : 100 ≤ n) (h1 : n < 110) : validDisk tableValue n := by
  interval_cases n
  · exact pass100
  · exact pass101
  · exact pass102
  · exact pass103
  · exact pass104
  · exact pass105
  · exact pass106
  · exact pass107
  · exact pass108
  · exact pass109
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass110 : validDisk tableValue 110 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass111 : validDisk tableValue 111 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass112 : validDisk tableValue 112 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass113 : validDisk tableValue 113 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass114 : validDisk tableValue 114 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass115 : validDisk tableValue 115 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass116 : validDisk tableValue 116 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass117 : validDisk tableValue 117 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass118 : validDisk tableValue 118 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass119 : validDisk tableValue 119 := by decide +kernel
theorem guards11 (n : ℕ) (h0 : 110 ≤ n) (h1 : n < 120) : validDisk tableValue n := by
  interval_cases n
  · exact pass110
  · exact pass111
  · exact pass112
  · exact pass113
  · exact pass114
  · exact pass115
  · exact pass116
  · exact pass117
  · exact pass118
  · exact pass119
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass120 : validDisk tableValue 120 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass121 : validDisk tableValue 121 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass122 : validDisk tableValue 122 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass123 : validDisk tableValue 123 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass124 : validDisk tableValue 124 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass125 : validDisk tableValue 125 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass126 : validDisk tableValue 126 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass127 : validDisk tableValue 127 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass128 : validDisk tableValue 128 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass129 : validDisk tableValue 129 := by decide +kernel
theorem guards12 (n : ℕ) (h0 : 120 ≤ n) (h1 : n < 130) : validDisk tableValue n := by
  interval_cases n
  · exact pass120
  · exact pass121
  · exact pass122
  · exact pass123
  · exact pass124
  · exact pass125
  · exact pass126
  · exact pass127
  · exact pass128
  · exact pass129
end A263979Disk
end

section
namespace A263979Disk
open A263979Fixed



set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass130 : validDisk tableValue 130 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass131 : validDisk tableValue 131 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass132 : validDisk tableValue 132 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass133 : validDisk tableValue 133 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass134 : validDisk tableValue 134 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass135 : validDisk tableValue 135 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass136 : validDisk tableValue 136 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass137 : validDisk tableValue 137 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass138 : validDisk tableValue 138 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private def pass139 : validDisk tableValue 139 := by decide +kernel
theorem guards13 (n : ℕ) (h0 : 130 ≤ n) (h1 : n < 140) : validDisk tableValue n := by
  interval_cases n
  · exact pass130
  · exact pass131
  · exact pass132
  · exact pass133
  · exact pass134
  · exact pass135
  · exact pass136
  · exact pass137
  · exact pass138
  · exact pass139
end A263979Disk
end

section
namespace A263979Disk
theorem guards_certified (n : ℕ) (lo : 0 ≤ n) (hi : n < 140) : validDisk tableValue n := by
  by_cases b0 : n < 10
  · exact guards0 n (by omega) b0
  by_cases b1 : n < 20
  · exact guards1 n (by omega) b1
  by_cases b2 : n < 30
  · exact guards2 n (by omega) b2
  by_cases b3 : n < 40
  · exact guards3 n (by omega) b3
  by_cases b4 : n < 50
  · exact guards4 n (by omega) b4
  by_cases b5 : n < 60
  · exact guards5 n (by omega) b5
  by_cases b6 : n < 70
  · exact guards6 n (by omega) b6
  by_cases b7 : n < 80
  · exact guards7 n (by omega) b7
  by_cases b8 : n < 90
  · exact guards8 n (by omega) b8
  by_cases b9 : n < 100
  · exact guards9 n (by omega) b9
  by_cases b10 : n < 110
  · exact guards10 n (by omega) b10
  by_cases b11 : n < 120
  · exact guards11 n (by omega) b11
  by_cases b12 : n < 130
  · exact guards12 n (by omega) b12
  exact guards13 n (by omega) hi
end A263979Disk
end

section
namespace A263979Disk
open Finset

theorem strict_dominance (k : ℕ) (hk : k<140) :
    ((∑ j ∈ range 8, ‖A263979Disks.zCombined k (j+1)‖*(3/20:ℝ)^(j+1)) +
      (24/1000*((2*(k:ℝ)+1)/8+1)+4/100) < ‖A263979Disks.zCombined k 0‖) ∧
    ((∑ j ∈ range 7, ‖A263979Disks.coeff A263979Disks.bWeight k (j+1)‖*(3/20:ℝ)^(j+1)) +
      201/1000 < ‖A263979Disks.coeff A263979Disks.bWeight k 0‖) := by
  have hw (n : ℕ) (h0 : 1≤n) (h1 : n≤131) : good tableValue n :=
    seeds_certified n h0 (by omega)
  obtain ⟨hz,hb⟩ := guards_certified k (by omega) hk
  constructor
  · have H := guard_strict _ _ 8 _ (fun j hj => zCoeff_valid tableValue k j hj hw) hz
    simpa [height] using H
  · have H := guard_strict _ _ 7 _ (fun j _ => bCoeff_valid tableValue k j hw) hb
    simpa using H


end A263979Disk
end


namespace A263979Hecke
noncomputable def chiFour : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
namespace ZeroMode
theorem chiFour_ne_one : chiFour ≠ 1 := by
  intro h
  have hval := congrArg (fun χ : DirichletCharacter ℂ 4 => χ (3 : ZMod 4)) h
  have hu : IsUnit (3 : ZMod 4) := by
    rw [show (3:ZMod 4) = -1 by decide]
    exact isUnit_one.neg
  change chiFour (3 : ZMod 4) = (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) at hval
  rw [MulChar.one_apply hu] at hval
  change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = 1 at hval
  norm_num [show ZMod.χ₄ (3 : ZMod 4) = -1 by decide] at hval

end ZeroMode
end A263979Hecke
/- Trapezoid -/
section
namespace A263979Trapezoid

open Complex Set MeasureTheory Finset
noncomputable section

def panel (A d : ℝ) (s : ℂ) (k : ℕ) : ℂ :=
  let x := A+d*k
  ((x:ℂ)^(-s)+((x+d:ℝ):ℂ)^(-s))/2 - (d:ℂ)⁻¹ * ∫ y in x..x+d, (y:ℂ)^(-s)

private def K (a b t : ℝ) : ℝ := (t-a)*(b-t)/2

/-- The exact Peano kernel for a single complex-valued trapezoid. -/
theorem panel_identity {a b : ℝ} (f f₁ f₂ : ℝ → ℂ)
    (h₁ : ∀ t ∈ uIcc a b, HasDerivAt f (f₁ t) t)
    (h₂ : ∀ t ∈ uIcc a b, HasDerivAt f₁ (f₂ t) t)
    (hc : ContinuousOn f₂ (uIcc a b)) :
    ((b-a:ℝ):ℂ)*(f a+f b)/2 - (∫ t in a..b, f t) =
      ∫ t in a..b, (K a b t:ℂ)*f₂ t := by
  let p (t : ℝ) := t-(a+b)/2
  let F (t : ℝ) := (p t:ℂ)*f t + (K a b t:ℂ)*f₁ t
  have dk (t : ℝ) : HasDerivAt (K a b) (-p t) t := by
    have e : (1*(b-t)+(t-a)*(-1))/2 = -p t := by dsimp [p]; ring
    rw [←e]
    exact (((hasDerivAt_id t).sub_const a).mul ((hasDerivAt_id t).const_sub b)).div_const 2
  have dp (t : ℝ) : HasDerivAt p 1 t := (hasDerivAt_id t).sub_const _
  have dF (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt F (f t+(K a b t:ℂ)*f₂ t) t := by
    have e : ((1:ℝ):ℂ)*f t+(p t:ℂ)*f₁ t +
        (((-p t:ℝ):ℂ)*f₁ t+(K a b t:ℂ)*f₂ t) = f t+(K a b t:ℂ)*f₂ t := by
      push_cast; ring
    rw [←e]
    exact ((dp t).ofReal_comp.mul (h₁ t ht)).add ((dk t).ofReal_comp.mul (h₂ t ht))
  have hcf : ContinuousOn f (uIcc a b) := fun x hx => (h₁ x hx).continuousAt.continuousWithinAt
  have hck : Continuous (fun t => (K a b t:ℂ)) :=
    Complex.continuous_ofReal.comp (show Continuous (K a b) by unfold K; fun_prop)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt dF
    (hcf.add (hck.continuousOn.mul hc) |>.intervalIntegrable)
  rw [intervalIntegral.integral_add (g:=fun t => (K a b t:ℂ)*f₂ t) hcf.intervalIntegrable (hck.continuousOn.mul hc).intervalIntegrable] at hi
  dsimp [F,p,K] at hi
  unfold K
  push_cast at hi ⊢
  linear_combination -hi

/-- The sharp pointwise bound 0 ≤ K ≤ (b−a)²/8 yields the required L¹ error. -/
theorem panel_l1_bound {a b : ℝ} (hab : a ≤ b) (f f₁ f₂ : ℝ → ℂ)
    (h₁ : ∀ t ∈ uIcc a b, HasDerivAt f (f₁ t) t)
    (h₂ : ∀ t ∈ uIcc a b, HasDerivAt f₁ (f₂ t) t)
    (hc : ContinuousOn f₂ (uIcc a b)) :
    ‖((b-a:ℝ):ℂ)*(f a+f b)/2 - (∫ t in a..b, f t)‖ ≤
      (b-a)^2/8 * ∫ t in a..b, ‖f₂ t‖ := by
  rw [panel_identity f f₁ f₂ h₁ h₂ hc, ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hab _ ((continuousOn_const.mul hc.norm).intervalIntegrable)
  filter_upwards with t ht
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ K a b t by
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr ht.2)) (by norm_num))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold K
  nlinarith only [sq_nonneg (2*t-a-b)]

private theorem cpow_panel_integral (A d : ℝ) (s : ℂ) (k : ℕ) (hA : 0 < A)
    (hd : 0 < d) (hs : 0 < s.re) :
    let x := A+d*k
    ‖panel A d s k‖ ≤ d/8*‖s*(s+1)‖ * ∫ t in x..x+d, t^(-s.re-2) := by
  let x := A+d*k
  have hx : 0 < x := add_pos_of_pos_of_nonneg hA (mul_nonneg hd.le (Nat.cast_nonneg _))
  have hy (t : ℝ) (ht : t ∈ uIcc x (x+d)) : 0<t := by
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact hx.trans_le ht.1
  let f (t : ℝ) := (t:ℂ)^(-s)
  let f₁ (t : ℝ) := (-s)*(t:ℂ)^(-s-1)
  let f₂ (t : ℝ) := (s*(s+1))*(t:ℂ)^(-s-2)
  have s0 : -s ≠ 0 := by intro h; rw [neg_eq_zero.mp h] at hs; exact (lt_irrefl _) hs
  have s1 : -s-1 ≠ 0 := by intro h; have e := congrArg Complex.re h; simp at e; linarith
  have d₁ (t : ℝ) (ht : t ∈ uIcc x (x+d)) : HasDerivAt f (f₁ t) t :=
    hasDerivAt_ofReal_cpow_const (hy t ht).ne' s0
  have d₂ (t : ℝ) (ht : t ∈ uIcc x (x+d)) : HasDerivAt f₁ (f₂ t) t := by
    have e := (hasDerivAt_ofReal_cpow_const (hy t ht).ne' s1).const_mul (-s)
    have he : (-s)*((-s-1)*(t:ℂ)^(-s-1-1)) = f₂ t := by
      dsimp [f₂]; rw [show -s-1-1 = -s-2 by ring]; ring
    rwa [←he]
  have hc : ContinuousOn f₂ (uIcc x (x+d)) := fun t ht =>
    ((Complex.continuousAt_ofReal_cpow_const t _ (.inr (hy t ht).ne')).const_mul _).continuousWithinAt
  have h := panel_l1_bound (a:=x) (b:=x+d) (by linarith) f f₁ f₂ d₁ d₂ hc
  have he : (∫ t in x..x+d, ‖f₂ t‖) = ‖s*(s+1)‖ * ∫ t in x..x+d, t^(-s.re-2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only [f₂]
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (hy t ht)]
    simp
  rw [he,add_sub_cancel_left] at h
  have hc' : (d:ℂ)*panel A d s k = (d:ℂ)*(f x+f (x+d))/2 - ∫ t in x..x+d, f t := by
    dsimp only [panel,f,x]
    field_simp [Complex.ofReal_ne_zero.mpr hd.ne']
  change ‖panel A d s k‖ ≤ d/8*‖s*(s+1)‖ * ∫ t in x..x+d, t^(-s.re-2)
  rw [← hc',norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd] at h
  apply le_of_mul_le_mul_left (a:=d) _ hd
  calc _ ≤ _ := h
       _ = _ := by ring

/-- Useful for a locally uniform dominating series in the continuation. -/
theorem panel_pointwise (A d : ℝ) (s : ℂ) (k : ℕ)
    (hA : 0 < A) (hd : 0 < d) (hs : 0 < s.re) :
    ‖panel A d s k‖ ≤ d^2/8 * ‖s*(s+1)‖ * (A+d*k)^(-s.re-2) := by
  let x := A+d*k
  have hx : 0 < x := by dsimp [x]; positivity
  have hm : (∫ t in x..x+d, t^(-s.re-2)) ≤ d*x^(-s.re-2) := by
    calc
      _ ≤ ∫ _ in x..x+d, x^(-s.re-2) := by
        apply intervalIntegral.integral_mono_on (by linarith) _ intervalIntegrable_const
        · intro t ht
          exact Real.rpow_le_rpow_of_nonpos hx ht.1 (by linarith)
        · apply ContinuousOn.intervalIntegrable
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          exact (Real.continuousAt_rpow_const _ _ (.inl (hx.trans_le ht.1).ne')).continuousWithinAt
      _ = _ := by simp
  calc
    _ ≤ _ := cpow_panel_integral A d s k hA hd hs
    _ ≤ d/8*‖s*(s+1)‖*(d*x^(-s.re-2)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by dsimp [x]; ring

theorem panel_estimate (A d : ℝ) (s : ℂ) (hA : 0 < A) (hd : 0 < d) (hs : 0 < s.re) :
    Summable (fun k => ‖panel A d s k‖) ∧
    ‖∑' k, panel A d s k‖ ≤ d/8*‖s*(s+1)‖/(s.re+1) * A^(-s.re-1) := by
  let C := d/8*‖s*(s+1)‖/(s.re+1)
  let V (k : ℕ) := C*(A+d*k)^(-s.re-1)
  have hC : 0≤C := by dsimp [C]; positivity
  have hV (k : ℕ) : 0≤V k := by dsimp [V]; positivity
  have one (k : ℕ) : ‖panel A d s k‖ ≤ V k-V (k+1) := by
    let x := A+d*k
    have hx : 0 < x := by dsimp [x]; positivity
    have h := cpow_panel_integral A d s k hA hd hs
    change ‖panel A d s k‖ ≤ d/8*‖s*(s+1)‖*(∫ t in x..x+d, t^(-s.re-2)) at h
    rw [integral_rpow (.inr ⟨by linarith, by
      rw [Set.uIcc_of_le (by linarith)]
      intro hz; exact hx.not_ge hz.1⟩), show -s.re-2+1 = -s.re-1 by ring] at h
    convert h using 1
    dsimp [V,C,x]; push_cast
    rw [show A+d*(k+1:ℝ) = A+d*k+d by ring]
    field_simp [show s.re+1 ≠ 0 by linarith,show -s.re-1≠0 by linarith]
    ring
  have blockBound (N : ℕ) : ∑ k ∈ range N, ‖panel A d s k‖ ≤ V 0 := by
    calc
      _ ≤ ∑ k ∈ range N, (V k-V (k+1)) := sum_le_sum fun k _ => one k
      _ = V 0 - V N := by
        have eq := Finset.sum_range_sub V N
        rw [← neg_sub (V N)]
        rw [←eq,←Finset.sum_neg_distrib]
        apply sum_congr rfl
        intro k _
        abel
      _ ≤ _ := sub_le_self _ (hV _)
  have sm := summable_of_sum_range_le (fun k => norm_nonneg (panel A d s k)) blockBound
  exact ⟨sm,(norm_tsum_le_tsum_norm sm).trans (by simpa [V,C] using sm.tsum_le_of_sum_range_le blockBound)⟩

end
end A263979Trapezoid
end

/- ZetaContinuation -/
section
open Complex Filter Set Topology Finset
noncomputable section
namespace A263979ZetaApprox

def value (s : ℂ) (k : ℕ) : ℂ := ((k : ℂ) + 128) ^ (-s)
def primitive (s : ℂ) (k : ℕ) : ℂ := ((k : ℂ) + 128) ^ (1-s)
def head (s : ℂ) : ℂ := ∑ k ∈ range 127, ((k : ℂ)+1)^(-s)
def approximant (s : ℂ) : ℂ := (s-1)*(head s + value s 0/2) + 128*value s 0
def scaledPanel (k : ℕ) (s : ℂ) : ℂ :=
  (s-1)*((value s k + value s (k+1))/2) + (primitive s (k+1) - primitive s k)

def domain : Set ℂ :=
  ({z : ℂ | 1/2 < z.re} ∩ {z : ℂ | z.re - z.im < 1}) ∩ Metric.ball 0 40

theorem domain_open : IsOpen domain :=
  ((isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt (continuous_re.sub continuous_im) continuous_const)).inter Metric.isOpen_ball

theorem domain_preconnected : IsPreconnected domain := by
  have h : Convex ℝ {z : ℂ | z.re - z.im < 1} :=
    convex_halfSpace_lt ((Complex.reLm - Complex.imLm).isLinear) 1
  exact (((convex_halfSpace_re_gt _).inter h).inter (convex_ball 0 40)).isPreconnected

theorem ne_one_of_mem {s : ℂ} (h : s∈domain) : s ≠ 1 := by
  rintro rfl
  have := h.1.2
  norm_num at this

theorem mem_domain {s : ℂ} (ha : 17/20 ≤ s.re) (hb : s.re ≤ 1) (hc : 0 ≤ s.im)
    (hd : s.im ≤ 35) (hne : s ≠ 1) : s ∈ domain := by
  refine ⟨⟨by change 1/2 < s.re; linarith, ?_⟩, ?_⟩
  · change s.re - s.im < 1
    by_contra! hn
    exact hne (Complex.ext (by simp; linarith) (by simp; linarith))
  · rw [Metric.mem_ball, dist_zero_right]
    have h := Complex.sq_norm s
    rw [Complex.normSq_apply] at h
    nlinarith [mul_nonneg (show 0 ≤ s.re+1 by linarith) (sub_nonneg.mpr hb),
      mul_nonneg (show 0 ≤ s.im+35 by linarith) (sub_nonneg.mpr hd), norm_nonneg s]

private theorem base_ne (k : ℕ) (a : ℕ) (ha : 0 < a) : (k : ℂ) + a ≠ 0 := by
  exact_mod_cast (show k + a ≠ 0 by omega)

theorem approximant_diff : Differentiable ℂ approximant := by
  have hf : Differentiable ℂ head := by
    unfold head
    exact Differentiable.fun_sum (fun k _ => differentiable_id.neg.const_cpow
      (.inl (by simpa using base_ne k 1 (by decide))))
  have hv : Differentiable ℂ (fun s => value s 0) :=
    differentiable_id.neg.const_cpow (.inl (base_ne _ 128 (by decide)))
  exact ((differentiable_id.sub_const 1).mul (hf.add (hv.div_const 2))).add (hv.const_mul 128)

theorem scaledPanel_diff (k : ℕ) : Differentiable ℂ (scaledPanel k) := by
  have hv (n : ℕ) : Differentiable ℂ (fun s => value s n) :=
    differentiable_id.neg.const_cpow (.inl (base_ne _ 128 (by decide)))
  have hp (n : ℕ) : Differentiable ℂ (fun s => primitive s n) :=
    (differentiable_id.const_sub 1).const_cpow (.inl (base_ne _ 128 (by decide)))
  exact ((differentiable_id.sub_const 1).mul (((hv k).add (hv (k+1))).div_const 2)).add
      ((hp (k+1)).sub (hp k))

private theorem partial_panel (s : ℂ) (N : ℕ) :
    ∑ k ∈ range N, scaledPanel k s =
      (s-1)*((∑ k ∈ range N, value s k)+(value s N-value s 0)/2)
        + (primitive s N-primitive s 0) := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ]; unfold scaledPanel; ring

private theorem tendsto_primitive {s : ℂ} (hs : 1 < s.re) :
    Tendsto (primitive s) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 128) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h' := (tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).comp h
  refine h'.congr (fun n => ?_)
  change ((n:ℝ)+128)^(-(s.re-1)) = ‖((n:ℂ)+128)^(1-s)‖
  rw [show (n:ℂ)+128 = (((n:ℝ)+128:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.sub_re, Complex.one_re]
  ring_nf

theorem scaled_dirichlet {s : ℂ} (hs : 1 < s.re) (hp : Summable (fun k => scaledPanel k s)) :
    (s-1)*riemannZeta s = approximant s + ∑' k, scaledPanel k s := by
  let b : ℕ → ℂ := fun n => ((n:ℂ)+1)^(-s)
  have hb : Summable b := by
    have h := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.mpr hs)
    simpa [b, cpow_neg, one_div] using h
  have hval (k : ℕ) : b (k+127) = value s k := by
    unfold b value; push_cast; ring_nf
  have hv : Summable (value s) := ((summable_nat_add_iff 127).2 hb).congr hval
  have hz : head s + ∑' k, value s k = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    simp_rw [one_div, ← cpow_neg]
    change head s + ∑' k, value s k = ∑' k, b k
    rw [← hb.sum_add_tsum_nat_add 127, tsum_congr hval]
    rfl
  have hlim := ((hv.hasSum.tendsto_sum_nat.add ((hv.tendsto_atTop_zero.sub
    (tendsto_const_nhds (x := (value s 0)))).div_const 2)).const_mul (s-1) |>.add
       ((tendsto_primitive hs).sub (tendsto_const_nhds (x := primitive s 0))))
  have hts := tendsto_nhds_unique hp.hasSum.tendsto_sum_nat
    (hlim.congr (fun n => (partial_panel s n).symm))
  have hpr : primitive s 0 = 128 * value s 0 := by
    simp only [primitive, value, Nat.cast_zero, zero_add, sub_eq_add_neg,
      cpow_add _ _ (by norm_num : (128:ℂ) ≠ 0), cpow_one]
  rw [← hz, hts, hpr]
  unfold approximant
  ring

theorem scaled_continuation {u : ℕ → ℝ} (hu : Summable u)
    (hbound : ∀ k s, s∈domain → ‖scaledPanel k s‖ ≤ u k) {s : ℂ} (hs : s∈domain) :
    (s-1)*riemannZeta s = approximant s + ∑' k, scaledPanel k s := by
  have hz : AnalyticOnNhd ℂ (fun s:ℂ => (s-1)*riemannZeta s) domain :=
    ((differentiable_id.sub_const 1).differentiableOn.mul
      (fun _ h => (differentiableAt_riemannZeta (ne_one_of_mem h)).differentiableWithinAt)
      ).analyticOnNhd domain_open
  have hw := Complex.differentiableOn_tsum_of_summable_norm hu
    (fun k => (scaledPanel_diff k).differentiableOn) domain_open hbound
  have hr := (approximant_diff.differentiableOn.add hw).analyticOnNhd domain_open
  let w : ℂ := ⟨2,3⟩
  have hwD : w ∈ domain := by
    refine ⟨⟨by norm_num [w], by norm_num [w]⟩, ?_⟩
    rw [Metric.mem_ball,dist_zero_right]
    have hi := Complex.sq_norm w
    norm_num [Complex.normSq_apply,w] at hi
    nlinarith
  apply hz.eqOn_of_preconnected_of_eventuallyEq hr domain_preconnected hwD _ hs
  filter_upwards [domain_open.mem_nhds hwD, (isOpen_lt continuous_const continuous_re).mem_nhds
    (show (1:ℝ)<w.re by norm_num [w])] with z hz' hre
  exact scaled_dirichlet hre (Summable.of_norm_bounded hu (fun k => hbound k z hz'))

end A263979ZetaApprox
end
end

/- ZetaBounds -/
section
open Complex Set
noncomputable section
namespace A263979ZetaApprox

theorem rectangular_norms {s : ℂ} (ha : 17/20 ≤ s.re) (hb : s.re ≤ 1) (hc : 0 ≤ s.im)
    (hd : s.im ≤ 35) : ‖s‖ ≤ 36 ∧ ‖s+1‖ ≤ 36 := by
  have h1 := Complex.sq_norm s
  have h2 := Complex.sq_norm (s+1)
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, add_zero] at h1 h2
  have hi := mul_nonneg (show 0 ≤ s.im+35 by linarith) (sub_nonneg.mpr hd)
  have hr := mul_nonneg (show 0 ≤ s.re+1 by linarith) (sub_nonneg.mpr hb)
  constructor <;> nlinarith [norm_nonneg s,norm_nonneg (s+1)]

private theorem rpow_floor : (7800:ℝ) ≤ (128:ℝ)^(37/20:ℝ) := by
  rw [show (37/20:ℝ) = (37:ℝ)*(20:ℝ)⁻¹ by norm_num, Real.rpow_mul (by norm_num)]
  apply (Real.le_rpow_inv_iff_of_pos (by norm_num) (by positivity) (by norm_num)).2
  norm_num

theorem panel_bound_rectangle {s : ℂ} (ha : 17/20 ≤ s.re) (hb : s.re ≤ 1) (hc : 0 ≤ s.im)
    (hd : s.im ≤ 35) : ‖∑' k, A263979Trapezoid.panel 128 1 s k‖ ≤ 23/2000 := by
  have hs : 0<s.re := by linarith
  have h := (A263979Trapezoid.panel_estimate 128 1 s (by norm_num) (by norm_num) hs).2
  obtain ⟨h1,h2⟩ := rectangular_norms ha hb hc hd
  have hmul : ‖s*(s+1)‖ ≤ 36*36 := by rw [norm_mul]; gcongr
  have hp : (128:ℝ)^(-s.re-1) ≤ 1/7800 := by
    rw [show -s.re-1 = -(s.re+1) by ring, Real.rpow_neg (by norm_num), one_div]
    exact inv_anti₀ (by norm_num) (rpow_floor.trans <| Real.rpow_le_rpow_of_exponent_le
      (by norm_num) (by linarith))
  calc
    _ ≤ _ := h
    _ ≤ (1/8 * (36*36)/(37/20))*(1/7800) := by
      gcongr
      linarith
    _ ≤ _ := by norm_num

end A263979ZetaApprox
end
end

/- ZetaTrapezoid -/
section
open Complex Filter Topology Finset
open Set (notMem_uIcc_of_lt)
noncomputable section
namespace A263979ZetaApprox

theorem scaledPanel_eq (k : ℕ) {s : ℂ} (hne : s ≠ 1) :
    scaledPanel k s = (s-1)*A263979Trapezoid.panel 128 1 s k := by
  let x : ℝ := 128 + k
  have hx : 0 < x := by dsimp [x]; positivity
  have hi := integral_cpow (a:=x) (b:=x+1) (r := -s)
    (Or.inr ⟨by simpa using hne,notMem_uIcc_of_lt hx (by linarith)⟩)
  have hval : (x:ℂ) = (k:ℂ)+128 := by dsimp [x]; push_cast; ring
  have hnext : ((x+1:ℝ):ℂ) = ((k+1:ℕ):ℂ)+128 := by rw [Complex.ofReal_add, hval]; push_cast; ring
  have hp : (1-s) ≠ 0 := sub_ne_zero.mpr hne.symm
  unfold A263979Trapezoid.panel
  simp only [one_mul, Complex.ofReal_one, inv_one]
  change _ = (s-1)* ((((x:ℂ)^(-s)+((x+1:ℝ):ℂ)^(-s))/2) - (∫ y in x..x+1, (y:ℂ)^(-s)))
  rw [hi, hval, hnext, show -s+1 = 1-s by ring]
  unfold scaledPanel value primitive
  field_simp
  ring

private def majorant (k : ℕ) : ℝ := 10000*((k:ℝ)+1)^(-2:ℝ)

private theorem majorant_summable : Summable majorant := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (show (-2:ℝ)< -1 by norm_num))
  unfold majorant
  simpa using h.mul_left 10000

private theorem majorant_bound (k : ℕ) (s : ℂ) (hs : s∈domain) :
    ‖scaledPanel k s‖ ≤ majorant k := by
  have hn : ‖s‖ < 40 := by simpa using hs.2
  have hre : 0 < s.re := lt_trans (by norm_num) hs.1.1
  have hp := A263979Trapezoid.panel_pointwise 128 1 s k (by norm_num) (by norm_num) hre
  norm_num only [one_pow,one_mul] at hp
  have hsub : ‖s-1‖ ≤ 41 := (norm_sub_le _ _).trans (by simp; linarith)
  have hadd : ‖s+1‖ ≤ 41 := (norm_add_le _ _).trans (by simp; linarith)
  have hmul : ‖s*(s+1)‖ ≤ 40*41 := by rw [norm_mul]; gcongr
  have hpow : (128+(k:ℝ))^(-s.re-2) ≤ ((k:ℝ)+1)^(-2:ℝ) := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α:=ℝ) k] : 1 ≤ 128+(k:ℝ))
      (show -s.re-2 ≤ -2 by linarith)).trans ?_
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  rw [scaledPanel_eq k (ne_one_of_mem hs),norm_mul]
  unfold majorant
  calc
    _ ≤ 41 * ((1/8)*(40*41))*(((k:ℝ)+1)^(-2:ℝ)) := by
      rw [mul_assoc 41]
      gcongr
      exact hp.trans (by gcongr)
    _ ≤ _ := by gcongr; norm_num

theorem zeta_approx_error {s : ℂ} (ha : 17/20 ≤ s.re) (hb : s.re ≤ 1)
    (hc : 0 ≤ s.im) (hd : s.im ≤ 35) (hne : s≠1) :
    ‖(s-1)*riemannZeta s-approximant s‖ ≤ ‖s-1‖*(23/2000) := by
  rw [scaled_continuation majorant_summable majorant_bound (mem_domain ha hb hc hd hne),
    add_sub_cancel_left, tsum_congr (fun k => scaledPanel_eq k hne), tsum_mul_left, norm_mul]
  gcongr
  exact panel_bound_rectangle ha hb hc hd

theorem head_eq (s : ℂ) : head s = ∑ n ∈ Icc (1:ℕ) 127, (n:ℂ)^(-s) := by
  rw [show Icc (1:ℕ) 127 = Ico 1 128 by ext n; simp; omega, Finset.sum_Ico_eq_sum_range]
  unfold head
  apply sum_congr rfl
  intro n _
  push_cast
  rw [add_comm]

theorem approximant_weighted (s : ℂ) (w : ℕ→ℤ)
    (hw : ∀ n, w n = if n<128 then 2 else if n=128 then 1 else 0) :
    approximant s = (s-1)*(∑ n ∈ Icc 1 131, (w n:ℂ)*(n:ℂ)^(-s))/2
                    + 128*(128:ℂ)^(-s) := by
  have hcut : (∑ n ∈ Icc 1 128, (w n:ℂ)*(n:ℂ)^(-s)) =
      ∑ n ∈ Icc 1 131, (w n:ℂ)*(n:ℂ)^(-s) := by
    have hsub : Icc (1:ℕ) 128 ⊆ Icc 1 131 := Finset.Icc_subset_Icc le_rfl (by decide)
    refine Finset.sum_subset hsub ?_
    intro n hn hnot
    have hn' : 128<n := by
      by_contra! h
      exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,h⟩)
    simp [hw,not_lt.mpr hn'.le, ne_of_gt hn']
  have hlt : (∑ n ∈ Icc (1:ℕ) 127, (w n:ℂ)*(n:ℂ)^(-s)) = 2*head s := by
    rw [head_eq, mul_sum]
    apply sum_congr rfl
    intro n hn
    have hn' : n<128 := by simp_all only [Finset.mem_Icc]; omega
    simp [hw,hn']
  rw [← hcut,show 128=127+1 by decide,
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 127+1), hlt]
  norm_num [approximant,value,hw]
  ring


end A263979ZetaApprox
end
end

/- ZetaDisk -/
section
open Complex Finset
noncomputable section
namespace A263979ZetaApprox

theorem two_approximant_eq_zPoly (s : ℂ) :
    2*approximant s = A263979Disks.zPoly s := by
  rw [approximant_weighted s A263979Disks.zWeight (fun _ => rfl)]
  unfold A263979Disks.zPoly A263979Disks.dirichletPoly
  ring

theorem zeta_disk_error {s : ℂ} (ha : 17/20 ≤ s.re) (hb : s.re ≤ 1)
    (hc : 0 ≤ s.im) (hd : s.im ≤ 35) (hne : s≠1) :
    ‖2*(s-1)*riemannZeta s - A263979Disks.zPoly s‖ ≤ (23/1000)*‖s-1‖ := by
  rw [← two_approximant_eq_zPoly]
  rw [show 2*(s-1)*riemannZeta s - 2*approximant s =
      2*((s-1)*riemannZeta s-approximant s) by ring, norm_mul]
  norm_num only [Complex.norm_ofNat]
  linarith [zeta_approx_error ha hb hc hd hne]


end A263979ZetaApprox
end
end

/- DiskEstimate -/
section
namespace A263979Disks
open Complex Finset
noncomputable section

theorem covering {s : ℂ} (ha : 17/20 ≤ s.re) (hb : s.re ≤ 1)
    (ht : 0 ≤ s.im) (hT : s.im ≤ 35) : ∃ k : Fin 140, ‖s-center k‖ ≤ 3/20 := by
  let m := ⌊4*s.im⌋₊
  have low : (m:ℝ) ≤ 4*s.im := Nat.floor_le (by linarith)
  have hi : 4*s.im < (m:ℝ)+1 := Nat.lt_floor_add_one _
  let k : Fin 140 := ⟨min m 139, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have kl : (k.val:ℝ) ≤ 4*s.im := le_trans (by exact_mod_cast min_le_left m 139) low
  have ku : 4*s.im ≤ (k.val:ℝ)+1 := by
    by_cases hm : m≤139
    · change 4*s.im≤((min m 139:ℕ):ℝ)+1; rw [min_eq_left hm]; exact hi.le
    · change 4*s.im≤((min m 139:ℕ):ℝ)+1; rw [min_eq_right (le_of_not_ge hm)]; norm_num; linarith
  refine ⟨k,?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤3/20)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  have hre : |s.re-37/40| ≤ 3/40 := abs_le.mpr ⟨by linarith,by linarith⟩
  have him : |s.im-(2*(k.val:ℝ)+1)/8| ≤ 1/8 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hr := pow_le_pow_left₀ (abs_nonneg _) hre 2
  have hi' := pow_le_pow_left₀ (abs_nonneg _) him 2
  simp only [sq_abs] at hr hi'
  change (s.re-37/40)*(s.re-37/40) +
    (s.im-(2*(k.val:ℝ)+1)/8)*(s.im-(2*(k.val:ℝ)+1)/8) ≤ _
  nlinarith only [hr,hi']

private theorem log_bound {n : ℕ} (hn : n ∈ Icc 1 131) : 0 ≤ Real.log n ∧ Real.log n ≤ 5 := by
  have hlo : (1:ℝ)≤n := by exact_mod_cast (mem_Icc.mp hn).1
  have hhi : (n:ℝ)≤131 := by exact_mod_cast (mem_Icc.mp hn).2
  refine ⟨Real.log_nonneg hlo,(Real.log_le_iff_le_exp (by linarith)).mpr ?_⟩
  have h : (8/3:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  calc (n:ℝ) ≤ 131 := hhi
       _ ≤ (8/3:ℝ)^5 := by norm_num
       _ ≤ (Real.exp 1)^5 := pow_le_pow_left₀ (by norm_num) h _
       _ = _ := by norm_num [←Real.exp_nat_mul]

theorem row_tail (k n : ℕ) (hn : n ∈ Icc 1 131) {s : ℂ} (h : ‖s-center k‖ ≤ 3/20) :
    ‖(n:ℂ)^(-s) - ∑ j ∈ range 8, row k n j*(s-center k)^j‖ ≤ 1/350000 := by
  let δ := s-center k
  let L := Real.log n
  let v := Complex.exp (-(center k)*(L:ℂ))
  let z : ℂ := δ*(-(L:ℂ))
  have hl := log_bound hn
  have hnorm : ‖z‖ ≤ 3/4 := by
    rw [show ‖z‖=‖δ‖*|L| by simp [z,Real.norm_eq_abs],abs_of_nonneg hl.1]
    exact (mul_le_mul h hl.2 hl.1 (by norm_num)).trans_eq (by norm_num)
  have hv : ‖v‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    simp only [Complex.mul_re, Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero, sub_zero,center]
    nlinarith only [hl.1]
  have hn0 : (0:ℝ)<n := by exact_mod_cast (mem_Icc.mp hn).1
  have hcp : (n:ℂ)^(-s)=v*Complex.exp z := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0.ne'),←Complex.exp_add]
    congr 1
    rw [← Complex.ofReal_natCast, ←Complex.ofReal_log hn0.le]
    dsimp only [z,δ,L]
    ring
  have hsum : (∑ j ∈ range 8, row k n j*(s-center k)^j) =
      v*∑ j ∈ range 8, z^j/(j.factorial:ℂ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [row,v,z,L,δ,mul_pow]
    ring
  rw [hcp,hsum,←mul_sub,norm_mul]
  calc
    _ ≤ 1 * (‖z‖^8 * (9*(40320*8:ℝ)⁻¹)) := by
      apply mul_le_mul hv _ (norm_nonneg _) zero_le_one
      simpa only [show (8:ℕ).factorial = 40320 by decide,show Nat.succ 8=9 by decide,Nat.cast_ofNat] using
        Complex.exp_bound (hnorm.trans (by norm_num)) (n:=8) (by decide)
    _ ≤ 1 * ((3/4:ℝ)^8 * (9*(40320*8:ℝ)⁻¹)) := by gcongr
    _ ≤ _ := by norm_num

theorem poly_tail (w : ℕ→ℤ) (hw : ∀ n ∈ Icc 1 131, |w n|≤2) (k : ℕ)
    {s : ℂ} (h : ‖s-center k‖ ≤ 3/20) :
    ‖dirichletPoly w s - ∑ j ∈ range 8, coeff w k j*(s-center k)^j‖ ≤ 262/350000 := by
  let u (n : ℕ) := (n:ℂ)^(-s) - ∑ j ∈ range 8, row k n j*(s-center k)^j
  have he : dirichletPoly w s - ∑ j ∈ range 8, coeff w k j*(s-center k)^j =
      ∑ n ∈ Icc 1 131, (w n:ℂ)*u n := by
    simp only [dirichletPoly,coeff,u,mul_sub,mul_sum,sum_mul,sum_sub_distrib]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro j _
    ring
  rw [he]
  calc
    _ ≤ ∑ n ∈ Icc 1 131, ‖(w n:ℂ)*u n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 1 131, (2:ℝ)*(1/350000) := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul]
      apply mul_le_mul _ (row_tail k n hn h) (norm_nonneg _) (by norm_num)
      simpa only [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,←Int.cast_abs] using
        (show ((|w n|:ℤ):ℝ)≤2 by exact_mod_cast hw n hn)
    _ = _ := by norm_num [Nat.card_Icc]

end
end A263979Disks
end

/- DiskNonzero -/
section
namespace A263979Disks
open Complex Finset

private theorem z_small (n : ℕ) : |zWeight n|≤2 := by
  unfold zWeight; split_ifs <;> decide
private theorem b_small (n : ℕ) : |bWeight n|≤2 := by
  unfold bWeight; split_ifs <;> decide

private theorem z_identity (s : ℂ) (k : ℕ) :
    (∑ j ∈ range 9, zCombined k j*(s-center k)^j) =
      (s-1)*(∑ j ∈ range 8, coeff zWeight k j*(s-center k)^j) +
      256*∑ j ∈ range 8, row k 128 j*(s-center k)^j := by
  let δ := s-center k
  change (∑ j ∈ range 9, zCombined k j*δ^j) =
    (s-1)*(∑ j ∈ range 8, coeff zWeight k j*δ^j)+256*∑ j ∈ range 8, row k 128 j*δ^j
  have e : s-1 = center k-1+δ := by dsimp [δ]; ring
  rw [e]
  norm_num [sum_range_succ,zCombined]
  ring

theorem z_tail (k : ℕ) {s : ℂ} (h : ‖s-center k‖ ≤ 3/20) :
    ‖zPoly s - ∑ j ∈ range 9, zCombined k j*(s-center k)^j‖ ≤
      ‖s-1‖*(262/350000) + 256/350000 := by
  have hz := poly_tail zWeight (fun n _ => z_small n) k h
  have hn := row_tail k 128 (by decide) h
  rw [z_identity,zPoly]
  rw [show (s-1)*dirichletPoly zWeight s + 256*(128:ℂ)^(-s) -
    ((s-1)*(∑ j ∈ range 8, coeff zWeight k j*(s-center k)^j)+
    256*∑ j ∈ range 8, row k 128 j*(s-center k)^j) =
    (s-1)*(dirichletPoly zWeight s - ∑ j ∈ range 8, coeff zWeight k j*(s-center k)^j)+
    256*((128:ℂ)^(-s)-∑ j ∈ range 8, row k 128 j*(s-center k)^j) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_ofNat]
  apply add_le_add (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  convert mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ)≤256) using 1 <;> norm_num

private theorem triangle (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

private theorem center_distance (k : ℕ) {s : ℂ} (h : ‖s-center k‖ ≤ 3/20) :
    ‖s-1‖ ≤ (2*(k:ℝ)+1)/8+1 := by
  have hd := triangle s (center k) 1
  have hx := Complex.norm_le_abs_re_add_abs_im (center k-1)
  simp only [center,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at hx
  rw [abs_of_nonneg (show (0:ℝ) ≤ (2*(k:ℝ)+1)/8 by positivity),
    abs_of_neg (by norm_num : (37/40:ℝ)-1<0)] at hx
  change ‖center k-1‖ ≤ -(37/40-1)+(2*(k:ℝ)+1)/8 at hx
  linarith only [h,hd,hx]

private theorem ne_zero_of_model (N : ℕ) (a : ℕ → ℂ) (δ Z : ℂ) (R tail : ℝ) (hδ : ‖δ‖≤R)
    (hmodel : ‖Z-∑ j ∈ range (N+1), a j*δ^j‖ ≤ tail)
    (hguard : (∑ j ∈ range N, ‖a (j+1)‖*R^(j+1))+tail < ‖a 0‖) : Z ≠ 0 := by
  intro hZ
  rw [hZ,zero_sub,norm_neg,sum_range_succ',pow_zero,mul_one] at hmodel
  let S := ∑ j ∈ range N, a (j+1)*δ^(j+1)
  have hS : ‖S‖ ≤ ∑ j ∈ range N, ‖a (j+1)‖*R^(j+1) := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum; intro j _
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hδ _) (norm_nonneg _)
  have ht := norm_sub_le (S+a 0) S
  rw [add_sub_cancel_left] at ht
  change ‖S+a 0‖ ≤ tail at hmodel
  linarith only [ht,hS,hmodel,hguard]

/-- Numerical coefficient inequalities suffice jointly for zeta and beta up to
height 35, with the explicitly allowed analytic truncation errors. -/
theorem nonzero_from_guards {s Z B : ℂ} (ha : 17/20 ≤ s.re) (hb : s.re ≤ 1)
    (ht : 0 ≤ s.im) (hT : s.im ≤ 35)
    (hZ : ‖Z-zPoly s‖ ≤ (24/1000)*‖s-1‖)
    (hB : ‖B-dirichletPoly bWeight s‖ ≤ 1/5)
    (zg : ∀ k : Fin 140, (∑ j ∈ range 8, ‖zCombined k (j+1)‖*(3/20)^(j+1))+
      (24/1000*((2*(k:ℝ)+1)/8+1)+4/100) < ‖zCombined k 0‖)
    (bg : ∀ k : Fin 140, (∑ j ∈ range 7, ‖coeff bWeight k (j+1)‖*(3/20)^(j+1))+
      201/1000 < ‖coeff bWeight k 0‖) :
    Z ≠ 0 ∧ B ≠ 0 := by
  obtain ⟨k,hk⟩ := covering ha hb ht hT
  constructor
  · apply ne_zero_of_model 8 (zCombined k) (s-center k) Z (3/20) _ hk _ (zg k)
    apply (triangle Z (zPoly s) _).trans
    have e := add_le_add hZ (z_tail k hk)
    have c := center_distance k hk
    have hk' : (k.val:ℝ) ≤ 139 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    linarith only [e,c,hk',norm_nonneg (s-1)]
  · apply ne_zero_of_model 7 (coeff bWeight k) (s-center k) B (3/20) _ hk _ (bg k)
    apply (triangle B (dirichletPoly bWeight s) _).trans
    linarith only [hB,poly_tail bWeight (fun n _ => b_small n) k hk]

end A263979Disks
end

/- PairedBeta -/
section
namespace A263979FiniteBeta

open Complex Filter Set Finset A263979Hecke
open scoped Topology

noncomputable section

def power (s : ℂ) (x : ℝ) : ℂ := (x:ℂ)^(-s)

theorem power_hasDerivAt (s : ℂ) {x : ℝ} (hs : 0 < s.re) (hx : 0 < x) :
    HasDerivAt (power s) ((-s) * (x:ℂ)^(-s-1)) x := by
  have hn : s ≠ 0 := by rintro rfl; simp at hs
  exact hasDerivAt_ofReal_cpow_const hx.ne' (neg_ne_zero.mpr hn)

theorem power_norm (s : ℂ) {x : ℝ} (hx : 0 < x) : ‖power s x‖ = x^(-s.re) := by
  unfold power
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re]

theorem power_difference (s : ℂ) (hs : 0 < s.re) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ‖power s a - power s b‖ ≤ (‖s‖ * a^(-s.re-1)) * (b-a) := by
  rw [norm_sub_rev]
  refine norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (power_hasDerivAt s hs (ha.trans_le hx.1)).hasDerivWithinAt)
    (fun x hx => ?_) b (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le hx.1),
    Complex.sub_re, Complex.neg_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx.1 (by linarith)) (norm_nonneg _)

def pair (s : ℂ) (n : ℕ) : ℂ := power s (4*n+1) - power s (4*n+3)

def pairedBeta (s : ℂ) : ℂ := ∑' n : ℕ, pair s n

private theorem pair_majorant (s : ℂ) (ε R : ℝ) (hε : 0 < ε)
    (hs : ε ≤ s.re) (hR : ‖s‖ ≤ R) (n : ℕ) :
    ‖pair s n‖ ≤ (2*R)*((n:ℝ)+1)^(-ε-1) := by
  have hp : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hbase : (n:ℝ)+1 ≤ 4*(n:ℝ)+1 := by linarith
  have hdec := Real.rpow_le_rpow_of_nonpos hp hbase (show -s.re-1 ≤ 0 by linarith)
  have hdec' := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ (n:ℝ)+1 by linarith)
    (show -s.re-1 ≤ -ε-1 by linarith)
  unfold pair
  calc
    _ ≤ (‖s‖ * (4*(n:ℝ)+1)^(-s.re-1)) * ((4*(n:ℝ)+3)-(4*(n:ℝ)+1)) :=
      power_difference s (by linarith) (by positivity) (by linarith)
    _ = 2*(‖s‖ * (4*(n:ℝ)+1)^(-s.re-1)) := by ring
    _ ≤ 2*(R*((n:ℝ)+1)^(-ε-1)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hR (hdec.trans hdec') (Real.rpow_nonneg (by positivity) _) (by linarith [norm_nonneg s]))
      (by norm_num)
    _ = _ := by ring

private theorem majorant_summable {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    Summable (fun n : ℕ => (2*R)*((n:ℝ)+1)^(-ε-1)) := by
  have h := Real.summable_nat_rpow.mpr (show -ε-1 < -1 by linarith)
  have hshift := (summable_nat_add_iff 1).mpr h
  simpa only [Nat.cast_add, Nat.cast_one] using hshift.mul_left (2*R)

theorem pair_summable (s : ℂ) (hs : 0 < s.re) : Summable (pair s) := by
  apply Summable.of_norm_bounded (majorant_summable hs ‖s‖)
  exact pair_majorant s _ _ hs le_rfl le_rfl

private theorem pair_differentiable (n : ℕ) : Differentiable ℂ (fun s => pair s n) := by
  intro s
  have hpow (x : ℝ) (hx : 0 < x) : DifferentiableAt ℂ (fun w => power w x) s :=
    differentiableAt_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  exact (hpow _ (by positivity)).sub (hpow _ (by positivity))

private theorem pairedBeta_differentiableOn : DifferentiableOn ℂ pairedBeta {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  let U := {w : ℂ | s.re/2 < w.re ∧ ‖w‖ < ‖s‖+1}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hsum := differentiableOn_tsum_of_summable_norm
    (majorant_summable (show 0 < s.re/2 by linarith) (‖s‖+1))
    (fun n => (pair_differentiable n).differentiableOn) hU
    (fun n w hw => by
      have hw' : s.re/2 < w.re ∧ ‖w‖ < ‖s‖+1 := hw
      exact pair_majorant w _ _ (by linarith) hw'.1.le hw'.2.le n)
  have hmem : s ∈ U := by change s.re/2 < s.re ∧ ‖s‖ < ‖s‖+1; exact ⟨by linarith, by linarith⟩
  exact (hsum.differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt

private theorem char_value (n : ℕ) : chiFour (n:ZMod 4) =
    if n%2=0 then 0 else if n%4=1 then 1 else -1 := by
  change ((ZMod.χ₄ (n:ZMod 4) : ℤ):ℂ) = _
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

private theorem dirichlet_term {s : ℂ} (hs : s ≠ 0) (n : ℕ) :
    LSeries.term (fun k => chiFour k) s n = chiFour n * power s n := by
  rw [LSeries.term_of_ne_zero' hs, div_eq_mul_inv, power, Complex.cpow_neg, Complex.ofReal_natCast]

private theorem finite_four_blocks {s : ℂ} (hs : s ≠ 0) (N : ℕ) :
    ∑ k ∈ range (4*N), LSeries.term (fun n => chiFour n) s k = ∑ n ∈ range N, pair s n := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 4*(n+1)=4*n+1+1+1+1 by omega]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    simp only [dirichlet_term hs]
    rw [char_value (4*n), char_value (4*n+1), char_value (4*n+2), char_value (4*n+3)]
    norm_num [pair, show (4*n)%2=0 by omega,
      show (4*n+1)%2=1 by omega, show (4*n+2)%2=0 by omega,
      show (4*n+3)%2=1 by omega, show (4*n+1)%4=1 by omega,
      show (4*n+3)%4=3 by omega, Nat.cast_add, Nat.cast_mul]
    ring

private theorem paired_eq_right {s : ℂ} (hs : 1 < s.re) :
    pairedBeta s = chiFour.LFunction s := by
  have hn : s ≠ 0 := by rintro rfl; norm_num at hs
  have hseries : HasSum (fun n => LSeries.term (fun k => chiFour k) s n) (chiFour.LFunction s) := by
    rw [chiFour.LFunction_eq_LSeries hs]
    exact (DirichletCharacter.LSeriesSummable_of_one_lt_re chiFour hs).LSeriesHasSum
  have hmul : Tendsto (fun n : ℕ => 4*n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have hp := ((pair_summable s (by linarith)).hasSum).tendsto_sum_nat
  have hf := hseries.tendsto_sum_nat.comp hmul
  change Tendsto (fun n => ∑ k ∈ range (4*n), LSeries.term (fun j => chiFour j) s k) atTop
    (𝓝 (chiFour.LFunction s)) at hf
  simp_rw [finite_four_blocks hn] at hf
  exact tendsto_nhds_unique hp hf

/-- Paired series for the quadratic character modulo four on its entire
conditional convergence half-plane. -/
theorem paired_eq_beta {s : ℂ} (hs : 0 < s.re) : pairedBeta s = chiFour.LFunction s := by
  let U := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hbeta : DifferentiableOn ℂ chiFour.LFunction U :=
    (DirichletCharacter.differentiable_LFunction ZeroMode.chiFour_ne_one).differentiableOn
  have hevent : pairedBeta =ᶠ[𝓝 (2:ℂ)] chiFour.LFunction := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2:ℂ) ∈ {x : ℂ | 1 < x.re} by simp)] with z hz
    exact paired_eq_right hz
  have heq := (pairedBeta_differentiableOn.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (hbeta.analyticOnNhd hU) (convex_halfSpace_re_gt 0).isPreconnected (z₀ := (2:ℂ))
    (by norm_num [U]) hevent
  exact heq hs

end
end A263979FiniteBeta
end

/- BetaApprox -/
section
namespace A263979FiniteBeta

open Complex Filter Set Finset A263979Trapezoid A263979Hecke MeasureTheory
open scoped Topology

noncomputable section

private theorem power_integrable (s : ℂ) (hs : 0 < s.re) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (power s) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  exact (power_hasDerivAt s hs ((lt_min ha hb).trans_le hx.1)).continuousAt.continuousWithinAt

private theorem panel_sum (s : ℂ) (hs : 0 < s.re) (A d : ℝ) (hA : 0 < A) (hd : 0 < d)
    (N : ℕ) :
    ∑ k ∈ range N, panel A d s k =
      (∑ k ∈ range N, power s (A+d*k)) - power s A/2 + power s (A+d*N)/2 -
        (d:ℂ)⁻¹*(∫ x in A..A+d*N, power s x) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hn : 0 < A+d*(n:ℝ) := by positivity
    have hn' : 0 < A+d*(n:ℝ)+d := by positivity
    rw [sum_range_succ, ih, sum_range_succ,
      show A+d*((n+1:ℕ):ℝ) = A+d*(n:ℝ)+d by push_cast; ring]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (power_integrable s hs hA hn) (power_integrable s hs hn hn')]
    unfold panel power
    ring

private theorem power_along_tendsto (s : ℂ) (hs : 0 < s.re) (A d : ℝ)
    (hA : 0 < A) (hd : 0 < d) :
    Tendsto (fun n : ℕ => power s (A+d*n)) atTop (𝓝 0) := by
  have harg : Tendsto (fun n : ℕ => A+d*(n:ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨j,hj⟩ := exists_nat_ge ((b-A)/d)
    filter_upwards [eventually_ge_atTop j] with k hk
    have hk' : (j:ℝ) ≤ k := by exact_mod_cast hk
    have hh := (div_le_iff₀ hd).mp (hj.trans hk')
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine ((tendsto_rpow_neg_atTop hs).comp harg).congr (fun n => ?_)
  exact (power_norm s (by positivity)).symm

private theorem short_integral_tendsto (s : ℂ) (hs : 0 < s.re) (A B d : ℝ)
    (hA : 0 < A) (hAB : A ≤ B) (hd : 0 < d) :
    Tendsto (fun n : ℕ => ∫ x in A+d*n..B+d*n, power s x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ => ‖power s (A+d*n)‖*(B-A))
    (fun _ => norm_nonneg _) (fun n => ?_) ?_
  · have ha : 0 < A+d*(n:ℝ) := by positivity
    have hb : A+d*(n:ℝ) ≤ B+d*n := by linarith
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := A+d*n) (b := B+d*n) (C := ‖power s (A+d*n)‖)
      (f := power s) fun x hx => by
        have hx' : x ∈ Ioc (A+d*n) (B+d*n) := by rwa [uIoc_of_le hb] at hx
        rw [power_norm s (ha.trans_le hx'.1.le), power_norm s ha]
        exact Real.rpow_le_rpow_of_nonpos ha hx'.1.le (by linarith)
    simpa only [show B+d*(n:ℝ)-(A+d*n)=B-A by ring,
      abs_of_nonneg (sub_nonneg.mpr hAB)] using h
  · simpa using (tendsto_zero_iff_norm_tendsto_zero.mp
      (power_along_tendsto s hs A d hA hd)).mul_const (B-A)

private theorem paired_tail_identity (s : ℂ) (hs : 0 < s.re) :
    (∑' n : ℕ, pair s (n+32)) =
      ((∑' n : ℕ, panel 129 4 s n)-(∑' n : ℕ, panel 131 4 s n)) +
      (power s 129-power s 131)/2 + (4:ℂ)⁻¹*(∫ x in 129..131, power s x) := by
  have hA := (panel_estimate 129 4 s (by norm_num) (by norm_num) hs).1.of_norm
  have hB := (panel_estimate 131 4 s (by norm_num) (by norm_num) hs).1.of_norm
  have ht := ((summable_nat_add_iff 32).mpr (pair_summable s hs)).hasSum.tendsto_sum_nat
  have hv := ((hA.hasSum.tendsto_sum_nat.sub hB.hasSum.tendsto_sum_nat).add
      (tendsto_const_nhds (x := (power s 129-power s 131)/2))).add
      (tendsto_const_nhds (x := (4:ℂ)⁻¹*(∫ x in 129..131, power s x)))
  have he := (((power_along_tendsto s hs 129 4 (by norm_num) (by norm_num)).sub
    (power_along_tendsto s hs 131 4 (by norm_num) (by norm_num))).div_const (2:ℂ)).add
      ((short_integral_tendsto s hs 129 131 4 (by norm_num) (by norm_num) (by norm_num)).const_mul ((4:ℂ)⁻¹))
  have hlimit := hv.sub he
  simp only [sub_zero, zero_div, mul_zero, add_zero] at hlimit
  refine tendsto_nhds_unique ht (hlimit.congr ?_)
  intro N
  rw [panel_sum s hs 129 4 (by norm_num) (by norm_num),
      panel_sum s hs 131 4 (by norm_num) (by norm_num)]
  have ha : 0 < (129+4*(N:ℝ)) := by positivity
  have hb : 0 < (131+4*(N:ℝ)) := by positivity
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (power_integrable s hs (by norm_num : (0:ℝ)<129) ha) (power_integrable s hs ha hb)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (power_integrable s hs (by norm_num : (0:ℝ)<129) (by norm_num : (0:ℝ)<131))
    (power_integrable s hs (by norm_num : (0:ℝ)<131) hb)
  have hI : (∫ x in (129:ℝ)..129+4*N,power s x)-(∫ x in (131:ℝ)..131+4*N, power s x) =
      (∫ x in (129:ℝ)..131,power s x)-(∫ x in (129+4*(N:ℝ))..131+4*N,power s x) := by
    linear_combination h₁-h₂
  have hf : (∑ k ∈ range N, pair s (k+32)) =
      (∑ k ∈ range N, power s (129+4*k))-(∑ k ∈ range N, power s (131+4*k)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold pair
    push_cast
    rw [show 4*((k:ℝ)+32)+1=129+4*k by ring,
      show 4*((k:ℝ)+32)+3=131+4*k by ring]
  rw [hf]
  norm_num only [Complex.ofReal_ofNat]
  linear_combination -((4:ℂ)⁻¹)*hI

def betaPolynomial (s : ℂ) : ℂ :=
  (∑ k ∈ range 32, pair s k) + power s 129 - power s 131 / 2

private theorem beta_error_identity (s : ℂ) (hs : 0 < s.re) :
    chiFour.LFunction s-betaPolynomial s =
      (∑' n : ℕ, panel 129 4 s n) - (∑' n : ℕ, panel 131 4 s n) +
        (4:ℂ)⁻¹ * (∫ x in 129..131, (power s x - power s 129)) := by
  rw [← paired_eq_beta hs, pairedBeta, ← (pair_summable s hs).sum_add_tsum_nat_add 32,
    paired_tail_identity s hs, betaPolynomial, intervalIntegral.integral_sub
      (power_integrable s hs (by norm_num) (by norm_num)) intervalIntegrable_const]
  rw [intervalIntegral.integral_const, show (131:ℝ)-129=2 by norm_num, Complex.real_smul]
  norm_num only [Complex.ofReal_ofNat]
  ring

private theorem power128_budget (σ : ℝ) (hσ : 17/20 ≤ σ) : (128:ℝ)^(-σ-1) ≤ 1/7600 := by
  have hp : (7600:ℝ) ≤ (128:ℝ)^((37:ℝ)/20) := by
    rw [show (128:ℝ)^((37:ℝ)/20) = ((128:ℝ)^(37:ℝ))^((20:ℝ)⁻¹) by
      rw [← Real.rpow_mul (by norm_num)]; congr 1]
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num) (by norm_num)
      (show 0 < (20:ℝ) by norm_num)).2
    norm_num [Real.rpow_natCast]
  calc
    _ ≤ (128:ℝ)^(-(37/20)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = ((128:ℝ)^(37/20))⁻¹ := Real.rpow_neg (by norm_num) _
    _ ≤ _ := by
      simpa only [one_div] using
        (inv_le_inv₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)).mpr hp

/-- Uniform elementary error bound for the degree-four character's finite
Dirichlet polynomial on the small rectangle used in the root proof. -/
theorem beta_approx_error (s : ℂ) (hslo : 17/20 ≤ s.re) (hshi : s.re ≤ 1)
    (htlo : 0 ≤ s.im) (hthi : s.im ≤ 35) :
    ‖chiFour.LFunction s-betaPolynomial s‖ ≤ 1/10 := by
  have hs : 0 < s.re := by linarith
  have norm36 : ‖s‖ ≤ 36 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [mul_nonneg (sub_nonneg.mpr hshi) (show 0 ≤ 1+s.re by linarith),
      mul_nonneg (sub_nonneg.mpr hthi) (show 0 ≤ 35+s.im by linarith)]
  have norm36' : ‖s+1‖ ≤ 36 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    nlinarith [mul_nonneg (sub_nonneg.mpr hshi) (show 0 ≤ 3+s.re by linarith),
      mul_nonneg (sub_nonneg.mpr hthi) (show 0 ≤ 35+s.im by linarith)]
  have hS : ‖s*(s+1)‖ ≤ 36*36 := by
    rw [norm_mul]
    exact mul_le_mul norm36 norm36' (norm_nonneg _) (by norm_num)
  have hD : ‖s*(s+1)‖ / (s.re+1) ≤ 701 := by
    exact (div_le_iff₀ (by linarith)).2 (by linarith)
  have hb := power128_budget s.re hslo
  have hn (A : ℝ) (hA : 128 ≤ A) : ‖∑' n : ℕ, panel A 4 s n‖ ≤ (701/2)/7600 := by
    have h := (panel_estimate A 4 s (by linarith) (by norm_num) hs).2
    have he := (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<128) hA
      (by linarith : -s.re-1≤0)).trans hb
    calc
      _ ≤ (‖s*(s+1)‖ / (s.re+1)/2)*A^(-s.re-1) := h.trans_eq (by ring)
      _ ≤ (701/2)/7600 := by
        simpa [div_eq_mul_inv] using mul_le_mul (div_le_div_of_nonneg_right hD (by norm_num : (0:ℝ)≤2))
          he (Real.rpow_nonneg (by linarith) _) (by norm_num : (0:ℝ)≤701/2)
  have ha₁ := hn 129 (by norm_num)
  have ha₂ := hn 131 (by norm_num)
  have hi : ‖∫ x in (129:ℝ)..131, (power s x-power s 129)‖ ≤ 144/7600 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (129:ℝ)) (b := 131) (C := (72:ℝ)/7600) (f := fun x => power s x-power s 129)
      fun x hx => by
        rw [uIoc_of_le (by norm_num : (129:ℝ)≤131)] at hx
        rw [norm_sub_rev]
        have hn := power_difference s hs (a := 129) (b := x) (by norm_num) hx.1.le
        have he := (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<128)
          (by norm_num : (128:ℝ)≤129) (by linarith : -s.re-1≤0)).trans hb
        have hp := mul_le_mul norm36 he (Real.rpow_nonneg (by norm_num) _) (by norm_num)
        exact hn.trans (by
          calc
            _ ≤ (36*(1/7600:ℝ))*2 := mul_le_mul hp (by linarith [hx.2]) (by linarith [hx.1]) (by norm_num)
            _ = _ := by norm_num)
    norm_num at h ⊢
    exact h
  rw [beta_error_identity s hs]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_inv, Complex.norm_ofNat]
  linarith only [(norm_sub_le _ _).trans (add_le_add ha₁ ha₂), hi]



end
end A263979FiniteBeta
end

/- BetaDisk -/
section
namespace A263979FiniteBeta

open Complex Finset A263979Disks A263979Hecke

noncomputable section

set_option maxHeartbeats 500000 in
theorem two_approximant_eq_bPoly (s : ℂ) :
    2*betaPolynomial s = dirichletPoly bWeight s := by
  unfold dirichletPoly
  rw [show Icc (1:ℕ) 131 = Ico 1 132 by ext n; simp; omega, sum_Ico_eq_sum_range]
  norm_num [betaPolynomial, pair, power, bWeight, sum_range_succ]
  ring

theorem beta_disk_error {s : ℂ} (ha : 17/20 ≤ s.re) (hb : s.re ≤ 1)
    (hc : 0 ≤ s.im) (hd : s.im ≤ 35) :
    ‖2*chiFour.LFunction s - dirichletPoly bWeight s‖ ≤ 1/5 := by
  rw [← two_approximant_eq_bPoly]
  rw [show 2*chiFour.LFunction s - 2*betaPolynomial s =
      2*(chiFour.LFunction s-betaPolynomial s) by ring, norm_mul]
  norm_num only [Complex.norm_ofNat]
  linarith only [beta_approx_error s ha hb hc hd]



end
end A263979FiniteBeta
end

namespace A263979ThinCertificate
open A263979Disks A263979Hecke

theorem rectangle_of_dominance
    (hg : ∀ k : ℕ, k<140 →
      ((∑ j ∈ Finset.range 8, ‖zCombined k (j+1)‖*(3/20:ℝ)^(j+1)) +
       (24/1000*((2*(k:ℝ)+1)/8+1)+4/100) < ‖zCombined k 0‖) ∧
      ((∑ j ∈ Finset.range 7, ‖coeff bWeight k (j+1)‖*(3/20:ℝ)^(j+1)) +
       201/1000 < ‖coeff bWeight k 0‖)) :
    ∀ s : ℂ, 17/20 < s.re → s.re < 1 → 0 ≤ s.im → s.im ≤ 35 →
    riemannZeta s * DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s ≠ 0 := by
  intro s ha hb hc hd
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hb
  have hz := A263979ZetaApprox.zeta_disk_error ha.le hb.le hc hd h1
  have hbeta := A263979FiniteBeta.beta_disk_error ha.le hb.le hc hd
  have h := nonzero_from_guards ha.le hb.le hc hd
    (hz.trans (mul_le_mul_of_nonneg_right (by norm_num : (23/1000:ℝ) ≤ 24/1000) (norm_nonneg _)))
    hbeta (fun k => (hg k k.isLt).1) (fun k => (hg k k.isLt).2)
  apply mul_ne_zero
  · intro hh
    apply h.1
    simp [hh]
  · intro hh
    apply h.2
    change chiFour.LFunction s = 0 at hh
    simp [hh]

end A263979ThinCertificate

theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1.H1 :=
  A263979ThinCertificate.rectangle_of_dominance A263979Disk.strict_dominance
