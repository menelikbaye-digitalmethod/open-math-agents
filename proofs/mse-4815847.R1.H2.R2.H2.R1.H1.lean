import OMAReductions.R_mse_4815847_R1_H2_R2_H2_R1
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod

-- Prop-valued helper abbreviations keep elaboration sequential.
-- Every proof body is checked by the Lean kernel.

namespace PascalTaylor

def A (j q : ℚ) : ℚ := (9*j^2+12*j*q-j+4*q^2)/4

def B (j q : ℚ) : ℚ :=
  (81*j^4+216*j^3*q-54*j^3+216*j^2*q^2-72*j^2*q+39*j^2+
    96*j*q^3-24*j*q^2+48*j*q-2*j+16*q^4+16*q^2)/32

def D (m j q : ℚ) : ℚ := (2*m-j)*(m+j+q+1)
def U (m j q : ℚ) : ℚ := 2*(m-2*j-q)*(m-2*j-q-1)
def P (m j q : ℚ) : ℚ := 1-A j q/m+B j q/m^2

def L (j q : ℚ) : ℚ :=
  (729*j^5+2430*j^4*q+810*j^4+3240*j^3*q^2+2700*j^3*q+1539*j^3+
    2160*j^2*q^3+3240*j^2*q^2+3618*j^2*q+1194*j^2+
    720*j*q^4+1680*j*q^3+2832*j*q^2+2004*j*q+600*j+
    96*q^5+320*q^4+736*q^3+832*q^2+512*q+128)/32

def Q (j q : ℚ) : ℚ :=
  -(729*j^6+2673*j^5*q+243*j^5+4050*j^4*q^2+1080*j^4*q+729*j^4+
    3240*j^3*q^3+1620*j^3*q^2+1791*j^3*q+741*j^3+
    1440*j^2*q^4+1080*j^2*q^3+1518*j^2*q^2+1236*j^2*q+294*j^2+
    336*j*q^5+320*j*q^4+480*j*q^3+556*j*q^2+252*j*q+64*j+
    32*q^6+32*q^5+32*q^4+32*q^3)/32

def E (j : ℚ) : ℚ := 2*(j+3)^6

set_option maxHeartbeats 500000 in
abbrev residual (m j q : ℚ) (hm : m ≠ 0) :
    m^2*(D m j q*P m (j+1) q-U m j q*P m j q)=m*L j q+Q j q := by
  unfold D U P A B L Q
  field_simp (disch := first | assumption | positivity | norm_num only)
  <;> ring

private abbrev q_cases (q : ℤ) (hq : -1 ≤ q ∧ q ≤ 2) :
    q = -1 ∨ q = 0 ∨ q = 1 ∨ q = 2 := by omega

set_option maxHeartbeats 500000 in
abbrev denominator_bounds (m j : ℕ) (hj : 1 ≤ j) (hm : 4*(j+3) ≤ m)
    (q : ℤ) (hq : -1 ≤ q ∧ q ≤ 2) :
    (m:ℚ)^2 ≤ D m j q ∧ 0 ≤ U m j q ∧ U m j q ≤ D m j q := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hm
  rcases q_cases q hq with rfl|rfl|rfl|rfl
  all_goals
    norm_num only [Int.cast_ofNat]
    unfold D U
    push_cast
    constructor
    · apply sub_nonneg.mp
      ring_nf
      positivity
    · constructor
      · ring_nf; positivity
      · apply sub_nonneg.mp
        ring_nf
        positivity

set_option maxHeartbeats 500000 in
abbrev residual_budget (m j : ℕ) (hj : 1 ≤ j) (hm : 4*(j+3) ≤ m)
    (q : ℤ) (hq : -1 ≤ q ∧ q ≤ 2) :
    -(D m j q*(E ((j:ℚ)+1)-E j)) ≤ (m:ℚ)^2*L j q+m*Q j q ∧
      (m:ℚ)^2*L j q+m*Q j q ≤ D m j q*(E ((j:ℚ)+1)-E j) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hm
  rcases q_cases q hq with rfl|rfl|rfl|rfl <;>
    constructor <;> apply sub_nonneg.mp <;>
    (norm_num only [Int.cast_ofNat]
     unfold D E L Q
     push_cast
     ring_nf
     positivity)

set_option maxHeartbeats 500000 in
abbrev step_error (m j : ℕ) (hj : 1 ≤ j) (hm : 4*(j+3) ≤ m)
    (q : ℤ) (hq : -1 ≤ q ∧ q ≤ 2) (x y : ℚ)
    (hrec : D m j q*y=U m j q*x)
    (hx : -E j ≤ (m:ℚ)^3*(x-P m j q) ∧
      (m:ℚ)^3*(x-P m j q) ≤ E j) :
    -E ((j:ℚ)+1) ≤ (m:ℚ)^3*(y-P m ((j:ℚ)+1) q) ∧
      (m:ℚ)^3*(y-P m ((j:ℚ)+1) q) ≤ E ((j:ℚ)+1) := by
  have hmp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨hd,hu,hud⟩ := denominator_bounds m j hj hm q hq
  have hdp : 0 < D m j q := lt_of_lt_of_le (sq_pos_of_pos hmp) hd
  have he : 0 ≤ E (j:ℚ) := by unfold E; positivity
  have hb := residual_budget m j hj hm q hq
  have hr := residual (m:ℚ) j q (ne_of_gt hmp)
  have hid : D m j q*((m:ℚ)^3*(y-P m ((j:ℚ)+1) q))=
      U m j q*((m:ℚ)^3*(x-P m j q))-((m:ℚ)^2*L j q+m*Q j q) := by
    linear_combination (m:ℚ)^3*hrec-(m:ℚ)*hr
  have hxl := mul_le_mul_of_nonneg_left hx.1 hu
  have hxu := mul_le_mul_of_nonneg_left hx.2 hu
  have hbound := mul_le_mul_of_nonneg_right hud he
  constructor
  · apply (mul_le_mul_iff_of_pos_left hdp).mp
    rw [hid]
    linear_combination hxl+hbound+hb.2
  · apply (mul_le_mul_iff_of_pos_left hdp).mp
    rw [hid]
    linear_combination hxu+hbound+hb.1

end PascalTaylor


namespace PascalTaylor

def baseDen (m : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => m+1
  | 2 => (m+1)*(m+2)
  | _ => (m+1)*(m+2)*(m+3)

def baseNum (m : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => m-1
  | 2 => (m-1)*(m-2)
  | _ => (m-1)*(m-2)*(m-3)

def baseValue (m : ℚ) (q : ℕ) : ℚ := baseNum m q/baseDen m q

set_option maxHeartbeats 500000 in
abbrev base_den_pos (m : ℕ) (q : ℕ) : 0 < baseDen m q := by
  unfold baseDen
  split <;> positivity

set_option maxHeartbeats 500000 in
abbrev base_identity (m : ℕ) (hm : 0 < m) (q : ℕ) :
    baseDen m q*((m:ℚ)^3*(baseValue m q-P m 1 ((q:ℚ)-1)))=
      (m:ℚ)^3*baseNum m q-baseDen m q*((m:ℚ)^3-
        A 1 ((q:ℚ)-1)*m^2+B 1 ((q:ℚ)-1)*m) := by
  have hm0 : (m:ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast hm)
  have hd0 := ne_of_gt (base_den_pos m q)
  unfold baseValue P
  field_simp (disch := first | assumption | positivity | norm_num only)
  <;> ring

set_option maxHeartbeats 500000 in
abbrev base_budget (m : ℕ) (hm : 16 ≤ m) (q : ℕ) (hq : q ≤ 3) :
    -(baseDen m q*E 1) ≤
      (m:ℚ)^3*baseNum m q-baseDen m q*((m:ℚ)^3-
        A 1 ((q:ℚ)-1)*m^2+B 1 ((q:ℚ)-1)*m) ∧
    (m:ℚ)^3*baseNum m q-baseDen m q*((m:ℚ)^3-
        A 1 ((q:ℚ)-1)*m^2+B 1 ((q:ℚ)-1)*m) ≤ baseDen m q*E 1 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hcases : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by omega
  rcases hcases with rfl|rfl|rfl|rfl <;>
    constructor <;> apply sub_nonneg.mp <;>
    (norm_num only [baseDen,baseNum,Nat.cast_add,Nat.cast_ofNat]
     unfold A B E
     push_cast
     ring_nf
     positivity)

set_option maxHeartbeats 500000 in
abbrev base_error (m : ℕ) (hm : 16 ≤ m) (q : ℕ) (hq : q ≤ 3) :
    -E 1 ≤ (m:ℚ)^3*(baseValue m q-P m 1 ((q:ℚ)-1)) ∧
      (m:ℚ)^3*(baseValue m q-P m 1 ((q:ℚ)-1)) ≤ E 1 := by
  have hd := base_den_pos m q
  have hi := base_identity m (by omega) q
  have hb := base_budget m hm q hq
  constructor
  · apply (mul_le_mul_iff_of_pos_left hd).mp
    rw [hi]
    simpa only [mul_neg] using hb.1
  · apply (mul_le_mul_iff_of_pos_left hd).mp
    rw [hi]
    exact hb.2

end PascalTaylor


namespace PascalTaylor

def coef (m j q : ℕ) : ℚ := (2*m-j).choose (m+j+q-1)
def center (m : ℕ) : ℚ := (2*m).choose m
def normalized (m j q : ℕ) : ℚ := 2^j*coef m j q/center m

set_option maxHeartbeats 300000 in
abbrev center_pos (m : ℕ) : 0 < center m := by
  unfold center
  exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)

set_option maxHeartbeats 300000 in
abbrev choose_down (r k : ℕ) (hk : k ≤ r) :
    ((r.choose (k+1):ℕ):ℚ)*((r:ℚ)+1)*(k+1)=
      ((r+1).choose k:ℚ)*((r:ℚ)+1-k)*((r:ℚ)-k) := by
  have h0 := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_mul_succ_eq r k)
  have h1 := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_succ_right_eq r k)
  push_cast [Nat.cast_sub (by omega : k ≤ r+1)] at h0
  push_cast [Nat.cast_sub hk] at h1
  push_cast
  linear_combination ((r:ℚ)+1)*h1+((r:ℚ)-k)*h0

set_option maxHeartbeats 500000 in
abbrev normalized_recurrence (m j q : ℕ) (hj : 1 ≤ j)
    (hm : 4*(j+3) ≤ m) (hq : q ≤ 3) :
    D m j ((q:ℚ)-1)*normalized m (j+1) q=
      U m j ((q:ℚ)-1)*normalized m j q := by
  let r := 2*m-j-1
  let k := m+j+q-1
  have hk : k ≤ r := by dsimp [r,k]; omega
  have hh := choose_down r k hk
  have hr : r+1=2*m-j := by dsimp [r]; omega
  have hrow : 2*m-(j+1)=r := by dsimp [r]; omega
  have hcol : m+(j+1)+q-1=k+1 := by dsimp [k]; omega
  have hc0 : ((r+1).choose k:ℚ)=coef m j q := by simp only [coef,hr,k]
  have hc1 : (r.choose (k+1):ℚ)=coef m (j+1) q := by rw [coef,hrow,hcol]
  have hri : (r:ℚ)=2*(m:ℚ)-j-1 := by
    exact_mod_cast (show (r:ℤ)=2*(m:ℤ)-j-1 by dsimp [r]; omega)
  have hki : (k:ℚ)=(m:ℚ)+j+q-1 := by
    exact_mod_cast (show (k:ℤ)=(m:ℤ)+j+q-1 by dsimp [k]; omega)
  rw [hc0,hc1,hri,hki] at hh
  unfold D U normalized
  rw [pow_succ]
  linear_combination (2:ℚ)^j*2/center m*hh

set_option maxHeartbeats 500000 in
abbrev normalized_base_zero (m : ℕ) (hm : 1 ≤ m) : normalized m 1 0=1 := by
  have hr : 2*m-1+1=2*m := by omega
  have hk : m-1+1=m := by omega
  have h := Nat.choose_succ_succ (2*m-1) (m-1)
  simp only [Nat.succ_eq_add_one] at h
  rw [hr,hk] at h
  have hs := Nat.choose_symm (show m-1 ≤ 2*m-1 by omega)
  rw [show 2*m-1-(m-1)=m by omega] at hs
  have hc : center m=2*coef m 1 0 := by
    unfold center coef
    rw [show m+1+0-1=m by omega]
    rw [h,← hs]
    push_cast
    ring
  unfold normalized
  norm_num only []
  rw [← hc]
  exact div_self (ne_of_gt (center_pos m))

set_option maxHeartbeats 500000 in
abbrev normalized_base_adjacent (m q : ℕ) (hm : 16 ≤ m) (hq : q ≤ 2) :
    ((m:ℚ)+q+1)*normalized m 1 (q+1)=
      ((m:ℚ)-q-1)*normalized m 1 q := by
  have h := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_succ_right_eq (2*m-1) (m+q))
  push_cast [Nat.cast_sub (by omega : m+q ≤ 2*m-1)] at h
  have hrow : 2*m-1=2*m-1 := rfl
  have h0 : m+1+q-1=m+q := by omega
  have h1 : m+1+(q+1)-1=m+q+1 := by omega
  unfold normalized coef
  rw [h0,h1]
  norm_num only []
  have hr : ((2*m-1:ℕ):ℚ)=2*(m:ℚ)-1 := by
    exact_mod_cast (show ((2*m-1:ℕ):ℤ)=2*(m:ℤ)-1 by omega)
  rw [hr] at h
  linear_combination 2/center m*h

set_option maxHeartbeats 500000 in
abbrev normalized_base (m q : ℕ) (hm : 16 ≤ m) (hq : q ≤ 3) :
    normalized m 1 q=baseValue m q := by
  have h0 := normalized_base_zero m (by omega)
  have h1 := normalized_base_adjacent m 0 hm (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero])
  have h2 := normalized_base_adjacent m 1 hm (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero])
  have h3 := normalized_base_adjacent m 2 hm (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero])
  norm_num only [Nat.cast_ofNat, Nat.zero_add, Nat.add_zero] at h1 h2 h3
  have hcases : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by omega
  rcases hcases with rfl|rfl|rfl|rfl
  · simpa only [baseValue, baseDen, baseNum, ne_eq, one_ne_zero, not_false_eq_true, div_self] using h0
  · unfold baseValue
    apply (eq_div_iff (ne_of_gt (base_den_pos m 1))).mpr
    norm_num only [baseDen,baseNum]
    push_cast
    linear_combination h1+((m:ℚ)-1)*h0
  · unfold baseValue
    apply (eq_div_iff (ne_of_gt (base_den_pos m 2))).mpr
    norm_num only [baseDen,baseNum]
    push_cast
    linear_combination ((m:ℚ)+1)*h2+((m:ℚ)-2)*h1+((m:ℚ)-2)*((m:ℚ)-1)*h0
  · unfold baseValue
    apply (eq_div_iff (ne_of_gt (base_den_pos m 3))).mpr
    norm_num only [baseDen,baseNum]
    push_cast
    change normalized m 1 3*(((m:ℚ)+1)*((m:ℚ)+2)*((m:ℚ)+3))=
      ((m:ℚ)-1)*((m:ℚ)-2)*((m:ℚ)-3)
    linear_combination ((m:ℚ)+1)*((m:ℚ)+2)*h3+
      ((m:ℚ)+1)*((m:ℚ)-3)*h2+((m:ℚ)-3)*((m:ℚ)-2)*h1+
      ((m:ℚ)-3)*((m:ℚ)-2)*((m:ℚ)-1)*h0 <;> (push_cast <;> ring)

set_option maxHeartbeats 500000 in
abbrev normalized_error (m j q : ℕ) (hj : 1 ≤ j)
    (hm : 4*(j+3) ≤ m) (hq : q ≤ 3) :
    -E j ≤ (m:ℚ)^3*(normalized m j q-P m j ((q:ℚ)-1)) ∧
      (m:ℚ)^3*(normalized m j q-P m j ((q:ℚ)-1)) ≤ E j := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hj
  induction s with
  | zero =>
    have hb := base_error m (by omega) q hq
    rw [normalized_base m q (by omega) hq]
    simpa only [add_zero, Nat.cast_one] using hb
  | succ s ih =>
    have hm0 : 4*(1+s+3) ≤ m := by omega
    have hi := ih (by omega) hm0
    have hr := normalized_recurrence m (1+s) q (by omega) hm0 hq
    have hqz : -1 ≤ (q:ℤ)-1 ∧ (q:ℤ)-1 ≤ 2 := by omega
    have hh := step_error m (1+s) (by omega) hm0 ((q:ℤ)-1) hqz
      (normalized m (1+s) q) (normalized m ((1+s)+1) q)
      (by simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_one] using hr)
      (by simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_one] using hi)
    simpa only [Nat.cast_add,Nat.cast_one,Int.cast_sub,Int.cast_natCast,Int.cast_one,add_assoc] using hh

end PascalTaylor


namespace PascalTaylor
open Finset

def avgA (j q : ℚ) : ℚ :=
  (9*j^2+(12*q+17)*j+4*q^2+12*q+26)/4

def avgB (j q : ℚ) : ℚ :=
  81*j^4/32+27*j^3*q/4+135*j^3/16+27*j^2*q^2/4+18*j^2*q+1335*j^2/32+
    3*j*q^3+51*j*q^2/4+231*j*q/4+1901*j/16+q^4/2+3*q^3+20*q^2+165*q/2+343/2

def avgError (j : ℚ) : ℚ :=
  2*((j+3)^6+6*(j+3)^5+45*(j+3)^4+260*(j+3)^3+
    1125*(j+3)^2+3246*(j+3)+4683)

def approxPotential (m q : ℚ) (j : ℕ) : ℚ :=
  2*(1-avgA j q/m+avgB j q/m^2)*(1/2)^j

def errorPotential (j : ℕ) : ℚ := 2*avgError j*(1/2)^j

set_option maxHeartbeats 300000 in
abbrev approx_diff (m q : ℚ) (j : ℕ) :
    approxPotential m q j-approxPotential m q (j+1)=(1/2:ℚ)^j*P m j q := by
  unfold approxPotential avgA avgB P A B
  push_cast
  rw [pow_succ]
  ring

set_option maxHeartbeats 300000 in
abbrev error_diff (j : ℕ) :
    errorPotential j-errorPotential (j+1)=(1/2:ℚ)^j*E j := by
  unfold errorPotential avgError E
  push_cast
  rw [pow_succ]
  ring

set_option maxHeartbeats 300000 in
abbrev approx_sum (m q : ℚ) (J L : ℕ) :
    (∑ i ∈ range L, (1/2:ℚ)^(J+i)*P m (J+i) q)=
      approxPotential m q J-approxPotential m q (J+L) := by
  induction L with
  | zero => simp only [range_zero, one_div, inv_pow, sum_empty, add_zero, sub_self]
  | succ L ih =>
    have hs := approx_diff m q (J+L)
    simp only [Nat.cast_add] at hs
    rw [sum_range_succ,ih,← hs]
    simp only [Nat.add_assoc]
    ring

set_option maxHeartbeats 300000 in
abbrev error_sum (J L : ℕ) :
    (∑ i ∈ range L, (1/2:ℚ)^(J+i)*E (J+i)) ≤ errorPotential J := by
  have he : (∑ i ∈ range L, (1/2:ℚ)^(J+i)*E (J+i))=
      errorPotential J-errorPotential (J+L) := by
    induction L with
    | zero => simp only [range_zero, one_div, inv_pow, sum_empty, add_zero, sub_self]
    | succ L ih =>
      have hs := error_diff (J+L)
      simp only [Nat.cast_add] at hs
      rw [sum_range_succ,ih,← hs]
      simp only [Nat.add_assoc]
      ring
  have hp : 0 ≤ errorPotential (J+L) := by unfold errorPotential avgError; positivity
  rw [he]
  linarith only [hp]

set_option maxHeartbeats 500000 in
abbrev finite_tail_error (m J L q : ℕ) (hJ : 1 ≤ J)
    (hm : 4*(J+L+3) ≤ m) (hq : q ≤ 3) :
    -errorPotential J ≤
      (m:ℚ)^3*(∑ i ∈ range L, (1/2:ℚ)^(J+i)*
        (normalized m (J+i) q-P m (J+i) ((q:ℚ)-1))) ∧
    (m:ℚ)^3*(∑ i ∈ range L, (1/2:ℚ)^(J+i)*
        (normalized m (J+i) q-P m (J+i) ((q:ℚ)-1))) ≤ errorPotential J := by
  have he : (m:ℚ)^3*(∑ i ∈ range L, (1/2:ℚ)^(J+i)*
        (normalized m (J+i) q-P m (J+i) ((q:ℚ)-1)))=
      ∑ i ∈ range L, (1/2:ℚ)^(J+i)*((m:ℚ)^3*
        (normalized m (J+i) q-P m (J+i) ((q:ℚ)-1))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  have hlo : (∑ i ∈ range L, (1/2:ℚ)^(J+i)*(-E (J+i))) ≤
      ∑ i ∈ range L, (1/2:ℚ)^(J+i)*((m:ℚ)^3*
        (normalized m (J+i) q-P m (J+i) ((q:ℚ)-1))) := by
    apply sum_le_sum
    intro i hi
    have h := normalized_error m (J+i) q (by omega)
      (by have := mem_range.mp hi; omega) hq
    simp only [Nat.cast_add] at h
    exact mul_le_mul_of_nonneg_left h.1 (by positivity)
  have hhi : (∑ i ∈ range L, (1/2:ℚ)^(J+i)*((m:ℚ)^3*
        (normalized m (J+i) q-P m (J+i) ((q:ℚ)-1)))) ≤
      ∑ i ∈ range L, (1/2:ℚ)^(J+i)*E (J+i) := by
    apply sum_le_sum
    intro i hi
    have h := normalized_error m (J+i) q (by omega)
      (by have := mem_range.mp hi; omega) hq
    simp only [Nat.cast_add] at h
    exact mul_le_mul_of_nonneg_left h.2 (by positivity)
  have herr := error_sum J L
  simp only [mul_neg,sum_neg_distrib] at hlo
  rw [he]
  constructor
  · linarith only [hlo,herr]
  · exact hhi.trans herr

set_option maxHeartbeats 300000 in
abbrev first_moment (J : ℚ) : avgA J 1=(9*J^2+29*J+42)/4 := by unfold avgA; ring

end PascalTaylor


namespace PascalTaylor
open Finset

def weightedA (j : ℚ) : ℚ := 2*A j 0+A j (-1)
def weightedB (j : ℚ) : ℚ := 2*B j 0+B j (-1)
def weightedAPotential (j : ℕ) : ℚ :=
    ((27*(j:ℚ)^2+39*j+70)/2)*(1/2)^j

set_option maxHeartbeats 300000 in
abbrev weightedB_nonneg (j : ℕ) (hj : 1 ≤ j) : 0 ≤ weightedB j := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hj
  unfold weightedB B
  push_cast
  ring_nf
  positivity

set_option maxHeartbeats 300000 in
abbrev weightedA_diff (j : ℕ) :
    weightedAPotential j-weightedAPotential (j+1)=(1/2:ℚ)^j*weightedA j := by
  unfold weightedAPotential weightedA A
  push_cast
  rw [pow_succ]
  ring

set_option maxHeartbeats 300000 in
abbrev weightedA_sum (L : ℕ) :
    (∑ i ∈ range L, (1/2:ℚ)^(1+i)*weightedA (1+(i:ℚ))) ≤ 34 := by
  have he : (∑ i ∈ range L, (1/2:ℚ)^(1+i)*weightedA (1+(i:ℚ)))=
      weightedAPotential 1-weightedAPotential (1+L) := by
    induction L with
    | zero => simp only [range_zero, one_div, inv_pow, sum_empty, add_zero, sub_self]
    | succ L ih =>
      have hs := weightedA_diff (1+L)
      simp only [Nat.cast_add,Nat.cast_one] at hs
      rw [sum_range_succ,ih,← hs]
      simp only [Nat.add_assoc]
      ring
  have hp : 0 ≤ weightedAPotential (1+L) := by unfold weightedAPotential; positivity
  have hbase : weightedAPotential 1=34 := by norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, add_zero, sub_self, neg_zero, weightedAPotential]
  rw [he,hbase]
  linarith only [hp]

set_option maxHeartbeats 300000 in
abbrev half_geometric_sum (L : ℕ) :
    (∑ i ∈ range L, (1/2:ℚ)^(1+i))=1-(1/2)^L := by
  induction L with
  | zero => norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, pow_zero, neg_zero, Finset.sum_range_zero]
  | succ L ih =>
    rw [sum_range_succ,ih,show 1+L=L+1 by omega,pow_succ]
    ring

set_option maxHeartbeats 500000 in
abbrev weighted_tail_lower (m L : ℕ) (hm : 4*(L+4) ≤ m) :
    3*(1-(1/2:ℚ)^L)-34/(m:ℚ)-444402/(m:ℚ)^3 ≤
      ∑ i ∈ range L, (1/2:ℚ)^(1+i)*
        (2*normalized m (1+i) 1+normalized m (1+i) 0) := by
  have hm0 : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hm3 := pow_pos hm0 3
  have h0 := finite_tail_error m 1 L 0 (by norm_num only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero]) (by omega) (by norm_num only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero])
  have h1 := finite_tail_error m 1 L 1 (by norm_num only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero]) (by omega) (by norm_num only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero])
  have hpot : errorPotential 1=148134 := by norm_num only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero, errorPotential, avgError]
  rw [hpot] at h0 h1
  norm_num only [Nat.cast_one, Nat.cast_zero, zero_sub] at h0 h1
  let S : ℚ := ∑ i ∈ range L, (1/2:ℚ)^(1+i)*(2*normalized m (1+i) 1+normalized m (1+i) 0)
  let T : ℚ := ∑ i ∈ range L, (1/2:ℚ)^(1+i)*(2*P m (1+(i:ℚ)) 0+P m (1+(i:ℚ)) (-1))
  have herr : -444402/(m:ℚ)^3 ≤ S-T := by
    apply (div_le_iff₀ hm3).mpr
    have heS : S=2*(∑ i ∈ range L, (1/2:ℚ)^(1+i)*normalized m (1+i) 1)+
        (∑ i ∈ range L, (1/2:ℚ)^(1+i)*normalized m (1+i) 0) := by
      dsimp [S]
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      ring
    have heT : T=2*(∑ i ∈ range L, (1/2:ℚ)^(1+i)*P m (1+(i:ℚ)) 0)+
        (∑ i ∈ range L, (1/2:ℚ)^(1+i)*P m (1+(i:ℚ)) (-1)) := by
      dsimp [T]
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      ring
    rw [heS,heT]
    simp only [mul_sub,sum_sub_distrib] at h0 h1
    linear_combination h0.1+2*h1.1
  have hpoint (i : ℕ) (hi : i ∈ range L) :
      3-weightedA (1+(i:ℚ))/m ≤ 2*P m (1+(i:ℚ)) 0+P m (1+(i:ℚ)) (-1) := by
    have hb := weightedB_nonneg (1+i) (by omega)
    simp only [Nat.cast_add,Nat.cast_one] at hb
    have hB := div_nonneg hb (sq_nonneg (m:ℚ))
    unfold P weightedA weightedB at *
    linear_combination hB
  have hs := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpoint i hi) (show 0 ≤ (1/2:ℚ)^(1+i) by positivity)
  have ha := div_le_div_of_nonneg_right (weightedA_sum L) hm0.le
  have ht : 3*(1-(1/2:ℚ)^L)-34/(m:ℚ) ≤ T := by
    dsimp [T]
    simp only [mul_sub,sum_sub_distrib,← mul_div_assoc,← sum_div] at hs
    have hg := half_geometric_sum L
    have he : (∑ i ∈ range L, (1/2:ℚ)^(1+i)*3)=3*(1-(1/2:ℚ)^L) := by
      rw [← sum_mul,hg]
      ring
    rw [he] at hs
    linarith only [hs,ha]
  change _ ≤ S
  simp only [neg_div] at herr
  linarith only [herr,ht]

end PascalTaylor

open Finset
namespace DeepPascal

def B (r k : ℕ) : ℚ := r.choose k

def M (r : ℕ) : ℚ := B r (r / 2)

set_option maxHeartbeats 300000 in
abbrev B_nonneg (r k : ℕ) : 0  ≤  B r k := by unfold B; positivity

set_option maxHeartbeats 300000 in
abbrev M_pos (r : ℕ) : 0  <  M r := by
  unfold M B
  exact_mod_cast Nat.choose_pos (Nat.div_le_self r 2)

set_option maxHeartbeats 300000 in
abbrev B_le_M (r k : ℕ) : B r k  ≤  M r := by
  unfold M B
  exact_mod_cast Nat.choose_le_middle k r

set_option maxHeartbeats 300000 in
abbrev mid_even_odd (q : ℕ) :
    M (2*q+1) * (q+1) = M (2*q) * (2*q+1) := by
  have h := congrArg (fun x : ℕ =>  (x : ℚ)) (Nat.choose_mul_succ_eq (2*q) q)
  unfold M B
  norm_num only [show (2*q+1)/2=q by omega, show (2*q)/2=q by omega]
  push_cast [Nat.cast_sub (by omega : q  ≤  2*q+1)] at h
  push_cast
  push_cast at * <;> nlinarith only [h]

set_option maxHeartbeats 300000 in
abbrev mid_odd_even (q : ℕ) : M (2*q+2) = 2*M (2*q+1) := by
  unfold M B
  rw [show (2*q+2)/2=q+1 by omega, show (2*q+1)/2=q by omega]
  rw [Nat.choose_succ_succ]
  have h : (2*q+1).choose (q+1) = (2*q+1).choose q := by
    simpa only [show 2*q+1-q=q+1 by omega] using Nat.choose_symm (show q  ≤  2*q+1 by omega)
  rw [h]
  push_cast
  ring

set_option maxHeartbeats 300000 in
abbrev central_step (r : ℕ) :
    M (r+1)  ≤  2*M r ∧ 2*(r+1)*M r  ≤  (r+2)*M (r+1) := by
  obtain ⟨q,hq⟩ : ∃ q, r=2*q ∨ r=2*q+1 := by
    refine ⟨r/2, ?_⟩; omega
  rcases hq with rfl|rfl
  · have h := mid_even_odd q
    have hM := (M_pos (2*q)).le
    push_cast at h ⊢
    constructor
    · have hd : (0:ℚ) < q+1 := by positivity
      apply le_of_mul_le_mul_right ?_ hd
      push_cast at * <;> nlinarith only [h,hM]
    · push_cast at * <;> nlinarith only [h]
  · rw [show 2*q+1+1=2*q+2 by omega, mid_odd_even]
    push_cast
    constructor
    · exact le_rfl
    · have hM := (M_pos (2*q+1)).le; push_cast at * <;> nlinarith

set_option maxHeartbeats 300000 in
abbrev central_power_lower (r j : ℕ) : M (r+j)  ≤  2^j*M r := by
  induction j with
  | zero =>  simp only [add_zero, pow_zero, one_mul, Std.le_refl]
  | succ j ih => 
    calc
      M (r+(j+1)) = M ((r+j)+1) := by rfl
      _  ≤  2*M (r+j) := (central_step _).1
      _  ≤  2*(2^j*M r) := mul_le_mul_of_nonneg_left ih (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, add_zero, one_mul, zero_mul, mul_zero, pow_zero])
      _ = 2^(j+1)*M r := by rw [pow_succ]; ring

set_option maxHeartbeats 300000 in
abbrev central_power_upper (r j : ℕ) :
    2^j*(r+1)*M r  ≤  (r+j+1)*M (r+j) := by
  induction j with
  | zero =>  simp only [pow_zero, one_mul, CharP.cast_eq_zero, add_zero, Std.le_refl]
  | succ j ih => 
    have h := (central_step (r+j)).2
    have hi := mul_le_mul_of_nonneg_left ih (show (0:ℚ)  ≤  2 by norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, add_zero, one_mul, zero_mul, mul_zero, pow_zero, neg_zero])
    push_cast at h hi ⊢
    rw [pow_succ]
    simp only [← Nat.add_assoc] at h hi ⊢
    push_cast at * <;> nlinarith only [h,hi]

set_option maxHeartbeats 300000 in
abbrev off_center_even (q s : ℕ) (hs : s  ≤  q) :
    B (2*q) (q+s) * ((q:ℚ)+s+s^2)  ≤  M (2*q) * (q+s) := by
  induction s with
  | zero =>  simp only [M, show (2*q)/2=q by omega, add_zero, CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Std.le_refl]
  | succ s ih => 
    have hs' : s  ≤  q := by omega
    have hi := ih hs'
    push_cast at hi ⊢
    have raw :=  congrArg (fun x : ℕ =>  (x:ℚ)) (Nat.choose_succ_right_eq (2*q) (q+s))
    push_cast [Nat.cast_sub (by omega : q+s  ≤  2*q)] at raw
    have adjacent : B (2*q) (q+s+1) * ((q:ℚ)+s+1) = B (2*q) (q+s)*((q:ℚ)-s) := by
      unfold B
      linear_combination raw
    have den : 0  <  (q:ℚ)+s+s^2 := by
      have : 1  ≤  q := by omega
      have : (1:ℚ)  ≤  q := by exact_mod_cast this
      positivity
    have hnext : 0  ≤  (q:ℚ)+s+1+(s+1)^2 := by positivity
    have hdiff : 0 ≤ (q:ℚ)-s := sub_nonneg.mpr (by exact_mod_cast hs')
    have fac : ((q:ℚ)-s)*(q+s)*(q+s+1+(s+1)^2)  ≤ 
        (q+s+1)^2*(q+s+s^2) := by
      have p : 0  ≤  2*(q:ℚ)*s^3+6*q*s^2+4*q*s+q+2*s^4+6*s^3+5*s^2+s := by positivity
      push_cast at * <;> nlinarith only [p]
    have hprod := mul_le_mul_of_nonneg_right hi (mul_nonneg hdiff hnext)
    have hpoly := mul_le_mul_of_nonneg_left fac (M_pos (2*q)).le
    have hrec := congrArg (fun x : ℚ =>  x*(q+s+s^2)*(q+s+1+(s+1)^2)) adjacent
    have hfin :
        B (2*q) (q+s+1)*(q+s+1+(s+1)^2) * ((q+s+1)*(q+s+s^2))  ≤ 
        (M (2*q)*(q+s+1))*((q+s+1)*(q+s+s^2)) := by
      push_cast at * <;> linear_combination hprod + hpoly + hrec
    have hd : 0  <  ((q:ℚ)+s+1)*(q+s+s^2) := by positivity
    have hh := (mul_le_mul_iff_of_pos_right hd).mp hfin
    convert hh using 1 <;> first | rfl | (push_cast <;> ring)

set_option maxHeartbeats 300000 in
abbrev off_center_odd (q s : ℕ) (hs : s  ≤  q) :
    B (2*q+1) (q+1+s) * ((q:ℚ)+1+s+s*(s+1))  ≤ 
      M (2*q+1) * (q+1+s) := by
  induction s with
  | zero => 
    have h : B (2*q+1) (q+1) = M (2*q+1) := by
      unfold M B
      rw [show (2*q+1)/2=q by omega]
      simpa only [show 2*q+1-q=q+1 by omega, Nat.cast_inj, add_zero, CharP.cast_eq_zero, zero_add, mul_one, Std.le_refl] using Nat.choose_symm (show q  ≤  2*q+1 by omega)
    simp only [h, add_zero, CharP.cast_eq_zero, zero_add, mul_one, Std.le_refl]
  | succ s ih => 
    have hs' : s  ≤  q := by omega
    have hi := ih hs'
    push_cast at hi ⊢
    have raw :=  congrArg (fun x : ℕ =>  (x:ℚ)) (Nat.choose_succ_right_eq (2*q+1) (q+1+s))
    push_cast [Nat.cast_sub (by omega : q+1+s  ≤  2*q+1)] at raw
    have adjacent : B (2*q+1) (q+1+s+1) * ((q:ℚ)+s+2) = B (2*q+1) (q+1+s)*((q:ℚ)-s) := by
      unfold B
      linear_combination raw
    have den : 0  <  (q:ℚ)+1+s+s*(s+1) := by positivity
    have hnext : 0  ≤  (q:ℚ)+s+2+(s+1)*(s+2) := by positivity
    have hdiff : 0 ≤ (q:ℚ)-s := sub_nonneg.mpr (by exact_mod_cast hs')
    have fac : ((q:ℚ)-s)*(q+1+s)*(q+s+2+(s+1)*(s+2))  ≤ 
        (q+s+2)^2*(q+1+s+s*(s+1)) := by
      have p : 0  ≤  ((s:ℚ)+1)*(2*q*s^2+7*q*s+4*q+2*s^3+9*s^2+12*s+4) := by positivity
      push_cast at * <;> nlinarith only [p]
    have hprod := mul_le_mul_of_nonneg_right hi (mul_nonneg hdiff hnext)
    have hpoly := mul_le_mul_of_nonneg_left fac (M_pos (2*q+1)).le
    have hrec := congrArg (fun x : ℚ =>  x*(q+1+s+s*(s+1))*(q+s+2+(s+1)*(s+2))) adjacent
    have hfin :
        B (2*q+1) (q+1+s+1)*(q+s+2+(s+1)*(s+2)) * ((q+s+2)*(q+1+s+s*(s+1)))  ≤ 
        (M (2*q+1)*(q+s+2))*((q+s+2)*(q+1+s+s*(s+1))) := by
      push_cast at * <;> linear_combination hprod + hpoly + hrec
    have hd : 0  <  ((q:ℚ)+s+2)*(q+1+s+s*(s+1)) := by positivity
    have hh := (mul_le_mul_iff_of_pos_right hd).mp hfin
    convert hh using 1 <;> first | rfl | (push_cast <;> ring)



-- Extended binomial prefix: out-of-row terms automatically vanish.
def P (r t : ℕ) : ℚ := ∑ k ∈ range t, B r k

set_option maxHeartbeats 300000 in
abbrev P_succ (r t : ℕ) : P r (t+1) = P r t + B r t := by
  exact Finset.sum_range_succ _ _

set_option maxHeartbeats 300000 in
abbrev P_add (r t s : ℕ) : P r (t+s) = P r t + ∑ i ∈ range s, B r (t+i) := by
  exact Finset.sum_range_add _ _ _

set_option maxHeartbeats 300000 in
abbrev P_pascal (r t : ℕ) : P (r+1) (t+1) = P r (t+1) + P r t := by
  induction t with
  | zero =>  simp only [P, B, zero_add, range_one, sum_singleton, Nat.choose_zero_right, Nat.cast_one, range_zero, sum_empty, add_zero]
  | succ t ih => 
    rw [P_succ,ih,P_succ r (t+1),P_succ r t]
    have h : B (r+1) (t+1) = B r t + B r (t+1) := by
      unfold B; rw [Nat.choose_succ_succ]; push_cast; rfl
    rw [h]
    ring

set_option maxHeartbeats 300000 in
abbrev P_odd_half (q : ℕ) : P (2*q+1) (q+1) = 2^(2*q) := by
  unfold P B
  have h := congrArg (fun x : ℕ =>  (x:ℚ)) (Nat.sum_range_choose_halfway q)
  push_cast at h
  convert h using 1 <;> norm_num only [Nat.cast_ofNat, Int.cast_ofNat, pow_mul]

set_option maxHeartbeats 300000 in
abbrev P_even_half (q : ℕ) : 2*P (2*q) (q+1) = 2^(2*q)+M (2*q) := by
  have h := P_pascal (2*q) q
  rw [P_odd_half] at h
  have hp := P_succ (2*q) q
  have e : B (2*q) q = M (2*q) := by simp only [M, show (2*q)/2=q by omega]
  rw [e] at hp
  linarith only [h,hp]

set_option maxHeartbeats 300000 in
abbrev P_even_window (q s : ℕ) :
    P (2*q) (q+s+1) - 2^(2*q)/2 =
      M (2*q)/2 + ∑ i ∈ range s, B (2*q) (q+1+i) := by
  have h := P_add (2*q) (q+1) s
  rw [show q+1+s=q+s+1 by omega] at h
  have hh := P_even_half q
  linarith

set_option maxHeartbeats 300000 in
abbrev P_odd_window (q s : ℕ) :
    P (2*q+1) (q+s+1) - 2^(2*q+1)/2 =
      ∑ i ∈ range s, B (2*q+1) (q+1+i) := by
  have h := P_add (2*q+1) (q+1) s
  rw [show q+1+s=q+s+1 by omega,P_odd_half] at h
  rw [pow_succ]
  linarith

set_option maxHeartbeats 300000 in
abbrev P_window_bound (r t : ℕ) (ht : r/2  ≤  t) :
    P r (t+1)-2^r/2  ≤  ((t:ℚ)+1/2-(r:ℚ)/2)*M r := by
  obtain ⟨q,hq⟩ : ∃ q, r=2*q ∨ r=2*q+1 := by refine ⟨r/2,?_⟩; omega
  rcases hq with rfl|rfl
  · have hq : q  ≤  t := by omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [P_even_window]
    have hsum : (∑ i ∈ range s, B (2*q) (q+1+i))  ≤  s*M (2*q) := by
      calc _  ≤  ∑ _i ∈ range s, M (2*q) := sum_le_sum (fun i _ =>  B_le_M _ _)
           _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]
    push_cast
    linarith
  · have hq : q  ≤  t := by omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [P_odd_window]
    have hsum : (∑ i ∈ range s, B (2*q+1) (q+1+i))  ≤  s*M (2*q+1) := by
      calc _  ≤  ∑ _i ∈ range s, M (2*q+1) := sum_le_sum (fun i _ =>  B_le_M _ _)
           _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]
    push_cast
    linarith

-- Finite geometric moment bound, proved by an exact telescoping potential.
def geoTerm (A : ℚ) (j : ℕ) : ℚ :=
  ((5*(j:ℚ)-6)+(5*(j:ℚ)^2-11*j+6)*A)*(1/2)^j

def geoPotential (A : ℚ) (j : ℕ) : ℚ :=
  ((10*(j:ℚ)-2)+(10*(j:ℚ)^2-2*j+20)*A)*(1/2)^j

set_option maxHeartbeats 300000 in
abbrev geo_diff (A : ℚ) (j : ℕ) :
    geoPotential A j-geoPotential A (j+1)=geoTerm A j := by
  unfold geoPotential geoTerm
  push_cast
  rw [pow_succ]
  ring

set_option maxHeartbeats 300000 in
abbrev geo_sum (A : ℚ) (hA : 0  ≤  A) (l : ℕ) :
    (∑ i ∈ range l, geoTerm A (i+2))  ≤  9/2+14*A := by
  have eq : (∑ i ∈ range l, geoTerm A (i+2)) =
      geoPotential A 2-geoPotential A (l+2) := by
    induction l with
    | zero =>  simp only [range_zero, sum_empty, zero_add, sub_self]
    | succ l ih => 
      rw [sum_range_succ,ih,← geo_diff]
      ring
  have hp : 0  ≤  geoPotential A (l+2) := by
    unfold geoPotential
    apply mul_nonneg _ (by positivity)
    have hl : (0:ℚ)  ≤  l := by positivity
    have hpoly : 0  ≤  10*((l:ℚ)+2)^2-2*(l+2)+20 := by push_cast at * <;> nlinarith only [hl,sq_nonneg (l:ℚ)]
    have hp := mul_nonneg hpoly hA
    push_cast
    linarith
  have hbase : geoPotential A 2=9/2+14*A := by norm_num only [Nat.cast_add, Nat.cast_ofNat, Int.cast_ofNat, zero_add, zero_mul, mul_zero, one_pow, pow_one, pow_zero, sub_self, neg_zero, geoPotential] <;> ring
  rw [eq,hbase]
  linarith only [hp]

set_option maxHeartbeats 300000 in
abbrev polynomial_exponential (m : ℕ) (hm : 7  ≤  m) :
    (2*m+1)*(m+1)  ≤  2^m := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  induction l with
  | zero =>  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero]
  | succ l ih =>
    have hi := ih (by omega)
    rw [show 7+(l+1)=7+l+1 by omega,pow_succ]
    push_cast at * <;> nlinarith only [hi,sq_nonneg (l:ℤ)]

set_option maxHeartbeats 300000 in
abbrev small_rows_bound (m : ℕ) (hm : 7  ≤  m) :
    (m+1:ℚ)*2^m  ≤  M (2*m) := by
  have h1 := polynomial_exponential m hm
  have h2 := Nat.four_pow_le_two_mul_add_one_mul_central_binom m
  have h1' : ((2*m+1)*(m+1):ℚ)  ≤  2^m := by exact_mod_cast h1
  have h2' : (2:ℚ)^(2*m)  ≤  (2*m+1)*M (2*m) := by
    unfold M B
    rw [show (2*m)/2=m by omega]
    norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, pow_zero, pow_mul] at *
    exact_mod_cast h2
  have hp := mul_le_mul_of_nonneg_right h1' (show (0:ℚ)  ≤  2^m by positivity)
  rw [← pow_add] at hp
  have hd : (0:ℚ)  <  2*m+1 := by positivity
  have hscaled : (2*m+1:ℚ)*((m+1)*2^m) ≤ (2*m+1)*M (2*m) := by
    calc (2*m+1:ℚ)*((m+1)*2^m)=((2*m+1)*(m+1))*2^m := by ring
         _ ≤ 2^(2*m) := by simpa only [show m+m=2*m by omega] using hp
         _ ≤ (2*m+1)*M (2*m) := h2'
  exact (mul_le_mul_iff_of_pos_left hd).mp hscaled


set_option maxHeartbeats 300000 in
abbrev off_center_even_lower (q s : ℕ) (hs : s  ≤  q) :
    (q+1:ℚ)*(M (2*q)-B (2*q) (q+s))  ≤  s^2*M (2*q) := by
  induction s with
  | zero =>  simp only [M, show (2*q)/2=q by omega, add_zero, sub_self, mul_zero, CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Std.le_refl]
  | succ s ih => 
    have hs' : s  ≤  q := by omega
    have hi := ih hs'
    push_cast at hi ⊢
    have raw :=  congrArg (fun x : ℕ =>  (x:ℚ)) (Nat.choose_succ_right_eq (2*q) (q+s))
    push_cast [Nat.cast_sub (by omega : q+s  ≤  2*q)] at raw
    have adjacent : B (2*q) (q+s+1) * ((q:ℚ)+s+1) = B (2*q) (q+s)*((q:ℚ)-s) := by
      unfold B
      linear_combination raw
    have hdiff : 0 ≤ (q:ℚ)-s := sub_nonneg.mpr (by exact_mod_cast hs')
    have hp := mul_le_mul_of_nonneg_right hi hdiff
    have hr := congrArg (fun x : ℚ =>  x*(q+1)) adjacent
    have hpoly : 0 ≤ (s:ℚ)*(s+1)*(2*s+1)*M (2*q) := mul_nonneg (by positivity) (M_pos _).le
    have hf : ((q+1:ℚ)*(M (2*q)-B (2*q) (q+s+1)))*((q:ℚ)+s+1)  ≤ 
        ((s+1)^2*M (2*q))*((q:ℚ)+s+1) := by
      push_cast at * <;> linear_combination hp - hr + hpoly
    have hd : 0  <  (q:ℚ)+s+1 := by positivity
    have hh := (mul_le_mul_iff_of_pos_right hd).mp hf
    convert hh using 1 <;> first | rfl | (push_cast <;> ring)

set_option maxHeartbeats 300000 in
abbrev off_center_odd_lower (q s : ℕ) (hs : s  ≤  q) :
    (q+1:ℚ)*(M (2*q+1)-B (2*q+1) (q+1+s))  ≤  s*(s+1)*M (2*q+1) := by
  induction s with
  | zero => 
    have h : B (2*q+1) (q+1) = M (2*q+1) := by
      unfold M B
      rw [show (2*q+1)/2=q by omega]
      simpa only [show 2*q+1-q=q+1 by omega, Nat.cast_inj, add_zero, sub_self, mul_zero, CharP.cast_eq_zero, zero_add, mul_one, zero_mul, Std.le_refl] using Nat.choose_symm (show q  ≤  2*q+1 by omega)
    simp only [h, add_zero, sub_self, mul_zero, CharP.cast_eq_zero, zero_add, mul_one, zero_mul, Std.le_refl]
  | succ s ih => 
    have hs' : s  ≤  q := by omega
    have hi := ih hs'
    push_cast at hi ⊢
    have raw :=  congrArg (fun x : ℕ =>  (x:ℚ)) (Nat.choose_succ_right_eq (2*q+1) (q+1+s))
    push_cast [Nat.cast_sub (by omega : q+1+s  ≤  2*q+1)] at raw
    have adjacent : B (2*q+1) (q+1+s+1) * ((q:ℚ)+s+2) = B (2*q+1) (q+1+s)*((q:ℚ)-s) := by
      unfold B
      linear_combination raw
    have hdiff : 0 ≤ (q:ℚ)-s := sub_nonneg.mpr (by exact_mod_cast hs')
    have hp := mul_le_mul_of_nonneg_right hi hdiff
    have hr := congrArg (fun x : ℚ =>  x*(q+1)) adjacent
    have hpoly : 0 ≤ 2*((s:ℚ)+1)^3*M (2*q+1) := mul_nonneg (by positivity) (M_pos _).le
    have hf : ((q+1:ℚ)*(M (2*q+1)-B (2*q+1) (q+1+s+1)))*((q:ℚ)+s+2)  ≤ 
        ((s+1)*(s+2)*M (2*q+1))*((q:ℚ)+s+2) := by
      push_cast at * <;> linear_combination hp - hr + hpoly
    have hd : 0  <  (q:ℚ)+s+2 := by positivity
    have hh := (mul_le_mul_iff_of_pos_right hd).mp hf
    convert hh using 1 <;> first | rfl | (push_cast <;> ring)

set_option maxHeartbeats 300000 in
abbrev even_window_lower (q s : ℕ) (hs : s  ≤  q) (D : ℚ) (hD : 0  <  D)
    (hq : D  ≤  q+1) :
    ((s:ℚ)+1/2-(∑ i ∈ range s, ((i:ℚ)+1)^2)/D)*M (2*q)  ≤ 
      P (2*q) (q+s+1)-2^(2*q)/2 := by
  rw [P_even_window]
  have hsum : (∑ i ∈ range s, (1-((i:ℚ)+1)^2/D)*M (2*q))  ≤ 
      ∑ i ∈ range s, B (2*q) (q+1+i) := by
    apply sum_le_sum
    intro i hi
    have his : i+1  ≤  s := by simp only [mem_range] at hi; omega
    have h := off_center_even_lower q (i+1) (by omega)
    have hn := sub_nonneg.mpr (B_le_M (2*q) (q+(i+1)))
    have hmul := mul_le_mul_of_nonneg_right hq hn
    have he : B (2*q) (q+(i+1))=B (2*q) (q+1+i) := by congr 1; omega
    rw [he] at h hmul
    apply (le_of_mul_le_mul_right ?_ hD)
    push_cast at h
    field_simp (disch := first | assumption | positivity | norm_num only)
    push_cast at * <;> nlinarith only [h,hmul]
  simp only [← sum_mul,sum_sub_distrib,← sum_div,sum_const,card_range,nsmul_eq_mul] at hsum
  linarith

set_option maxHeartbeats 300000 in
abbrev odd_window_lower (q s : ℕ) (hs : s  ≤  q+1) (D : ℚ) (hD : 0  <  D)
    (hq : D  ≤  q+1) :
    ((s:ℚ)-(∑ i ∈ range s, (i:ℚ)*(i+1))/D)*M (2*q+1)  ≤ 
      P (2*q+1) (q+s+1)-2^(2*q+1)/2 := by
  rw [P_odd_window]
  have hsum : (∑ i ∈ range s, (1-(i:ℚ)*(i+1)/D)*M (2*q+1))  ≤ 
      ∑ i ∈ range s, B (2*q+1) (q+1+i) := by
    apply sum_le_sum
    intro i hi
    have his : i  <  s := mem_range.mp hi
    have h := off_center_odd_lower q i (by omega)
    have hn := sub_nonneg.mpr (B_le_M (2*q+1) (q+1+i))
    have hmul := mul_le_mul_of_nonneg_right hq hn
    apply (le_of_mul_le_mul_right ?_ hD)
    field_simp (disch := first | assumption | positivity | norm_num only)
    push_cast at * <;> nlinarith only [h,hmul]
  simp only [← sum_mul,sum_sub_distrib,← sum_div,sum_const,card_range,nsmul_eq_mul] at hsum
  push_cast at * <;> nlinarith only [hsum]


set_option maxHeartbeats 300000 in
abbrev even_coeff_loss (q s : ℕ) (hs : s  ≤  q) (D : ℚ)
    (hD : (q:ℚ)+s+s^2  ≤  D) :
    B (2*q) (q+s)*D  ≤  (D-s^2)*M (2*q) := by
  have h := off_center_even q s hs
  have hp := mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr (B_le_M (2*q) (q+s)))
  push_cast at * <;> linear_combination h + hp

set_option maxHeartbeats 300000 in
abbrev odd_coeff_loss (q s : ℕ) (hs : s  ≤  q) (D : ℚ)
    (hD : (q:ℚ)+1+s+s*(s+1)  ≤  D) :
    B (2*q+1) (q+1+s)*D  ≤  (D-s*(s+1))*M (2*q+1) := by
  have h := off_center_odd q s hs
  have hp := mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr (B_le_M (2*q+1) (q+1+s)))
  push_cast at * <;> linear_combination h + hp

set_option maxHeartbeats 300000 in
abbrev even_window_loss (q s : ℕ) (hs : s  ≤  q) (D : ℚ)
    (hD : (q:ℚ)+s+s^2  ≤  D) :
    (P (2*q) (q+s+1)-2^(2*q)/2-((s:ℚ)+1/2)*M (2*q))*D  ≤ 
      -(∑ i ∈ range s, ((i:ℚ)+1)^2)*M (2*q) := by
  rw [P_even_window]
  have hsum : (∑ i ∈ range s, B (2*q) (q+1+i)*D)  ≤ 
      ∑ i ∈ range s, (D-((i:ℚ)+1)^2)*M (2*q) := by
    apply sum_le_sum
    intro i hi
    have hi' : i+1  ≤  s := by simp only [mem_range] at hi; omega
    have hiq : (i:ℚ)+1  ≤  s := by exact_mod_cast hi'
    have hsq := mul_nonneg (sub_nonneg.mpr hiq) (show (0:ℚ)  ≤  s+(i+1) by positivity)
    have hh : (q:ℚ)+(i+1)+(i+1)^2  ≤  D := by push_cast at * <;> nlinarith only [hD,hiq,hsq]
    have h := even_coeff_loss q (i+1) (by omega) D (by simpa only [Nat.cast_add, Nat.cast_one] using hh)
    have he : q+(i+1)=q+1+i := by omega
    rw [he] at h
    push_cast at h
    exact h
  simp only [← sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hsum
  push_cast at * <;> nlinarith only [hsum]

set_option maxHeartbeats 300000 in
abbrev odd_window_loss (q s : ℕ) (hs : s  ≤  q+1) (D : ℚ)
    (hD : (q:ℚ)+s+((s:ℚ)-1)*s  ≤  D) :
    (P (2*q+1) (q+s+1)-2^(2*q+1)/2-(s:ℚ)*M (2*q+1))*D  ≤ 
      -(∑ i ∈ range s, (i:ℚ)*(i+1))*M (2*q+1) := by
  rw [P_odd_window]
  have hsum : (∑ i ∈ range s, B (2*q+1) (q+1+i)*D)  ≤ 
      ∑ i ∈ range s, (D-(i:ℚ)*(i+1))*M (2*q+1) := by
    apply sum_le_sum
    intro i hi
    have hi' : i+1  ≤  s := by simp only [mem_range] at hi; omega
    have hiq : (i:ℚ)+1  ≤  s := by exact_mod_cast hi'
    have hsq := mul_nonneg (sub_nonneg.mpr hiq) (show (0:ℚ)  ≤  s+i by positivity)
    have hh : (q:ℚ)+1+i+i*(i+1)  ≤  D := by push_cast at * <;> nlinarith only [hD,hiq,hsq]
    exact odd_coeff_loss q i (by omega) D hh
  simp only [← sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hsum
  push_cast at * <;> nlinarith only [hsum]

set_option maxHeartbeats 300000 in
abbrev rational_gap (m : ℚ) (hm : 150  ≤  m) :
    15/(m+1)+6/(m+2)  <  30/(4*(m+19))+112/(8*(m+47))+285/(16*(m+88)) := by
  have h1 : 0  <  m+1 := by linarith
  have h2 : 0  <  m+2 := by linarith
  have h19 : 0  <  m+19 := by linarith
  have h47 : 0  <  m+47 := by linarith
  have h88 : 0  <  m+88 := by linarith
  have hx : 0  ≤  m-150 := by linarith
  let num := 293*(m-150)^4+184345*(m-150)^3+42363555*(m-150)^2+
      4194509015*(m-150)+149786476072
  have hp : 0 < num := by dsimp [num]; positivity
  have he : 30/(4*(m+19))+112/(8*(m+47))+285/(16*(m+88))-(15/(m+1)+6/(m+2))=
      num/(16*(m+1)*(m+2)*(m+19)*(m+47)*(m+88)) := by
    dsimp [num]
    field_simp (disch := first | assumption | positivity | norm_num only)
    ring
  apply sub_pos.mp
  rw [he]
  exact div_pos hp (by positivity)


set_option maxHeartbeats 300000 in
abbrev P_mono (r : ℕ) {t u : ℕ} (htu : t  ≤  u) : P r t  ≤  P r u := by
  unfold P
  exact sum_le_sum_of_subset_of_nonneg (range_mono htu) (fun _ _ _ =>  B_nonneg _ _)

set_option maxHeartbeats 300000 in
abbrev P_full (r : ℕ) : P r (r+1)=2^r := by
  unfold P B
  exact_mod_cast Nat.sum_range_choose r

set_option maxHeartbeats 300000 in
abbrev P_ge (r t : ℕ) (ht : r  <  t) : P r t=2^r := by
  have he : t=r+1+(t-(r+1)) := by omega
  rw [he,P_add,P_full]
  have hz : (∑ i ∈ range (t-(r+1)), B r (r+1+i))=0 := by
    apply sum_eq_zero
    intro i _
    unfold B
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    rfl
  rw [hz,add_zero]

set_option maxHeartbeats 300000 in
abbrev P_le_pow (r t : ℕ) : P r t  ≤  2^r := by
  rcases le_or_gt t (r+1) with h|h
  · simpa only [P_full] using P_mono r h
  · exact (P_ge r t (by omega)).le

set_option maxHeartbeats 300000 in
abbrev P_window_nonneg (r t : ℕ) (ht : r/2+1  ≤  t) : 0  ≤  P r t-2^r/2 := by
  obtain ⟨q,hq⟩ : ∃ q, r=2*q ∨ r=2*q+1 := by refine ⟨r/2,?_⟩; omega
  rcases hq with rfl|rfl
  · have hq : q+1  ≤  t := by omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [show q+1+s=q+s+1 by omega,P_even_window]
    exact add_nonneg (div_nonneg (M_pos _).le (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat])) (sum_nonneg (fun _ _ =>  B_nonneg _ _))
  · have hq : q+1  ≤  t := by omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [show q+1+s=q+s+1 by omega,P_odd_window]
    exact sum_nonneg (fun _ _ =>  B_nonneg _ _)

-- Interior entries remove the two boundary ones from each nonzero row.
def rowTotal (r : ℕ) : ℚ := ∑ k ∈ Ioo 0 r, B r k

def rowPrefix (r t : ℕ) : ℚ := ∑ k ∈ (Ioo 0 r).filter (fun k =>  k < t), B r k

def rowGap (r t : ℕ) : ℚ := rowPrefix r t-rowTotal r/2

set_option maxHeartbeats 300000 in
abbrev row_total (r : ℕ) (hr : 1  ≤  r) : rowTotal r+2=2^r := by
  have h := P_full r
  rw [P_succ] at h
  unfold P at h
  rw [range_eq_Ico,Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < r)] at h
  have he : Ico 1 r=Ioo 0 r := by ext k; simp only [mem_Ico,mem_Ioo]; omega
  rw [he] at h
  simp only [B,Nat.choose_zero_right,Nat.choose_self,Nat.cast_one] at h
  unfold rowTotal B
  linarith only [h]

set_option maxHeartbeats 300000 in
abbrev row_prefix (r t : ℕ) (ht0 : 1  ≤  t) (htr : t  ≤  r) :
    rowPrefix r t=P r t-1 := by
  have he : (Ioo 0 r).filter (fun k =>  k < t)=Ico 1 t := by
    ext k; simp only [mem_filter,mem_Ioo,mem_Ico]; omega
  unfold rowPrefix P
  rw [he,range_eq_Ico,Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < t)]
  simp only [B, Nat.choose_zero_right, Nat.cast_one, zero_add, add_sub_cancel_left]

set_option maxHeartbeats 300000 in
abbrev row_gap_eq (r t : ℕ) (ht0 : 1  ≤  t) (htr : t  ≤  r) :
    rowGap r t=P r t-2^r/2 := by
  have h := row_total r (by omega)
  unfold rowGap
  rw [row_prefix r t ht0 htr]
  linarith

set_option maxHeartbeats 300000 in
abbrev row_gap_full (r t : ℕ) (hrt : r  <  t) : rowGap r t=rowTotal r/2 := by
  have he : (Ioo 0 r).filter (fun k =>  k < t)=Ioo 0 r := by
    ext k; simp only [mem_filter,mem_Ioo]; omega
  simp only [rowGap,rowPrefix,he]
  unfold rowTotal
  ring

set_option maxHeartbeats 300000 in
abbrev row_gap_upper (r t : ℕ) (ht : 1  ≤  t) : rowGap r t  ≤  P r t-2^r/2 := by
  by_cases hr : r=0
  · subst r
    norm_num only [Finset.sum_empty, Finset.Ioo_self, Finset.filter_empty, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, pow_zero, sub_self, zero_div, neg_zero, rowGap, rowPrefix, rowTotal, P_ge 0 t (by omega), B]
  rcases le_or_gt t r with h|h
  · exact (row_gap_eq r t ht h).le
  · rw [row_gap_full r t h,P_ge r t h]
    have ht := row_total r (by omega)
    linarith

set_option maxHeartbeats 300000 in
abbrev row_gap_nonneg (r t : ℕ) (ht : r/2+1  ≤  t) : 0  ≤  rowGap r t := by
  rcases le_or_gt t r with h|h
  · rw [row_gap_eq r t (by omega) h]
    exact P_window_nonneg r t ht
  · rw [row_gap_full r t h]
    exact div_nonneg (sum_nonneg (fun _ _ =>  B_nonneg _ _)) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat])

set_option maxHeartbeats 300000 in
abbrev central_lower_to (m r h : ℕ) (he : r+h=2*m) :
    M (2*m)  ≤  2^h*M r := by simpa only [he] using central_power_lower r h

set_option maxHeartbeats 300000 in
abbrev central_upper_to (m r h : ℕ) (hmr : m  ≤  r) (he : r+h=2*m) :
    M r  ≤  (1/2)^h*(1+(h:ℚ)/(m+1))*M (2*m) := by
  have hx := central_power_upper r h
  rw [he] at hx
  have hm1 : (0:ℚ) < m+1 := by positivity
  have hr1 : (0:ℚ) < r+1 := by positivity
  have hh : (0:ℚ) ≤ h := by positivity
  have hrm : (m:ℚ) ≤ r := by exact_mod_cast hmr
  have he' : (r:ℚ)+h=2*m := by exact_mod_cast he
  have fac : ((r:ℚ)+h+1) ≤ (r+1)*(1+(h:ℚ)/(m+1)) := by
    apply (le_of_mul_le_mul_right ?_ hm1)
    field_simp (disch := first | assumption | positivity | norm_num only)
    push_cast at * <;> nlinarith only [mul_nonneg (sub_nonneg.mpr hrm) hh]
  have hp := mul_le_mul_of_nonneg_right fac (M_pos (2*m)).le
  have hfin : 2^h*M r  ≤  (1+(h:ℚ)/(m+1))*M (2*m) := by
    have hz : (2^h*M r)*(r+1)  ≤  ((1+(h:ℚ)/(m+1))*M (2*m))*(r+1) := by
      push_cast at hx
      push_cast at * <;> nlinarith only [hx,hp]
    exact (mul_le_mul_iff_of_pos_right hr1).mp hz
  have hpow : (0:ℚ) < 2^h := by positivity
  apply (le_of_mul_le_mul_left ?_ hpow)
  have heq : (2:ℚ)^h*(1/2)^h=1 := by rw [← mul_pow]; norm_num only [Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_zero, div_one, neg_zero]
  calc 2^h*M r  ≤  (1+(h:ℚ)/(m+1))*M (2*m) := hfin
       _ = 2^h*((1/2)^h*(1+(h:ℚ)/(m+1))*M (2*m)) := by rw [← mul_assoc,← mul_assoc,heq,one_mul]


def highRow (m r : ℕ) : ℚ := rowGap r (5*m-2*r)

set_option maxHeartbeats 300000 in
abbrev upper_weight (m i : ℕ) (hi : i < m) :
    ((5*(i:ℚ)+4)/2)*M (2*m-1-i) ≤
      geoTerm (1/(m+1)) (i+2)*M (2*m) := by
  have he : (2*m-1-i)+(i+1)=2*m := by omega
  have hc := central_upper_to m (2*m-1-i) (i+1) (by omega) he
  have hn : 0 ≤ (5*(i:ℚ)+4)/2 := by positivity
  have h := mul_le_mul_of_nonneg_left hc hn
  push_cast at h
  calc ((5*(i:ℚ)+4)/2)*M (2*m-1-i) ≤
        ((5*(i:ℚ)+4)/2)*((1/2)^(i+1)*(1+((i:ℚ)+1)/(m+1))*M (2*m)) := h
       _=geoTerm (1/(m+1)) (i+2)*M (2*m) := by
         unfold geoTerm
         push_cast
         simp only [pow_succ,div_eq_mul_inv]
         ring

set_option maxHeartbeats 300000 in
abbrev high_row_base (m i : ℕ) (hm : 150  ≤  m) (hi : i < m) :
    highRow m (2*m-1-i)  ≤  geoTerm (1/(m+1)) (i+2)*M (2*m) := by
  let r := 2*m-1-i
  have he : 5*m-2*r=m+2*i+2 := by dsimp [r] <;> omega
  have hg := row_gap_upper r (5*m-2*r) (by omega)
  rw [he] at hg
  have hw := P_window_bound r (m+2*i+1) (by dsimp [r] <;> omega)
  have hf : P r (m+2*i+2)-2^r/2  ≤  ((5*(i:ℚ)+4)/2)*M r := by
    have hr : (r:ℚ)=2*m-1-i := by
      have hz : (r:ℚ)+i+1=2*m := by
        exact_mod_cast (show r+i+1=2*m by dsimp [r] <;> omega)
      linarith only [hz]
    push_cast at hw
    rw [hr] at hw
    push_cast at * <;> nlinarith only [hw]
  change rowGap r (5*m-2*r) ≤ geoTerm (1/(m+1)) (i+2)*M (2*m)
  rw [he]
  exact hg.trans (hf.trans (upper_weight m i hi))

set_option maxHeartbeats 300000 in
abbrev loss_to_bound (X C A w G D S p : ℚ) (hD : 0 < D) (hp : 0 < p) (hS : 0 ≤ S)
    (hs : (X-w*A)*D  ≤  -S*A) (hb : w*A ≤ G*C) (hc : C ≤ p*A) :
    X ≤ (G-S/(p*D))*C := by
  have h1 := mul_le_mul_of_nonneg_right hs hp.le
  have h2 := mul_le_mul_of_nonneg_right hb (mul_nonneg hp.le hD.le)
  have h3 := mul_le_mul_of_nonneg_left hc hS
  have h : X*(p*D) ≤ G*C*(p*D)-S*C := by push_cast at * <;> nlinarith only [h1,h2,h3]
  apply le_of_mul_le_mul_right ?_ (mul_pos hp hD)
  calc X*(p*D) ≤ G*C*(p*D)-S*C := h
       _=(G-S/(p*D))*C*(p*D) := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring

set_option maxHeartbeats 300000 in
abbrev high_row_save3 (m : ℕ) (hm : 150 ≤ m) :
    highRow m (2*m-2)  ≤ 
      (geoTerm (1/(m+1)) 3-30/(4*(m+19)))*M (2*m) := by
  let q := m-1
  have he : 2*m-2=2*q := by dsimp [q] <;> omega
  have ht : 5*m-2*(2*q)=q+4+1 := by dsimp [q] <;> omega
  have hgap := row_gap_eq (2*q) (5*m-2*(2*q)) (by dsimp [q] <;> omega) (by dsimp [q] <;> omega)
  have hs := even_window_loss q 4 (by dsimp [q] <;> omega) (m+19) (by dsimp [q]; push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero] <;> linarith)
  have hb := upper_weight m 1 (by omega)
  have hc := central_lower_to m (2*q) 2 (by dsimp [q] <;> omega)
  rw [ht] at hgap
  norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero, Finset.sum_range_succ] at hs hb hc
  have hD : (0:ℚ) < m+19 := by positivity
  have hresult := loss_to_bound (P (2*q) (q+4+1)-2^(2*q)/2) (M (2*m))
    (M (2*q)) (9/2) (geoTerm (1/(m+1)) 3) (m+19) 30 4 hD (by norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero]) (by norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero])
    (by simpa only [neg_mul] using hs) (by simpa only [Nat.sub_sub, he, one_div, Nat.reduceAdd] using hb) hc
  simpa only [highRow,he,ht,hgap] using hresult

set_option maxHeartbeats 300000 in
abbrev high_row_save4 (m : ℕ) (hm : 150 ≤ m) :
    highRow m (2*m-3)  ≤ 
      (geoTerm (1/(m+1)) 4-112/(8*(m+47)))*M (2*m) := by
  let q := m-2
  have he : 2*m-3=2*q+1 := by dsimp [q] <;> omega
  have ht : 5*m-2*(2*q+1)=q+7+1 := by dsimp [q] <;> omega
  have hgap := row_gap_eq (2*q+1) (5*m-2*(2*q+1)) (by dsimp [q] <;> omega) (by dsimp [q] <;> omega)
  have hs := odd_window_loss q 7 (by dsimp [q] <;> omega) (m+47) (by dsimp [q]; push_cast [Nat.cast_sub (by omega : 2 ≤ m)]; norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, neg_zero, Finset.sum_range_zero] <;> linarith)
  have hb := upper_weight m 2 (by omega)
  have hc := central_lower_to m (2*q+1) 3 (by dsimp [q] <;> omega)
  rw [ht] at hgap
  norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, neg_zero, Finset.sum_range_zero, Finset.sum_range_succ] at hs hb hc
  have hD : (0:ℚ) < m+47 := by positivity
  have hresult := loss_to_bound (P (2*q+1) (q+7+1)-2^(2*q+1)/2) (M (2*m))
    (M (2*q+1)) 7 (geoTerm (1/(m+1)) 4) (m+47) 112 8 hD (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, neg_zero, Finset.sum_range_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, neg_zero, Finset.sum_range_zero])
    (by simpa only [neg_mul] using hs) (by simpa only [Nat.sub_sub, he, one_div, Nat.reduceAdd] using hb) hc
  simpa only [highRow,he,ht,hgap] using hresult

set_option maxHeartbeats 300000 in
abbrev high_row_save5 (m : ℕ) (hm : 150 ≤ m) :
    highRow m (2*m-4)  ≤ 
      (geoTerm (1/(m+1)) 5-285/(16*(m+88)))*M (2*m) := by
  let q := m-2
  have he : 2*m-4=2*q := by dsimp [q] <;> omega
  have ht : 5*m-2*(2*q)=q+9+1 := by dsimp [q] <;> omega
  have hgap := row_gap_eq (2*q) (5*m-2*(2*q)) (by dsimp [q] <;> omega) (by dsimp [q] <;> omega)
  have hs := even_window_loss q 9 (by dsimp [q] <;> omega) (m+88) (by dsimp [q]; push_cast [Nat.cast_sub (by omega : 2 ≤ m)]; norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero] <;> linarith)
  have hb := upper_weight m 3 (by omega)
  have hc := central_lower_to m (2*q) 4 (by dsimp [q] <;> omega)
  rw [ht] at hgap
  norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero, Finset.sum_range_succ] at hs hb hc
  have hD : (0:ℚ) < m+88 := by positivity
  have hresult := loss_to_bound (P (2*q) (q+9+1)-2^(2*q)/2) (M (2*m))
    (M (2*q)) (19/2) (geoTerm (1/(m+1)) 5) (m+88) 285 16 hD (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero])
    (by simpa only [neg_mul] using hs) (by simpa only [Nat.sub_sub, he, one_div, Nat.reduceAdd] using hb) hc
  simpa only [highRow,he,ht,hgap] using hresult


set_option maxHeartbeats 300000 in
abbrev sum_two_pow (m : ℕ) : (∑ r ∈ range m, (2:ℚ)^r)=2^m-1 := by
  induction m with
  | zero =>  simp only [range_zero, sum_empty, pow_zero, sub_self]
  | succ m ih =>  rw [sum_range_succ,ih,pow_succ]; ring

set_option maxHeartbeats 300000 in
abbrev high_early (m : ℕ) (hm : 150 ≤ m) :
    (∑ r ∈ range m, highRow m r)  ≤  M (2*m)/(m+1) := by
  have hsum : (∑ r ∈ range m, highRow m r)  ≤  ∑ r ∈ range m, (2:ℚ)^r/2 := by
    apply sum_le_sum
    intro r hr
    have hrm : r < m := mem_range.mp hr
    have h := row_gap_upper r (5*m-2*r) (by omega)
    have hP := P_le_pow r (5*m-2*r)
    unfold highRow
    linarith only [h,hP]
  rw [← sum_div,sum_two_pow] at hsum
  have hsmall := small_rows_bound m (by omega)
  have hm1 : (0:ℚ) < m+1 := by positivity
  have hpow : (0:ℚ) < 2^m := by positivity
  have h2 : (2:ℚ)^m  ≤  M (2*m)/(m+1) := by
    apply (le_div_iff₀ hm1).mpr
    push_cast at * <;> nlinarith only [hsmall]
  linarith only [hsum,h2,hpow]

set_option maxHeartbeats 300000 in
abbrev high_positive_rows (m : ℕ) (hm : 150 ≤ m) :
    (∑ i ∈ range m, highRow m (2*m-1-i))  ≤ 
      (9/2+14/(m+1)-30/(4*(m+19))-112/(8*(m+47))-285/(16*(m+88)))*M (2*m) := by
  let d3 : ℚ := 30/(4*(m+19))
  let d4 : ℚ := 112/(8*(m+47))
  let d5 : ℚ := 285/(16*(m+88))
  have hterm (i : ℕ) (hi : i∈range m) :
      highRow m (2*m-1-i)  ≤ 
        (geoTerm (1/(m+1)) (i+2)-(if i=1 then d3 else 0)-
          (if i=2 then d4 else 0)-(if i=3 then d5 else 0))*M (2*m) := by
    by_cases h1 : i=1
    · subst i
      simpa only [d3, d4, d5, Nat.sub_sub, Nat.reduceAdd, one_div, ↓reduceIte, OfNat.one_ne_ofNat, sub_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, Nat.succ_ne_self, sum_ite_eq', mem_range] using high_row_save3 m hm
    by_cases h2 : i=2
    · subst i
      simpa only [d3, d4, d5, Nat.sub_sub, Nat.reduceAdd, one_div, ↓reduceIte, OfNat.one_ne_ofNat, sub_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, Nat.succ_ne_self, sum_ite_eq', mem_range] using high_row_save4 m hm
    by_cases h3 : i=3
    · subst i
      simpa only [d3, d4, d5, Nat.sub_sub, Nat.reduceAdd, one_div, ↓reduceIte, OfNat.one_ne_ofNat, sub_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, Nat.succ_ne_self, sum_ite_eq', mem_range] using high_row_save5 m hm
    simpa only [h1, h2, h3, Nat.sub_sub, Nat.reduceAdd, one_div, ↓reduceIte, OfNat.one_ne_ofNat, sub_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, Nat.succ_ne_self, sum_ite_eq', mem_range] using high_row_base m i hm (mem_range.mp hi)
  have hsum := sum_le_sum hterm
  simp only [sub_mul,sum_sub_distrib,← sum_mul] at hsum
  have h3 : (∑ i ∈ range m, if i=1 then d3 else 0)=d3 := by simp only [show 1 < m by omega, ↓reduceIte, sum_ite_eq', mem_range]
  have h4 : (∑ i ∈ range m, if i=2 then d4 else 0)=d4 := by simp only [show 2 < m by omega, ↓reduceIte, sum_ite_eq', mem_range]
  have h5 : (∑ i ∈ range m, if i=3 then d5 else 0)=d5 := by simp only [show 3 < m by omega, ↓reduceIte, sum_ite_eq', mem_range]
  rw [h3,h4,h5] at hsum
  have hgeo := geo_sum (1/(m+1)) (by positivity) m
  have hg := mul_le_mul_of_nonneg_right hgeo (M_pos (2*m)).le
  dsimp [d3,d4,d5] at hsum
  simp only [div_eq_mul_inv] at hsum hg ⊢
  linear_combination hsum + hg

set_option maxHeartbeats 300000 in
abbrev high_penultimate (m : ℕ) (hm : 150 ≤ m) : highRow m (2*m)=-M (2*m)/2 := by
  have ht : 5*m-2*(2*m)=m := by omega
  have hgap := row_gap_eq (2*m) (5*m-2*(2*m)) (by omega) (by omega)
  rw [ht] at hgap
  have hhalf := P_even_half m
  rw [P_succ] at hhalf
  have he : B (2*m) m=M (2*m) := by simp only [M, show (2*m)/2=m by omega]
  rw [he] at hhalf
  unfold highRow
  rw [ht,hgap]
  linarith only [hhalf]

set_option maxHeartbeats 300000 in
abbrev last_adjacent (m : ℕ) (hm : 1 ≤ m) :
    (B (2*m+1) (m-1)+B (2*m+1) m)*(m+2)=(4*m+2)*M (2*m) := by
  have h := congrArg (fun x : ℕ =>  (x:ℚ)) (Nat.choose_succ_right_eq (2*m+1) (m-1))
  have he : m-1+1=m := by omega
  rw [he] at h
  push_cast [Nat.cast_sub (by omega : m-1 ≤ 2*m+1)] at h
  have hmcast : ((m-1:ℕ):ℚ)=(m:ℚ)-1 := by
    have h : ((m-1:ℕ):ℚ)+1=m := by exact_mod_cast (Nat.sub_add_cancel hm)
    linarith only [h]
  rw [hmcast] at h
  have hg := mid_even_odd m
  have heM : B (2*m+1) m=M (2*m+1) := by simp only [M, show (2*m+1)/2=m by omega]
  change B (2*m+1) m*(m:ℚ)=B (2*m+1) (m-1)*((2*(m:ℚ)+1)-((m:ℚ)-1)) at h
  rw [heM] at h ⊢
  push_cast at * <;> nlinarith only [h,hg]

set_option maxHeartbeats 300000 in
abbrev high_last (m : ℕ) (hm : 150 ≤ m) :
    highRow m (2*m+1)+B (2*m+1) (m-2)=-(4-6/(m+2))*M (2*m) := by
  have ht : 5*m-2*(2*m+1)=m-2 := by omega
  have hgap := row_gap_eq (2*m+1) (5*m-2*(2*m+1)) (by omega) (by omega)
  rw [ht] at hgap
  have hhalf := P_odd_half m
  have he0 : m-2+1=m-1 := by omega
  have he1 : m-1+1=m := by omega
  have h0 := P_succ (2*m+1) (m-2)
  have h1 := P_succ (2*m+1) (m-1)
  have h2 := P_succ (2*m+1) m
  rw [he0] at h0
  rw [he1] at h1
  have hpair := last_adjacent m (by omega)
  have hpos : (0:ℚ) < m+2 := by positivity
  have hex : highRow m (2*m+1)+B (2*m+1) (m-2)=
      -(B (2*m+1) (m-1)+B (2*m+1) m) := by
    unfold highRow
    rw [ht,hgap,pow_succ]
    linarith only [h0,h1,h2,hhalf]
  rw [hex]
  apply (mul_right_cancel₀ (ne_of_gt hpos))
  calc -(B (2*m+1) (m-1)+B (2*m+1) m)*(m+2) = -(4*m+2)*M (2*m) := by push_cast at * <;> nlinarith only [hpair]
       _ = (-(4-6/(m+2))*M (2*m))*(m+2) := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring

set_option maxHeartbeats 300000 in
abbrev sum_rows_split (f : ℕ→ℚ) (m : ℕ) :
    (∑ r ∈ range (2*m+2), f r) =
      (∑ r ∈ range m, f r)+(∑ i ∈ range m, f (2*m-1-i))+f (2*m)+f (2*m+1) := by
  rw [sum_range_succ,sum_range_succ,show 2*m=m+m by omega,sum_range_add]
  have he : (∑ i ∈ range m, f (m+i))=∑ i ∈ range m, f (2*m-1-i) := by
    rw [← sum_range_reflect (fun i =>  f (m+i)) m]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    congr 1
    omega
  rw [he] <;> simp only [two_mul]

set_option maxHeartbeats 300000 in
abbrev upper_endpoint (m : ℕ) (hm : 150 ≤ m) :
    (∑ r ∈ range (2*m+2), highRow m r)+B (2*m+1) (m-2) < 0 := by
  have hearly := high_early m hm
  have hpositive := high_positive_rows m hm
  have hnext := high_penultimate m hm
  have hlast := high_last m hm
  have hgap := rational_gap (m:ℚ) (by exact_mod_cast hm)
  have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hgap) (M_pos (2*m))
  rw [sum_rows_split]
  simp only [div_eq_mul_inv] at hearly hpositive hnext hlast hneg ⊢
  linear_combination hearly + hpositive + hnext + hlast + hneg


def triangle (N : ℕ) : Finset (ℕ×ℕ) :=
  ((range (N+1)) ×ˢ (range (N+1))).filter (fun p =>  1 ≤ p.2 ∧ p.2+1 ≤ p.1)

set_option maxHeartbeats 300000 in
abbrev mem_triangle (N : ℕ) (p : ℕ×ℕ) :
    p∈triangle N ↔ p.1 ≤ N ∧ 0 < p.2 ∧ p.2 < p.1 := by
  simp only [triangle,mem_filter,mem_product,mem_range]
  omega

set_option maxHeartbeats 300000 in
abbrev triangle_rows (N : ℕ) (f : ℕ×ℕ→ℚ) :
    (∑ p ∈ triangle N, f p)=∑ r ∈ range (N+1), ∑ k ∈ Ioo 0 r, f (r,k) := by
  unfold triangle
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro r hr
  have hr' : r ≤ N := by have := mem_range.mp hr; omega
  have he : (range (N+1)).filter (fun k =>  1 ≤ k ∧ k+1 ≤ r)=Ioo 0 r := by
    ext k; simp only [mem_filter,mem_range,mem_Ioo]; omega
  rw [← sum_filter,he]

def gap (N : ℕ) (F : ℕ×ℕ→Prop) [DecidablePred F] : ℚ :=
  (∑ p ∈ triangle N, if F p then B p.1 p.2 else 0)-
    (∑ p ∈ triangle N, B p.1 p.2)/2

set_option maxHeartbeats 300000 in
abbrev gap_rows (N : ℕ) (T : ℕ→ℕ) :
    gap N (fun p =>  p.2 < T p.1)=∑ r ∈ range (N+1), rowGap r (T r) := by
  unfold gap
  rw [triangle_rows,triangle_rows]
  simp only [rowGap,rowPrefix,rowTotal,sum_filter,sum_sub_distrib,sum_div]

set_option maxHeartbeats 300000 in
abbrev gap_congr (N : ℕ) (F G : ℕ×ℕ→Prop) [DecidablePred F] [DecidablePred G]
    (h : ∀ p∈triangle N, F p↔G p) : gap N F=gap N G := by
  unfold gap
  congr 1
  apply sum_congr rfl
  intro p hp
  simp only [h p hp]

set_option maxHeartbeats 300000 in
abbrev gap_mono (N : ℕ) (F G : ℕ×ℕ→Prop) [DecidablePred F] [DecidablePred G]
    (h : ∀ p∈triangle N, F p→G p) : gap N F ≤ gap N G := by
  unfold gap
  apply sub_le_sub_right
  apply sum_le_sum
  intro p hp
  by_cases hF : F p
  · simp only [hF, h p hp hF, ↓reduceIte, Std.le_refl]
  · by_cases hG : G p
    · simpa only [hF, hG, ↓reduceIte, Std.le_refl] using B_nonneg p.1 p.2
    · simp only [hF, hG, ↓reduceIte, Std.le_refl]

set_option maxHeartbeats 300000 in
abbrev gap_single (N : ℕ) (F : ℕ×ℕ→Prop) [DecidablePred F] (q : ℕ×ℕ)
    (hq : q∈triangle N) (hF : ¬F q) :
    gap N (fun p =>  F p ∨ p=q)=gap N F+B q.1 q.2 := by
  have he : (∑ p ∈ triangle N, if F p ∨ p=q then B p.1 p.2 else 0)=
      (∑ p ∈ triangle N, if F p then B p.1 p.2 else 0)+
        (∑ p ∈ triangle N, if p=q then B p.1 p.2 else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hp : p=q
    · subst p; simp only [hF, or_true, ↓reduceIte, zero_add]
    · by_cases hf : F p <;> simp only [hp, hf, ↓reduceIte, or_false, add_zero, or_self]
  unfold gap
  rw [he]
  simp only [sum_ite_eq',hq,ite_true]
  ring

set_option maxHeartbeats 300000 in
abbrev gap_high (m : ℕ) (hm : 150 ≤ m) :
    gap (2*m+1) (fun p =>  2*p.1+p.2 < 5*m ∨ p=(2*m+1,m-2)) < 0 := by
  have hq : (2*m+1,m-2)∈triangle (2*m+1) := by rw [mem_triangle]; simp only []; omega
  have hn : ¬(2*(2*m+1)+(m-2) < 5*m) := by omega
  rw [gap_single _ _ _ hq hn]
  have he : gap (2*m+1) (fun p =>  2*p.1+p.2 < 5*m)=
      gap (2*m+1) (fun p =>  p.2 < 5*m-2*p.1) := by
    apply gap_congr
    intro p hp
    have hr := (mem_triangle _ _).mp hp
    omega
  rw [he,gap_rows (2*m+1) (fun r => 5*m-2*r)]
  exact upper_endpoint m hm

set_option maxHeartbeats 300000 in
abbrev balanced_gap (N : ℕ) (f : ℕ×ℕ→ℤ) (d : ℤ)
    (h : (∑ p ∈ (triangle N).filter (fun p =>  d < f p), p.1.choose p.2)=
      ∑ p ∈ (triangle N).filter (fun p =>  f p ≤ d), p.1.choose p.2) :
    gap N (fun p =>  f p ≤ d)=0 := by
  have he : (∑ p ∈ triangle N, if d < f p then B p.1 p.2 else 0)=
      ∑ p ∈ triangle N, if f p ≤ d then B p.1 p.2 else 0 := by
    simp only [← sum_filter]
    unfold B
    exact_mod_cast h
  have hp : (∑ p ∈ triangle N, if d < f p then B p.1 p.2 else 0)+
      (∑ p ∈ triangle N, if f p ≤ d then B p.1 p.2 else 0)=
      ∑ p ∈ triangle N, B p.1 p.2 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hh : f p ≤ d
    · simp only [hh, not_lt.mpr hh, ↓reduceIte, zero_add]
    · simp only [hh, lt_of_not_ge hh, ↓reduceIte, add_zero]
  unfold gap
  linarith only [he,hp]

set_option maxHeartbeats 300000 in
abbrev transport_low (X C A K p : ℚ) (hK : 0 ≤ K) (hp : 0 < p)
    (hw : K*A ≤ X) (hc : C ≤ p*A) : (K/p)*C ≤ X := by
  have h := mul_le_mul_of_nonneg_left hc (div_nonneg hK hp.le)
  have he : (K/p)*(p*A)=K*A := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
  rw [he] at h
  exact h.trans hw



end DeepPascal

namespace OddLow
open DeepPascal Finset

set_option maxHeartbeats 300000 in
abbrev strict_to_upper (m : ℕ) (hm : 150 ≤ m) (a b : ℤ)
    (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (p : ℕ×ℕ) (hp : p ∈ triangle (2*m+1))
    (hc : a*(p.1:ℤ)+b*p.2 < a*(2*(m:ℤ))+b*m) :
    2*p.1+p.2 < 5*m ∨ p=(2*m+1,m-2) := by
  have hr := (mem_triangle _ _).mp hp
  by_cases he : p.1=2*m+1
  · have he' : (p.1:ℤ)=2*(m:ℤ)+1 := by exact_mod_cast he
    rw [he'] at hc
    have h0 : b*(p.2:ℤ) < b*((m:ℤ)-1) := by push_cast at * <;> nlinarith only [hc,hab]
    have hk : (p.2:ℤ) < (m:ℤ)-1 := (mul_lt_mul_iff_of_pos_left hb).mp h0
    have hkn : p.2 ≤ m-2 := by omega
    rcases lt_or_eq_of_le hkn with h|h
    · left; omega
    · right; apply Prod.ext <;> assumption
  · have h0 : 0 ≤ 2*(m:ℤ)-p.1 := by omega
    have h1 := mul_nonneg (show 0 ≤ 2*b-a by omega) h0
    have h2 : b*(2*(p.1:ℤ)+p.2) < b*(5*(m:ℤ)) := by push_cast at * <;> nlinarith only [h1,hc]
    have h3 := (mul_lt_mul_iff_of_pos_left hb).mp h2
    left; exact_mod_cast h3

set_option maxHeartbeats 300000 in
abbrev base_below (m : ℕ) (hm : 150 ≤ m) (a b d : ℤ)
    (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : d < a*(2*(m:ℤ))+b*m) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ d) < 0 := by
  apply lt_of_le_of_lt ?_ (gap_high m hm)
  apply gap_mono
  intro p hp hc
  exact strict_to_upper m hm a b hb hab ha p hp (hc.trans_lt hd)

def unitRow (m r : ℕ) : ℚ := rowGap r (3*m-r+1)

set_option maxHeartbeats 300000 in
abbrev unit_last (m : ℕ) (hm : 150 ≤ m) :
    -2*M (2*m) ≤ unitRow m (2*m+1) := by
  have hg := row_gap_eq (2*m+1) m (by omega) (by omega)
  have he : 3*m-(2*m+1)+1=m := by omega
  have hp := P_succ (2*m+1) m
  rw [P_odd_half] at hp
  have hB : B (2*m+1) m = M (2*m+1) := by
    unfold M; rw [show (2*m+1)/2=m by omega]
  rw [hB] at hp
  have hm' := (central_step (2*m)).1
  have ht : unitRow m (2*m+1)= -M (2*m+1) := by
    unfold unitRow; rw [he,hg]
    rw [pow_succ] at *
    linarith only [hp]
  rw [ht]
  linarith only [hm']

set_option maxHeartbeats 300000 in
abbrev unit_near0 (m : ℕ) (hm : 150 ≤ m) :
    unitRow m (2*m)=M (2*m)/2 := by
  have ht : 3*m-2*m+1=m+1 := by omega
  unfold unitRow
  rw [ht,row_gap_eq _ _ (by omega) (by omega)]
  have hp := P_even_window m 0
  simpa only [add_zero, range_zero, sum_empty] using hp

set_option maxHeartbeats 300000 in
abbrev unit_near1 (m : ℕ) (hm : 150 ≤ m) :
    (139/140:ℚ)*M (2*m) ≤ unitRow m (2*m-1) := by
  let q := m-1
  have he : 2*m-1=2*q+1 := by dsimp [q] <;> omega
  have ht : 3*m-(2*q+1)+1=q+2+1 := by dsimp [q] <;> omega
  have hg := row_gap_eq (2*q+1) (q+2+1) (by omega) (by dsimp [q] <;> omega)
  have htarget : unitRow m (2*m-1)=P (2*q+1) (q+2+1)-2^(2*q+1)/2 := by
    simpa only [unitRow,he,ht] using hg
  have hw := odd_window_lower q 2 (by dsimp [q] <;> omega) 140 (by norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, pow_one, Finset.sum_range_zero])
    (by dsimp [q]; exact_mod_cast (show 140 ≤ m-1+1 by omega))
  have hK : (((2:ℕ):ℚ)-(∑ i ∈ range 2, (i:ℚ)*(i+1))/140)=(139/70:ℚ) := by norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, pow_one, Finset.sum_range_zero, Finset.sum_range_succ]
  have hw' : (139/70:ℚ)*M (2*q+1) ≤ P (2*q+1) (q+2+1)-2^(2*q+1)/2 := by
    calc (139/70:ℚ)*M (2*q+1)=(((2:ℕ):ℚ)-(∑ i ∈ range 2, (i:ℚ)*(i+1))/140)*M (2*q+1) := congrArg (fun x : ℚ => x*M (2*q+1)) hK.symm
         _ ≤ P (2*q+1) (q+2+1)-2^(2*q+1)/2 := hw
  have hc := central_lower_to m (2*q+1) 1 (by dsimp [q] <;> omega)
  have hc' : M (2*m) ≤ 2*M (2*q+1) := by simpa only [pow_one] using hc
  have hf := transport_low (P (2*q+1) (q+2+1)-2^(2*q+1)/2) (M (2*m))
    (M (2*q+1)) (139/70:ℚ) 2 (by norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, pow_one, Finset.sum_range_zero]) (by norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, pow_one, Finset.sum_range_zero]) hw' hc'
  norm_num only [show (139/70:ℚ)/2=139/140 by norm_num only [and_true,true_and,and_self,Finset.Ioo_self,Finset.filter_empty,Finset.sum_empty,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat,zero_add,add_zero,one_mul,mul_one,zero_mul,mul_zero,one_pow,pow_one,pow_zero,sub_zero,sub_self,zero_div,div_one,neg_zero,Finset.sum_range_zero,Finset.sum_range_one,Finset.prod_range_zero,Nat.choose_zero_right,Nat.choose_self]] at hf
  exact hf.trans_eq htarget.symm

set_option maxHeartbeats 300000 in
abbrev unit_near2 (m : ℕ) (hm : 150 ≤ m) :
    (17/20:ℚ)*M (2*m) ≤ unitRow m (2*m-2) := by
  let q := m-1
  have he : 2*m-2=2*q := by dsimp [q] <;> omega
  have ht : 3*m-2*q+1=q+3+1 := by dsimp [q] <;> omega
  have hg := row_gap_eq (2*q) (q+3+1) (by omega) (by dsimp [q] <;> omega)
  have htarget : unitRow m (2*m-2)=P (2*q) (q+3+1)-2^(2*q)/2 := by
    simpa only [unitRow,he,ht] using hg
  have hw := even_window_lower q 3 (by dsimp [q] <;> omega) 140 (by norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, Finset.sum_range_zero])
    (by dsimp [q]; exact_mod_cast (show 140 ≤ m-1+1 by omega))
  have hK : ((((3:ℕ):ℚ)+1/2)-(∑ i ∈ range 3, ((i:ℚ)+1)^2)/140)=(17/5:ℚ) := by norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, Finset.sum_range_zero, Finset.sum_range_succ]
  have hw' : (17/5:ℚ)*M (2*q) ≤ P (2*q) (q+3+1)-2^(2*q)/2 := by
    calc (17/5:ℚ)*M (2*q)=((((3:ℕ):ℚ)+1/2)-(∑ i ∈ range 3, ((i:ℚ)+1)^2)/140)*M (2*q) := congrArg (fun x : ℚ => x*M (2*q)) hK.symm
         _ ≤ P (2*q) (q+3+1)-2^(2*q)/2 := hw
  have hc := central_lower_to m (2*q) 2 (by dsimp [q] <;> omega)
  have hc' : M (2*m) ≤ 4*M (2*q) := by norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, Finset.sum_range_zero] at hc ⊢; exact hc
  have hf := transport_low (P (2*q) (q+3+1)-2^(2*q)/2) (M (2*m))
    (M (2*q)) (17/5:ℚ) 4 (by norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, Finset.sum_range_zero]) (by norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, Finset.sum_range_zero]) hw' hc'
  norm_num only [show (17/5:ℚ)/4=17/20 by norm_num only [and_true,true_and,and_self,Finset.Ioo_self,Finset.filter_empty,Finset.sum_empty,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat,zero_add,add_zero,one_mul,mul_one,zero_mul,mul_zero,one_pow,pow_one,pow_zero,sub_zero,sub_self,zero_div,div_one,neg_zero,Finset.sum_range_zero,Finset.sum_range_one,Finset.prod_range_zero,Nat.choose_zero_right,Nat.choose_self]] at hf
  exact hf.trans_eq htarget.symm

set_option maxHeartbeats 300000 in
abbrev unit_endpoint (m : ℕ) (hm : 150 ≤ m) :
    0 < gap (2*m+1) (fun p => p.1+p.2 ≤ 3*m) := by
  have he : gap (2*m+1) (fun p => p.1+p.2 ≤ 3*m)=
      gap (2*m+1) (fun p => p.2 < 3*m-p.1+1) := by
    apply gap_congr
    intro p hp
    have hr := (mem_triangle _ _).mp hp
    omega
  rw [he,gap_rows (2*m+1) (fun r => 3*m-r+1)]
  change 0 < ∑ r ∈ range (2*m+2), unitRow m r
  have hsplit : (∑ r ∈ range (2*m+2), unitRow m r)=
      (∑ r ∈ range (2*m-2), unitRow m r)+unitRow m (2*m-2)+
        unitRow m (2*m-1)+unitRow m (2*m)+unitRow m (2*m+1) := by
    have he : 2*m+2=(2*m-2)+4 := by omega
    rw [he,sum_range_add]
    simp only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
    rw [show 2*m-2+1=2*m-1 by omega,
      show 2*m-2+2=2*m by omega, show 2*m-2+3=2*m+1 by omega]
    ring
  have hnonneg : 0 ≤ ∑ r ∈ range (2*m-2), unitRow m r := by
    apply sum_nonneg
    intro r hr
    apply row_gap_nonneg
    have hr' := mem_range.mp hr
    omega
  have h0 := unit_near0 m hm
  have h1 := unit_near1 m hm
  have h2 := unit_near2 m hm
  have hl := unit_last m hm
  have hp := M_pos (2*m)
  rw [hsplit]
  linarith only [hnonneg,h0,h1,h2,hl,hp]

set_option maxHeartbeats 300000 in
abbrev last_above (m : ℕ) (hm : 150 ≤ m) (a b d : ℤ)
    (hb : 0 < b) (hab : b < a)
    (hd : a*(2*(m:ℤ)+1)+b*((m:ℤ)-1) ≤ d) :
    0 < gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ d) := by
  apply lt_of_lt_of_le (unit_endpoint m hm)
  apply gap_mono
  intro p hp hc
  have hr := (mem_triangle _ _).mp hp
  have hri : (p.1:ℤ) ≤ 2*(m:ℤ)+1 := by exact_mod_cast hr.1
  have hci : (p.1:ℤ)+p.2 ≤ 3*(m:ℤ) := by exact_mod_cast hc
  have h1 := mul_nonneg (show 0 ≤ a-b by omega) (show 0 ≤ 2*(m:ℤ)+1-p.1 by omega)
  have h2 := mul_le_mul_of_nonneg_left hci hb.le
  have h3 : a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ)+1)+b*((m:ℤ)-1) := by
    nlinarith only [h1,h2]
  exact h3.trans hd

end OddLow

namespace OddBaseline
open DeepPascal OddLow Finset

def term (A : ℚ) (j : ℕ) : ℚ :=
  ((3*(j:ℚ)+1)/2)*(1+j*A)*(1/2)^j

def potential (A : ℚ) (j : ℕ) : ℚ :=
  ((3*(j:ℚ)+4)+(3*(j:ℚ)^2+7*j+10)*A)*(1/2)^j

set_option maxHeartbeats 300000 in
abbrev geo_diff (A : ℚ) (j : ℕ) : potential A j-potential A (j+1)=term A j := by
  unfold potential term
  push_cast
  rw [pow_succ]
  ring

set_option maxHeartbeats 300000 in
abbrev geo_sum (A : ℚ) (hA : 0 ≤ A) (l : ℕ) :
    (∑ i ∈ range l, term A (i+1)) ≤ 7/2+10*A := by
  have he : (∑ i ∈ range l, term A (i+1))=potential A 1-potential A (l+1) := by
    induction l with
    | zero => simp only [range_zero, sum_empty, zero_add, sub_self]
    | succ l ih =>
      rw [sum_range_succ,ih,← geo_diff]
      ring
  have hp : 0 ≤ potential A (l+1) := by unfold potential; positivity
  have hbase : potential A 1=7/2+10*A := by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, zero_mul, mul_zero, sub_self, neg_zero, potential] <;> ring
  rw [he,hbase]
  linarith only [hp]

set_option maxHeartbeats 300000 in
abbrev upper_weight (m j : ℕ) (hj : j ≤ m) :
    ((3*(j:ℚ)+1)/2)*M (2*m-j) ≤ term (1/(m+1)) j*M (2*m) := by
  have hc := central_upper_to m (2*m-j) j (by omega) (by omega)
  have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ (3*(j:ℚ)+1)/2 by positivity)
  unfold term
  push_cast at h ⊢
  simp only [div_eq_mul_inv] at h ⊢
  linear_combination h

set_option maxHeartbeats 300000 in
abbrev row_base (m j : ℕ) (hm : 150 ≤ m) (hj : j ≤ m) :
    unitRow m (2*m-j) ≤ term (1/(m+1)) j*M (2*m) := by
  let r := 2*m-j
  have ht : 3*m-r+1=m+j+1 := by dsimp [r]; omega
  have hg := row_gap_upper r (3*m-r+1) (by omega)
  rw [ht] at hg
  have hw := P_window_bound r (m+j) (by dsimp [r]; omega)
  have hri : (r:ℚ)=2*(m:ℚ)-j := by
    exact_mod_cast (show (r:ℤ)=2*(m:ℤ)-j by dsimp [r]; omega)
  have hf : P r (m+j+1)-2^r/2 ≤ ((3*(j:ℚ)+1)/2)*M r := by
    push_cast at hw
    rw [hri] at hw
    nlinarith only [hw]
  unfold unitRow
  change rowGap r (3*m-r+1) ≤ _
  rw [ht]
  exact hg.trans (hf.trans (upper_weight m j hj))

set_option maxHeartbeats 300000 in
abbrev save1 (m : ℕ) (hm : 150 ≤ m) :
    unitRow m (2*m-1) ≤
      (term (1/(m+1)) 1-2/(2*(m+3)))*M (2*m) := by
  let q := m-1
  have he : 2*m-1=2*q+1 := by dsimp [q]; omega
  have ht : 3*m-(2*q+1)+1=q+2+1 := by dsimp [q]; omega
  have hg := row_gap_eq (2*q+1) (3*m-(2*q+1)+1) (by dsimp [q]; omega) (by dsimp [q]; omega)
  have hs := odd_window_loss q 2 (by dsimp [q]; omega) (m+3)
    (by dsimp [q]; push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, neg_zero, Finset.sum_range_zero] <;> linarith)
  have hb := upper_weight m 1 (by omega)
  have hc := central_lower_to m (2*q+1) 1 (by dsimp [q]; omega)
  rw [ht] at hg
  norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, neg_zero, Finset.sum_range_zero, Finset.sum_range_succ] at hs hb hc
  have hresult := loss_to_bound (P (2*q+1) (q+2+1)-2^(2*q+1)/2) (M (2*m))
    (M (2*q+1)) (2:ℚ) (term (1/(m+1)) 1) (m+3) 2 2
    (by positivity) (by norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, neg_zero, Finset.sum_range_zero]) (by norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, neg_zero, Finset.sum_range_zero])
    (by simpa only [neg_mul] using hs) (by simpa only [he,one_div] using hb) hc
  simpa only [unitRow,he,ht,hg] using hresult

set_option maxHeartbeats 300000 in
abbrev save2 (m : ℕ) (hm : 150 ≤ m) :
    unitRow m (2*m-2) ≤
      (term (1/(m+1)) 2-14/(4*(m+11)))*M (2*m) := by
  let q := m-1
  have he : 2*m-2=2*q := by dsimp [q]; omega
  have ht : 3*m-(2*q)+1=q+3+1 := by dsimp [q]; omega
  have hg := row_gap_eq (2*q) (3*m-(2*q)+1) (by dsimp [q]; omega) (by dsimp [q]; omega)
  have hs := even_window_loss q 3 (by dsimp [q]; omega) (m+11)
    (by dsimp [q]; push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero] <;> linarith)
  have hb := upper_weight m 2 (by omega)
  have hc := central_lower_to m (2*q) 2 (by dsimp [q]; omega)
  rw [ht] at hg
  norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero, Finset.sum_range_succ] at hs hb hc
  have hresult := loss_to_bound (P (2*q) (q+3+1)-2^(2*q)/2) (M (2*m))
    (M (2*q)) (7/2:ℚ) (term (1/(m+1)) 2) (m+11) 14 4
    (by positivity) (by norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero]) (by norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero])
    (by simpa only [neg_mul] using hs) (by simpa only [he,one_div] using hb) hc
  simpa only [unitRow,he,ht,hg] using hresult

set_option maxHeartbeats 300000 in
abbrev save3 (m : ℕ) (hm : 150 ≤ m) :
    unitRow m (2*m-3) ≤
      (term (1/(m+1)) 3-40/(8*(m+23)))*M (2*m) := by
  let q := m-2
  have he : 2*m-3=2*q+1 := by dsimp [q]; omega
  have ht : 3*m-(2*q+1)+1=q+5+1 := by dsimp [q]; omega
  have hg := row_gap_eq (2*q+1) (3*m-(2*q+1)+1) (by dsimp [q]; omega) (by dsimp [q]; omega)
  have hs := odd_window_loss q 5 (by dsimp [q]; omega) (m+23)
    (by dsimp [q]; push_cast [Nat.cast_sub (by omega : 2 ≤ m)]; norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, neg_zero, Finset.sum_range_zero] <;> linarith)
  have hb := upper_weight m 3 (by omega)
  have hc := central_lower_to m (2*q+1) 3 (by dsimp [q]; omega)
  rw [ht] at hg
  norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, neg_zero, Finset.sum_range_zero, Finset.sum_range_succ] at hs hb hc
  have hresult := loss_to_bound (P (2*q+1) (q+5+1)-2^(2*q+1)/2) (M (2*m))
    (M (2*q+1)) (5:ℚ) (term (1/(m+1)) 3) (m+23) 40 8
    (by positivity) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, neg_zero, Finset.sum_range_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, neg_zero, Finset.sum_range_zero])
    (by simpa only [neg_mul] using hs) (by simpa only [he,one_div] using hb) hc
  simpa only [unitRow,he,ht,hg] using hresult

set_option maxHeartbeats 300000 in
abbrev save4 (m : ℕ) (hm : 150 ≤ m) :
    unitRow m (2*m-4) ≤
      (term (1/(m+1)) 4-91/(16*(m+40)))*M (2*m) := by
  let q := m-2
  have he : 2*m-4=2*q := by dsimp [q]; omega
  have ht : 3*m-(2*q)+1=q+6+1 := by dsimp [q]; omega
  have hg := row_gap_eq (2*q) (3*m-(2*q)+1) (by dsimp [q]; omega) (by dsimp [q]; omega)
  have hs := even_window_loss q 6 (by dsimp [q]; omega) (m+40)
    (by dsimp [q]; push_cast [Nat.cast_sub (by omega : 2 ≤ m)]; norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero] <;> linarith)
  have hb := upper_weight m 4 (by omega)
  have hc := central_lower_to m (2*q) 4 (by dsimp [q]; omega)
  rw [ht] at hg
  norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero, Finset.sum_range_succ] at hs hb hc
  have hresult := loss_to_bound (P (2*q) (q+6+1)-2^(2*q)/2) (M (2*m))
    (M (2*q)) (13/2:ℚ) (term (1/(m+1)) 4) (m+40) 91 16
    (by positivity) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero])
    (by simpa only [neg_mul] using hs) (by simpa only [he,one_div] using hb) hc
  simpa only [unitRow,he,ht,hg] using hresult

set_option maxHeartbeats 300000 in
abbrev save5 (m : ℕ) (hm : 150 ≤ m) :
    unitRow m (2*m-5) ≤
      (term (1/(m+1)) 5-168/(32*(m+61)))*M (2*m) := by
  let q := m-3
  have he : 2*m-5=2*q+1 := by dsimp [q]; omega
  have ht : 3*m-(2*q+1)+1=q+8+1 := by dsimp [q]; omega
  have hg := row_gap_eq (2*q+1) (3*m-(2*q+1)+1) (by dsimp [q]; omega) (by dsimp [q]; omega)
  have hs := odd_window_loss q 8 (by dsimp [q]; omega) (m+61)
    (by dsimp [q]; push_cast [Nat.cast_sub (by omega : 3 ≤ m)]; norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, neg_zero, Finset.sum_range_zero] <;> linarith)
  have hb := upper_weight m 5 (by omega)
  have hc := central_lower_to m (2*q+1) 5 (by dsimp [q]; omega)
  rw [ht] at hg
  norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, neg_zero, Finset.sum_range_zero, Finset.sum_range_succ] at hs hb hc
  have hresult := loss_to_bound (P (2*q+1) (q+8+1)-2^(2*q+1)/2) (M (2*m))
    (M (2*q+1)) (8:ℚ) (term (1/(m+1)) 5) (m+61) 168 32
    (by positivity) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, neg_zero, Finset.sum_range_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, neg_zero, Finset.sum_range_zero])
    (by simpa only [neg_mul] using hs) (by simpa only [he,one_div] using hb) hc
  simpa only [unitRow,he,ht,hg] using hresult

set_option maxHeartbeats 300000 in
abbrev save6 (m : ℕ) (hm : 150 ≤ m) :
    unitRow m (2*m-6) ≤
      (term (1/(m+1)) 6-285/(64*(m+87)))*M (2*m) := by
  let q := m-3
  have he : 2*m-6=2*q := by dsimp [q]; omega
  have ht : 3*m-(2*q)+1=q+9+1 := by dsimp [q]; omega
  have hg := row_gap_eq (2*q) (3*m-(2*q)+1) (by dsimp [q]; omega) (by dsimp [q]; omega)
  have hs := even_window_loss q 9 (by dsimp [q]; omega) (m+87)
    (by dsimp [q]; push_cast [Nat.cast_sub (by omega : 3 ≤ m)]; norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero] <;> linarith)
  have hb := upper_weight m 6 (by omega)
  have hc := central_lower_to m (2*q) 6 (by dsimp [q]; omega)
  rw [ht] at hg
  norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero, Finset.sum_range_succ] at hs hb hc
  have hresult := loss_to_bound (P (2*q) (q+9+1)-2^(2*q)/2) (M (2*m))
    (M (2*q)) (19/2:ℚ) (term (1/(m+1)) 6) (m+87) 285 64
    (by positivity) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, neg_zero, Finset.sum_range_zero])
    (by simpa only [neg_mul] using hs) (by simpa only [he,one_div] using hb) hc
  simpa only [unitRow,he,ht,hg] using hresult

set_option maxHeartbeats 300000 in
abbrev early (m : ℕ) (hm : 150 ≤ m) :
    (∑ r ∈ range m, unitRow m r) ≤ M (2*m)/(m+1)/2 := by
  have hs : (∑ r ∈ range m, unitRow m r) ≤ ∑ r ∈ range m, (2:ℚ)^r/2 := by
    apply sum_le_sum
    intro r hr
    have hrm : r < m := mem_range.mp hr
    have hg := row_gap_upper r (3*m-r+1) (by omega)
    have hp := P_le_pow r (3*m-r+1)
    unfold unitRow
    linarith only [hg,hp]
  rw [← sum_div,sum_two_pow] at hs
  have hc := small_rows_bound m (by omega)
  have hc' : (2:ℚ)^m ≤ M (2*m)/(m+1) := by
    apply (le_div_iff₀ (by positivity : (0:ℚ) < m+1)).mpr
    push_cast at hc
    nlinarith only [hc]
  linarith only [hs,hc']

set_option maxHeartbeats 300000 in
abbrev positive_rows (m : ℕ) (hm : 150 ≤ m) :
    (∑ i ∈ range m, unitRow m (2*m-1-i)) ≤
      (7/2+10/(m+1)-2/(2*(m+3))-14/(4*(m+11))-40/(8*(m+23))-
        91/(16*(m+40))-168/(32*(m+61))-285/(64*(m+87)))*M (2*m) := by
  let d1 : ℚ := 2/(2*(m+3))
  let d2 : ℚ := 14/(4*(m+11))
  let d3 : ℚ := 40/(8*(m+23))
  let d4 : ℚ := 91/(16*(m+40))
  let d5 : ℚ := 168/(32*(m+61))
  let d6 : ℚ := 285/(64*(m+87))
  have ht (i : ℕ) (hi : i ∈ range m) :
      unitRow m (2*m-1-i) ≤
        (term (1/(m+1)) (i+1)-(if i=0 then d1 else 0)-(if i=1 then d2 else 0)-
          (if i=2 then d3 else 0)-(if i=3 then d4 else 0)-
          (if i=4 then d5 else 0)-(if i=5 then d6 else 0))*M (2*m) := by
    by_cases h0 : i=0
    · subst i
      simpa only [d1, d2, d3, d4, d5, d6, Nat.sub_sub, tsub_zero, one_div, zero_add, ↓reduceIte, zero_ne_one, OfNat.zero_ne_ofNat, Nat.reduceAdd, one_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, Nat.succ_ne_self, ge_iff_le, sum_ite_eq', mem_range] using save1 m hm
    by_cases h1 : i=1
    · subst i
      simpa only [d1, d2, d3, d4, d5, d6, Nat.sub_sub, tsub_zero, one_div, zero_add, ↓reduceIte, zero_ne_one, OfNat.zero_ne_ofNat, Nat.reduceAdd, one_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, Nat.succ_ne_self, ge_iff_le, sum_ite_eq', mem_range] using save2 m hm
    by_cases h2 : i=2
    · subst i
      simpa only [d1, d2, d3, d4, d5, d6, Nat.sub_sub, tsub_zero, one_div, zero_add, ↓reduceIte, zero_ne_one, OfNat.zero_ne_ofNat, Nat.reduceAdd, one_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, Nat.succ_ne_self, ge_iff_le, sum_ite_eq', mem_range] using save3 m hm
    by_cases h3 : i=3
    · subst i
      simpa only [d1, d2, d3, d4, d5, d6, Nat.sub_sub, tsub_zero, one_div, zero_add, ↓reduceIte, zero_ne_one, OfNat.zero_ne_ofNat, Nat.reduceAdd, one_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, Nat.succ_ne_self, ge_iff_le, sum_ite_eq', mem_range] using save4 m hm
    by_cases h4 : i=4
    · subst i
      simpa only [d1, d2, d3, d4, d5, d6, Nat.sub_sub, tsub_zero, one_div, zero_add, ↓reduceIte, zero_ne_one, OfNat.zero_ne_ofNat, Nat.reduceAdd, one_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, Nat.succ_ne_self, ge_iff_le, sum_ite_eq', mem_range] using save5 m hm
    by_cases h5 : i=5
    · subst i
      simpa only [d1, d2, d3, d4, d5, d6, Nat.sub_sub, tsub_zero, one_div, zero_add, ↓reduceIte, zero_ne_one, OfNat.zero_ne_ofNat, Nat.reduceAdd, one_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, Nat.succ_ne_self, ge_iff_le, sum_ite_eq', mem_range] using save6 m hm
    have hb := row_base m (i+1) hm (by have := mem_range.mp hi; omega)
    rw [show 2*m-(i+1)=2*m-1-i by omega] at hb
    simpa only [h0, h1, h2, h3, h4, h5, tsub_zero, one_div, zero_add, ↓reduceIte, zero_ne_one, OfNat.zero_ne_ofNat, Nat.sub_sub, Nat.reduceAdd, one_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, Nat.succ_ne_self, ge_iff_le, sum_ite_eq', mem_range] using hb
  have hs := sum_le_sum ht
  simp only [sub_mul,sum_sub_distrib,← sum_mul] at hs
  have h1 : (∑ i ∈ range m, if i=0 then d1 else 0)=d1 := by simp only [show 0 < m by omega, ↓reduceIte, sum_ite_eq', mem_range]
  have h2 : (∑ i ∈ range m, if i=1 then d2 else 0)=d2 := by simp only [show 1 < m by omega, ↓reduceIte, sum_ite_eq', mem_range]
  have h3 : (∑ i ∈ range m, if i=2 then d3 else 0)=d3 := by simp only [show 2 < m by omega, ↓reduceIte, sum_ite_eq', mem_range]
  have h4 : (∑ i ∈ range m, if i=3 then d4 else 0)=d4 := by simp only [show 3 < m by omega, ↓reduceIte, sum_ite_eq', mem_range]
  have h5 : (∑ i ∈ range m, if i=4 then d5 else 0)=d5 := by simp only [show 4 < m by omega, ↓reduceIte, sum_ite_eq', mem_range]
  have h6 : (∑ i ∈ range m, if i=5 then d6 else 0)=d6 := by simp only [show 5 < m by omega, ↓reduceIte, sum_ite_eq', mem_range]
  rw [h1,h2,h3,h4,h5,h6] at hs
  have hg := mul_le_mul_of_nonneg_right (geo_sum (1/(m+1)) (by positivity) m) (M_pos (2*m)).le
  dsimp [d1,d2,d3,d4,d5,d6] at hs
  simp only [div_eq_mul_inv] at hs hg ⊢
  linear_combination hs+hg

set_option maxHeartbeats 300000 in
abbrev last_row (m : ℕ) (hm : 150 ≤ m) :
    rowGap (2*m+1) (m-1)=(-4+6/(m+2))*M (2*m) := by
  have h0 := row_gap_eq (2*m+1) (m-1) (by omega) (by omega)
  have h1 := row_gap_eq (2*m+1) (m-2) (by omega) (by omega)
  have hp := P_succ (2*m+1) (m-2)
  rw [show m-2+1=m-1 by omega] at hp
  have hh := high_last m hm
  simp only [highRow,show 5*m-2*(2*m+1)=m-2 by omega] at hh
  linarith only [h0,h1,hp,hh]

set_option maxHeartbeats 300000 in
abbrev denominator_lower (m c S p d : ℚ) (hm : 150 ≤ m) (hc : 0 ≤ c)
    (hp : 0 < p) (hd : 0 ≤ d) (hbudget : c*p*(150+d) ≤ 150*S) :
    c/m ≤ S/(p*(m+d)) := by
  have hcpd := mul_nonneg (mul_nonneg hc hp.le) hd
  have hdiff : 0 ≤ S-c*p := by nlinarith only [hbudget,hcpd]
  have hs := mul_nonneg hdiff (sub_nonneg.mpr hm)
  apply (div_le_div_iff₀ (show 0 < m by linarith) (mul_pos hp (show 0 < m+d by linarith))).mpr
  nlinarith only [hbudget,hs]

set_option maxHeartbeats 300000 in
abbrev scalar_gap (m : ℚ) (hm : 150 ≤ m) :
    21/(2*(m+1))+6/(m+2)-2/(2*(m+3))-14/(4*(m+11))-
      40/(8*(m+23))-91/(16*(m+40))-168/(32*(m+61))-285/(64*(m+87)) ≤ -3/m := by
  have h1 := denominator_lower m (98/100) 2 2 3 hm (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero])
  have h2 := denominator_lower m (326/100) 14 4 11 hm (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero])
  have h3 := denominator_lower m (433/100) 40 8 23 hm (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero])
  have h4 := denominator_lower m (449/100) 91 16 40 hm (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero])
  have h5 := denominator_lower m (373/100) 168 32 61 hm (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero])
  have h6 := denominator_lower m (271/100) 285 64 87 hm (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, neg_zero])
  have hm0 : 0 < m := by linarith
  have hA : 21/(2*(m+1)) ≤ (21/2)/m := by
    apply (div_le_div_iff₀ (show 0 < 2*(m+1) by positivity) hm0).mpr
    linarith
  have hB : 6/(m+2) ≤ 6/m := by
    apply (div_le_div_iff₀ (show 0 < m+2 by positivity) hm0).mpr
    linarith
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 h5 h6 hA hB ⊢
  linear_combination h1+h2+h3+h4+h5+h6+hA+hB

def excess (m : ℕ) : ℚ :=
    (∑ r ∈ range (2*m+1), unitRow m r)+rowGap (2*m+1) (m-1)

set_option maxHeartbeats 300000 in
abbrev upper_bound (m : ℕ) (hm : 150 ≤ m) : excess m ≤ (-3/(m:ℚ))*M (2*m) := by
  have he := early m hm
  have hp := positive_rows m hm
  have hn := unit_near0 m hm
  have hl := last_row m hm
  have hg := mul_le_mul_of_nonneg_right (scalar_gap (m:ℚ) (by exact_mod_cast hm)) (M_pos (2*m)).le
  have hsplit := sum_rows_split (unitRow m) m
  rw [sum_range_succ] at hsplit
  unfold excess
  simp only [div_eq_mul_inv,mul_inv_rev] at he hp hn hl hg ⊢
  linear_combination he+hp+hn+hl+hg+hsplit

end OddBaseline

namespace OddBaseline
open DeepPascal OddLow Finset

def H (m j : ℕ) : ℚ := P (2*m-j) (m+j+1)-2^(2*m-j)/2
def W0 (m j : ℕ) : ℚ := B (2*m-j) (m+j)
def W1 (m j : ℕ) : ℚ := B (2*m-j) (m+j-1)

set_option maxHeartbeats 300000 in
abbrev H_zero (m : ℕ) : H m 0=M (2*m)/2 := by
  unfold H
  norm_num only [Nat.sub_zero,Nat.add_zero]
  have hh := P_even_half m
  linarith only [hh]

set_option maxHeartbeats 300000 in
abbrev H_step (m j : ℕ) (hj : j < 2*m) :
    H m (j+1)=H m j/2+W0 m (j+1)+W1 m (j+1)/2 := by
  let r := 2*m-j-1
  let t := m+j
  have hp := P_pascal r t
  have h0 := P_succ r t
  have h1 := P_succ r (t+1)
  have hr : 2*m-j=r+1 := by dsimp [r]; omega
  have hr' : 2*m-(j+1)=r := by dsimp [r]; omega
  have ht : m+(j+1)+1=t+2 := by dsimp [t] <;> omega
  have ht0 : m+(j+1)=t+1 := by dsimp [t] <;> omega
  have ht1 : m+(j+1)-1=t := by dsimp [t] <;> omega
  unfold H W0 W1
  rw [hr,hr',ht,ht0]
  change P r (t+2)-2^r/2=(P (r+1) (t+1)-2^(r+1)/2)/2+B r (t+1)+B r t/2
  rw [pow_succ]
  linarith only [hp,h0,h1]

set_option maxHeartbeats 300000 in
abbrev H_sum (m L : ℕ) (hL : L ≤ 2*m) :
    (∑ j ∈ range (L+1), H m j)=M (2*m)-H m L+
      (∑ i ∈ range L, (2*W0 m (i+1)+W1 m (i+1))) := by
  induction L with
  | zero => simp only [Nat.zero_add,sum_range_one,sum_range_zero,add_zero]; rw [H_zero]; ring
  | succ L ih =>
    have hi := ih (by omega)
    have hs := H_step m L (by omega)
    rw [sum_range_succ,hi,sum_range_succ]
    linarith only [hs]

set_option maxHeartbeats 300000 in
abbrev H_row (m j : ℕ) (hj : 2*j+1 ≤ m) : H m j=unitRow m (2*m-j) := by
  have ht : 3*m-(2*m-j)+1=m+j+1 := by omega
  have hg := row_gap_eq (2*m-j) (m+j+1) (by omega) (by omega)
  simpa only [H,unitRow,ht] using hg.symm

set_option maxHeartbeats 300000 in
abbrev row_nonneg (m r : ℕ) (hr : r ≤ 2*m) : 0 ≤ unitRow m r := by
  apply row_gap_nonneg
  omega

set_option maxHeartbeats 300000 in
abbrev terminal_lower (m L : ℕ) (hL : 2*L+1 ≤ m) :
    (∑ j ∈ range (L+1), H m j) ≤ ∑ r ∈ range (2*m+1), unitRow m r := by
  have he : 2*m+1=(2*m-L)+(L+1) := by omega
  conv_rhs => rw [he,sum_range_add]
  have hearly : 0 ≤ ∑ r ∈ range (2*m-L), unitRow m r := by
    apply sum_nonneg
    intro r hr
    apply row_nonneg
    have := mem_range.mp hr
    omega
  have hlate : (∑ i ∈ range (L+1), unitRow m (2*m-L+i))=
      ∑ j ∈ range (L+1), H m j := by
    rw [← sum_range_reflect (fun i => unitRow m (2*m-L+i)) (L+1)]
    apply sum_congr rfl
    intro j hj
    have hjL : j ≤ L := by have := mem_range.mp hj; omega
    rw [H_row m j (by omega)]
    congr 1
    omega
  rw [hlate]
  linarith only [hearly]

set_option maxHeartbeats 300000 in
abbrev H_upper (m L : ℕ) (hm : 150 ≤ m) (hL : 2*L+1 ≤ m) :
    H m L ≤ (3*(L:ℚ)+1)*(1/2)^L*M (2*m) := by
  rw [H_row m L hL]
  have hr := row_base m L hm (by omega)
  have hL' : (L:ℚ) ≤ m := by exact_mod_cast (show L ≤ m by omega)
  have hfrac : (L:ℚ)/(m+1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℚ) < m+1)).mpr
    linarith only [hL']
  have hz : 0 ≤ (1/2:ℚ)^L*M (2*m) := mul_nonneg (by positivity) (M_pos _).le
  have hmul := mul_le_mul_of_nonneg_right hfrac (mul_nonneg (show 0 ≤ (3*(L:ℚ)+1)/2 by positivity) hz)
  unfold term at hr
  simp only [div_eq_mul_inv] at hr hmul ⊢
  linear_combination hr+hmul

end OddBaseline


namespace OddBaseline

set_option maxHeartbeats 300000 in
abbrev polynomial_two_pow (L : ℕ) (hL : 33 ≤ L) :
    (4*L+19)*(3*L+4) ≤ 2^L := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hL
  induction s with
  | zero => norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero]
  | succ s ih =>
    have hi := ih (by omega)
    rw [show 33+(s+1)=33+s+1 by omega,pow_succ]
    push_cast at * <;> nlinarith only [hi,sq_nonneg (s:ℤ)]

set_option maxHeartbeats 300000 in
abbrev tail_scalar (m L : ℕ) (hm : 0 < m) (hL : 33 ≤ L) (hml : m ≤ 4*L+19) :
    (3*(L:ℚ)+4)*(1/2)^L ≤ 1/(m:ℚ) := by
  have hn : m*(3*L+4) ≤ 2^L :=
    (Nat.mul_le_mul_right (3*L+4) hml).trans (polynomial_two_pow L hL)
  have hnQ : (m:ℚ)*(3*(L:ℚ)+4) ≤ 2^L := by exact_mod_cast hn
  have hmQ : 0 < (m:ℚ) := by exact_mod_cast hm
  rw [div_pow,one_pow,mul_one_div]
  apply (div_le_div_iff₀ (by positivity : (0:ℚ) < 2^L) hmQ).mpr
  nlinarith only [hnQ]

set_option maxHeartbeats 300000 in
abbrev lower_indices (m : ℕ) (hm : 150 ≤ m) :
    33 ≤ m/4-4 ∧ 4*(m/4-4+4) ≤ m ∧ m ≤ 4*(m/4-4)+19 := by omega

set_option maxHeartbeats 300000 in
abbrev cubic_error (m : ℕ) (hm : 150 ≤ m) :
    (444402:ℚ)/(m:ℚ)^3 ≤ 20/(m:ℚ) := by
  have hmQ : (150:ℚ) ≤ m := by exact_mod_cast hm
  have hmp : 0 < (m:ℚ) := by linarith only [hmQ]
  have hs := mul_nonneg (show 0 ≤ (m:ℚ)-150 by linarith only [hmQ])
    (show 0 ≤ (m:ℚ)+150 by positivity)
  have hp := mul_nonneg hmp.le (show 0 ≤ 20*(m:ℚ)^2-444402 by nlinarith only [hs])
  apply (div_le_div_iff₀ (pow_pos hmp 3) hmp).mpr
  nlinarith only [hp]

end OddBaseline


namespace OddBaseline
open DeepPascal OddLow Finset

set_option maxHeartbeats 300000 in
abbrev center_bridge (m : ℕ) : PascalTaylor.center m=M (2*m) := by
  unfold PascalTaylor.center M B
  rw [show (2*m)/2=m by omega]

set_option maxHeartbeats 300000 in
abbrev coef_zero_bridge (m j : ℕ) : PascalTaylor.coef m j 0=W1 m j := by
  unfold PascalTaylor.coef W1 B
  simp only [Nat.add_zero]

set_option maxHeartbeats 300000 in
abbrev coef_one_bridge (m j : ℕ) : PascalTaylor.coef m j 1=W0 m j := by
  unfold PascalTaylor.coef W0 B
  rw [show m+j+1-1=m+j by omega]

set_option maxHeartbeats 300000 in
abbrev scaled_coefficient (m j q : ℕ) :
    (1/2:ℚ)^j*PascalTaylor.normalized m j q*PascalTaylor.center m=PascalTaylor.coef m j q := by
  have hc := ne_of_gt (PascalTaylor.center_pos m)
  have hp : (1/2:ℚ)^j*(2:ℚ)^j=1 := by rw [← mul_pow]; norm_num only [Nat.cast_ofNat, Int.cast_ofNat, one_mul, one_pow]
  unfold PascalTaylor.normalized
  rw [← mul_div_assoc,div_mul_cancel₀ _ hc,← mul_assoc,hp,one_mul]

set_option maxHeartbeats 300000 in
abbrev scaled_tail (m L : ℕ) :
    (∑ i ∈ range L, (1/2:ℚ)^(1+i)*(2*PascalTaylor.normalized m (1+i) 1+
      PascalTaylor.normalized m (1+i) 0))*M (2*m)=
      ∑ i ∈ range L, (2*W0 m (i+1)+W1 m (i+1)) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [show 1+i=i+1 by omega]
  have h0 := scaled_coefficient m (i+1) 0
  have h1 := scaled_coefficient m (i+1) 1
  rw [center_bridge,coef_zero_bridge] at h0
  rw [center_bridge,coef_one_bridge] at h1
  linear_combination 2*h1+h0

set_option maxHeartbeats 500000 in
abbrev lower_bound (m : ℕ) (hm : 150 ≤ m) :
    (-55/(m:ℚ))*M (2*m) ≤ excess m := by
  let L := m/4-4
  obtain ⟨hL,hRange,hML⟩ := lower_indices m hm
  change 33 ≤ L at hL
  change 4*(L+4) ≤ m at hRange
  change m ≤ 4*L+19 at hML
  have hsmall : 2*L+1 ≤ m := by omega
  have hterm := terminal_lower m L hsmall
  have hsum := H_sum m L (by omega)
  have hlast := last_row m hm
  have hupper := H_upper m L hm hsmall
  have hscalar := tail_scalar m L (by omega) hL hML
  have hC := (M_pos (2*m)).le
  have hweighted := mul_le_mul_of_nonneg_right (PascalTaylor.weighted_tail_lower m L hRange) hC
  rw [scaled_tail] at hweighted
  have hscalarC := mul_le_mul_of_nonneg_right hscalar hC
  have htail : H m L+3*(1/2:ℚ)^L*M (2*m) ≤ M (2*m)/(m:ℚ) := by
    simp only [div_eq_mul_inv] at hscalarC ⊢
    linear_combination hupper+hscalarC
  have herr := mul_le_mul_of_nonneg_right (cubic_error m hm) hC
  have hpos : 0 ≤ (6/((m:ℚ)+2))*M (2*m) := mul_nonneg (by positivity) hC
  unfold excess
  simp only [div_eq_mul_inv] at hweighted hsum hlast htail herr hpos ⊢
  linear_combination hweighted+hterm-hsum-hlast+htail+herr+hpos

end OddBaseline


namespace PascalTaylor
open Finset

set_option maxHeartbeats 300000 in
abbrev choose_mono_half (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n/2) :
    n.choose a ≤ n.choose b := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction s with
  | zero => simp only [add_zero, Std.le_refl]
  | succ s ih =>
    have hi := ih (by omega)
    have hn := Nat.choose_le_succ_of_lt_half_left (show a+s < n/2 by omega)
    simpa only [Nat.add_assoc] using hi.trans hn

set_option maxHeartbeats 300000 in
abbrev choose_interval (n a b : ℕ) (hab : a ≤ b) (hasum : a+b ≤ n) :
    n.choose a ≤ n.choose b := by
  by_cases hb : b ≤ n/2
  · exact choose_mono_half n a b hab hb
  · have hbn : b ≤ n := by omega
    rw [← Nat.choose_symm hbn]
    exact choose_mono_half n a (n-b) (by omega) (by omega)

set_option maxHeartbeats 500000 in
abbrev global_choose_bound (m j q : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) :
    2^j*(2*m-j).choose (m+j+q-1) ≤ (2*m).choose m := by
  by_cases hk : m+j+q-1 ≤ 2*m-j
  · let r := 2*m-j
    let k := m+j+q-1
    have hjm : j ≤ m := by omega
    have hkr : k ≤ r := hk
    have h1 : (∑ s ∈ range (j+1), j.choose s*r.choose k) ≤
        ∑ s ∈ range (j+1), j.choose s*r.choose (m-s) := by
      apply sum_le_sum
      intro s hs
      have hsj : s ≤ j := by have := mem_range.mp hs; omega
      have hc : r.choose k ≤ r.choose (m-s) := by
        rw [← Nat.choose_symm hkr]
        apply choose_interval
        · dsimp [r,k] at *; omega
        · dsimp [r,k] at *; omega
      exact Nat.mul_le_mul_left (j.choose s) hc
    have h2 : (∑ s ∈ range (j+1), j.choose s*r.choose (m-s)) ≤
        ∑ s ∈ range (m+1), j.choose s*r.choose (m-s) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro i hi hnot
      exact Nat.zero_le _
    have hv := Nat.add_choose_eq j r m
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
    rw [show j+r=2*m by dsimp [r]; omega] at hv
    rw [← sum_mul,Nat.sum_range_choose] at h1
    exact h1.trans (h2.trans_eq hv.symm)
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.mul_zero]
    exact Nat.zero_le _

set_option maxHeartbeats 300000 in
abbrev normalized_le_one (m j q : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) :
    normalized m j q ≤ 1 := by
  have hn := global_choose_bound m j q hm hj
  have hq : (2:ℚ)^j*coef m j q ≤ center m := by
    unfold coef center
    exact_mod_cast hn
  unfold normalized
  exact (div_le_one (center_pos m)).mpr hq

end PascalTaylor


namespace PascalTaylor

set_option maxHeartbeats 300000 in
abbrev B_one_nonneg (j : ℚ) (hj : 0 ≤ j) : 0 ≤ B j 1 := by
  unfold B
  ring_nf
  positivity

set_option maxHeartbeats 300000 in
abbrev A_one_bound (j : ℚ) (hj : 0 ≤ j) : A j 1 ≤ 3*(j+3)^2 := by
  apply sub_nonneg.mp
  unfold A
  ring_nf
  positivity

set_option maxHeartbeats 500000 in
abbrev first_lower (m j : ℕ) (hj : 1 ≤ j) (hm : 12*(j+3)^2 ≤ m) :
    (1/2:ℚ) ≤ normalized m j 2 := by
  have hjQ : (1:ℚ) ≤ j := by exact_mod_cast hj
  have hmQ : 12*((j:ℚ)+3)^2 ≤ m := by exact_mod_cast hm
  have hm0 : 4*(j+3) ≤ m := by
    exact_mod_cast (show 4*((j:ℚ)+3) ≤ m by nlinarith only [hmQ,hjQ,sq_nonneg (j:ℚ)])
  have hmp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hmp3 := pow_pos hmp 3
  have hh := normalized_error m j 2 hj hm0 (by norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_one, pow_zero, neg_zero])
  norm_num only [Nat.cast_ofNat,show (2:ℚ)-1=1 by norm_num only [and_true,true_and,and_self,Finset.Ioo_self,Finset.filter_empty,Finset.sum_empty,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat,zero_add,add_zero,one_mul,mul_one,zero_mul,mul_zero,one_pow,pow_one,pow_zero,sub_zero,sub_self,zero_div,div_one,neg_zero,Finset.sum_range_zero,Finset.sum_range_one,Finset.prod_range_zero,Nat.choose_zero_right,Nat.choose_self]] at hh
  have hA := A_one_bound (j:ℚ) (by positivity)
  have hA' : A j 1/(m:ℚ) ≤ 1/4 := by
    apply (div_le_iff₀ hmp).mpr
    nlinarith only [hA,hmQ]
  have hu : 0 ≤ (m:ℚ)-2*((j:ℚ)+3)^2 := by nlinarith only [hmQ,sq_nonneg ((j:ℚ)+3)]
  have hp := mul_nonneg hu (show 0 ≤ (m:ℚ)^2+2*m*((j:ℚ)+3)^2+4*((j:ℚ)+3)^4 by positivity)
  have hE : 4*E j ≤ (m:ℚ)^3 := by
    unfold E
    nlinarith only [hp]
  have hE' : E j/(m:ℚ)^3 ≤ 1/4 := by
    apply (div_le_iff₀ hmp3).mpr
    linarith only [hE]
  have hB := div_nonneg (B_one_nonneg (j:ℚ) (by positivity)) (sq_nonneg (m:ℚ))
  have herr : -(E j)/(m:ℚ)^3 ≤ normalized m j 2-P m j 1 := by
    apply (div_le_iff₀ hmp3).mpr
    linear_combination hh.1
  unfold P at herr
  simp only [neg_div] at herr
  linarith only [herr,hA',hE',hB]

end PascalTaylor

namespace PascalLevels

def Level (B C D : ℤ) (q J : ℕ) : Prop :=
    1 ≤ J ∧ C*((J:ℤ)-1)+D < q*B ∧ q*B ≤ C*J+D

set_option maxHeartbeats 300000 in
abbrev exists_level (B C D : ℤ) (hC : 0 < C) (hD : 0 ≤ D) (hDC : D < C)
    (hB : 2*C < B) (q : ℕ) (hq : 1 ≤ q) : ∃ J, Level B C D q J := by
  have hB0 : 0 < B := by omega
  have hqB : D < (q:ℤ)*B := by
    have hq1 : (1:ℤ) ≤ q := by exact_mod_cast hq
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq1) hB0.le,hB,hDC,hC]
  have ht0 : 0 ≤ (q:ℤ)*B := le_trans hD hqB.le
  have hex : ∃ j : ℕ, (q:ℤ)*B ≤ C*j+D := by
    refine ⟨((q:ℤ)*B).toNat,?_⟩
    have he : (((q:ℤ)*B).toNat:ℤ)=(q:ℤ)*B := Int.toNat_of_nonneg ht0
    rw [he]
    nlinarith only [mul_nonneg (show 0 ≤ C-1 by omega) ht0,hD]
  let J := Nat.find hex
  have hu : (q:ℤ)*B ≤ C*J+D := Nat.find_spec hex
  have hJ : 1 ≤ J := by
    by_contra h
    have he : J=0 := by omega
    rw [he] at hu
    norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, zero_mul, mul_zero, neg_zero] at hu
    omega
  have hl : C*((J:ℤ)-1)+D < (q:ℤ)*B := by
    have hlt : J-1 < Nat.find hex := by dsimp [J] at *; omega
    have hmin := Nat.find_min hex hlt
    have he : ((J-1:ℕ):ℤ)=(J:ℤ)-1 := by omega
    rw [he] at hmin
    omega
  exact ⟨J,hJ,hl,hu⟩

set_option maxHeartbeats 300000 in
abbrev level_iff (B C D : ℤ) (hC : 0 < C) (q J j : ℕ)
    (hJ : Level B C D q J) : (q:ℤ)*B ≤ C*j+D ↔ J ≤ j := by
  rcases hJ with ⟨hJ,hl,hu⟩
  constructor
  · intro h
    by_contra hh
    have hj : (j:ℤ) ≤ (J:ℤ)-1 := by omega
    have hc := mul_le_mul_of_nonneg_left hj hC.le
    linarith only [h,hc,hl]
  · intro h
    have hj : (J:ℤ) ≤ j := by exact_mod_cast h
    have hc := mul_le_mul_of_nonneg_left hj hC.le
    linarith only [hu,hc]

set_option maxHeartbeats 300000 in
abbrev second_level (B C D : ℤ) (hC : 0 < C) (hD : 0 ≤ D) (hDC : D < C)
    (hB : 2*C < B) (J K : ℕ) (hJ : Level B C D 1 J)
    (hK : Level B C D 2 K) : 2*J-1 ≤ K ∧ K ≤ 2*J+1 := by
  have hJ2 : 2 ≤ J := by
    have hu := hJ.2.2
    simp only [Nat.cast_one,one_mul] at hu
    by_contra hh
    have he : J=1 := by have := hJ.1; omega
    rw [he] at hu
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, neg_zero] at hu
    omega
  have hlow : ¬((2:ℕ):ℤ)*B ≤ C*(2*J-2:ℕ)+D := by
    have he : ((2*J-2:ℕ):ℤ)=2*(J:ℤ)-2 := by omega
    rw [he]
    have hl := hJ.2.1
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, neg_zero] at hl ⊢
    nlinarith only [hl,hD]
  have hupp : ((2:ℕ):ℤ)*B ≤ C*(2*J+1:ℕ)+D := by
    have hu := hJ.2.2
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, neg_zero] at hu ⊢
    push_cast
    nlinarith only [hu,hDC]
  have h1 := (level_iff B C D hC 2 K (2*J-2) hK).not.mp hlow
  have h2 := (level_iff B C D hC 2 K (2*J+1) hK).mp hupp
  constructor <;> omega

set_option maxHeartbeats 300000 in
abbrev arithmetic_gap (m k t : ℤ) :
    (1/7:ℚ) ≤ |(m:ℚ)-((k:ℚ)+(t:ℚ)/2-148/7)| := by
  by_contra hh
  have habs : |(m:ℚ)-((k:ℚ)+(t:ℚ)/2-148/7)| < (1/7:ℚ) := lt_of_not_ge hh
  obtain ⟨hl,hu⟩ := abs_lt.mp habs
  let X : ℤ := 2*m-2*k-t+42
  have hl' : (-4:ℚ) < 7*(X:ℚ) := by dsimp [X]; push_cast; linarith only [hl]
  have hu' : (7:ℚ)*(X:ℚ) < 0 := by dsimp [X]; push_cast; linarith only [hu]
  have hlz : (-4:ℤ) < 7*X := by exact_mod_cast hl'
  have huz : (7:ℤ)*X < 0 := by exact_mod_cast hu'
  omega

end PascalLevels


namespace PascalLevels

set_option maxHeartbeats 300000 in
abbrev level_one_ge_two (B C D : ℤ) (hC : 0 < C) (hDC : D < C)
    (hB : 2*C < B) (J : ℕ) (hJ : Level B C D 1 J) : 2 ≤ J := by
  have hu := hJ.2.2
  simp only [Nat.cast_one,one_mul] at hu
  by_contra h
  have he : J=1 := by have := hJ.1; omega
  rw [he] at hu
  norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one] at hu
  omega

set_option maxHeartbeats 300000 in
abbrev all_later_start (B C D : ℤ) (hC : 0 < C) (hD : 0 ≤ D)
    (J q j : ℕ) (hJ : Level B C D 1 J) (hq : 1 ≤ q)
    (hcut : (q:ℤ)*B ≤ C*j+D) : q*(J-1)+1 ≤ j := by
  have hJ1 := hJ.1
  have hl := hJ.2.1
  norm_num only [Nat.cast_one,one_mul] at hl
  have hqz : (1:ℤ) ≤ q := by exact_mod_cast hq
  have hmul := mul_le_mul_of_nonneg_left (show C*((J:ℤ)-1)+D+1 ≤ B by omega)
    (show (0:ℤ) ≤ q by omega)
  have hDq := mul_nonneg (show 0 ≤ (q:ℤ)-1 by omega) hD
  have hJcast : ((J-1:ℕ):ℤ)=(J:ℤ)-1 := by omega
  have hjz : (q:ℤ)*((J:ℤ)-1) < j := by
    apply (mul_lt_mul_iff_of_pos_left hC).mp
    nlinarith only [hmul,hcut,hDq,hqz]
  exact_mod_cast (show (q:ℤ)*((J-1:ℕ):ℤ)+1 ≤ j by rw [hJcast]; omega)

end PascalLevels

namespace PascalTaylor
open Finset PascalLevels

def extraMass (m : ℕ) (B C D : ℤ) (L P Q : ℕ) : ℚ :=
  ∑ i ∈ range Q, ∑ j ∈ range L,
    if ((P+i+1:ℕ):ℤ)*B ≤ C*j+D then
      (1/2:ℚ)^j*normalized m j (P+i+2) else 0

set_option maxHeartbeats 300000 in
abbrev normalized_nonneg (m j q : ℕ) : 0 ≤ normalized m j q := by
  unfold normalized
  exact div_nonneg (mul_nonneg (by positivity) (by unfold coef; positivity)) (center_pos m).le

set_option maxHeartbeats 300000 in
abbrev half_tail_identity (L K : ℕ) :
    (∑ j ∈ range L, if K ≤ j then (1/2:ℚ)^j else 0)=
      if K ≤ L then 2*((1/2:ℚ)^K-(1/2:ℚ)^L) else 0 := by
  induction L with
  | zero => by_cases h : K=0 <;> simp only [h, range_zero, zero_le, ↓reduceIte, one_div, inv_pow, sum_empty, Std.le_refl, pow_zero, sub_self, mul_zero, nonpos_iff_eq_zero]
  | succ L ih =>
    rw [sum_range_succ,ih]
    by_cases h : K ≤ L
    · simp only [h,if_true,show K ≤ L+1 by omega,pow_succ]
      ring
    · by_cases h' : K ≤ L+1
      · have he : K=L+1 := by omega
        simp only [he, ↓reduceIte, one_div, inv_pow, Std.le_refl, sub_self, mul_zero, nonpos_iff_eq_zero, add_le_iff_nonpos_right, one_ne_zero, add_zero]
      · simp only [h, h', ↓reduceIte, add_zero]

set_option maxHeartbeats 300000 in
abbrev half_tail_upper (L K : ℕ) :
    (∑ j ∈ range L, if K ≤ j then (1/2:ℚ)^j else 0) ≤ 2*(1/2:ℚ)^K := by
  rw [half_tail_identity]
  split_ifs
  · have hp := pow_nonneg (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, pow_zero, neg_zero] : (0:ℚ) ≤ 1/2) L
    linarith only [hp]
  · positivity

set_option maxHeartbeats 300000 in
abbrev geo_finite_upper (s : ℚ) (hs : 0 ≤ s) (hs' : s ≤ 1/2) (Q : ℕ) :
    (∑ i ∈ range Q, s^i) ≤ 2 := by
  have hstrong : ∀ Q : ℕ, (∑ i ∈ range Q, s^i) ≤ 2-2*s^Q := by
    intro Q
    induction Q with
    | zero => norm_num only [Nat.cast_ofNat, Int.cast_ofNat, mul_one, zero_mul, mul_zero, one_pow, pow_zero, sub_self, neg_zero, Finset.sum_range_zero]
    | succ Q ih =>
      rw [sum_range_succ,pow_succ]
      have hh := mul_le_mul_of_nonneg_left hs' (pow_nonneg hs Q)
      linarith only [ih,hh]
  have hp := pow_nonneg hs Q
  linarith only [hstrong Q,hp]

set_option maxHeartbeats 500000 in
abbrev extra_upper (m : ℕ) (hm : 1 ≤ m) (B C D : ℤ)
    (hC : 0 < C) (hD : 0 ≤ D) (hDC : D < C) (hB : 2*C < B)
    (J L P Q : ℕ) (hJ : Level B C D 1 J) :
    extraMass m B C D L P Q ≤ 2*(1/2:ℚ)^((P+1)*(J-1)) := by
  have hJ2 := level_one_ge_two B C D hC hDC hB J hJ
  have hjbound (i : ℕ) :
      (∑ j ∈ range L, if ((P+i+1:ℕ):ℤ)*B ≤ C*j+D then
        (1/2:ℚ)^j*normalized m j (P+i+2) else 0) ≤
      2*(1/2:ℚ)^((P+i+1)*(J-1)+1) := by
    apply le_trans _ (half_tail_upper L ((P+i+1)*(J-1)+1))
    apply sum_le_sum
    intro j hj
    by_cases hc : ((P+i+1:ℕ):ℤ)*B ≤ C*j+D
    · have hstart := all_later_start B C D hC hD J (P+i+1) j hJ (by omega) hc
      simp only [hc,hstart,if_true]
      exact mul_le_of_le_one_right (by positivity) (normalized_le_one m j (P+i+2) hm (by omega))
    · simp only [hc,if_false]
      split_ifs <;> positivity
  have hs : (1/2:ℚ)^(J-1) ≤ 1/2 := by
    have h := pow_le_pow_of_le_one (a := (1/2:ℚ)) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, pow_one, pow_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, pow_one, pow_zero, neg_zero]) (show 1 ≤ J-1 by omega)
    simpa only [pow_one] using h
  have hg := geo_finite_upper ((1/2:ℚ)^(J-1)) (by positivity) hs Q
  have hsum := sum_le_sum (s := range Q) (fun i hi => hjbound i)
  have he : (∑ i ∈ range Q, 2*(1/2:ℚ)^((P+i+1)*(J-1)+1))=
      (1/2:ℚ)^((P+1)*(J-1))*(∑ i ∈ range Q, ((1/2:ℚ)^(J-1))^i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [show (P+i+1)*(J-1)+1=(P+1)*(J-1)+i*(J-1)+1 by ring,pow_succ,pow_add,← pow_mul]
    ring
  rw [he] at hsum
  have hmul := mul_le_mul_of_nonneg_left hg (show 0 ≤ (1/2:ℚ)^((P+1)*(J-1)) by positivity)
  unfold extraMass
  linarith only [hsum,hmul]

set_option maxHeartbeats 300000 in
abbrev extra_upper_first (m : ℕ) (hm : 1 ≤ m) (B C D : ℤ)
    (hC : 0 < C) (hD : 0 ≤ D) (hDC : D < C) (hB : 2*C < B)
    (J L Q : ℕ) (hJ : Level B C D 1 J) :
    extraMass m B C D L 0 Q ≤ 4*(1/2:ℚ)^J := by
  have h := extra_upper m hm B C D hC hD hDC hB J L 0 Q hJ
  have hJ1 := hJ.1
  have he : 2*(1/2:ℚ)^((0+1)*(J-1))=4*(1/2:ℚ)^J := by
    simp only [zero_add,one_mul]
    have hp : (1/2:ℚ)^J=(1/2:ℚ)^(J-1)*(1/2) := by
      conv_lhs => rw [show J=(J-1)+1 by omega,pow_succ]
    rw [hp]
    ring
  rwa [he] at h

end PascalTaylor


namespace OddCut
open DeepPascal OddLow OddBaseline Finset

def cutRow (a b d : ℤ) (r : ℕ) : ℚ :=
  (∑ k ∈ Ioo 0 r, if a*(r:ℤ)+b*k ≤ d then B r k else 0)-rowTotal r/2

def actualExtra (m : ℕ) (b c delta : ℤ) (j : ℕ) : ℚ :=
  ∑ q ∈ range (2*m+1),
    if m+j+q+1 < 2*m-j ∧ ((q+1:ℕ):ℤ)*b ≤ c*j+delta then
      B (2*m-j) (m+j+q+1) else 0

set_option maxHeartbeats 300000 in
abbrev row_cut_split (r t R : ℕ) (hR : r ≤ R) (F : ℕ → Prop) [DecidablePred F]
    (hbase : ∀ k ∈ Ioo 0 r, k ≤ t → F k) :
    (∑ k ∈ Ioo 0 r, if F k then B r k else 0)=rowPrefix r (t+1)+
      ∑ q ∈ range R, if t+q+1 < r ∧ F (t+q+1) then B r (t+q+1) else 0 := by
  have hs : (∑ k ∈ Ioo 0 r, if F k then B r k else 0)=
      rowPrefix r (t+1)+(∑ k ∈ (Ioo 0 r).filter (fun k => t < k ∧ F k), B r k) := by
    unfold rowPrefix
    rw [sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hb := hbase k hk
    by_cases ht : k ≤ t
    · simp only [show k < t+1 by omega,if_true,hb ht,show ¬t < k by omega,false_and,if_false,add_zero]
    · simp only [show ¬k < t+1 by omega,if_false,show t < k by omega,true_and,zero_add]
  rw [hs]
  congr 1
  rw [←sum_filter]
  apply sum_nbij' (fun k => k-t-1) (fun q => t+q+1)
  · intro k hk
    simp only [mem_filter,mem_Ioo] at hk
    simp only [mem_filter,mem_range]
    have he : t+(k-t-1)+1=k := by omega
    rw [he]
    exact ⟨by omega,hk.1.2,hk.2.2⟩
  · intro q hq
    simp only [mem_filter,mem_range] at hq
    simp only [mem_filter,mem_Ioo]
    exact ⟨⟨by omega,hq.2.1⟩,by omega,hq.2.2⟩
  · intro k hk
    simp only [mem_filter,mem_Ioo] at hk
    omega
  · intro q hq
    omega
  · intro k hk
    simp only [mem_filter,mem_Ioo] at hk
    congr 1
    omega

set_option maxHeartbeats 300000 in
abbrev base_included (m r k : ℕ) (a b delta : ℤ) (hb : 0 < b)
    (hab : b < a) (hd : 0 ≤ delta) (hr : r ≤ 2*m) (hk : r+k ≤ 3*m) :
    a*(r:ℤ)+b*k ≤ a*(2*(m:ℤ))+b*m+delta := by
  have hrz : (r:ℤ) ≤ 2*m := by exact_mod_cast hr
  have hkz : (r:ℤ)+k ≤ 3*m := by exact_mod_cast hk
  have h1 := mul_nonneg (show 0 ≤ a-b by omega) (sub_nonneg.mpr hrz)
  have h2 := mul_le_mul_of_nonneg_left hkz hb.le
  nlinarith only [h1,h2,hd]

set_option maxHeartbeats 300000 in
abbrev extra_cut_iff (m j q : ℕ) (hj : j ≤ 2*m) (a b delta : ℤ) :
    a*((2*m-j:ℕ):ℤ)+b*((m+j+q+1:ℕ):ℤ) ≤ a*(2*(m:ℤ))+b*m+delta ↔
      ((q+1:ℕ):ℤ)*b ≤ (a-b)*j+delta := by
  have hr : ((2*m-j:ℕ):ℤ)=2*(m:ℤ)-j := by omega
  rw [hr]
  push_cast
  constructor <;> intro h <;> nlinarith only [h]

set_option maxHeartbeats 300000 in
abbrev last_cut_iff (m k : ℕ) (hm : 2 ≤ m) (a b delta : ℤ)
    (hb : 0 < b) (hab : b < a) (ha : a < 2*b) (hd : 0 ≤ delta) (hdu : delta < a-b) :
    a*((2*m+1:ℕ):ℤ)+b*k ≤ a*(2*(m:ℤ))+b*m+delta ↔ k ≤ m-2 := by
  push_cast
  constructor
  · intro h
    by_contra hk
    have hkz : (m:ℤ)-1 ≤ k := by omega
    have hh := mul_le_mul_of_nonneg_left hkz hb.le
    nlinarith only [hh,h,hdu]
  · intro h
    have hkz : (k:ℤ) ≤ (m:ℤ)-2 := by omega
    have hh := mul_le_mul_of_nonneg_left hkz hb.le
    nlinarith only [hh,ha,hd]

set_option maxHeartbeats 300000 in
abbrev earlier_row (m j : ℕ) (hj : j ≤ 2*m) (a b delta : ℤ)
    (hb : 0 < b) (hab : b < a) (hd : 0 ≤ delta) :
    cutRow a b (a*(2*(m:ℤ))+b*m+delta) (2*m-j)=
      unitRow m (2*m-j)+actualExtra m b (a-b) delta j := by
  have ht : 3*m-(2*m-j)=m+j := by omega
  have hs := row_cut_split (2*m-j) (m+j) (2*m+1) (by omega)
    (fun k => a*((2*m-j:ℕ):ℤ)+b*k ≤ a*(2*(m:ℤ))+b*m+delta) (by
      intro k hk hkt
      apply base_included m (2*m-j) k a b delta hb hab hd (by omega) (by omega))
  simp only [extra_cut_iff m j _ hj a b delta] at hs
  unfold cutRow unitRow rowGap actualExtra
  rw [ht,hs]
  ring

set_option maxHeartbeats 300000 in
abbrev last_row (m : ℕ) (hm : 2 ≤ m) (a b delta : ℤ)
    (hb : 0 < b) (hab : b < a) (ha : a < 2*b) (hd : 0 ≤ delta) (hdu : delta < a-b) :
    cutRow a b (a*(2*(m:ℤ))+b*m+delta) (2*m+1)=rowGap (2*m+1) (m-1) := by
  unfold cutRow rowGap rowPrefix
  rw [sum_filter]
  congr 1
  apply sum_congr rfl
  intro k hk
  simp only [last_cut_iff m k hm a b delta hb hab ha hd hdu]
  have he : k ≤ m-2 ↔ k < m-1 := by omega
  simp only [he]

set_option maxHeartbeats 300000 in
abbrev gap_cut_rows (N : ℕ) (a b d : ℤ) :
    gap N (fun p => a*(p.1:ℤ)+b*p.2 ≤ d)=∑ r ∈ range (N+1),cutRow a b d r := by
  unfold gap cutRow rowTotal
  rw [triangle_rows,triangle_rows,sum_sub_distrib,sum_div]

set_option maxHeartbeats 300000 in
abbrev gap_decomposition (m : ℕ) (hm : 2 ≤ m) (a b delta : ℤ)
    (hb : 0 < b) (hab : b < a) (ha : a < 2*b) (hd : 0 ≤ delta) (hdu : delta < a-b) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta)=
      excess m+∑ j ∈ range (2*m+1),actualExtra m b (a-b) delta j := by
  rw [gap_cut_rows,sum_range_succ,last_row m hm a b delta hb hab ha hd hdu]
  have hrev : (∑ r ∈ range (2*m+1),cutRow a b (a*(2*(m:ℤ))+b*m+delta) r)=
      ∑ j ∈ range (2*m+1), (unitRow m (2*m-j)+actualExtra m b (a-b) delta j) := by
    rw [←sum_range_reflect (fun r => cutRow a b (a*(2*(m:ℤ))+b*m+delta) r) (2*m+1)]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ 2*m := by have := mem_range.mp hj; omega
    rw [show 2*m+1-1-j=2*m-j by omega]
    exact earlier_row m j hj' a b delta hb hab hd
  rw [hrev,sum_add_distrib]
  have hu : (∑ j ∈ range (2*m+1),unitRow m (2*m-j))=∑ r ∈ range (2*m+1),unitRow m r := by
    simpa only [add_tsub_cancel_right] using (sum_range_reflect (fun r => unitRow m r) (2*m+1))
  rw [hu]
  unfold excess
  ring

set_option maxHeartbeats 300000 in
abbrev actual_nonneg (m : ℕ) (b c delta : ℤ) (j : ℕ) : 0 ≤ actualExtra m b c delta j := by
  apply sum_nonneg
  intro q hq
  split_ifs <;> first | exact B_nonneg _ _ | rfl

end OddCut


namespace OddCut
open DeepPascal OddLow OddBaseline Finset PascalLevels

set_option maxHeartbeats 300000 in
abbrev extra_coefficient (m j q : ℕ) :
    (1/2:ℚ)^j*PascalTaylor.normalized m j (q+2)*M (2*m)=B (2*m-j) (m+j+q+1) := by
  have h := scaled_coefficient m j (q+2)
  rw [center_bridge] at h
  unfold PascalTaylor.coef at h
  rw [show m+j+(q+2)-1=m+j+q+1 by omega] at h
  exact h

set_option maxHeartbeats 500000 in
abbrev actual_upper (m : ℕ) (b c delta : ℤ) :
    (∑ j ∈ range (2*m+1), actualExtra m b c delta j) ≤
      PascalTaylor.extraMass m b c delta (2*m+1) 0 (2*m+1)*M (2*m) := by
  have hpoint (j q : ℕ) :
      (if m+j+q+1 < 2*m-j ∧ ((q+1:ℕ):ℤ)*b ≤ c*j+delta then
        B (2*m-j) (m+j+q+1) else 0) ≤
      (if ((q+1:ℕ):ℤ)*b ≤ c*j+delta then
        (1/2:ℚ)^j*PascalTaylor.normalized m j (q+2) else 0)*M (2*m) := by
    by_cases hc : ((q+1:ℕ):ℤ)*b ≤ c*j+delta
    · simp only [hc,and_true,if_true]
      split_ifs
      · exact (extra_coefficient m j q).ge
      · exact mul_nonneg (mul_nonneg (by positivity) (PascalTaylor.normalized_nonneg _ _ _)) (M_pos _).le
    · simp only [hc,and_false,if_false,zero_mul,le_refl]
  unfold actualExtra PascalTaylor.extraMass
  simp only [Nat.zero_add]
  rw [sum_mul]
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  exact sum_le_sum (fun q hq => hpoint q j)

set_option maxHeartbeats 300000 in
abbrev actual_single (m J : ℕ) (hJ : J ≤ 2*m) (hcol : m+J+1 < 2*m-J)
    (b c delta : ℤ) (hcut : b ≤ c*J+delta) :
    B (2*m-J) (m+J+1) ≤ ∑ j ∈ range (2*m+1),actualExtra m b c delta j := by
  have hjmem : J ∈ range (2*m+1) := by simp only [mem_range, Order.lt_add_one_iff]; omega
  apply le_trans _ (single_le_sum (fun j hj => actual_nonneg _ _ _ _ _) hjmem)
  unfold actualExtra
  have hqmem : 0 ∈ range (2*m+1) := by simp only [mem_range, Order.lt_add_one_iff, lt_add_iff_pos_left, zero_le]
  have h := single_le_sum (f := fun q => if m+J+q+1 < 2*m-J ∧ ((q+1:ℕ):ℤ)*b ≤ c*J+delta
    then B (2*m-J) (m+J+q+1) else 0)
    (fun q hq => by split_ifs <;> first | exact B_nonneg _ _ | rfl) hqmem
  simpa only [Nat.add_zero,Nat.zero_add,Nat.cast_one,one_mul,hcol,hcut,and_self,if_true] using h

set_option maxHeartbeats 500000 in
abbrev balance_size_lower (m J : ℕ) (hm : 150 ≤ m) (b c delta : ℤ)
    (hc : 0 < c) (hd : 0 ≤ delta) (hdu : delta < c) (hb : 2*c < b)
    (hJ : Level b c delta 1 J)
    (hz : excess m+∑ j ∈ range (2*m+1),actualExtra m b c delta j=0) :
    3*2^J ≤ 4*m := by
  have hC := M_pos (2*m)
  have hmp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hu := upper_bound m hm
  have ha := actual_upper m b c delta
  have he := PascalTaylor.extra_upper_first m (by omega) b c delta hc hd hdu hb J (2*m+1) (2*m+1) hJ
  have heC := mul_le_mul_of_nonneg_right he hC.le
  have hscaled : (3/(m:ℚ))*M (2*m) ≤ 4*(1/2:ℚ)^J*M (2*m) := by
    simp only [neg_div] at hu
    linarith only [hu,ha,heC,hz]
  have hscalar := (mul_le_mul_iff_of_pos_right hC).mp hscaled
  have hprod := (div_le_iff₀ hmp).mp hscalar
  have hh := mul_le_mul_of_nonneg_right hprod (show (0:ℚ) ≤ 2^J by positivity)
  have hi : (1/2:ℚ)^J*(2:ℚ)^J=1 := by rw [←mul_pow]; norm_num only [Nat.cast_zero, Nat.cast_ofNat, Int.cast_ofNat, mul_one, zero_mul, mul_zero, one_pow, pow_zero, neg_zero]
  have hfin : (3:ℚ)*2^J ≤ 4*m := by
    calc
      _ ≤ (4*(1/2:ℚ)^J*m)*2^J := hh
      _ = 4*m*((1/2:ℚ)^J*2^J) := by ring
      _ = _ := by rw [hi,mul_one]
  exact_mod_cast hfin

set_option maxHeartbeats 500000 in
abbrev balance_size_upper (m J : ℕ) (hm : 150 ≤ m) (b c delta : ℤ)
    (hJ : Level b c delta 1 J)
    (hz : excess m+∑ j ∈ range (2*m+1),actualExtra m b c delta j=0) :
    m ≤ 12*(J+3)^2+110*2^J := by
  by_cases hsmall : m < 12*(J+3)^2
  · omega
  have hmJ : 12*(J+3)^2 ≤ m := by omega
  have hC := M_pos (2*m)
  have hmp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hJsmall : 2*J+2 < m := by nlinarith only [hmJ,Nat.zero_le J,sq_nonneg (J:ℤ)]
  have hfirst := PascalTaylor.first_lower m J hJ.1 hmJ
  have hcoef := mul_le_mul_of_nonneg_right hfirst (show 0 ≤ (1/2:ℚ)^J*M (2*m) by positivity)
  have hcoef' : (1/2:ℚ)*(1/2:ℚ)^J*M (2*m) ≤ B (2*m-J) (m+J+1) := by
    have he := extra_coefficient m J 0
    simp only [Nat.zero_add,Nat.add_zero] at he
    linear_combination hcoef+he
  have hs := actual_single m J (by omega) (by omega) b c delta (by simpa only [Nat.cast_one, one_mul] using hJ.2.2)
  have hl := lower_bound m hm
  have hscaled : ((1/2:ℚ)*(1/2:ℚ)^J)*M (2*m) ≤ (55/(m:ℚ))*M (2*m) := by
    simp only [neg_div] at hl
    linarith only [hcoef',hs,hl,hz]
  have hscalar := (mul_le_mul_iff_of_pos_right hC).mp hscaled
  have hprod := (le_div_iff₀ hmp).mp hscalar
  have hi : (1/2:ℚ)^J*(2:ℚ)^J=1 := by rw [←mul_pow]; norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, neg_zero]
  have hh := mul_le_mul_of_nonneg_right hprod (show (0:ℚ) ≤ 2^J by positivity)
  have hfin : (m:ℚ) ≤ 110*2^J := by
    have he : ((1/2:ℚ)*(1/2:ℚ)^J*m)*2^J=(m:ℚ)/2 := by
      calc
        _ = (m:ℚ)/2*((1/2:ℚ)^J*2^J) := by ring
        _ = _ := by rw [hi,mul_one]
    rw [he] at hh
    linarith only [hh]
  have hf : m ≤ 110*2^J := by exact_mod_cast hfin
  omega

end OddCut


namespace PascalTaylor

set_option maxHeartbeats 300000 in
abbrev choose_up (r k : ℕ) (hk : k ≤ r) :
    ((r+2).choose (k+1):ℚ)*((k:ℚ)+1)*((r:ℚ)-k+1)=
      (r.choose k:ℚ)*((r:ℚ)+1)*((r:ℚ)+2) := by
  have h := congrArg (fun n : ℕ => (n:ℚ)) (Nat.add_one_mul_choose_eq r k)
  have g := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_mul_succ_eq (r+1) (k+1))
  push_cast [Nat.cast_sub (by omega : k+1 ≤ r+1+1)] at g
  push_cast [Nat.cast_sub (by omega : k ≤ r+1)] at g
  push_cast at h
  push_cast
  linear_combination -((r:ℚ)+2)*h-((k:ℚ)+1)*g

set_option maxHeartbeats 300000 in
abbrev denominator_comparison (m j q : ℕ) (hj : 1 ≤ j) :
    ((2*(m:ℚ)+1)*(2*m+2))*((m+j+q)*(m-2*j-q+2)) ≤
      (m+1)^2*((2*m-j+1)*(2*m-j+2)) := by
  let v : ℚ := 3*j+2*q-2
  have hjq : (1:ℚ) ≤ j := by exact_mod_cast hj
  have hq : (0:ℚ) ≤ q := by positivity
  have hv : (j:ℚ) ≤ v := by dsimp [v]; linarith
  have hs1 := mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ v+j by linarith)
  have hs2 := mul_nonneg (show (0:ℚ) ≤ j by positivity) (sub_nonneg.mpr hjq)
  have hsq : 0 ≤ v^2-j := by nlinarith only [hs1,hs2]
  have hp := mul_nonneg (show (0:ℚ) ≤ 2*m+1 by positivity) hsq
  have he : (m+1)^2*((2*(m:ℚ)-j+1)*(2*m-j+2))-
      ((2*m+1)*(2*m+2))*((m+j+q)*(m-2*j-q+2))=
      ((m+1)/2)*((2*m+1)*(v^2-j)+j*(j-1)) := by
    dsimp [v]
    ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (by positivity) (add_nonneg hp hs2)

set_option maxHeartbeats 500000 in
abbrev coef_boost (m j q : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hk : m+j+q-1 ≤ 2*m-j) :
    coef (m+1) j q*((m:ℚ)+j+q)*((m:ℚ)-2*j-q+2)=
      coef m j q*(2*(m:ℚ)-j+1)*(2*m-j+2) := by
  let r := 2*m-j
  let k := m+j+q-1
  have hk0 : k ≤ r := hk
  have hh := choose_up r k hk0
  have hri : (r:ℚ)=2*(m:ℚ)-j := by
    exact_mod_cast (show (r:ℤ)=2*(m:ℤ)-j by dsimp [r,k] at *; omega)
  have hki : (k:ℚ)=(m:ℚ)+j+q-1 := by
    exact_mod_cast (show (k:ℤ)=(m:ℤ)+j+q-1 by dsimp [k]; omega)
  have hrnext : 2*(m+1)-j=r+2 := by dsimp [r,k] at *; omega
  have hknext : (m+1)+j+q-1=k+1 := by dsimp [k]; omega
  have hc0 : (r.choose k:ℚ)=coef m j q := by rfl
  have hc1 : ((r+2).choose (k+1):ℚ)=coef (m+1) j q := by
    rw [coef,hrnext,hknext]
  rw [hc0,hc1,hri,hki] at hh
  linear_combination hh

set_option maxHeartbeats 300000 in
abbrev center_boost (m : ℕ) :
    center (m+1)*(m+1)^2=center m*(2*(m:ℚ)+1)*(2*m+2) := by
  have hh := choose_up (2*m) m (by omega)
  have hc : 2*(m+1)=2*m+2 := by omega
  unfold center
  rw [hc]
  push_cast at hh ⊢
  linear_combination hh

set_option maxHeartbeats 500000 in
abbrev normalized_mono (m j q : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) :
    normalized m j q ≤ normalized (m+1) j q := by
  by_cases hk : m+j+q-1 ≤ 2*m-j
  · have hb := coef_boost m j q hm hj hk
    have hc := center_boost m
    have hd := denominator_comparison m j q hj
    have hfac : 0 < ((m:ℚ)+1)^2*((m+j+q)*(m-2*j-q+2)) := by
      have h1 : 0 < (m:ℚ)+j+q := by positivity
      have h2 : 0 < (m:ℚ)-2*j-q+2 := by
        have hi : 2*j+q ≤ m+1 := by omega
        have hi' : 2*(j:ℚ)+q ≤ m+1 := by exact_mod_cast hi
        linarith
      exact mul_pos (sq_pos_of_pos (by positivity)) (mul_pos h1 h2)
    have hcoef : 0 ≤ coef m j q := by unfold coef; positivity
    have hcen := center_pos m
    have hcen' := center_pos (m+1)
    have hp := mul_nonneg (mul_nonneg hcoef hcen.le) (sub_nonneg.mpr hd)
    have hcross : coef m j q*center (m+1) ≤ coef (m+1) j q*center m := by
      apply (mul_le_mul_iff_of_pos_right hfac).mp
      linear_combination hp+coef m j q*((m+j+q)*(m-2*j-q+2))*hc-
        center m*((m:ℚ)+1)^2*hb
    have hratio := (div_le_div_iff₀ hcen hcen').mpr hcross
    unfold normalized
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hratio (show (0:ℚ) ≤ 2^j by positivity)
  · have hz : coef m j q=0 := by
      unfold coef
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      rfl
    unfold normalized
    rw [hz]
    simp only [mul_zero,zero_div]
    apply div_nonneg _ (center_pos (m+1)).le
    unfold coef
    positivity

end PascalTaylor


namespace PascalTaylor
open Finset

set_option maxHeartbeats 500000 in
abbrev normalized_recurrence_general (m j q : ℕ) (hj : 1 ≤ j)
    (hm : 2*j+q+2 ≤ m) :
    D m j ((q:ℚ)-1)*normalized m (j+1) q=
      U m j ((q:ℚ)-1)*normalized m j q := by
  let r := 2*m-j-1
  let k := m+j+q-1
  have hk : k ≤ r := by dsimp [r,k]; omega
  have hh := choose_down r k hk
  have hr : r+1=2*m-j := by dsimp [r]; omega
  have hrow : 2*m-(j+1)=r := by dsimp [r]; omega
  have hcol : m+(j+1)+q-1=k+1 := by dsimp [k]; omega
  have hc0 : ((r+1).choose k:ℚ)=coef m j q := by simp only [coef,hr,k]
  have hc1 : (r.choose (k+1):ℚ)=coef m (j+1) q := by rw [coef,hrow,hcol]
  have hri : (r:ℚ)=2*(m:ℚ)-j-1 := by
    exact_mod_cast (show (r:ℤ)=2*(m:ℤ)-j-1 by dsimp [r]; omega)
  have hki : (k:ℚ)=(m:ℚ)+j+q-1 := by
    exact_mod_cast (show (k:ℤ)=(m:ℤ)+j+q-1 by dsimp [k]; omega)
  rw [hc0,hc1,hri,hki] at hh
  unfold D U normalized
  rw [pow_succ]
  linear_combination (2:ℚ)^j*2/center m*hh

set_option maxHeartbeats 500000 in
abbrev base_adjacent_general (m q : ℕ) (hm : 1 ≤ m) (hq : q+1 ≤ m) :
    ((m:ℚ)+q+1)*normalized m 1 (q+1)=
      ((m:ℚ)-q-1)*normalized m 1 q := by
  have h := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_succ_right_eq (2*m-1) (m+q))
  push_cast [Nat.cast_sub (by omega : m+q ≤ 2*m-1)] at h
  have h0 : m+1+q-1=m+q := by omega
  have h1 : m+1+(q+1)-1=m+q+1 := by omega
  unfold normalized coef
  rw [h0,h1]
  norm_num only []
  have hr : ((2*m-1:ℕ):ℚ)=2*(m:ℚ)-1 := by
    exact_mod_cast (show ((2*m-1:ℕ):ℤ)=2*(m:ℤ)-1 by omega)
  rw [hr] at h
  linear_combination 2/center m*h

def baseProduct (m q : ℕ) : ℚ :=
  ∏ i ∈ range q, ((m:ℚ)-i-1)/(m+i+1)

def evalNormalized (m j q : ℕ) : ℚ :=
  baseProduct m q*∏ i ∈ range (j-1), U m ((i+1:ℕ):ℚ) ((q:ℚ)-1)/D m ((i+1:ℕ):ℚ) ((q:ℚ)-1)

set_option maxHeartbeats 500000 in
abbrev base_product (m q : ℕ) (hm : 1 ≤ m) (hq : q+1 ≤ m) :
    normalized m 1 q=baseProduct m q := by
  induction q with
  | zero =>
    rw [normalized_base_zero m hm]
    simp only [baseProduct, range_zero, prod_div_distrib, prod_empty, ne_eq, one_ne_zero, not_false_eq_true, div_self]
  | succ q ih =>
    have hi := ih (by omega)
    have ha := base_adjacent_general m q hm (by omega)
    have hd : 0 < (m:ℚ)+q+1 := by positivity
    have he : normalized m 1 (q+1)=normalized m 1 q*(((m:ℚ)-q-1)/(m+q+1)) := by
      apply (mul_left_cancel₀ (ne_of_gt hd))
      field_simp (disch := first | assumption | positivity | norm_num only)
      <;> linear_combination ha
    rw [he,hi]
    simp only [baseProduct,prod_range_succ]

set_option maxHeartbeats 500000 in
abbrev normalized_evaluation (m j q : ℕ) (hj : 1 ≤ j) (hm : 2*j+q+2 ≤ m) :
    normalized m j q=evalNormalized m j q := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction s with
  | zero =>
    rw [base_product m q (by omega) (by omega)]
    simp only [evalNormalized, add_zero, tsub_self, range_zero, Nat.cast_add, Nat.cast_one, prod_div_distrib, prod_empty, ne_eq, one_ne_zero, not_false_eq_true, div_self, mul_one]
  | succ s ih =>
    have hi := ih (by omega)
    have hr := normalized_recurrence_general m (1+s) q (by omega) (by omega)
    have hd : 0 < D m ((1+s:ℕ):ℚ) ((q:ℚ)-1) := by
      unfold D
      have hmQ : 2*(1+(s:ℚ))+q+2 ≤ m := by exact_mod_cast (show 2*(1+s)+q+2 ≤ m by omega)
      push_cast
      apply mul_pos <;> linarith
    have he : normalized m ((1+s)+1) q=normalized m (1+s) q*
        (U m ((1+s:ℕ):ℚ) ((q:ℚ)-1)/D m ((1+s:ℕ):ℚ) ((q:ℚ)-1)) := by
      apply (mul_left_cancel₀ (ne_of_gt hd))
      field_simp (disch := first | assumption | positivity | norm_num only)
      <;> linear_combination hr
    have hidx : 1+(s+1)=(1+s)+1 := by omega
    rw [hidx,he,hi]
    simp only [evalNormalized,show 1+s-1=s by omega,show 1+s+1-1=s+1 by omega,prod_range_succ]
    rw [show s+1=1+s by omega]
    ring

end PascalTaylor


namespace PascalTaylor
open Finset

def recH (m : ℕ) : ℕ → ℚ
  | 0 => 1/2
  | j+1 => recH m j/2+(1/2:ℚ)^(j+1)*
      (normalized m (j+1) 1+normalized m (j+1) 0/2)

def terminalBase (m L : ℕ) : ℚ := -4+6/((m:ℚ)+2)+∑ j ∈ range L, recH m j

def fourBase (m : ℚ) : ℚ :=
  -7/2+6/(m+2)+(7/4)*(m/(m+1))+
    (3/4)*((m-1)*(m-2)*(3*m-4)/(2*(2*m-1)*(m+1)*(m+2)))+
    (1/2)*((m-2)*(m-3)*(m-4)*(3*m-7)/(4*(2*m-1)*(m+1)*(m+2)*(m+3)))

set_option maxHeartbeats 500000 in
abbrev fourBase_step (m : ℚ) (hm : 150 ≤ m) : fourBase m < fourBase (m+1) := by
  obtain ⟨x,hx,rfl⟩ : ∃ x : ℚ, 0 ≤ x ∧ m=150+x :=
    ⟨m-150,sub_nonneg.mpr hm,by ring⟩
  have he : fourBase (150+x+1)-fourBase (150+x)=
      (11*(150+x)^4-118*(150+x)^3+58*(150+x)^2-23*(150+x)-48)/
        ((150+x+1)*(150+x+2)*(150+x+3)*(150+x+4)*(2*(150+x)-1)*(2*(150+x)+1)) := by
    unfold fourBase
    ring_nf
    field_simp (disch := positivity)
    <;> ring
  apply lt_of_sub_pos
  rw [he]
  apply div_pos
  · ring_nf
    positivity
  · ring_nf
    positivity

set_option maxHeartbeats 300000 in
abbrev recH_mono_step (m j : ℕ) (hm : 1 ≤ m) : recH m j ≤ recH (m+1) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h0 := normalized_mono m (j+1) 0 hm (by omega)
    have h1 := normalized_mono m (j+1) 1 hm (by omega)
    have h0' := div_le_div_of_nonneg_right h0 (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat] : (0:ℚ) ≤ 2)
    have hi := div_le_div_of_nonneg_right ih (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat] : (0:ℚ) ≤ 2)
    exact add_le_add hi (mul_le_mul_of_nonneg_left (add_le_add h1 h0') (by positivity))

set_option maxHeartbeats 500000 in
abbrev terminalBase_four (m : ℕ) (hm : 150 ≤ m) : terminalBase m 4=fourBase m := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hm
  have h10 := normalized_evaluation (150+s) 1 0 (by norm_num only [Nat.cast_add, Nat.cast_ofNat, Int.cast_ofNat, add_zero, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, sub_zero, div_one, neg_zero, Finset.sum_range_zero, Finset.prod_range_zero]) (by omega)
  have h11 := normalized_evaluation (150+s) 1 1 (by norm_num only [Nat.cast_add, Nat.cast_ofNat, Int.cast_ofNat, add_zero, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, sub_zero, div_one, neg_zero, Finset.sum_range_zero, Finset.prod_range_zero]) (by omega)
  have h20 := normalized_evaluation (150+s) 2 0 (by norm_num only [Nat.cast_add, Nat.cast_ofNat, Int.cast_ofNat, add_zero, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, sub_zero, div_one, neg_zero, Finset.sum_range_zero, Finset.prod_range_zero]) (by omega)
  have h21 := normalized_evaluation (150+s) 2 1 (by norm_num only [Nat.cast_add, Nat.cast_ofNat, Int.cast_ofNat, add_zero, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, sub_zero, div_one, neg_zero, Finset.sum_range_zero, Finset.prod_range_zero]) (by omega)
  have h30 := normalized_evaluation (150+s) 3 0 (by norm_num only [Nat.cast_add, Nat.cast_ofNat, Int.cast_ofNat, add_zero, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, sub_zero, div_one, neg_zero, Finset.sum_range_zero, Finset.prod_range_zero]) (by omega)
  have h31 := normalized_evaluation (150+s) 3 1 (by norm_num only [Nat.cast_add, Nat.cast_ofNat, Int.cast_ofNat, add_zero, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, sub_zero, div_one, neg_zero, Finset.sum_range_zero, Finset.prod_range_zero]) (by omega)
  unfold terminalBase
  norm_num only [sum_range_succ,sum_range_zero,recH,Nat.cast_ofNat]
  rw [h10,h11,h20,h21,h30,h31]
  norm_num only [Nat.cast_add, Nat.cast_ofNat, Int.cast_ofNat, add_zero, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, sub_zero, div_one, neg_zero, Finset.sum_range_zero, Finset.prod_range_zero, evalNormalized, baseProduct, prod_range_succ, D, U, fourBase]
  ring_nf
  field_simp (disch := positivity)
  <;> ring

set_option maxHeartbeats 300000 in
abbrev terminalBase_step (m L : ℕ) (hm : 150 ≤ m) (hL : 4 ≤ L) :
    terminalBase m L ≤ terminalBase (m+1) L := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hL
  have h4 := (fourBase_step (m:ℚ) (by exact_mod_cast hm)).le
  have h4' : terminalBase m 4 ≤ terminalBase (m+1) 4 := by
    rw [terminalBase_four m hm,terminalBase_four (m+1) (by omega)]
    simpa only [Nat.cast_add,Nat.cast_one] using h4
  have hs : (∑ i ∈ range s, recH m (4+i)) ≤ ∑ i ∈ range s, recH (m+1) (4+i) := by
    apply sum_le_sum
    intro i hi
    exact recH_mono_step m (4+i) (by omega)
  unfold terminalBase at h4' ⊢
  rw [sum_range_add,sum_range_add]
  linarith only [h4',hs]

set_option maxHeartbeats 300000 in
abbrev terminalBase_mono (m n L : ℕ) (hm : 150 ≤ m) (hmn : m ≤ n) (hL : 4 ≤ L) :
    terminalBase m L ≤ terminalBase n L := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction s with
  | zero => simp only [add_zero, Std.le_refl]
  | succ s ih =>
    exact ih.trans (by simpa only [Nat.add_assoc] using terminalBase_step (m+s) L (by omega) hL)

end PascalTaylor


namespace PascalTaylor
open Finset

def diagonalTail (m L q k : ℕ) : ℚ :=
  ∑ j ∈ range L, if k ≤ j then (1/2:ℚ)^j*normalized m j q else 0

def profileExtras (m L : ℕ) : ℕ → List ℕ → ℚ
  | _, [] => 0
  | q, k::ks => diagonalTail m L (q+2) k+profileExtras m L (q+1) ks

def profileMass (m L : ℕ) (ks : List ℕ) : ℚ := terminalBase m L+profileExtras m L 0 ks

set_option maxHeartbeats 300000 in
abbrev normalized_mono_all (m n j q : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (hj : 1 ≤ j) :
    normalized m j q ≤ normalized n j q := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction s with
  | zero => simp only [add_zero, Std.le_refl]
  | succ s ih =>
    exact ih.trans (by simpa only [Nat.add_assoc] using normalized_mono (m+s) j q (by omega) hj)

set_option maxHeartbeats 300000 in
abbrev diagonalTail_mono (m n L q k : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k) :
    diagonalTail m L q k ≤ diagonalTail n L q k := by
  apply sum_le_sum
  intro j hj
  by_cases hkj : k ≤ j
  · simp only [hkj,if_true]
    exact mul_le_mul_of_nonneg_left (normalized_mono_all m n j q hm hmn (by omega)) (by positivity)
  · simp only [hkj,if_false,le_refl]

set_option maxHeartbeats 300000 in
abbrev profileExtras_mono (m n L q : ℕ) (ks : List ℕ) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hk : ∀ k ∈ ks, 1 ≤ k) : profileExtras m L q ks ≤ profileExtras n L q ks := by
  induction ks generalizing q with
  | nil => rfl
  | cons k ks ih =>
    exact add_le_add (diagonalTail_mono m n L (q+2) k hm hmn (hk k (by simp only [List.mem_cons, true_or])))
      (ih (q+1) (by intro x hx; exact hk x (by simp only [hx, List.mem_cons, or_true])))

set_option maxHeartbeats 300000 in
abbrev profileMass_mono (m n L : ℕ) (ks : List ℕ) (hm : 150 ≤ m) (hmn : m ≤ n)
    (hL : 4 ≤ L) (hk : ∀ k ∈ ks, 1 ≤ k) : profileMass m L ks ≤ profileMass n L ks :=
  add_le_add (terminalBase_mono m n L hm hmn hL) (profileExtras_mono m n L 0 ks (by omega) hmn hk)

end PascalTaylor


namespace PascalTaylor
open Finset

def BelowLevels (b c delta : ℤ) : ℕ → List ℕ → Prop
  | _, [] => True
  | q, k::ks => (1 ≤ k ∧ c*((k:ℤ)-1)+delta < ((q+1:ℕ):ℤ)*b) ∧ BelowLevels b c delta (q+1) ks

def AboveLevels (b c delta : ℤ) : ℕ → List ℕ → Prop
  | _, [] => True
  | q, k::ks => (1 ≤ k ∧ ((q+1:ℕ):ℤ)*b ≤ c*k+delta) ∧ AboveLevels b c delta (q+1) ks

set_option maxHeartbeats 300000 in
abbrev extraMass_cons (m L q Q : ℕ) (b c delta : ℤ) :
    extraMass m b c delta L q (Q+1)=
      (∑ j ∈ range L, if ((q+1:ℕ):ℤ)*b ≤ c*j+delta then
        (1/2:ℚ)^j*normalized m j (q+2) else 0)+
      extraMass m b c delta L (q+1) Q := by
  unfold extraMass
  rw [sum_range_succ',add_comm]
  simp only [Nat.add_zero,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

set_option maxHeartbeats 300000 in
abbrev cut_after_level (b c delta : ℤ) (hc : 0 < c) (q k j : ℕ)
    (hk : 1 ≤ k) (hl : c*((k:ℤ)-1)+delta < (q:ℤ)*b)
    (hcut : (q:ℤ)*b ≤ c*j+delta) : k ≤ j := by
  by_contra h
  have hj : (j:ℤ) ≤ (k:ℤ)-1 := by omega
  have hh := mul_le_mul_of_nonneg_left hj hc.le
  linarith only [hl,hcut,hh]

set_option maxHeartbeats 300000 in
abbrev cut_from_level (b c delta : ℤ) (hc : 0 < c) (q k j : ℕ)
    (hu : (q:ℤ)*b ≤ c*k+delta) (hkj : k ≤ j) : (q:ℤ)*b ≤ c*j+delta := by
  have hj : (k:ℤ) ≤ j := by exact_mod_cast hkj
  have hh := mul_le_mul_of_nonneg_left hj hc.le
  linarith only [hu,hh]

set_option maxHeartbeats 300000 in
abbrev selectedTail_upper (m L q k : ℕ) (b c delta : ℤ) (hc : 0 < c)
    (hk : 1 ≤ k) (hl : c*((k:ℤ)-1)+delta < ((q+1:ℕ):ℤ)*b) :
    (∑ j ∈ range L, if ((q+1:ℕ):ℤ)*b ≤ c*j+delta then
      (1/2:ℚ)^j*normalized m j (q+2) else 0) ≤ diagonalTail m L (q+2) k := by
  apply sum_le_sum
  intro j hj
  by_cases h : ((q+1:ℕ):ℤ)*b ≤ c*j+delta
  · have hkj := cut_after_level b c delta hc (q+1) k j hk hl h
    simp only [h,hkj,if_true,le_refl]
  · simp only [h,if_false]
    split_ifs <;> first | exact mul_nonneg (by positivity) (normalized_nonneg _ _ _) | rfl

set_option maxHeartbeats 300000 in
abbrev selectedTail_lower (m L q k : ℕ) (b c delta : ℤ) (hc : 0 < c)
    (hu : ((q+1:ℕ):ℤ)*b ≤ c*k+delta) :
    diagonalTail m L (q+2) k ≤
    (∑ j ∈ range L, if ((q+1:ℕ):ℤ)*b ≤ c*j+delta then
      (1/2:ℚ)^j*normalized m j (q+2) else 0) := by
  apply sum_le_sum
  intro j hj
  by_cases hkj : k ≤ j
  · have h := cut_from_level b c delta hc (q+1) k j hu hkj
    simp only [h,hkj,if_true,le_refl]
  · simp only [hkj,if_false]
    split_ifs <;> first | exact mul_nonneg (by positivity) (normalized_nonneg _ _ _) | rfl

set_option maxHeartbeats 300000 in
abbrev profileExtras_upper (m L q : ℕ) (ks : List ℕ) (b c delta : ℤ) (hc : 0 < c)
    (hl : BelowLevels b c delta q ks) :
    extraMass m b c delta L q ks.length ≤ profileExtras m L q ks := by
  induction ks generalizing q with
  | nil => simp only [extraMass, profileExtras, List.length_nil, range_zero, Nat.cast_add, Nat.cast_one, one_div, inv_pow, sum_empty, Std.le_refl]
  | cons k ks ih =>
    rw [List.length_cons,extraMass_cons]
    exact add_le_add (selectedTail_upper m L q k b c delta hc hl.1.1 hl.1.2)
      (ih (q+1) hl.2)

set_option maxHeartbeats 300000 in
abbrev profileExtras_lower (m L q : ℕ) (ks : List ℕ) (b c delta : ℤ) (hc : 0 < c)
    (hu : AboveLevels b c delta q ks) :
    profileExtras m L q ks ≤ extraMass m b c delta L q ks.length := by
  induction ks generalizing q with
  | nil => simp only [extraMass, profileExtras, List.length_nil, range_zero, Nat.cast_add, Nat.cast_one, one_div, inv_pow, sum_empty, Std.le_refl]
  | cons k ks ih =>
    rw [List.length_cons,extraMass_cons]
    exact add_le_add (selectedTail_lower m L q k b c delta hc hu.1.2) (ih (q+1) hu.2)

set_option maxHeartbeats 300000 in
abbrev below_levels_pos (b c delta : ℤ) (q : ℕ) (ks : List ℕ)
    (hl : BelowLevels b c delta q ks) : ∀ k ∈ ks, 1 ≤ k := by
  induction ks generalizing q with
  | nil => simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  | cons k ks ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hl.1.1
    · exact ih (q+1) hl.2 x hx

set_option maxHeartbeats 300000 in
abbrev above_levels_pos (b c delta : ℤ) (q : ℕ) (ks : List ℕ)
    (hl : AboveLevels b c delta q ks) : ∀ k ∈ ks, 1 ≤ k := by
  induction ks generalizing q with
  | nil => simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  | cons k ks ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hl.1.1
    · exact ih (q+1) hl.2 x hx

end PascalTaylor


namespace OddCut
open DeepPascal OddLow OddBaseline Finset

set_option maxHeartbeats 300000 in
abbrev H_scaled (m j : ℕ) (hj : j ≤ 2*m) : H m j=PascalTaylor.recH m j*M (2*m) := by
  induction j with
  | zero => rw [H_zero,PascalTaylor.recH]; ring
  | succ j ih =>
    have hi := ih (by omega)
    have hs := H_step m j (by omega)
    have h0 := scaled_coefficient m (j+1) 0
    have h1 := scaled_coefficient m (j+1) 1
    rw [center_bridge,coef_zero_bridge] at h0
    rw [center_bridge,coef_one_bridge] at h1
    rw [hs,hi,PascalTaylor.recH]
    linear_combination -h1-h0/2

set_option maxHeartbeats 300000 in
abbrev actual_truncated (m L Q j : ℕ) (hsize : 2*L+Q+3 ≤ m) (hj : j < L)
    (b c delta : ℤ) (hb : 0 < b) (hc : 0 < c)
    (hend : c*((L-1:ℕ):ℤ)+delta < ((Q+1:ℕ):ℤ)*b) :
    actualExtra m b c delta j=
      ∑ q ∈ range Q, if ((q+1:ℕ):ℤ)*b ≤ c*j+delta then B (2*m-j) (m+j+q+1) else 0 := by
  have hQ : Q ≤ 2*m+1 := by omega
  have hlen : 2*m+1=Q+(2*m+1-Q) := by omega
  unfold actualExtra
  rw [hlen,sum_range_add]
  have hzero : (∑ i ∈ range (2*m+1-Q),
      if m+j+(Q+i)+1 < 2*m-j ∧ ((Q+i+1:ℕ):ℤ)*b ≤ c*j+delta then B (2*m-j) (m+j+(Q+i)+1) else 0)=0 := by
    apply sum_eq_zero
    intro i hi
    have hq : ((Q+1:ℕ):ℤ) ≤ ((Q+i+1:ℕ):ℤ) := by omega
    have hr : (j:ℤ) ≤ ((L-1:ℕ):ℤ) := by omega
    have h1 := mul_le_mul_of_nonneg_right hq hb.le
    have h2 := mul_le_mul_of_nonneg_left hr hc.le
    have hnot : ¬((Q+i+1:ℕ):ℤ)*b ≤ c*j+delta := by linarith only [hend,h1,h2]
    simp only [hnot,and_false,if_false]
  rw [hzero,add_zero]
  apply sum_congr rfl
  intro q hq
  have hqQ := mem_range.mp hq
  have hcol : m+j+q+1 < 2*m-j := by omega
  simp only [hcol,true_and]

set_option maxHeartbeats 300000 in
abbrev terminal_exact (m L Q : ℕ) (hm : 150 ≤ m) (hsize : 2*L+Q+3 ≤ m)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hend : (a-b)*((L-1:ℕ):ℤ)+delta < ((Q+1:ℕ):ℤ)*b) :
    rowGap (2*m+1) (m-1)+
      (∑ j ∈ range L,cutRow a b (a*(2*(m:ℤ))+b*m+delta) (2*m-j))=
      (PascalTaylor.terminalBase m L+PascalTaylor.extraMass m b (a-b) delta L 0 Q)*M (2*m) := by
  have he (j : ℕ) (hj : j ∈ range L) :
      cutRow a b (a*(2*(m:ℤ))+b*m+delta) (2*m-j)=
        PascalTaylor.recH m j*M (2*m)+
        ∑ q ∈ range Q, (if ((q+1:ℕ):ℤ)*b ≤ (a-b)*j+delta then
          (1/2:ℚ)^j*PascalTaylor.normalized m j (q+2) else 0)*M (2*m) := by
    have hjL := mem_range.mp hj
    rw [earlier_row m j (by omega) a b delta hb hab hd,
      ←H_row m j (by omega),H_scaled m j (by omega),
      actual_truncated m L Q j hsize hjL b (a-b) delta hb (by omega) hend]
    congr 1
    apply sum_congr rfl
    intro q hq
    split_ifs
    · exact (extra_coefficient m j q).symm
    · simp only [zero_mul]
  have hs := sum_congr rfl he
  rw [sum_add_distrib,←sum_mul] at hs
  have hx : (∑ j ∈ range L,∑ q ∈ range Q,
      (if ((q+1:ℕ):ℤ)*b ≤ (a-b)*j+delta then
        (1/2:ℚ)^j*PascalTaylor.normalized m j (q+2) else 0)*M (2*m))=
      PascalTaylor.extraMass m b (a-b) delta L 0 Q*M (2*m) := by
    unfold PascalTaylor.extraMass
    simp only [Nat.zero_add]
    rw [sum_comm,sum_mul]
    simp_rw [sum_mul]
  rw [hx] at hs
  have hl := OddBaseline.last_row m hm
  rw [hs,hl]
  unfold PascalTaylor.terminalBase
  ring

set_option maxHeartbeats 300000 in
abbrev cutRow_nonneg (m r : ℕ) (hr : r ≤ 2*m) (a b delta : ℤ)
    (hb : 0 < b) (hab : b < a) (hd : 0 ≤ delta) :
    0 ≤ cutRow a b (a*(2*(m:ℤ))+b*m+delta) r := by
  have he := earlier_row m (2*m-r) (by omega) a b delta hb hab hd
  rw [show 2*m-(2*m-r)=r by omega] at he
  rw [he]
  exact add_nonneg (row_nonneg m r hr) (actual_nonneg _ _ _ _ _)

set_option maxHeartbeats 300000 in
abbrev cutRow_upper (a b d : ℤ) (r : ℕ) : cutRow a b d r ≤ (2:ℚ)^r/2 := by
  have hs : (∑ k ∈ Ioo 0 r,if a*(r:ℤ)+b*k ≤ d then B r k else 0) ≤ rowTotal r := by
    apply sum_le_sum
    intro k hk
    split_ifs <;> first | rfl | exact B_nonneg _ _
  have ht : rowTotal r ≤ (2:ℚ)^r := by
    by_cases hr : r=0
    · subst r; norm_num only [Finset.sum_empty, Finset.Ioo_self, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, pow_zero, neg_zero, rowTotal]
    · have h := row_total r (by omega)
      linarith only [h]
  unfold cutRow
  linarith only [hs,ht]

set_option maxHeartbeats 300000 in
abbrev center_average (m : ℕ) : (2:ℚ)^(2*m) ≤ (2*m+1)*M (2*m) := by
  have hsum : (∑ k ∈ range (2*m+1),B (2*m) k) ≤ ∑ _k ∈ range (2*m+1),M (2*m) :=
    sum_le_sum (fun k hk => B_le_M _ _)
  unfold B at hsum
  rw [←Nat.cast_sum,Nat.sum_range_choose] at hsum
  simpa only [ge_iff_le, Nat.cast_pow, Nat.cast_ofNat, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hsum

set_option maxHeartbeats 300000 in
abbrev power_tail_upper (m L : ℕ) (hL : L ≤ 2*m) :
    (2:ℚ)^(2*m-L) ≤ (2*m+1)*(1/2:ℚ)^L*M (2*m) := by
  have h := center_average m
  have hp : (0:ℚ) < 2^L := by positivity
  apply (mul_le_mul_iff_of_pos_right hp).mp
  have he : (2:ℚ)^(2*m-L)*2^L=2^(2*m) := by rw [←pow_add,show 2*m-L+L=2*m by omega]
  have hi : (1/2:ℚ)^L*2^L=1 := by rw [←mul_pow]; norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero]
  calc
    _ = 2^(2*m) := he
    _ ≤ (2*m+1)*M (2*m) := h
    _ = ((2*m+1)*(1/2:ℚ)^L*M (2*m))*2^L := by linear_combination -(2*m+1)*M (2*m)*hi

set_option maxHeartbeats 500000 in
abbrev terminal_tail (m L : ℕ) (hm : 2 ≤ m) (hL : L ≤ 2*m)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b) :
    let T := rowGap (2*m+1) (m-1)+
      (∑ j ∈ range L,cutRow a b (a*(2*(m:ℤ))+b*m+delta) (2*m-j))
    T ≤ gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ∧
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≤
      T+(2*m+1)*(1/2:ℚ)^L*M (2*m) := by
  dsimp only
  let f := cutRow a b (a*(2*(m:ℤ))+b*m+delta)
  have he : 2*m+1=(2*m+1-L)+L := by omega
  have hsplit : (∑ r ∈ range (2*m+1),f r)=
      (∑ r ∈ range (2*m+1-L),f r)+(∑ j ∈ range L,f (2*m-j)) := by
    conv_lhs => rw [he,sum_range_add]
    congr 1
    rw [←sum_range_reflect (fun i => f (2*m+1-L+i)) L]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    congr 1
    omega
  have hlo : 0 ≤ ∑ r ∈ range (2*m+1-L),f r := by
    apply sum_nonneg
    intro r hr
    have := mem_range.mp hr
    exact cutRow_nonneg m r (by omega) a b delta hb hab hd
  have hup : (∑ r ∈ range (2*m+1-L),f r) ≤ (2*m+1)*(1/2:ℚ)^L*M (2*m) := by
    have hsum := sum_le_sum (s := range (2*m+1-L)) (fun r hr => cutRow_upper a b (a*(2*(m:ℤ))+b*m+delta) r)
    rw [←sum_div,sum_two_pow,show 2*m+1-L=(2*m-L)+1 by omega,pow_succ] at hsum
    have hp := power_tail_upper m L hL
    dsimp [f]
    rw [show 2*m+1-L=2*m-L+1 by omega]
    linarith only [hsum,hp]
  rw [gap_cut_rows,sum_range_succ,last_row m hm a b delta hb hab ha hd hdu,hsplit]
  dsimp [f] at hlo hup ⊢
  constructor <;> linarith only [hlo,hup]

end OddCut



namespace OddCut
open DeepPascal OddBaseline PascalTaylor Finset

set_option maxHeartbeats 500000 in
abbrev profile_cut_brackets (m L Q cap : ℕ) (kslo kshi : List ℕ)
    (hm : 150 ≤ m) (hcap : m ≤ cap) (hsize : 2*L+Q+3 ≤ m)
    (hlo_len : kslo.length=Q) (hhi_len : kshi.length=Q)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hend : (a-b)*((L-1:ℕ):ℤ)+delta < ((Q+1:ℕ):ℤ)*b)
    (hbelow : BelowLevels b (a-b) delta 0 kslo) (habove : AboveLevels b (a-b) delta 0 kshi) :
    profileMass m L kshi*M (2*m) ≤
      gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ∧
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≤
      (profileMass m L kslo+(2*(cap:ℚ)+1)*(1/2:ℚ)^L)*M (2*m) := by
  have ht := terminal_tail m L (by omega) (by omega) a b delta hb hab ha hd hdu
  dsimp only at ht
  have he := terminal_exact m L Q hm hsize a b delta hb hab ha hd hdu hend
  rw [he] at ht
  have hl := profileExtras_lower m L 0 kshi b (a-b) delta (by omega) habove
  have hu := profileExtras_upper m L 0 kslo b (a-b) delta (by omega) hbelow
  rw [hlo_len] at hu
  rw [hhi_len] at hl
  have hC : 0 ≤ M (2*m) := (M_pos _).le
  have hlC := mul_le_mul_of_nonneg_right hl hC
  have huC := mul_le_mul_of_nonneg_right hu hC
  have hcapQ : (m:ℚ) ≤ cap := by exact_mod_cast hcap
  have htail := mul_le_mul_of_nonneg_right (show 2*(m:ℚ)+1 ≤ 2*(cap:ℚ)+1 by linarith only [hcapQ])
    (show 0 ≤ (1/2:ℚ)^L*M (2*m) by positivity)
  unfold profileMass
  constructor <;> nlinarith only [ht.1,ht.2,hlC,huC,htail]

end OddCut


namespace PascalTaylor
open Finset

def normalizedTail (m J L q : ℕ) : ℚ :=
  ∑ i ∈ range (L-J), (1/2:ℚ)^(J+i)*normalized m (J+i) q

set_option maxHeartbeats 500000 in
abbrev averages_bounds (j : ℚ) (hj : 0 ≤ j) (q : ℤ) (hq : -1 ≤ q ∧ q ≤ 2) :
    (0 ≤ avgA j q ∧ avgA j q ≤ 3*(j+4)^2) ∧
    (0 ≤ avgB j q ∧ avgB j q ≤ 3*(j+4)^4) := by
  rcases q_cases q hq with rfl|rfl|rfl|rfl
  all_goals
    norm_num only [Int.cast_ofNat]
    constructor
    · constructor
      · unfold avgA
        ring_nf
        positivity
      · apply sub_nonneg.mp
        unfold avgA
        ring_nf
        positivity
    · constructor
      · unfold avgB
        ring_nf
        positivity
      · apply sub_nonneg.mp
        unfold avgB
        ring_nf
        positivity

set_option maxHeartbeats 300000 in
abbrev error_potential_step (j : ℕ) : errorPotential (j+1) ≤ errorPotential j := by
  have h := error_diff j
  have hp : 0 ≤ (1/2:ℚ)^j*E j := by unfold E; positivity
  linarith only [h,hp]

set_option maxHeartbeats 300000 in
abbrev error_potential_bound (J : ℕ) (hJ : 1 ≤ J) : errorPotential J ≤ 148134 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hJ
  have he : errorPotential 1=(148134:ℚ) := by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, errorPotential, avgError]
  have hm : ∀ s : ℕ, errorPotential (1+s) ≤ errorPotential 1 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => exact (error_potential_step (1+s)).trans ih
  simpa only [he] using hm s

set_option maxHeartbeats 500000 in
abbrev normalized_tail_error (m J L q : ℕ) (hJ : 1 ≤ J) (hJL : J ≤ L)
    (hm : 4*(L+3) ≤ m) (hq : q ≤ 3) :
    -errorPotential J ≤ (m:ℚ)^3*(normalizedTail m J L q-
      (approxPotential m ((q:ℚ)-1) J-approxPotential m ((q:ℚ)-1) L)) ∧
    (m:ℚ)^3*(normalizedTail m J L q-
      (approxPotential m ((q:ℚ)-1) J-approxPotential m ((q:ℚ)-1) L)) ≤ errorPotential J := by
  have hh := finite_tail_error m J (L-J) q hJ (by omega) hq
  have hs := approx_sum (m:ℚ) ((q:ℚ)-1) J (L-J)
  rw [show J+(L-J)=L by omega] at hs
  have he : (∑ i ∈ range (L-J), (1/2:ℚ)^(J+i)*
      (normalized m (J+i) q-P m (J+i) ((q:ℚ)-1)))=
      normalizedTail m J L q-(approxPotential m ((q:ℚ)-1) J-approxPotential m ((q:ℚ)-1) L) := by
    simp only [mul_sub,sum_sub_distrib]
    rw [hs]
    rfl
  rw [he] at hh
  exact hh

end PascalTaylor

namespace PascalLarge

set_option maxHeartbeats 300000 in
abbrev trunc_error (M m l : ℚ) (hM : 100 ≤ M) (hm : 0 < m) (hmhi : m ≤ 111*M)
    (hl0 : 0 ≤ l) (hl : l ≤ M) :
    m^3*((2*m+6*l+100)/M^10) ≤ 1 := by
  have hM0 : 0 < M := by linarith only [hM]
  have hcoef : 2*m+6*l+100 ≤ 230*M := by linarith only [hmhi,hl,hM]
  have hprod : m^3*(2*m+6*l+100) ≤ (111*M)^3*(230*M) := by gcongr
  have hp : (100:ℚ)^6 ≤ M^6 := by gcongr
  have hcap : (314555130:ℚ)*M^4 ≤ M^6*M^4 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    norm_num only [show (100:ℚ)^6=1000000000000 by norm_num only [and_true,true_and,and_self,Finset.Ioo_self,Finset.filter_empty,Finset.sum_empty,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat,zero_add,add_zero,one_mul,mul_one,zero_mul,mul_zero,one_pow,pow_one,pow_zero,sub_zero,sub_self,zero_div,div_one,neg_zero,Finset.sum_range_zero,Finset.sum_range_one,Finset.prod_range_zero,Nat.choose_zero_right,Nat.choose_self]] at hp
    linarith only [hp]
  rw [←mul_div_assoc]
  apply (div_le_one (pow_pos hM0 10)).mpr
  calc
    _ ≤ (111*M)^3*(230*M) := hprod
    _ = 314555130*M^4 := by ring
    _ ≤ M^6*M^4 := hcap
    _ = M^10 := by ring

end PascalLarge


namespace PascalTaylor
open Finset

set_option maxHeartbeats 300000 in
abbrev recH_sum (m S : ℕ) :
    (∑ j ∈ range (S+1),recH m j)=1-recH m S+
      ∑ i ∈ range S,(1/2:ℚ)^(i+1)*(2*normalized m (i+1) 1+normalized m (i+1) 0) := by
  induction S with
  | zero => norm_num only [Nat.cast_ofNat, Int.cast_ofNat, add_zero, zero_mul, mul_zero, pow_zero, neg_zero, Finset.sum_range_zero, Finset.sum_range_one, recH]
  | succ S ih =>
    rw [sum_range_succ,ih,sum_range_succ]
    have he : recH m (S+1)=recH m S/2+(1/2:ℚ)^(S+1)*
      (normalized m (S+1) 1+normalized m (S+1) 0/2) := rfl
    linarith only [he]

set_option maxHeartbeats 300000 in
abbrev terminalBase_identity (m L : ℕ) (hL : 1 ≤ L) :
    terminalBase m L=-3+6/((m:ℚ)+2)+2*normalizedTail m 1 L 1+
      normalizedTail m 1 L 0-recH m (L-1) := by
  have hs := recH_sum m (L-1)
  rw [show L-1+1=L by omega] at hs
  have hw : (∑ i ∈ range (L-1),(1/2:ℚ)^(i+1)*
      (2*normalized m (i+1) 1+normalized m (i+1) 0))=
      2*normalizedTail m 1 L 1+normalizedTail m 1 L 0 := by
    unfold normalizedTail
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [show 1+i=i+1 by omega]
    ring
  rw [hw] at hs
  unfold terminalBase
  linarith only [hs]

set_option maxHeartbeats 300000 in
abbrev diagonalTail_identity (m L q J : ℕ) (hJL : J ≤ L) :
    diagonalTail m L q J=normalizedTail m J L q := by
  unfold diagonalTail
  conv_lhs => rw [show L=J+(L-J) by omega,sum_range_add]
  have hz : (∑ j ∈ range J,if J ≤ j then (1/2:ℚ)^j*normalized m j q else 0)=0 := by
    apply sum_eq_zero
    intro j hj
    have hnot : ¬J ≤ j := by have := mem_range.mp hj; omega
    simp only [hnot,if_false]
  rw [hz,zero_add]
  unfold normalizedTail
  apply sum_congr rfl
  intro i hi
  simp only [show J ≤ J+i by omega,if_true]

set_option maxHeartbeats 300000 in
abbrev profile_two_identity (m L J K : ℕ) (hJL : J ≤ L) (hKL : K ≤ L) :
    profileMass m L [J,K]=terminalBase m L+normalizedTail m J L 2+normalizedTail m K L 3 := by
  unfold profileMass
  simp only [profileExtras,Nat.zero_add,Nat.reduceAdd,add_zero]
  rw [diagonalTail_identity m L 2 J hJL,diagonalTail_identity m L 3 K hKL]
  ring

def combinedRemainder (m L J K : ℕ) : ℚ :=
  2*(normalizedTail m 1 L 1-(approxPotential m 0 1-approxPotential m 0 L))+
    (normalizedTail m 1 L 0-(approxPotential m (-1) 1-approxPotential m (-1) L))+
    (normalizedTail m J L 2-(approxPotential m 1 J-approxPotential m 1 L))+
    (normalizedTail m K L 3-(approxPotential m 2 K-approxPotential m 2 L))

def idealMass (m J K : ℕ) : ℚ :=
  -28/(m:ℚ)+886/(m:ℚ)^2+approxPotential m 1 J+approxPotential m 2 K

set_option maxHeartbeats 500000 in
abbrev combined_remainder_bound (m L J K : ℕ) (hL : 1 ≤ L) (hJ : 1 ≤ J)
    (hK : 1 ≤ K) (hJL : J ≤ L) (hKL : K ≤ L) (hm : 4*(L+3) ≤ m) :
    |(m:ℚ)^3*combinedRemainder m L J K| ≤ 740670 := by
  have h0 := normalized_tail_error m 1 L 1 (by decide) hL hm (by decide)
  have h1 := normalized_tail_error m 1 L 0 (by decide) hL hm (by decide)
  have h2 := normalized_tail_error m J L 2 hJ hJL hm (by decide)
  have h3 := normalized_tail_error m K L 3 hK hKL hm (by decide)
  have hE1 : errorPotential 1=(148134:ℚ) := by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero, errorPotential, avgError]
  have hE2 := error_potential_bound J hJ
  have hE3 := error_potential_bound K hK
  norm_num only [Nat.cast_ofNat, zero_sub, show (2:ℚ)-1=1 by norm_num only [and_true,true_and,and_self,Finset.Ioo_self,Finset.filter_empty,Finset.sum_empty,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat,zero_add,add_zero,one_mul,mul_one,zero_mul,mul_zero,one_pow,pow_one,pow_zero,sub_zero,sub_self,zero_div,div_one,neg_zero,Finset.sum_range_zero,Finset.sum_range_one,Finset.prod_range_zero,Nat.choose_zero_right,Nat.choose_self], show (3:ℚ)-1=2 by norm_num only [and_true,true_and,and_self,Finset.Ioo_self,Finset.filter_empty,Finset.sum_empty,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat,zero_add,add_zero,one_mul,mul_one,zero_mul,mul_zero,one_pow,pow_one,pow_zero,sub_zero,sub_self,zero_div,div_one,neg_zero,Finset.sum_range_zero,Finset.sum_range_one,Finset.prod_range_zero,Nat.choose_zero_right,Nat.choose_self], hE1] at h0 h1 h2 h3
  unfold combinedRemainder
  apply abs_le.mpr
  constructor <;> nlinarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,hE2,hE3]

set_option maxHeartbeats 300000 in
abbrev center_moment_identity (m : ℚ) :
    -3+6/m-12/m^2+2*approxPotential m 0 1+approxPotential m (-1) 1=-28/m+886/m^2 := by
  norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero, approxPotential, avgA, avgB]
  ring

set_option maxHeartbeats 500000 in
abbrev profile_error_identity (m L J K : ℕ) (hL : 1 ≤ L) (hJL : J ≤ L) (hKL : K ≤ L) :
    profileMass m L [J,K]-idealMass m J K=
      combinedRemainder m L J K+(6/((m:ℚ)+2)-6/(m:ℚ)+12/(m:ℚ)^2)-recH m (L-1)-
      2*approxPotential m 0 L-approxPotential m (-1) L-approxPotential m 1 L-approxPotential m 2 L := by
  rw [profile_two_identity m L J K hJL hKL,terminalBase_identity m L hL]
  unfold idealMass combinedRemainder
  have h := center_moment_identity (m:ℚ)
  linear_combination h

set_option maxHeartbeats 300000 in
abbrev rational_six_bound (m : ℚ) (hm : 0 < m) :
    0 ≤ 6/(m+2)-6/m+12/m^2 ∧ 6/(m+2)-6/m+12/m^2 ≤ 24/m^3 := by
  have he : 6/(m+2)-6/m+12/m^2=24/(m^2*(m+2)) := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
  rw [he]
  constructor
  · positivity
  · apply (div_le_div_iff₀ (by positivity : (0:ℚ) < m^2*(m+2)) (pow_pos hm 3)).mpr
    nlinarith only [sq_nonneg m]

set_option maxHeartbeats 300000 in
abbrev recH_nonneg (m j : ℕ) : 0 ≤ recH m j := by
  induction j with
  | zero => norm_num only [Nat.cast_ofNat, Int.cast_ofNat, recH]
  | succ j ih =>
    have h0 := normalized_nonneg m (j+1) 0
    have h1 := normalized_nonneg m (j+1) 1
    simp only [recH]
    positivity

set_option maxHeartbeats 300000 in
abbrev recH_tail_bound (m L : ℕ) (hm : 150 ≤ m) (hL : 1 ≤ L) (hLm : 2*L+1 ≤ m) :
    recH m (L-1) ≤ 6*(L:ℚ)*(1/2:ℚ)^L := by
  have hC := DeepPascal.M_pos (2*m)
  have he := OddCut.H_scaled m (L-1) (by omega)
  have hu := OddBaseline.H_upper m (L-1) hm (by omega)
  rw [he] at hu
  have hs := (mul_le_mul_iff_of_pos_right hC).mp hu
  have hLcast : ((L-1:ℕ):ℚ)=(L:ℚ)-1 := by rw [Nat.cast_sub hL,Nat.cast_one]
  have hz : (1/2:ℚ)^L=(1/2:ℚ)^(L-1)*(1/2) := by
    conv_lhs => rw [show L=(L-1)+1 by omega,pow_succ]
  rw [hLcast] at hs
  have hp := pow_nonneg (by norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, pow_zero, neg_zero] : (0:ℚ) ≤ 1/2) (L-1)
  rw [hz]
  nlinarith only [hs,hp]

set_option maxHeartbeats 500000 in
abbrev endpoint_bound (m L : ℕ) (M x : ℚ) (hM : 1048576 ≤ M) (hx : 0 ≤ x)
    (hx2 : 1000*x^2 ≤ M) (hx4 : x^4 ≤ M) (hmlo : (3/4)*M ≤ m)
    (hL : (L:ℚ)+4 ≤ 10*x) (q : ℤ) (hq : -1 ≤ q ∧ q ≤ 2) :
    |approxPotential m q L| ≤ 4*(1/2:ℚ)^L := by
  have hM0 : 0 < M := by linarith only [hM]
  have hm0 : 0 < (m:ℚ) := by linarith only [hmlo,hM0]
  have havg := averages_bounds (L:ℚ) (by positivity) q hq
  have hA : avgA L q ≤ 300*x^2 := by
    calc
      _ ≤ 3*((L:ℚ)+4)^2 := havg.1.2
      _ ≤ 3*(10*x)^2 := by gcongr
      _ = _ := by ring
  have hB : avgB L q ≤ 30000*M := by
    calc
      _ ≤ 3*((L:ℚ)+4)^4 := havg.2.2
      _ ≤ 3*(10*x)^4 := by gcongr
      _ = 30000*x^4 := by ring
      _ ≤ 30000*M := mul_le_mul_of_nonneg_left hx4 (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero])
  have hAd : avgA L q/(m:ℚ) ≤ 2/5 := by
    apply (div_le_iff₀ hm0).mpr
    linarith only [hA,hx2,hmlo]
  have hm400 : (400000:ℚ) ≤ m := by linarith only [hmlo,hM]
  have hp := mul_nonneg hm0.le (show 0 ≤ (m:ℚ)-400000 by linarith only [hm400])
  have hBd : avgB L q/(m:ℚ)^2 ≤ 1/10 := by
    apply (div_le_iff₀ (sq_pos_of_pos hm0)).mpr
    nlinarith only [hB,hp,hmlo]
  have hAd0 := div_nonneg havg.1.1 hm0.le
  have hBd0 := div_nonneg havg.2.1 (sq_nonneg (m:ℚ))
  have hlo : 0 ≤ 1-avgA L q/(m:ℚ)+avgB L q/(m:ℚ)^2 := by linarith only [hAd,hBd0]
  have hhi : 1-avgA L q/(m:ℚ)+avgB L q/(m:ℚ)^2 ≤ 2 := by linarith only [hAd0,hBd]
  have hpos : 0 ≤ approxPotential m q L := by unfold approxPotential; positivity
  rw [abs_of_nonneg hpos]
  unfold approxPotential
  have hh := mul_le_mul_of_nonneg_right hhi (show 0 ≤ 2*(1/2:ℚ)^L by positivity)
  linear_combination hh

set_option maxHeartbeats 1000000 in
abbrev profile_error_bound (m L J K : ℕ) (M x : ℚ) (hm : 150 ≤ m) (hL : 1 ≤ L)
    (hJ : 1 ≤ J) (hK : 1 ≤ K) (hJL : J ≤ L) (hKL : K ≤ L)
    (hmTaylor : 4*(L+3) ≤ m) (hM : 1048576 ≤ M) (hx : 0 ≤ x)
    (hx2 : 1000*x^2 ≤ M) (hx4 : x^4 ≤ M) (hmlo : (3/4)*M ≤ m)
    (hLx : (L:ℚ)+4 ≤ 10*x) :
    |profileMass m L [J,K]-idealMass m J K| ≤ 740694/(m:ℚ)^3+(6*(L:ℚ)+20)*(1/2:ℚ)^L := by
  have hm0 : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hr := combined_remainder_bound m L J K hL hJ hK hJL hKL hmTaylor
  rw [abs_mul,abs_of_pos (pow_pos hm0 3)] at hr
  have hr' : |combinedRemainder m L J K| ≤ 740670/(m:ℚ)^3 := by
    apply (le_div_iff₀ (pow_pos hm0 3)).mpr
    nlinarith only [hr]
  obtain ⟨hrlo,hrhi⟩ := abs_le.mp hr'
  have hs := rational_six_bound (m:ℚ) hm0
  have hc0 := recH_nonneg m (L-1)
  have hc := recH_tail_bound m L hm hL (by omega)
  have h0 := endpoint_bound m L M x hM hx hx2 hx4 hmlo hLx 0 (by norm_num only [and_self, Nat.cast_zero, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero])
  have h1 := endpoint_bound m L M x hM hx hx2 hx4 hmlo hLx (-1) (by norm_num only [and_self, Nat.cast_zero, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero])
  have h2 := endpoint_bound m L M x hM hx hx2 hx4 hmlo hLx 1 (by norm_num only [and_self, Nat.cast_zero, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero])
  have h3 := endpoint_bound m L M x hM hx hx2 hx4 hmlo hLx 2 (by norm_num only [and_self, Nat.cast_zero, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero])
  norm_num only [Int.cast_ofNat] at h0 h1 h2 h3
  obtain ⟨h0lo,h0hi⟩ := abs_le.mp h0
  obtain ⟨h1lo,h1hi⟩ := abs_le.mp h1
  obtain ⟨h2lo,h2hi⟩ := abs_le.mp h2
  obtain ⟨h3lo,h3hi⟩ := abs_le.mp h3
  have hid := profile_error_identity m L J K hL hJL hKL
  have hb : (0:ℚ) ≤ 24/(m:ℚ)^3 := by positivity
  have hz : (0:ℚ) ≤ 6*(L:ℚ)*(1/2:ℚ)^L := by positivity
  apply abs_le.mpr
  constructor
  · linear_combination hrlo+hb+hc+2*h0hi+h1hi+h2hi+h3hi+hs.1-hid
  · linear_combination hrhi+hs.2+hc0+2*h0lo+h1lo+h2lo+h3lo+hz+hid

end PascalTaylor


namespace PascalTaylor
open Finset

set_option maxHeartbeats 300000 in
abbrev extraMass_split (m L P Q R : ℕ) (b c delta : ℤ) :
    extraMass m b c delta L P (Q+R)=
      extraMass m b c delta L P Q+extraMass m b c delta L (P+Q) R := by
  unfold extraMass
  rw [sum_range_add]
  simp only [Nat.add_assoc]

end PascalTaylor

namespace OddCut
open DeepPascal OddLow OddBaseline PascalTaylor Finset

set_option maxHeartbeats 300000 in
abbrev terminal_baseline (m L : ℕ) (hm : 150 ≤ m) (hL : 2*L+1 ≤ m) :
    rowGap (2*m+1) (m-1)+(∑ j ∈ range L,unitRow m (2*m-j))=terminalBase m L*M (2*m) := by
  have hs : (∑ j ∈ range L,unitRow m (2*m-j))=(∑ j ∈ range L,recH m j)*M (2*m) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro j hj
    have hjL := mem_range.mp hj
    rw [←H_row m j (by omega),H_scaled m j (by omega)]
  rw [hs,OddBaseline.last_row m hm]
  unfold terminalBase
  ring

set_option maxHeartbeats 300000 in
abbrev terminal_selected (m L : ℕ) (hL : L ≤ 2*m+1)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (hd : 0 ≤ delta) :
    (∑ j ∈ range L,cutRow a b (a*(2*(m:ℤ))+b*m+delta) (2*m-j))=
      (∑ j ∈ range L,unitRow m (2*m-j))+(∑ j ∈ range L,actualExtra m b (a-b) delta j) := by
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hjL := mem_range.mp hj
  exact earlier_row m j (by omega) a b delta hb hab hd

set_option maxHeartbeats 500000 in
abbrev actual_upper_range (m L : ℕ) (b c delta : ℤ) :
    (∑ j ∈ range L,actualExtra m b c delta j) ≤
      extraMass m b c delta L 0 (2*m+1)*M (2*m) := by
  have hpoint (j q : ℕ) :
      (if m+j+q+1 < 2*m-j ∧ ((q+1:ℕ):ℤ)*b ≤ c*j+delta then
        DeepPascal.B (2*m-j) (m+j+q+1) else 0) ≤
      (if ((q+1:ℕ):ℤ)*b ≤ c*j+delta then
        (1/2:ℚ)^j*normalized m j (q+2) else 0)*M (2*m) := by
    by_cases hc : ((q+1:ℕ):ℤ)*b ≤ c*j+delta
    · simp only [hc,and_true,if_true]
      split_ifs
      · exact (extra_coefficient m j q).ge
      · exact mul_nonneg (mul_nonneg (by positivity) (normalized_nonneg _ _ _)) (M_pos _).le
    · simp only [hc,and_false,if_false,zero_mul,le_refl]
  unfold actualExtra extraMass
  simp only [Nat.zero_add]
  rw [sum_mul]
  simp_rw [sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro j hj
  exact sum_le_sum (fun q hq => hpoint j q)

set_option maxHeartbeats 500000 in
abbrev actual_partial_lower (m L Q : ℕ) (hsize : 2*L+Q+3 ≤ m) (b c delta : ℤ) :
    extraMass m b c delta L 0 Q*M (2*m) ≤ ∑ j ∈ range L,actualExtra m b c delta j := by
  unfold extraMass actualExtra
  simp only [Nat.zero_add]
  rw [sum_mul]
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  have hjL := mem_range.mp hj
  calc
    _ = ∑ q ∈ range Q, if m+j+q+1 < 2*m-j ∧ ((q+1:ℕ):ℤ)*b ≤ c*j+delta then
        DeepPascal.B (2*m-j) (m+j+q+1) else 0 := by
      apply sum_congr rfl
      intro q hq
      have hqQ := mem_range.mp hq
      have hc : m+j+q+1 < 2*m-j := by omega
      simp only [hc,true_and]
      split_ifs
      · exact extra_coefficient m j q
      · simp only [zero_mul]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro q hq hnot
      split_ifs <;> first | exact B_nonneg _ _ | rfl

set_option maxHeartbeats 500000 in
abbrev partial_brackets (m L Q : ℕ) (ks : List ℕ) (hm : 150 ≤ m)
    (hsize : 2*L+Q+3 ≤ m) (hlen : ks.length=Q)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hbelow : BelowLevels b (a-b) delta 0 ks) (habove : AboveLevels b (a-b) delta 0 ks) :
    profileMass m L ks*M (2*m) ≤
      gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ∧
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≤
      (profileMass m L ks+extraMass m b (a-b) delta L Q (2*m+1-Q)+(2*m+1)*(1/2:ℚ)^L)*M (2*m) := by
  have hC : 0 ≤ M (2*m) := (M_pos _).le
  have hl := profileExtras_lower m L 0 ks b (a-b) delta (by omega) habove
  have hu := profileExtras_upper m L 0 ks b (a-b) delta (by omega) hbelow
  rw [hlen] at hl hu
  have hex : profileExtras m L 0 ks=extraMass m b (a-b) delta L 0 Q := le_antisymm hl hu
  have ht := terminal_tail m L (by omega) (by omega) a b delta hb hab ha hd hdu
  dsimp only at ht
  rw [terminal_selected m L (by omega) a b delta hb hab hd] at ht
  have hbline := terminal_baseline m L hm (by omega)
  have hal := actual_partial_lower m L Q hsize b (a-b) delta
  have hau := actual_upper_range m L b (a-b) delta
  have hsplit := extraMass_split m L 0 Q (2*m+1-Q) b (a-b) delta
  rw [show Q+(2*m+1-Q)=2*m+1 by omega] at hsplit
  simp only [Nat.zero_add] at hsplit
  rw [hsplit] at hau
  unfold profileMass
  rw [hex]
  constructor <;> nlinarith only [ht.1,ht.2,hbline,hal,hau]

end OddCut

namespace PascalLarge

set_option maxHeartbeats 1000000 in
abbrev root_coarse (m M x A B A2 B2 t e : ℚ)
    (hM : 1048576 ≤ M) (hx : 23 ≤ x) (hx2 : 1000*x^2 ≤ M) (hx4 : x^4 ≤ M)
    (hmlo : (3/4)*M ≤ m) (hmhi : m ≤ 111*M)
    (hA0 : 0 ≤ A) (hA : A ≤ 3*x^2) (hB0 : 0 ≤ B) (hB : B ≤ 3*x^4)
    (hA20 : 0 ≤ A2) (hA2 : A2 ≤ 12*x^2) (hB20 : 0 ≤ B2) (hB2 : B2 ≤ 48*x^4)
    (ht0 : 0 ≤ t) (ht : t ≤ 4/M^2)
    (he : |e| ≤ 1000000/m^3+16/M^3)
    (hz : -28/m+886/m^2+(2/M)*(1-A/m+B/m^2)+t*(1-A2/m+B2/m^2)+e=0) :
    13*M ≤ m ∧ m ≤ 15*M := by
  have hM0 : 0 < M := by linarith only [hM]
  have hm0 : 0 < m := by linarith only [hmlo,hM0]
  have hM2 : (1000000:ℚ)^2 ≤ M^2 := by gcongr; linarith only [hM]
  have hm60 : 60 ≤ m := by linarith only [hmlo,hM]
  have hB' : B ≤ 3*M := by linarith only [hB,hx4]
  have hA2' : A2 ≤ M := by linarith only [hA2,hx2,sq_nonneg x]
  have hB2' : B2 ≤ 48*M := by linarith only [hB2,hx4]
  have hq0 : 0 ≤ 886/m := by positivity
  have hq : 886/m ≤ (1/10:ℚ) := by
    apply (div_le_iff₀ hm0).mpr
    linarith only [hmlo,hM]
  have hTA0 : 0 ≤ (2/M)*A := by positivity
  have hTA : (2/M)*A ≤ 1/10 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hM0).mpr
    linarith only [hA,hx2,sq_nonneg x]
  have hTB0 : 0 ≤ (2/M)*B/m := by positivity
  have hTB : (2/M)*B/m ≤ 1/10 := by
    rw [div_mul_eq_mul_div,div_div]
    apply (div_le_iff₀ (mul_pos hM0 hm0)).mpr
    have hp := mul_nonneg hM0.le (sub_nonneg.mpr hm60)
    nlinarith only [hB',hp]
  have hTm0 : 0 ≤ t*m := by positivity
  have hTm : t*m ≤ 1/10 := by
    calc
      _ ≤ (4/M^2)*(111*M) := mul_le_mul ht hmhi hm0.le (by positivity)
      _ = 444/M := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 1/10 := (div_le_iff₀ hM0).mpr (by linarith only [hM])
  have hT20 : 0 ≤ t*A2 := by positivity
  have hT2 : t*A2 ≤ 1/10 := by
    calc
      _ ≤ (4/M^2)*M := mul_le_mul ht hA2' hA20 (by positivity)
      _ = 4/M := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 1/10 := (div_le_iff₀ hM0).mpr (by linarith only [hM])
  have hT30 : 0 ≤ t*B2/m := by positivity
  have hT3 : t*B2/m ≤ 1/10 := by
    calc
      _ ≤ (4/M^2)*(48*M)/((3/4)*M) := by gcongr
      _ = 256/M^2 := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 1/10 := (div_le_iff₀ (sq_pos_of_pos hM0)).mpr (by nlinarith only [hM2])
  have hE : |m*e| ≤ 1/10 := by
    rw [abs_mul,abs_of_pos hm0]
    calc
      _ ≤ m*(1000000/m^3+16/M^3) := mul_le_mul_of_nonneg_left he hm0.le
      _ = 1000000/m^2+16*m/M^3 := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 1000000/(((3/4)*M)^2)+16*(111*M)/M^3 := by gcongr
      _ = (16000000/9+1776)/M^2 := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 1/10 := (div_le_iff₀ (sq_pos_of_pos hM0)).mpr (by nlinarith only [hM2])
  obtain ⟨hElo,hEhi⟩ := abs_le.mp hE
  have hbal : (2/M)*m-28=(2/M)*A-886/m-(2/M)*B/m-t*m+t*A2-t*B2/m-m*e := by
    have hh := hz
    field_simp (disch := first | assumption | positivity | norm_num only) at hh ⊢
    linear_combination hh
  have hlo : (26:ℚ) ≤ (2/M)*m := by
    linarith only [hbal,hq0,hq,hTA0,hTA,hTB0,hTB,hTm0,hTm,hT20,hT2,hT30,hT3,hElo,hEhi]
  have hhi : (2/M)*m ≤ (30:ℚ) := by
    linarith only [hbal,hq0,hq,hTA0,hTA,hTB0,hTB,hTm0,hTm,hT20,hT2,hT30,hT3,hElo,hEhi]
  rw [div_mul_eq_mul_div] at hlo hhi
  have hlow := (le_div_iff₀ hM0).mp hlo
  have hupp := (div_le_iff₀ hM0).mp hhi
  constructor <;> linarith only [hlow,hupp]

end PascalLarge


namespace PascalLarge

set_option maxHeartbeats 300000 in
abbrev abs_five (a b c d e : ℚ) : |a-b+c-d-e| ≤ |a|+|b|+|c|+|d|+|e| := by
  have h1 := abs_sub a b
  have h2 := abs_add_le (a-b) c
  have h3 := abs_sub (a-b+c) d
  have h4 := abs_sub (a-b+c-d) e
  linarith only [h1,h2,h3,h4]

set_option maxHeartbeats 2000000 in
abbrev root_fine (m M x A B A2 B2 t e : ℚ)
    (hM : 1048576 ≤ M) (hx : 23 ≤ x) (hx2 : 1000*x^2 ≤ M) (hx4 : x^4 ≤ M)
    (hmlo : 13*M ≤ m) (hmhi : m ≤ 15*M)
    (hA0 : 0 ≤ A) (hA : A ≤ 3*x^2) (hB0 : 0 ≤ B) (hB : B ≤ 3*x^4)
    (hA20 : 0 ≤ A2) (hA2 : A2 ≤ 12*x^2) (hB20 : 0 ≤ B2) (hB2 : B2 ≤ 48*x^4)
    (ht0 : 0 ≤ t) (ht : t ≤ 4/M^2)
    (he : |e| ≤ 1000000/m^3+16/M^3)
    (hz : -28/m+886/m^2+(2/M)*(1-A/m+B/m^2)+t*(1-A2/m+B2/m^2)+e=0) :
    |m-(14*M+A-443/14-7*M^2*t)| ≤ (x^4/4+100*x^2+5000)/M := by
  have hM0 : 0 < M := by linarith only [hM]
  have hm0 : 0 < m := by linarith only [hmlo,hM0]
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hx2lo : (529:ℚ) ≤ x^2 := by nlinarith only [hx,sq_nonneg (x-23)]
  have hB' : B ≤ 3*M := by linarith only [hB,hx4]
  have hB2' : B2 ≤ 48*M := by linarith only [hB2,hx4]
  have hQ0 : 0 ≤ 443*M/m := by positivity
  have hQ : 443*M/m ≤ 35 := by
    calc
      _ ≤ 443*M/(13*M) := by gcongr
      _ = 443/13 := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 35 := by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, div_one, neg_zero]
  have hU0 : 0 ≤ B/m := by positivity
  have hU : B/m ≤ x^4/(4*M) := by
    calc
      _ ≤ (3*x^4)/(13*M) := by gcongr
      _ ≤ x^4/(4*M) := by
        apply (div_le_div_iff₀ (by positivity : (0:ℚ) < 13*M) (by positivity : (0:ℚ) < 4*M)).mpr
        nlinarith only [mul_nonneg hM0.le (pow_nonneg hx0 4)]
  have hU1 : B/m ≤ 1 := by
    calc
      _ ≤ (3*M)/(13*M) := by gcongr
      _ = 3/13 := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 1 := by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, div_one, neg_zero]
  have hV0 : 0 ≤ t*m*M/2 := by positivity
  have hV : t*m*M/2 ≤ 30 := by
    calc
      _ ≤ (4/M^2)*(15*M)*M/2 := by gcongr
      _ = 30 := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
  have hR0 : 0 ≤ t*A2*M/2 := by positivity
  have hR : t*A2*M/2 ≤ 24*x^2/M := by
    calc
      _ ≤ (4/M^2)*(12*x^2)*M/2 := by gcongr
      _ = 24*x^2/M := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
  have hR1 : t*A2*M/2 ≤ 1 := by
    apply hR.trans
    apply (div_le_one hM0).mpr
    linarith only [hx2,sq_nonneg x]
  have hZ0 : 0 ≤ t*B2*M/(2*m) := by positivity
  have hZ : t*B2*M/(2*m) ≤ 8/M := by
    calc
      _ ≤ (4/M^2)*(48*M)*M/(2*(13*M)) := by gcongr
      _ = (96/13)/M := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 8/M := div_le_div_of_nonneg_right (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, div_one, neg_zero]) hM0.le
  have hZ1 : t*B2*M/(2*m) ≤ 1 := by
    apply hZ.trans
    apply (div_le_one hM0).mpr
    linarith only [hM]
  have hE : |e*m*M/2| ≤ 3080/M := by
    have heq : |e*m*M/2|=(m*M/2)*|e| := by
      rw [abs_div,abs_mul,abs_mul,abs_of_pos hm0,abs_of_pos hM0]
      norm_num only [Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, div_one, neg_zero]
      ring
    rw [heq]
    calc
      _ ≤ (m*M/2)*(1000000/m^3+16/M^3) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 500000*M/m^2+8*m/M^2 := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 500000*M/((13*M)^2)+8*(15*M)/M^2 := by gcongr
      _ = (500000/169+120)/M := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 3080/M := div_le_div_of_nonneg_right (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, div_one, neg_zero]) hM0.le
  have hE1 : |e*m*M/2| ≤ 1 := by
    apply hE.trans
    apply (div_le_one hM0).mpr
    linarith only [hM]
  obtain ⟨hElo,hEhi⟩ := abs_le.mp hE1
  have hw : m-14*M=A-443*M/m-B/m-t*m*M/2+t*A2*M/2-t*B2*M/(2*m)-e*m*M/2 := by
    linear_combination (norm := (field_simp (disch := first | assumption | positivity | norm_num only) <;> ring)) (m*M/2)*hz
  have hwabs : |m-14*M| ≤ 4*x^2 := by
    apply abs_le.mpr
    constructor <;> linarith only [hw,hA0,hA,hQ0,hQ,hU0,hU1,hV0,hV,hR0,hR1,hZ0,hZ1,hElo,hEhi,hx2lo]
  have hF0 : 0 ≤ 886/(28*m) := by positivity
  have hF : 886/(28*m) ≤ (5/2)/M := by
    calc
      _ ≤ 886/(28*(13*M)) := by gcongr
      _ = (443/182)/M := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ (5/2)/M := div_le_div_of_nonneg_right (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, div_one, neg_zero]) hM0.le
  have hT0 : 0 ≤ t*M/2 := by positivity
  have hT : t*M/2 ≤ 2/M := by
    calc
      _ ≤ (4/M^2)*M/2 := by gcongr
      _ = 2/M := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
  have hFT : |886/(28*m)-t*M/2| ≤ (9/2)/M := by
    have h := abs_sub (886/(28*m)) (t*M/2)
    rw [abs_of_nonneg hF0,abs_of_nonneg hT0] at h
    apply h.trans
    calc
      _ ≤ (5/2)/M+2/M := add_le_add hF hT
      _ = _ := by ring
  have hWF : |(m-14*M)*(886/(28*m)-t*M/2)| ≤ 18*x^2/M := by
    rw [abs_mul]
    calc
      _ ≤ (4*x^2)*((9/2)/M) := mul_le_mul hwabs hFT (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hroot : m-(14*M+A-443/14-7*M^2*t)=
      (m-14*M)*(886/(28*m)-t*M/2)-B/m+t*A2*M/2-t*B2*M/(2*m)-e*m*M/2 := by
    linear_combination (norm := (field_simp (disch := first | assumption | positivity | norm_num only) <;> ring)) (m*M/2)*hz
  rw [hroot]
  calc
    _ ≤ |(m-14*M)*(886/(28*m)-t*M/2)|+|B/m|+|t*A2*M/2|+|t*B2*M/(2*m)|+|e*m*M/2| := abs_five _ _ _ _ _
    _ = |(m-14*M)*(886/(28*m)-t*M/2)|+B/m+t*A2*M/2+t*B2*M/(2*m)+|e*m*M/2| := by
      rw [abs_of_nonneg hU0,abs_of_nonneg hR0,abs_of_nonneg hZ0]
    _ ≤ 18*x^2/M+x^4/(4*M)+24*x^2/M+8/M+3080/M :=
      add_le_add (add_le_add (add_le_add (add_le_add hWF hU) hR) hZ) hE
    _ = (x^4/4+42*x^2+3088)/M := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
    _ ≤ (x^4/4+100*x^2+5000)/M := by
      apply div_le_div_of_nonneg_right _ hM0.le
      nlinarith only [sq_nonneg x]

end PascalLarge

namespace PascalLarge

set_option maxHeartbeats 500000 in
abbrev large_powers (J : ℕ) (hJ : 20 ≤ J) :
    (1048576:ℚ) ≤ 2^J ∧
    1000*((J:ℚ)+3)^2 ≤ 2^J ∧
    ((J:ℚ)+3)^4+10*((J:ℚ)+3)^2 ≤ 2^J ∧
    7*(((J:ℚ)+3)^4+400*((J:ℚ)+3)^2+20000) < 4*2^J := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hJ
  clear hJ
  induction s with
  | zero => norm_num only [and_self, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, add_zero, mul_one, zero_mul, mul_zero, pow_one, pow_zero, neg_zero]
  | succ s ih =>
    obtain ⟨h0,h1,h2,h3⟩ := ih
    have hd1 : 1000*((s:ℚ)+24)^2 ≤ 2*(1000*((s:ℚ)+23)^2) := by
      apply sub_nonneg.mp
      ring_nf
      positivity
    have hd2 : ((s:ℚ)+24)^4+10*((s:ℚ)+24)^2 ≤
        2*(((s:ℚ)+23)^4+10*((s:ℚ)+23)^2) := by
      apply sub_nonneg.mp
      ring_nf
      positivity
    have hd3 : 7*(((s:ℚ)+24)^4+400*((s:ℚ)+24)^2+20000) ≤
        2*(7*(((s:ℚ)+23)^4+400*((s:ℚ)+23)^2+20000)) := by
      apply sub_nonneg.mp
      ring_nf
      positivity
    rw [show 20+(s+1)=(20+s)+1 by omega,pow_succ]
    push_cast at h1 h2 h3 ⊢
    constructor
    · linarith only [h0]
    constructor
    · nlinarith only [h1,hd1]
    constructor
    · nlinarith only [h2,hd2]
    · nlinarith only [h3,hd3]

set_option maxHeartbeats 300000 in
abbrev final_margin (J : ℕ) (hJ : 20 ≤ J) :
    ((((J:ℚ)+3)^4/4+100*((J:ℚ)+3)^2+5000)/2^J) < 1/7 := by
  have h := (large_powers J hJ).2.2.2
  apply (div_lt_iff₀ (by positivity : (0:ℚ) < 2^J)).mpr
  linarith only [h]

end PascalLarge


namespace PascalLarge

set_option maxHeartbeats 300000 in
abbrev quadratic_half (J : ℕ) : ∃ u : ℤ, (9*(J:ℚ)^2+29*J)/4=(u:ℚ)/2 := by
  have hp : (9*J^2+29*J)%2=0 := by
    rcases Nat.mod_two_eq_zero_or_one J with h|h
    all_goals norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_add, add_zero, mul_one, zero_mul, mul_zero, one_pow, pow_zero, neg_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
  let v := (9*J^2+29*J)/2
  have hd := Nat.mod_add_div (9*J^2+29*J) 2
  rw [hp,zero_add] at hd
  have he : 2*v=9*J^2+29*J := hd
  have heQ : 2*(v:ℚ)=9*(J:ℚ)^2+29*J := by exact_mod_cast he
  refine ⟨(v:ℤ),?_⟩
  push_cast
  linarith only [heQ]

set_option maxHeartbeats 500000 in
abbrev second_shift (J K : ℕ) (hJ : 1 ≤ J) (hK : 2*J-1 ≤ K ∧ K ≤ 2*J+1) :
    7*((2:ℚ)^J)^2*(2*(1/2:ℚ)^K)=28 ∨
    7*((2:ℚ)^J)^2*(2*(1/2:ℚ)^K)=14 ∨
    7*((2:ℚ)^J)^2*(2*(1/2:ℚ)^K)=7 := by
  have hM : ((2:ℚ)^J)^2=(2:ℚ)^(2*J) := by rw [←pow_mul,Nat.mul_comm]
  have hi : (1/2:ℚ)^K*(2:ℚ)^K=1 := by rw [←mul_pow]; norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero]
  have hKs : K=2*J-1 ∨ K=2*J ∨ K=2*J+1 := by omega
  rcases hKs with hk|hk|hk
  · have he : (2:ℚ)^(2*J)=(2:ℚ)^K*2 := by rw [show 2*J=K+1 by omega,pow_succ]
    left
    rw [hM,he]
    linear_combination 28*hi
  · have he : (2:ℚ)^(2*J)=(2:ℚ)^K := by rw [hk]
    right; left
    rw [hM,he]
    linear_combination 14*hi
  · have he : (2:ℚ)^K=(2:ℚ)^(2*J)*2 := by rw [hk,pow_succ]
    right; right
    rw [hM]
    rw [he] at hi
    linear_combination 7*hi

set_option maxHeartbeats 500000 in
abbrev root_grid (m J K : ℕ) (hJ : 1 ≤ J) (hK : 2*J-1 ≤ K ∧ K ≤ 2*J+1) :
    (1/7:ℚ) ≤ |(m:ℚ)-(14*(2:ℚ)^J+(9*(J:ℚ)^2+29*J+42)/4-443/14-
      7*((2:ℚ)^J)^2*(2*(1/2:ℚ)^K))| := by
  obtain ⟨u,hu⟩ := quadratic_half J
  have hs := second_shift J K hJ hK
  rcases hs with hs|hs|hs
  · have hr : 14*(2:ℚ)^J+(9*(J:ℚ)^2+29*J+42)/4-443/14-
        7*((2:ℚ)^J)^2*(2*(1/2:ℚ)^K)=
        ((14*(2^J:ℤ)-28:ℤ):ℚ)+(u:ℚ)/2-148/7 := by
      push_cast
      rw [hs]
      linear_combination hu
    rw [hr]
    simpa only [one_div, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, ge_iff_le, Int.cast_natCast] using PascalLevels.arithmetic_gap (m:ℤ) (14*(2^J:ℤ)-28) u
  · have hr : 14*(2:ℚ)^J+(9*(J:ℚ)^2+29*J+42)/4-443/14-
        7*((2:ℚ)^J)^2*(2*(1/2:ℚ)^K)=
        ((14*(2^J:ℤ)-14:ℤ):ℚ)+(u:ℚ)/2-148/7 := by
      push_cast
      rw [hs]
      linear_combination hu
    rw [hr]
    simpa only [one_div, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, ge_iff_le, Int.cast_natCast] using PascalLevels.arithmetic_gap (m:ℤ) (14*(2^J:ℤ)-14) u
  · have hr : 14*(2:ℚ)^J+(9*(J:ℚ)^2+29*J+42)/4-443/14-
        7*((2:ℚ)^J)^2*(2*(1/2:ℚ)^K)=
        ((14*(2^J:ℤ)-7:ℤ):ℚ)+(u:ℚ)/2-148/7 := by
      push_cast
      rw [hs]
      linear_combination hu
    rw [hr]
    simpa only [one_div, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, ge_iff_le, Int.cast_natCast] using PascalLevels.arithmetic_gap (m:ℤ) (14*(2^J:ℤ)-7) u

end PascalLarge


namespace PascalTaylor

set_option maxHeartbeats 300000 in
abbrev first_averages (J : ℕ) (hJ : 1 ≤ J) :
    (0 ≤ avgA J 1 ∧ avgA J 1 ≤ 3*((J:ℚ)+3)^2) ∧
    (0 ≤ avgB J 1 ∧ avgB J 1 ≤ 3*((J:ℚ)+3)^4) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hJ
  constructor
  · constructor
    · unfold avgA
      push_cast
      ring_nf
      positivity
    · apply sub_nonneg.mp
      unfold avgA
      push_cast
      ring_nf
      positivity
  · constructor
    · unfold avgB
      push_cast
      ring_nf
      positivity
    · apply sub_nonneg.mp
      unfold avgB
      push_cast
      ring_nf
      positivity

set_option maxHeartbeats 300000 in
abbrev first_potential (m J : ℕ) :
    approxPotential m 1 J=(2/(2:ℚ)^J)*(1-avgA J 1/(m:ℚ)+avgB J 1/(m:ℚ)^2) := by
  unfold approxPotential
  rw [div_pow,one_pow]
  ring

end PascalTaylor

namespace PascalLarge

set_option maxHeartbeats 300000 in
abbrev large_indices (m J : ℕ) (hJ : 20 ≤ J) (hmin : 3*2^J ≤ 4*m)
    (hmax : m ≤ 12*(J+3)^2+110*2^J) :
    (3/4:ℚ)*(2:ℚ)^J ≤ m ∧ (m:ℚ) ≤ 111*(2:ℚ)^J ∧
    4*(10*J+3) ≤ m ∧ 2*(10*J)+2+3 ≤ m ∧ ((10*J:ℕ):ℚ) ≤ (2:ℚ)^J := by
  have hp := large_powers J hJ
  have hJQ : (20:ℚ) ≤ J := by exact_mod_cast hJ
  have hminQ : (3:ℚ)*2^J ≤ 4*m := by exact_mod_cast hmin
  have hmaxQ : (m:ℚ) ≤ 12*((J:ℚ)+3)^2+110*2^J := by exact_mod_cast hmax
  have hml : (3/4:ℚ)*(2:ℚ)^J ≤ m := by linarith only [hminQ]
  have hmu : (m:ℚ) ≤ 111*(2:ℚ)^J := by linarith only [hmaxQ,hp.2.1,hp.1]
  have hmt : (4:ℚ)*(10*J+3) ≤ m := by
    nlinarith only [hml,hp.2.1,hJQ,sq_nonneg (J:ℚ)]
  have hmtN : 4*(10*J+3) ≤ m := by exact_mod_cast hmt
  have hLm : ((10*J:ℕ):ℚ) ≤ (2:ℚ)^J := by
    push_cast
    nlinarith only [hp.2.1,hJQ,sq_nonneg (J:ℚ)]
  exact ⟨hml,hmu,hmtN,by omega,hLm⟩

set_option maxHeartbeats 300000 in
abbrev dyadic_decade (J : ℕ) : (1/2:ℚ)^(10*J)=1/((2:ℚ)^J)^10 := by
  rw [div_pow,one_pow,←pow_mul,Nat.mul_comm J 10]

set_option maxHeartbeats 300000 in
abbrev dyadic_third (J : ℕ) (hJ : 1 ≤ J) :
    2*(1/2:ℚ)^(3*(J-1))=16/((2:ℚ)^J)^3 := by
  have hM : ((2:ℚ)^J)^3=(2:ℚ)^(3*J) := by rw [←pow_mul,Nat.mul_comm]
  have hi : (1/2:ℚ)^(3*(J-1))*(2:ℚ)^(3*(J-1))=1 := by rw [←mul_pow]; norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero]
  apply (eq_div_iff (by positivity : ((2:ℚ)^J)^3 ≠ 0)).mpr
  rw [hM,show 3*J=3*(J-1)+3 by omega,pow_add]
  norm_num only [show (2:ℚ)^3=8 by norm_num only [and_true,true_and,and_self,Finset.Ioo_self,Finset.filter_empty,Finset.sum_empty,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat,zero_add,add_zero,one_mul,mul_one,zero_mul,mul_zero,one_pow,pow_one,pow_zero,sub_zero,sub_self,zero_div,div_one,neg_zero,Finset.sum_range_zero,Finset.sum_range_one,Finset.prod_range_zero,Nat.choose_zero_right,Nat.choose_self]]
  linear_combination 16*hi

set_option maxHeartbeats 300000 in
abbrev second_t_bound (J K : ℕ) (hJ : 1 ≤ J) (hK : 2*J-1 ≤ K ∧ K ≤ 2*J+1) :
    2*(1/2:ℚ)^K ≤ 4/((2:ℚ)^J)^2 := by
  have hs := second_shift J K hJ hK
  apply (le_div_iff₀ (by positivity : (0:ℚ) < ((2:ℚ)^J)^2)).mpr
  rcases hs with h|h|h <;> nlinarith only [h]

end PascalLarge


namespace PascalLarge
open PascalTaylor

set_option maxHeartbeats 1000000 in
abbrev large_root_contradiction (m J K : ℕ) (hJ : 20 ≤ J)
    (hK : 2*J-1 ≤ K ∧ K ≤ 2*J+1)
    (hmin : 3*2^J ≤ 4*m) (hmax : m ≤ 12*(J+3)^2+110*2^J)
    (herror : |idealMass m J K| ≤ 1000000/(m:ℚ)^3+16/((2:ℚ)^J)^3) : False := by
  have hp := large_powers J hJ
  have hi := large_indices m J hJ hmin hmax
  have hJ1 : 1 ≤ J := by omega
  have hx : (23:ℚ) ≤ (J:ℚ)+3 := by exact_mod_cast (show 23 ≤ J+3 by omega)
  have hab1 := first_averages J hJ1
  have hab2 := averages_bounds (K:ℚ) (by positivity) 2 (by norm_num only [and_self, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_one, pow_zero, neg_zero])
  norm_num only [Int.cast_ofNat] at hab2
  have hKQ : (K:ℚ)+4 ≤ 2*((J:ℚ)+3) := by
    have hu : (K:ℚ) ≤ 2*J+1 := by exact_mod_cast hK.2
    linarith only [hu]
  have hA2 : avgA K 2 ≤ 12*((J:ℚ)+3)^2 := by
    calc
      _ ≤ 3*((K:ℚ)+4)^2 := hab2.1.2
      _ ≤ 3*(2*((J:ℚ)+3))^2 := by gcongr
      _ = _ := by ring
  have hB2 : avgB K 2 ≤ 48*((J:ℚ)+3)^4 := by
    calc
      _ ≤ 3*((K:ℚ)+4)^4 := hab2.2.2
      _ ≤ 3*(2*((J:ℚ)+3))^4 := by gcongr
      _ = _ := by ring
  have ht0 : 0 ≤ 2*(1/2:ℚ)^K := by positivity
  have ht := second_t_bound J K hJ1 hK
  have hx4 : ((J:ℚ)+3)^4 ≤ (2:ℚ)^J := by linarith only [hp.2.2.1,sq_nonneg ((J:ℚ)+3)]
  have he : |-idealMass m J K| ≤ 1000000/(m:ℚ)^3+16/((2:ℚ)^J)^3 := by
    simpa only [abs_neg] using herror
  have hz : -28/(m:ℚ)+886/(m:ℚ)^2+
      (2/(2:ℚ)^J)*(1-avgA J 1/(m:ℚ)+avgB J 1/(m:ℚ)^2)+
      (2*(1/2:ℚ)^K)*(1-avgA K 2/(m:ℚ)+avgB K 2/(m:ℚ)^2)+(-idealMass m J K)=0 := by
    unfold idealMass
    rw [first_potential m J]
    unfold approxPotential
    ring
  have hcoarse := root_coarse (m:ℚ) ((2:ℚ)^J) ((J:ℚ)+3) (avgA J 1) (avgB J 1)
    (avgA K 2) (avgB K 2) (2*(1/2:ℚ)^K) (-idealMass m J K)
    hp.1 hx hp.2.1 hx4 hi.1 hi.2.1 hab1.1.1 hab1.1.2 hab1.2.1 hab1.2.2
    hab2.1.1 hA2 hab2.2.1 hB2 ht0 ht he hz
  have hfine := root_fine (m:ℚ) ((2:ℚ)^J) ((J:ℚ)+3) (avgA J 1) (avgB J 1)
    (avgA K 2) (avgB K 2) (2*(1/2:ℚ)^K) (-idealMass m J K)
    hp.1 hx hp.2.1 hx4 hcoarse.1 hcoarse.2 hab1.1.1 hab1.1.2 hab1.2.1 hab1.2.2
    hab2.1.1 hA2 hab2.2.1 hB2 ht0 ht he hz
  rw [first_moment] at hfine
  have hgrid := root_grid m J K hJ1 hK
  exact (not_lt_of_ge hgrid) (hfine.trans_lt (final_margin J hJ))

end PascalLarge


namespace OddCut
open DeepPascal OddBaseline PascalTaylor PascalLevels PascalLarge Finset

set_option maxHeartbeats 1000000 in
abbrev large_level (m J K : ℕ) (hm : 150 ≤ m) (hJlarge : 20 ≤ J)
    (hmin : 3*2^J ≤ 4*m) (hmax : m ≤ 12*(J+3)^2+110*2^J)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b) (hB : 2*(a-b) < b)
    (hJ : Level b (a-b) delta 1 J) (hK : Level b (a-b) delta 2 K) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  intro hz
  have hi := large_indices m J hJlarge hmin hmax
  have hp := large_powers J hJlarge
  have hKr := second_level b (a-b) delta (by omega) hd hdu hB J K hJ hK
  have hJ1 : 1 ≤ J := by omega
  have hK1 : 1 ≤ K := by omega
  have hbl : BelowLevels b (a-b) delta 0 [J,K] := by
    refine ⟨⟨hJ.1,?_⟩,⟨⟨hK.1,?_⟩,True.intro⟩⟩
    · simpa only [zero_add, Nat.cast_one, one_mul, Nat.reduceAdd, Nat.cast_ofNat] using hJ.2.1
    · simpa only [zero_add, Nat.cast_one, one_mul, Nat.reduceAdd, Nat.cast_ofNat] using hK.2.1
  have habv : AboveLevels b (a-b) delta 0 [J,K] := by
    refine ⟨⟨hJ.1,?_⟩,⟨⟨hK.1,?_⟩,True.intro⟩⟩
    · simpa only [zero_add, Nat.cast_one, one_mul, Nat.reduceAdd, Nat.cast_ofNat] using hJ.2.2
    · simpa only [zero_add, Nat.cast_one, one_mul, Nat.reduceAdd, Nat.cast_ofNat] using hK.2.2
  have hbr := partial_brackets m (10*J) 2 [J,K] hm hi.2.2.2.1 (by rfl)
    a b delta hb hab ha hd hdu hbl habv
  rw [hz] at hbr
  have hC := M_pos (2*m)
  have hlo : profileMass m (10*J) [J,K] ≤ 0 := by
    apply (mul_le_mul_iff_of_pos_right hC).mp
    simpa only [zero_mul] using hbr.1
  have hhi : 0 ≤ profileMass m (10*J) [J,K]+
      extraMass m b (a-b) delta (10*J) 2 (2*m+1-2)+(2*m+1)*(1/2:ℚ)^(10*J) := by
    apply (mul_le_mul_iff_of_pos_right hC).mp
    simpa only [zero_mul] using hbr.2
  have hex := extra_upper m (by omega) b (a-b) delta (by omega) hd hdu hB
    J (10*J) 2 (2*m+1-2) hJ
  norm_num only [Nat.reduceAdd] at hex
  rw [dyadic_third J hJ1] at hex
  have hm0 : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have htr := trunc_error ((2:ℚ)^J) (m:ℚ) ((10*J:ℕ):ℚ) (by linarith only [hp.1])
    hm0 hi.2.1 (by positivity) hi.2.2.2.2
  have htail : (2*(m:ℚ)+6*((10*J:ℕ):ℚ)+100)*(1/2:ℚ)^(10*J) ≤ 1/(m:ℚ)^3 := by
    apply (le_div_iff₀ (pow_pos hm0 3)).mpr
    rw [dyadic_decade]
    linear_combination htr
  have hx4 : ((J:ℚ)+3)^4 ≤ (2:ℚ)^J := by linarith only [hp.2.2.1,sq_nonneg ((J:ℚ)+3)]
  have hLx : ((10*J:ℕ):ℚ)+4 ≤ 10*((J:ℚ)+3) := by push_cast; linarith
  have herr := profile_error_bound m (10*J) J K ((2:ℚ)^J) ((J:ℚ)+3) hm (by omega)
    hJ1 hK1 (by omega) (by omega) hi.2.2.1 hp.1 (by positivity) hp.2.1 hx4 hi.1 hLx
  obtain ⟨herrlo,herrhi⟩ := abs_le.mp herr
  have hslack : (0:ℚ) ≤ 259305/(m:ℚ)^3 := by positivity
  have hz79 : (0:ℚ) ≤ 79*(1/2:ℚ)^(10*J) := by positivity
  have hzrest : (0:ℚ) ≤ (2*(m:ℚ)+80)*(1/2:ℚ)^(10*J) := by positivity
  have hMtail : (0:ℚ) ≤ 16/((2:ℚ)^J)^3 := by positivity
  have herror : |idealMass m J K| ≤ 1000000/(m:ℚ)^3+16/((2:ℚ)^J)^3 := by
    apply abs_le.mpr
    constructor
    · linear_combination hhi+herrhi+hex+htail+hslack+hz79
    · linear_combination hlo+herrlo+htail+hzrest+hslack+hMtail
  exact large_root_contradiction m J K hJlarge hKr hmin hmax herror

end OddCut


namespace OddCut
open DeepPascal OddLow OddBaseline PascalTaylor Finset

set_option maxHeartbeats 500000 in
abbrev partial_lower (m L Q : ℕ) (ks : List ℕ) (hm : 150 ≤ m)
    (hsize : 2*L+Q+3 ≤ m) (hlen : ks.length=Q)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b) (habove : AboveLevels b (a-b) delta 0 ks) :
    profileMass m L ks*M (2*m) ≤
      gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) := by
  have hC : 0 ≤ M (2*m) := (M_pos _).le
  have hl := profileExtras_lower m L 0 ks b (a-b) delta (by omega) habove
  rw [hlen] at hl
  have hlC := mul_le_mul_of_nonneg_right hl hC
  have ht := (terminal_tail m L (by omega) (by omega) a b delta hb hab ha hd hdu).1
  rw [terminal_selected m L (by omega) a b delta hb hab hd] at ht
  have hbline := terminal_baseline m L hm (by omega)
  have hal := actual_partial_lower m L Q hsize b (a-b) delta
  unfold profileMass
  nlinarith only [ht,hbline,hal,hlC]

end OddCut



namespace PascalDyadic
open PascalTaylor

def scale : ℕ := 2^56

def lowerBase (m : ℕ) : ℕ → ℕ
  | 0 => 2^55
  | q+1 => lowerBase m q*(m-q-1)/(m+q+1)

def upperBase (m : ℕ) : ℕ → ℕ
  | 0 => 2^55
  | q+1 => upperBase m q*(m-q-1)/(m+q+1)+1

def lowerAtom (m : ℕ) : ℕ → ℕ → ℕ
  | 0, q => lowerBase m q
  | j+1, q => lowerAtom m j q*((m-2*(j+1)-q+1)*(m-2*(j+1)-q))/
      ((2*m-(j+1))*(m+(j+1)+q))

def upperAtom (m : ℕ) : ℕ → ℕ → ℕ
  | 0, q => upperBase m q
  | j+1, q => upperAtom m j q*((m-2*(j+1)-q+1)*(m-2*(j+1)-q))/
      ((2*m-(j+1))*(m+(j+1)+q))+1

def scaledAtom (m j q : ℕ) : ℚ := (scale:ℚ)*(1/2:ℚ)^j*normalized m j q

set_option maxHeartbeats 300000 in
abbrev rounded_ratio (lo hi v d : ℕ) (hd : 0 < d) (x y : ℚ)
    (hl : (lo:ℚ) ≤ x) (hu : x ≤ hi) (he : (d:ℚ)*y=(v:ℚ)*x) :
    ((lo*v/d:ℕ):ℚ) ≤ y ∧ y ≤ ((hi*v/d+1:ℕ):ℚ) := by
  have hln := Nat.div_mul_le_self (lo*v) d
  have hun : hi*v ≤ (hi*v/d+1)*d := by
    have he := Nat.div_add_mod (hi*v) d
    have hm := Nat.mod_lt (hi*v) hd
    nlinarith only [he,hm]
  have hlq : ((lo*v/d:ℕ):ℚ)*(d:ℚ) ≤ (lo:ℚ)*v := by exact_mod_cast hln
  have huq : (hi:ℚ)*v ≤ ((hi*v/d+1:ℕ):ℚ)*(d:ℚ) := by exact_mod_cast hun
  have hdp : (0:ℚ) < d := by exact_mod_cast hd
  have hvl := mul_le_mul_of_nonneg_right hl (show (0:ℚ) ≤ v by positivity)
  have hvu := mul_le_mul_of_nonneg_right hu (show (0:ℚ) ≤ v by positivity)
  constructor
  · apply (mul_le_mul_iff_of_pos_right hdp).mp
    linear_combination hlq+hvl-he
  · apply (mul_le_mul_iff_of_pos_right hdp).mp
    linear_combination huq+hvu+he

set_option maxHeartbeats 500000 in
abbrev scaled_initial (m : ℕ) (hm : 1 ≤ m) : scaledAtom m 1 0=((2^55:ℕ):ℚ) := by
  unfold scaledAtom
  rw [normalized_base_zero m hm]
  norm_num only [Nat.cast_ofNat, Int.cast_ofNat, mul_one, scale]

set_option maxHeartbeats 500000 in
abbrev scaled_base_adjacent (m q : ℕ) (hm : 1 ≤ m) (hq : q+1 ≤ m) :
    ((m+q+1:ℕ):ℚ)*scaledAtom m 1 (q+1)=((m-q-1:ℕ):ℚ)*scaledAtom m 1 q := by
  have h := base_adjacent_general m q hm hq
  have hv : ((m-q-1:ℕ):ℚ)=(m:ℚ)-q-1 := by
    exact_mod_cast (show ((m-q-1:ℕ):ℤ)=(m:ℤ)-q-1 by omega)
  unfold scaledAtom
  rw [hv]
  push_cast
  norm_num only []
  linear_combination (scale:ℚ)/2*h

set_option maxHeartbeats 500000 in
abbrev scaled_next (m j q : ℕ) (hj : 1 ≤ j) (hm : 2*j+q+2 ≤ m) :
    (((2*m-j)*(m+j+q):ℕ):ℚ)*scaledAtom m (j+1) q=
      (((m-2*j-q+1)*(m-2*j-q):ℕ):ℚ)*scaledAtom m j q := by
  have h := normalized_recurrence_general m j q hj hm
  have hr : ((2*m-j:ℕ):ℚ)=2*(m:ℚ)-j := by
    exact_mod_cast (show ((2*m-j:ℕ):ℤ)=2*(m:ℤ)-j by omega)
  have hv : ((m-2*j-q:ℕ):ℚ)=(m:ℚ)-2*j-q := by
    exact_mod_cast (show ((m-2*j-q:ℕ):ℤ)=(m:ℤ)-2*j-q by omega)
  unfold scaledAtom
  push_cast
  rw [hr,hv,pow_succ]
  unfold D U at h
  linear_combination ((scale:ℚ)*(1/2:ℚ)^j/2)*h

set_option maxHeartbeats 500000 in
abbrev base_bounds (m q : ℕ) (hm : 1 ≤ m) (hq : q+1 ≤ m) :
    (lowerBase m q:ℚ) ≤ scaledAtom m 1 q ∧ scaledAtom m 1 q ≤ (upperBase m q:ℚ) := by
  induction q with
  | zero => rw [scaled_initial m hm]; exact ⟨le_rfl,le_rfl⟩
  | succ q ih =>
    have hi := ih (by omega)
    have he := scaled_base_adjacent m q hm (by omega)
    exact rounded_ratio (lowerBase m q) (upperBase m q) (m-q-1) (m+q+1) (by omega)
      (scaledAtom m 1 q) (scaledAtom m 1 (q+1)) hi.1 hi.2 he

set_option maxHeartbeats 500000 in
abbrev atom_bounds (m j q : ℕ) (hm : 2*(j+1)+q+2 ≤ m) :
    (lowerAtom m j q:ℚ) ≤ scaledAtom m (j+1) q ∧
      scaledAtom m (j+1) q ≤ (upperAtom m j q:ℚ) := by
  induction j with
  | zero => exact base_bounds m q (by omega) (by omega)
  | succ j ih =>
    have hi := ih (by omega)
    have he := scaled_next m (j+1) q (by omega) (by omega)
    have hd0 : 0 < 2*m-(j+1) := by omega
    have hd1 : 0 < m+(j+1)+q := by omega
    exact rounded_ratio (lowerAtom m j q) (upperAtom m j q)
      ((m-2*(j+1)-q+1)*(m-2*(j+1)-q)) ((2*m-(j+1))*(m+(j+1)+q))
      (Nat.mul_pos hd0 hd1) (scaledAtom m (j+1) q) (scaledAtom m ((j+1)+1) q) hi.1 hi.2 he

end PascalDyadic


namespace PascalDyadic
open PascalTaylor Finset

def lowerTail (m L q k : ℕ) : ℚ :=
  ((∑ j ∈ range L,if k ≤ j then lowerAtom m (j-1) q else 0 : ℕ):ℚ)

def upperTail (m L q k : ℕ) : ℚ :=
  ((∑ j ∈ range L,if k ≤ j then upperAtom m (j-1) q else 0 : ℕ):ℚ)

def lowerExtras (m L : ℕ) : ℕ → List ℕ → ℚ
  | _, [] => 0
  | q, k::ks => lowerTail m L (q+2) k+lowerExtras m L (q+1) ks

def upperExtras (m L : ℕ) : ℕ → List ℕ → ℚ
  | _, [] => 0
  | q, k::ks => upperTail m L (q+2) k+upperExtras m L (q+1) ks

def lowerBare (m L : ℕ) (ks : List ℕ) : ℚ :=
  -3+6/((m:ℚ)+2)+(2*lowerTail m L 1 1+lowerTail m L 0 1+lowerExtras m L 0 ks)/(scale:ℚ)

def upperBare (m L : ℕ) (ks : List ℕ) : ℚ :=
  -3+6/((m:ℚ)+2)+(2*upperTail m L 1 1+upperTail m L 0 1+upperExtras m L 0 ks)/(scale:ℚ)

set_option maxHeartbeats 500000 in
abbrev tail_bounds (m L q k : ℕ) (hk : 1 ≤ k) (hm : 2*L+q+2 ≤ m) :
    lowerTail m L q k ≤ (scale:ℚ)*diagonalTail m L q k ∧
      (scale:ℚ)*diagonalTail m L q k ≤ upperTail m L q k := by
  constructor
  · unfold lowerTail diagonalTail
    push_cast
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hjL := mem_range.mp hj
    by_cases hkj : k ≤ j
    · have hb := (atom_bounds m (j-1) q (by omega)).1
      rw [show j-1+1=j by omega] at hb
      simp only [hkj,if_true]
      simpa only [scaledAtom,mul_assoc] using hb
    · simp only [hkj,if_false,mul_zero,le_refl]
  · unfold upperTail diagonalTail
    push_cast
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hjL := mem_range.mp hj
    by_cases hkj : k ≤ j
    · have hb := (atom_bounds m (j-1) q (by omega)).2
      rw [show j-1+1=j by omega] at hb
      simp only [hkj,if_true]
      simpa only [scaledAtom,mul_assoc] using hb
    · simp only [hkj,if_false,mul_zero,le_refl]

set_option maxHeartbeats 500000 in
abbrev extras_bounds (m L q : ℕ) (ks : List ℕ) (hk : ∀ k ∈ ks,1 ≤ k)
    (hm : 2*L+q+ks.length+3 ≤ m) :
    lowerExtras m L q ks ≤ (scale:ℚ)*profileExtras m L q ks ∧
      (scale:ℚ)*profileExtras m L q ks ≤ upperExtras m L q ks := by
  induction ks generalizing q with
  | nil => simp only [lowerExtras, upperExtras, profileExtras, mul_zero, Std.le_refl, and_self]
  | cons k ks ih =>
    simp only [List.length_cons] at hm
    have ht := tail_bounds m L (q+2) k (hk k (by simp only [List.mem_cons, true_or])) (by omega)
    have hi := ih (q+1) (by intro x hx; exact hk x (by simp only [hx, List.mem_cons, or_true])) (by omega)
    simp only [lowerExtras,upperExtras,profileExtras]
    constructor
    · linear_combination ht.1+hi.1
    · linear_combination ht.2+hi.2

set_option maxHeartbeats 500000 in
abbrev profile_bounds (m L : ℕ) (ks : List ℕ) (hm : 150 ≤ m) (hL : 1 ≤ L)
    (hk : ∀ k ∈ ks,1 ≤ k) (hsize : 2*L+ks.length+3 ≤ m) :
    lowerBare m L ks-6*(L:ℚ)*(1/2:ℚ)^L ≤ profileMass m L ks ∧
      profileMass m L ks ≤ upperBare m L ks := by
  have hs : (0:ℚ) < scale := by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, pow_zero, neg_zero, scale]
  have h0 := tail_bounds m L 0 1 (by decide) (by omega)
  have h1 := tail_bounds m L 1 1 (by decide) (by omega)
  have hex := extras_bounds m L 0 ks hk (by omega)
  have hid : profileMass m L ks+recH m (L-1)=
      -3+6/((m:ℚ)+2)+(2*diagonalTail m L 1 1+diagonalTail m L 0 1+profileExtras m L 0 ks) := by
    unfold profileMass
    rw [terminalBase_identity m L hL,
      ←diagonalTail_identity m L 1 1 hL,←diagonalTail_identity m L 0 1 hL]
    ring
  have hlo : lowerBare m L ks ≤ profileMass m L ks+recH m (L-1) := by
    apply (mul_le_mul_iff_of_pos_right hs).mp
    unfold lowerBare
    conv_lhs => rw [add_mul,div_mul_cancel₀ _ (ne_of_gt hs)]
    linear_combination 2*h1.1+h0.1+hex.1-(scale:ℚ)*hid
  have hhi : profileMass m L ks+recH m (L-1) ≤ upperBare m L ks := by
    apply (mul_le_mul_iff_of_pos_right hs).mp
    unfold upperBare
    conv_rhs => rw [add_mul,div_mul_cancel₀ _ (ne_of_gt hs)]
    linear_combination 2*h1.2+h0.2+hex.2+(scale:ℚ)*hid
  have hr0 := recH_nonneg m (L-1)
  have hr := recH_tail_bound m L hm hL (by omega)
  constructor
  · linear_combination hlo+hr
  · linear_combination hhi+hr0

end PascalDyadic


namespace OddCut
open DeepPascal PascalTaylor PascalDyadic

set_option maxHeartbeats 500000 in
abbrev finite_certificate_dyadic (m lo L cap : ℕ) (kslo kshi : List ℕ) (hm : 150 ≤ m)
    (hlo : 150 ≤ lo) (hL : 4 ≤ L)
    (hklo : ∀ k ∈ kslo,1 ≤ k) (hkhi : ∀ k ∈ kshi,1 ≤ k)
    (hsize_lo : 2*L+kslo.length+3 ≤ lo) (hsize_hi : 2*L+kshi.length+3 ≤ lo+1)
    (hcertlo : upperBare lo L kslo+(2*(cap:ℚ)+1)*(1/2:ℚ)^L < 0)
    (hcerthi : 0 < lowerBare (lo+1) L kshi-6*(L:ℚ)*(1/2:ℚ)^L)
    (g : ℚ) (hgl : profileMass m L kshi*M (2*m) ≤ g)
    (hgu : g ≤ (profileMass m L kslo+(2*(cap:ℚ)+1)*(1/2:ℚ)^L)*M (2*m)) : g ≠ 0 := by
  have hlb := (profile_bounds lo L kslo hlo (by omega) hklo hsize_lo).2
  have hub := (profile_bounds (lo+1) L kshi (by omega) (by omega) hkhi hsize_hi).1
  have hclo : profileMass lo L kslo+(2*(cap:ℚ)+1)*(1/2:ℚ)^L < 0 := by
    linarith only [hlb,hcertlo]
  have hchi : 0 < profileMass (lo+1) L kshi := hcerthi.trans_le hub
  by_cases h : m ≤ lo
  · have hmono := profileMass_mono m lo L kslo hm h hL hklo
    have hneg : profileMass m L kslo+(2*(cap:ℚ)+1)*(1/2:ℚ)^L < 0 := by
      linarith only [hmono,hclo]
    exact ne_of_lt (hgu.trans_lt (mul_neg_of_neg_of_pos hneg (M_pos _)))
  · have hmono := profileMass_mono (lo+1) m L kshi (by omega) (by omega) hL hkhi
    have hpos : 0 < profileMass m L kshi := hchi.trans_le hmono
    exact ne_of_gt ((mul_pos hpos (M_pos _)).trans_le hgl)

set_option maxHeartbeats 300000 in
abbrev profile_positive_dyadic (m lo L : ℕ) (ks : List ℕ) (hlo : 150 ≤ lo)
    (hlom : lo ≤ m) (hL : 4 ≤ L) (hk : ∀ k ∈ ks,1 ≤ k)
    (hsize : 2*L+ks.length+3 ≤ lo)
    (hc : 0 < lowerBare lo L ks-6*(L:ℚ)*(1/2:ℚ)^L) : 0 < profileMass m L ks := by
  have hp := (profile_bounds lo L ks hlo (by omega) hk hsize).1
  have hm := profileMass_mono lo m L ks hlo hlom hL hk
  exact (hc.trans_le hp).trans_le hm

set_option maxHeartbeats 500000 in
abbrev small_level_dyadic (hcert : 0 < lowerBare 150 37 [3]-6*37*(1/2:ℚ)^37)
    (m J : ℕ) (hm : 150 ≤ m) (hJsmall : J ≤ 3)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b) (hJ : PascalLevels.Level b (a-b) delta 1 J) :
    0 < gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) := by
  have hJu := hJ.2.2
  norm_num only [one_mul] at hJu
  have hjz : (J:ℤ) ≤ 3 := by exact_mod_cast hJsmall
  have hh := mul_le_mul_of_nonneg_left hjz (show 0 ≤ a-b by omega)
  have habv : AboveLevels b (a-b) delta 0 [3] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hg := partial_lower m 37 1 [3] hm (by omega) (by decide)
    a b delta hb hab ha hd hdu habv
  have hpos := profile_positive_dyadic m 150 37 [3] (by decide) hm (by decide) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Nat.one_le_ofNat]) (by decide) hcert
  exact (mul_pos hpos (M_pos _)).trans_le hg

end OddCut


namespace PascalFinite
open PascalTaylor PascalDyadic DeepPascal PascalLevels OddCut

structure Cell where
  L : ℕ
  cap : ℕ
  lo : ℕ
  kslo : List ℕ
  kshi : List ℕ

def Cell.Certified (c : Cell) : Prop :=
  upperBare c.lo c.L c.kslo+(2*(c.cap:ℚ)+1)*(1/2:ℚ)^c.L < 0 ∧
  0 < lowerBare (c.lo+1) c.L c.kshi-6*(c.L:ℚ)*(1/2:ℚ)^c.L

def cell_4_0 : Cell := ⟨37,2348,247,[4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 34],[4, 7, 11, 15, 19, 23, 27, 31, 35, 39, 43]⟩

def cell_4_1 : Cell := ⟨37,2348,256,[4, 8, 11, 15, 18, 22, 25, 29, 32, 36, 39],[4, 8, 11, 15, 19, 23, 27, 31, 35, 39, 43]⟩

def cell_4_2 : Cell := ⟨37,2348,257,[4, 8, 12, 15, 19, 23, 26, 30, 34, 37, 41],[4, 8, 12, 17, 21, 25, 30, 34, 38, 43, 47]⟩

def cell_4_3 : Cell := ⟨37,2348,257,[4, 8, 13, 17, 21, 25, 29, 33, 37, 41, 45],[4, 8, 13, 17, 22, 26, 31, 35, 40, 44, 49]⟩

def cell_4_4 : Cell := ⟨37,2348,261,[4, 9, 13, 17, 21, 25, 29, 33, 37, 41, 45],[4, 9, 14, 19, 24, 29, 34, 39, 44, 49, 54]⟩

def cell_5_0 : Cell := ⟨40,4288,495,[5, 9, 13, 17, 21, 25, 29, 33, 37],[5, 9, 14, 19, 24, 29, 34, 39, 44]⟩

def cell_5_1 : Cell := ⟨40,4288,505,[5, 10, 14, 19, 23, 28, 32, 37, 41],[5, 10, 16, 21, 27, 32, 38, 43, 49]⟩

def cell_5_2 : Cell := ⟨40,4288,510,[5, 11, 16, 21, 26, 31, 36, 41, 46],[5, 11, 17, 23, 29, 35, 41, 47, 53]⟩

def cell_6_0 : Cell := ⟨43,8012,972,[6, 11, 16, 21, 26, 31, 36, 41],[6, 11, 17, 23, 29, 35, 41, 47]⟩

def cell_6_1 : Cell := ⟨43,8012,983,[6, 12, 17, 23, 28, 34, 39, 45],[6, 12, 19, 25, 32, 38, 45, 51]⟩

def cell_6_2 : Cell := ⟨43,8012,989,[6, 13, 19, 25, 31, 37, 43, 49],[6, 13, 20, 27, 34, 41, 48, 55]⟩

def cell_7_0 : Cell := ⟨46,15280,1903,[7, 13, 19, 25, 31, 37, 43],[7, 13, 20, 27, 34, 41, 48]⟩

def cell_7_1 : Cell := ⟨46,15280,1915,[7, 14, 20, 27, 33, 40, 46],[7, 14, 22, 29, 37, 44, 52]⟩

def cell_7_2 : Cell := ⟨46,15280,1921,[7, 15, 22, 29, 36, 43, 50],[7, 15, 23, 31, 39, 47, 55]⟩

def cell_8_0 : Cell := ⟨49,29612,3735,[8, 15, 22, 29, 36, 43],[8, 15, 23, 31, 39, 47]⟩

def cell_8_1 : Cell := ⟨49,29612,3748,[8, 16, 23, 31, 38, 46],[8, 16, 25, 33, 42, 50]⟩

def cell_8_2 : Cell := ⟨49,29612,3754,[8, 17, 25, 33, 41, 49],[8, 17, 26, 35, 44, 53]⟩

def cell_9_0 : Cell := ⟨52,58048,7364,[9, 17, 25, 33, 41, 49],[9, 17, 26, 35, 44, 53]⟩

def cell_9_1 : Cell := ⟨52,58048,7378,[9, 18, 26, 35, 43, 52],[9, 18, 28, 37, 47, 56]⟩

def cell_9_2 : Cell := ⟨52,58048,7384,[9, 19, 28, 37, 46, 55],[9, 19, 29, 39, 49, 59]⟩

def cell_10_0 : Cell := ⟨55,114668,14583,[10, 19, 28, 37, 46],[10, 19, 29, 39, 49]⟩

def cell_10_1 : Cell := ⟨55,114668,14596,[10, 20, 29, 39, 48],[10, 20, 31, 41, 52]⟩

def cell_10_2 : Cell := ⟨55,114668,14603,[10, 21, 31, 41, 51],[10, 21, 32, 43, 54]⟩

def cell_11_0 : Cell := ⟨58,227632,28973,[11, 21, 31, 41, 51],[11, 21, 32, 43, 54]⟩

def cell_11_1 : Cell := ⟨58,227632,28987,[11, 22, 32, 43, 53],[11, 22, 34, 45, 57]⟩

def cell_11_2 : Cell := ⟨58,227632,28994,[11, 23, 34, 45, 56],[11, 23, 35, 47, 59]⟩

def cell_12_0 : Cell := ⟨61,453260,57705,[12, 23, 34, 45, 56],[12, 23, 35, 47, 59]⟩

def cell_12_1 : Cell := ⟨61,453260,57718,[12, 24, 35, 47, 58],[12, 24, 37, 49, 62]⟩

def cell_12_2 : Cell := ⟨61,453260,57725,[12, 25, 37, 49, 61],[12, 25, 38, 51, 64]⟩

def cell_13_0 : Cell := ⟨64,904192,115112,[13, 25, 37, 49, 61],[13, 25, 38, 51, 64]⟩

def cell_13_1 : Cell := ⟨64,904192,115126,[13, 26, 38, 51, 63],[13, 26, 40, 53, 67]⟩

def cell_13_2 : Cell := ⟨64,904192,115133,[13, 27, 40, 53, 66],[13, 27, 41, 55, 69]⟩

def cell_14_0 : Cell := ⟨67,1805708,229868,[14, 27, 40, 53, 66],[14, 27, 41, 55, 69]⟩

def cell_14_1 : Cell := ⟨67,1805708,229882,[14, 28, 41, 55, 68],[14, 28, 43, 57, 72]⟩

def cell_14_2 : Cell := ⟨67,1805708,229889,[14, 29, 43, 57, 71],[14, 29, 44, 59, 74]⟩

def cell_15_0 : Cell := ⟨70,3608368,459317,[15, 29, 43, 57],[15, 29, 44, 59]⟩

def cell_15_1 : Cell := ⟨70,3608368,459331,[15, 30, 44, 59],[15, 30, 46, 61]⟩

def cell_15_2 : Cell := ⟨70,3608368,459338,[15, 31, 46, 61],[15, 31, 47, 63]⟩

def cell_16_0 : Cell := ⟨73,7213292,918146,[16, 31, 46, 61],[16, 31, 47, 63]⟩

def cell_16_1 : Cell := ⟨73,7213292,918160,[16, 32, 47, 63],[16, 32, 49, 65]⟩

def cell_16_2 : Cell := ⟨73,7213292,918167,[16, 33, 49, 65],[16, 33, 50, 67]⟩

def cell_17_0 : Cell := ⟨76,14422720,1835732,[17, 33, 49, 65],[17, 33, 50, 67]⟩

def cell_17_1 : Cell := ⟨76,14422720,1835746,[17, 34, 50, 67],[17, 34, 52, 69]⟩

def cell_17_2 : Cell := ⟨76,14422720,1835753,[17, 35, 52, 69],[17, 35, 53, 71]⟩

def cell_18_0 : Cell := ⟨79,28841132,3670826,[18, 35, 52, 69],[18, 35, 53, 71]⟩

def cell_18_1 : Cell := ⟨79,28841132,3670840,[18, 36, 53, 71],[18, 36, 55, 73]⟩

def cell_18_2 : Cell := ⟨79,28841132,3670847,[18, 37, 55, 73],[18, 37, 56, 75]⟩

def cell_19_0 : Cell := ⟨82,57677488,7340932,[19, 37, 55, 73],[19, 37, 56, 75]⟩

def cell_19_1 : Cell := ⟨82,57677488,7340946,[19, 38, 56, 75],[19, 38, 58, 77]⟩

def cell_19_2 : Cell := ⟨82,57677488,7340953,[19, 39, 58, 77],[19, 39, 59, 79]⟩

def cells : List Cell := [cell_4_0,cell_4_1,cell_4_2,cell_4_3,cell_4_4,cell_5_0,cell_5_1,cell_5_2,cell_6_0,cell_6_1,cell_6_2,cell_7_0,cell_7_1,cell_7_2,cell_8_0,cell_8_1,cell_8_2,cell_9_0,cell_9_1,cell_9_2,cell_10_0,cell_10_1,cell_10_2,cell_11_0,cell_11_1,cell_11_2,cell_12_0,cell_12_1,cell_12_2,cell_13_0,cell_13_1,cell_13_2,cell_14_0,cell_14_1,cell_14_2,cell_15_0,cell_15_1,cell_15_2,cell_16_0,cell_16_1,cell_16_2,cell_17_0,cell_17_1,cell_17_2,cell_18_0,cell_18_1,cell_18_2,cell_19_0,cell_19_1,cell_19_2]

def AllCertified : Prop := ∀ c ∈ cells, c.Certified

set_option maxHeartbeats 1000000 in
abbrev excludes_4_0 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^4 ≤ 4*m) (hmax : m ≤ 12*(4+3)^2+110*2^4)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 4) (hK : Level b (a-b) delta 2 7)
    (hcert : cell_4_0.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 34] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [4, 7, 11, 15, 19, 23, 27, 31, 35, 39, 43] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((37-1:ℕ):ℤ)+delta < ((11+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 37 11 2348 [4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 34] [4, 7, 11, 15, 19, 23, 27, 31, 35, 39, 43]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 247 37 2348 [4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 34] [4, 7, 11, 15, 19, 23, 27, 31, 35, 39, 43] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_4_1 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^4 ≤ 4*m) (hmax : m ≤ 12*(4+3)^2+110*2^4)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 4) (hK : Level b (a-b) delta 2 8)
    (hTlo : (a-b)*10+delta < 3*b) (hThi : 3*b ≤ (a-b)*11+delta)
    (hcert : cell_4_1.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [4, 8, 11, 15, 18, 22, 25, 29, 32, 36, 39] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [4, 8, 11, 15, 19, 23, 27, 31, 35, 39, 43] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((37-1:ℕ):ℤ)+delta < ((11+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 37 11 2348 [4, 8, 11, 15, 18, 22, 25, 29, 32, 36, 39] [4, 8, 11, 15, 19, 23, 27, 31, 35, 39, 43]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 256 37 2348 [4, 8, 11, 15, 18, 22, 25, 29, 32, 36, 39] [4, 8, 11, 15, 19, 23, 27, 31, 35, 39, 43] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_4_2 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^4 ≤ 4*m) (hmax : m ≤ 12*(4+3)^2+110*2^4)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 4) (hK : Level b (a-b) delta 2 8)
    (hTlo : (a-b)*11+delta < 3*b) (hThi : 3*b ≤ (a-b)*12+delta)
    (hcert : cell_4_2.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [4, 8, 12, 15, 19, 23, 26, 30, 34, 37, 41] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [4, 8, 12, 17, 21, 25, 30, 34, 38, 43, 47] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((37-1:ℕ):ℤ)+delta < ((11+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 37 11 2348 [4, 8, 12, 15, 19, 23, 26, 30, 34, 37, 41] [4, 8, 12, 17, 21, 25, 30, 34, 38, 43, 47]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 257 37 2348 [4, 8, 12, 15, 19, 23, 26, 30, 34, 37, 41] [4, 8, 12, 17, 21, 25, 30, 34, 38, 43, 47] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_4_3 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^4 ≤ 4*m) (hmax : m ≤ 12*(4+3)^2+110*2^4)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 4) (hK : Level b (a-b) delta 2 8)
    (hTlo : (a-b)*12+delta < 3*b) (hThi : 3*b ≤ (a-b)*13+delta)
    (hcert : cell_4_3.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [4, 8, 13, 17, 21, 25, 29, 33, 37, 41, 45] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [4, 8, 13, 17, 22, 26, 31, 35, 40, 44, 49] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((37-1:ℕ):ℤ)+delta < ((11+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 37 11 2348 [4, 8, 13, 17, 21, 25, 29, 33, 37, 41, 45] [4, 8, 13, 17, 22, 26, 31, 35, 40, 44, 49]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 257 37 2348 [4, 8, 13, 17, 21, 25, 29, 33, 37, 41, 45] [4, 8, 13, 17, 22, 26, 31, 35, 40, 44, 49] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_4_4 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^4 ≤ 4*m) (hmax : m ≤ 12*(4+3)^2+110*2^4)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 4) (hK : Level b (a-b) delta 2 9)
    (hcert : cell_4_4.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [4, 9, 13, 17, 21, 25, 29, 33, 37, 41, 45] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [4, 9, 14, 19, 24, 29, 34, 39, 44, 49, 54] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((37-1:ℕ):ℤ)+delta < ((11+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 37 11 2348 [4, 9, 13, 17, 21, 25, 29, 33, 37, 41, 45] [4, 9, 14, 19, 24, 29, 34, 39, 44, 49, 54]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 261 37 2348 [4, 9, 13, 17, 21, 25, 29, 33, 37, 41, 45] [4, 9, 14, 19, 24, 29, 34, 39, 44, 49, 54] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_5_0 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^5 ≤ 4*m) (hmax : m ≤ 12*(5+3)^2+110*2^5)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 5) (hK : Level b (a-b) delta 2 9)
    (hcert : cell_5_0.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [5, 9, 13, 17, 21, 25, 29, 33, 37] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [5, 9, 14, 19, 24, 29, 34, 39, 44] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((40-1:ℕ):ℤ)+delta < ((9+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 40 9 4288 [5, 9, 13, 17, 21, 25, 29, 33, 37] [5, 9, 14, 19, 24, 29, 34, 39, 44]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 495 40 4288 [5, 9, 13, 17, 21, 25, 29, 33, 37] [5, 9, 14, 19, 24, 29, 34, 39, 44] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_5_1 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^5 ≤ 4*m) (hmax : m ≤ 12*(5+3)^2+110*2^5)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 5) (hK : Level b (a-b) delta 2 10)
    (hcert : cell_5_1.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [5, 10, 14, 19, 23, 28, 32, 37, 41] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [5, 10, 16, 21, 27, 32, 38, 43, 49] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((40-1:ℕ):ℤ)+delta < ((9+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 40 9 4288 [5, 10, 14, 19, 23, 28, 32, 37, 41] [5, 10, 16, 21, 27, 32, 38, 43, 49]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 505 40 4288 [5, 10, 14, 19, 23, 28, 32, 37, 41] [5, 10, 16, 21, 27, 32, 38, 43, 49] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_5_2 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^5 ≤ 4*m) (hmax : m ≤ 12*(5+3)^2+110*2^5)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 5) (hK : Level b (a-b) delta 2 11)
    (hcert : cell_5_2.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [5, 11, 16, 21, 26, 31, 36, 41, 46] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [5, 11, 17, 23, 29, 35, 41, 47, 53] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((40-1:ℕ):ℤ)+delta < ((9+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 40 9 4288 [5, 11, 16, 21, 26, 31, 36, 41, 46] [5, 11, 17, 23, 29, 35, 41, 47, 53]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 510 40 4288 [5, 11, 16, 21, 26, 31, 36, 41, 46] [5, 11, 17, 23, 29, 35, 41, 47, 53] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_6_0 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^6 ≤ 4*m) (hmax : m ≤ 12*(6+3)^2+110*2^6)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 6) (hK : Level b (a-b) delta 2 11)
    (hcert : cell_6_0.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [6, 11, 16, 21, 26, 31, 36, 41] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [6, 11, 17, 23, 29, 35, 41, 47] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((43-1:ℕ):ℤ)+delta < ((8+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 43 8 8012 [6, 11, 16, 21, 26, 31, 36, 41] [6, 11, 17, 23, 29, 35, 41, 47]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 972 43 8012 [6, 11, 16, 21, 26, 31, 36, 41] [6, 11, 17, 23, 29, 35, 41, 47] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_6_1 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^6 ≤ 4*m) (hmax : m ≤ 12*(6+3)^2+110*2^6)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 6) (hK : Level b (a-b) delta 2 12)
    (hcert : cell_6_1.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [6, 12, 17, 23, 28, 34, 39, 45] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [6, 12, 19, 25, 32, 38, 45, 51] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((43-1:ℕ):ℤ)+delta < ((8+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 43 8 8012 [6, 12, 17, 23, 28, 34, 39, 45] [6, 12, 19, 25, 32, 38, 45, 51]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 983 43 8012 [6, 12, 17, 23, 28, 34, 39, 45] [6, 12, 19, 25, 32, 38, 45, 51] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_6_2 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^6 ≤ 4*m) (hmax : m ≤ 12*(6+3)^2+110*2^6)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 6) (hK : Level b (a-b) delta 2 13)
    (hcert : cell_6_2.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [6, 13, 19, 25, 31, 37, 43, 49] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [6, 13, 20, 27, 34, 41, 48, 55] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((43-1:ℕ):ℤ)+delta < ((8+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 43 8 8012 [6, 13, 19, 25, 31, 37, 43, 49] [6, 13, 20, 27, 34, 41, 48, 55]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 989 43 8012 [6, 13, 19, 25, 31, 37, 43, 49] [6, 13, 20, 27, 34, 41, 48, 55] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_7_0 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^7 ≤ 4*m) (hmax : m ≤ 12*(7+3)^2+110*2^7)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 7) (hK : Level b (a-b) delta 2 13)
    (hcert : cell_7_0.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [7, 13, 19, 25, 31, 37, 43] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [7, 13, 20, 27, 34, 41, 48] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((46-1:ℕ):ℤ)+delta < ((7+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 46 7 15280 [7, 13, 19, 25, 31, 37, 43] [7, 13, 20, 27, 34, 41, 48]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 1903 46 15280 [7, 13, 19, 25, 31, 37, 43] [7, 13, 20, 27, 34, 41, 48] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_7_1 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^7 ≤ 4*m) (hmax : m ≤ 12*(7+3)^2+110*2^7)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 7) (hK : Level b (a-b) delta 2 14)
    (hcert : cell_7_1.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [7, 14, 20, 27, 33, 40, 46] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [7, 14, 22, 29, 37, 44, 52] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((46-1:ℕ):ℤ)+delta < ((7+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 46 7 15280 [7, 14, 20, 27, 33, 40, 46] [7, 14, 22, 29, 37, 44, 52]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 1915 46 15280 [7, 14, 20, 27, 33, 40, 46] [7, 14, 22, 29, 37, 44, 52] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_7_2 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^7 ≤ 4*m) (hmax : m ≤ 12*(7+3)^2+110*2^7)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 7) (hK : Level b (a-b) delta 2 15)
    (hcert : cell_7_2.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [7, 15, 22, 29, 36, 43, 50] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [7, 15, 23, 31, 39, 47, 55] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((46-1:ℕ):ℤ)+delta < ((7+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 46 7 15280 [7, 15, 22, 29, 36, 43, 50] [7, 15, 23, 31, 39, 47, 55]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 1921 46 15280 [7, 15, 22, 29, 36, 43, 50] [7, 15, 23, 31, 39, 47, 55] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_8_0 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^8 ≤ 4*m) (hmax : m ≤ 12*(8+3)^2+110*2^8)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 8) (hK : Level b (a-b) delta 2 15)
    (hcert : cell_8_0.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [8, 15, 22, 29, 36, 43] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [8, 15, 23, 31, 39, 47] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((49-1:ℕ):ℤ)+delta < ((6+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 49 6 29612 [8, 15, 22, 29, 36, 43] [8, 15, 23, 31, 39, 47]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 3735 49 29612 [8, 15, 22, 29, 36, 43] [8, 15, 23, 31, 39, 47] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_8_1 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^8 ≤ 4*m) (hmax : m ≤ 12*(8+3)^2+110*2^8)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 8) (hK : Level b (a-b) delta 2 16)
    (hcert : cell_8_1.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [8, 16, 23, 31, 38, 46] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [8, 16, 25, 33, 42, 50] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((49-1:ℕ):ℤ)+delta < ((6+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 49 6 29612 [8, 16, 23, 31, 38, 46] [8, 16, 25, 33, 42, 50]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 3748 49 29612 [8, 16, 23, 31, 38, 46] [8, 16, 25, 33, 42, 50] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_8_2 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^8 ≤ 4*m) (hmax : m ≤ 12*(8+3)^2+110*2^8)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 8) (hK : Level b (a-b) delta 2 17)
    (hcert : cell_8_2.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [8, 17, 25, 33, 41, 49] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [8, 17, 26, 35, 44, 53] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((49-1:ℕ):ℤ)+delta < ((6+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 49 6 29612 [8, 17, 25, 33, 41, 49] [8, 17, 26, 35, 44, 53]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 3754 49 29612 [8, 17, 25, 33, 41, 49] [8, 17, 26, 35, 44, 53] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_9_0 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^9 ≤ 4*m) (hmax : m ≤ 12*(9+3)^2+110*2^9)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 9) (hK : Level b (a-b) delta 2 17)
    (hcert : cell_9_0.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [9, 17, 25, 33, 41, 49] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [9, 17, 26, 35, 44, 53] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((52-1:ℕ):ℤ)+delta < ((6+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 52 6 58048 [9, 17, 25, 33, 41, 49] [9, 17, 26, 35, 44, 53]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 7364 52 58048 [9, 17, 25, 33, 41, 49] [9, 17, 26, 35, 44, 53] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_9_1 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^9 ≤ 4*m) (hmax : m ≤ 12*(9+3)^2+110*2^9)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 9) (hK : Level b (a-b) delta 2 18)
    (hcert : cell_9_1.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [9, 18, 26, 35, 43, 52] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [9, 18, 28, 37, 47, 56] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((52-1:ℕ):ℤ)+delta < ((6+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 52 6 58048 [9, 18, 26, 35, 43, 52] [9, 18, 28, 37, 47, 56]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 7378 52 58048 [9, 18, 26, 35, 43, 52] [9, 18, 28, 37, 47, 56] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_9_2 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^9 ≤ 4*m) (hmax : m ≤ 12*(9+3)^2+110*2^9)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 9) (hK : Level b (a-b) delta 2 19)
    (hcert : cell_9_2.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [9, 19, 28, 37, 46, 55] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [9, 19, 29, 39, 49, 59] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((52-1:ℕ):ℤ)+delta < ((6+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 52 6 58048 [9, 19, 28, 37, 46, 55] [9, 19, 29, 39, 49, 59]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 7384 52 58048 [9, 19, 28, 37, 46, 55] [9, 19, 29, 39, 49, 59] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_10_0 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^10 ≤ 4*m) (hmax : m ≤ 12*(10+3)^2+110*2^10)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 10) (hK : Level b (a-b) delta 2 19)
    (hcert : cell_10_0.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [10, 19, 28, 37, 46] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [10, 19, 29, 39, 49] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((55-1:ℕ):ℤ)+delta < ((5+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 55 5 114668 [10, 19, 28, 37, 46] [10, 19, 29, 39, 49]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 14583 55 114668 [10, 19, 28, 37, 46] [10, 19, 29, 39, 49] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_10_1 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^10 ≤ 4*m) (hmax : m ≤ 12*(10+3)^2+110*2^10)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 10) (hK : Level b (a-b) delta 2 20)
    (hcert : cell_10_1.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [10, 20, 29, 39, 48] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [10, 20, 31, 41, 52] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((55-1:ℕ):ℤ)+delta < ((5+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 55 5 114668 [10, 20, 29, 39, 48] [10, 20, 31, 41, 52]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 14596 55 114668 [10, 20, 29, 39, 48] [10, 20, 31, 41, 52] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_10_2 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^10 ≤ 4*m) (hmax : m ≤ 12*(10+3)^2+110*2^10)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 10) (hK : Level b (a-b) delta 2 21)
    (hcert : cell_10_2.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [10, 21, 31, 41, 51] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [10, 21, 32, 43, 54] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((55-1:ℕ):ℤ)+delta < ((5+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 55 5 114668 [10, 21, 31, 41, 51] [10, 21, 32, 43, 54]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 14603 55 114668 [10, 21, 31, 41, 51] [10, 21, 32, 43, 54] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_11_0 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^11 ≤ 4*m) (hmax : m ≤ 12*(11+3)^2+110*2^11)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 11) (hK : Level b (a-b) delta 2 21)
    (hcert : cell_11_0.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [11, 21, 31, 41, 51] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [11, 21, 32, 43, 54] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((58-1:ℕ):ℤ)+delta < ((5+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 58 5 227632 [11, 21, 31, 41, 51] [11, 21, 32, 43, 54]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 28973 58 227632 [11, 21, 31, 41, 51] [11, 21, 32, 43, 54] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_11_1 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^11 ≤ 4*m) (hmax : m ≤ 12*(11+3)^2+110*2^11)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 11) (hK : Level b (a-b) delta 2 22)
    (hcert : cell_11_1.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [11, 22, 32, 43, 53] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [11, 22, 34, 45, 57] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((58-1:ℕ):ℤ)+delta < ((5+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 58 5 227632 [11, 22, 32, 43, 53] [11, 22, 34, 45, 57]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 28987 58 227632 [11, 22, 32, 43, 53] [11, 22, 34, 45, 57] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_11_2 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^11 ≤ 4*m) (hmax : m ≤ 12*(11+3)^2+110*2^11)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 11) (hK : Level b (a-b) delta 2 23)
    (hcert : cell_11_2.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [11, 23, 34, 45, 56] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [11, 23, 35, 47, 59] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((58-1:ℕ):ℤ)+delta < ((5+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 58 5 227632 [11, 23, 34, 45, 56] [11, 23, 35, 47, 59]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 28994 58 227632 [11, 23, 34, 45, 56] [11, 23, 35, 47, 59] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_12_0 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^12 ≤ 4*m) (hmax : m ≤ 12*(12+3)^2+110*2^12)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 12) (hK : Level b (a-b) delta 2 23)
    (hcert : cell_12_0.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [12, 23, 34, 45, 56] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [12, 23, 35, 47, 59] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((61-1:ℕ):ℤ)+delta < ((5+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 61 5 453260 [12, 23, 34, 45, 56] [12, 23, 35, 47, 59]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 57705 61 453260 [12, 23, 34, 45, 56] [12, 23, 35, 47, 59] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_12_1 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^12 ≤ 4*m) (hmax : m ≤ 12*(12+3)^2+110*2^12)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 12) (hK : Level b (a-b) delta 2 24)
    (hcert : cell_12_1.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [12, 24, 35, 47, 58] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [12, 24, 37, 49, 62] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((61-1:ℕ):ℤ)+delta < ((5+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 61 5 453260 [12, 24, 35, 47, 58] [12, 24, 37, 49, 62]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 57718 61 453260 [12, 24, 35, 47, 58] [12, 24, 37, 49, 62] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_12_2 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^12 ≤ 4*m) (hmax : m ≤ 12*(12+3)^2+110*2^12)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 12) (hK : Level b (a-b) delta 2 25)
    (hcert : cell_12_2.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [12, 25, 37, 49, 61] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [12, 25, 38, 51, 64] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((61-1:ℕ):ℤ)+delta < ((5+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 61 5 453260 [12, 25, 37, 49, 61] [12, 25, 38, 51, 64]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 57725 61 453260 [12, 25, 37, 49, 61] [12, 25, 38, 51, 64] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_13_0 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^13 ≤ 4*m) (hmax : m ≤ 12*(13+3)^2+110*2^13)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 13) (hK : Level b (a-b) delta 2 25)
    (hcert : cell_13_0.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [13, 25, 37, 49, 61] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [13, 25, 38, 51, 64] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((64-1:ℕ):ℤ)+delta < ((5+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 64 5 904192 [13, 25, 37, 49, 61] [13, 25, 38, 51, 64]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 115112 64 904192 [13, 25, 37, 49, 61] [13, 25, 38, 51, 64] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_13_1 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^13 ≤ 4*m) (hmax : m ≤ 12*(13+3)^2+110*2^13)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 13) (hK : Level b (a-b) delta 2 26)
    (hcert : cell_13_1.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [13, 26, 38, 51, 63] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [13, 26, 40, 53, 67] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((64-1:ℕ):ℤ)+delta < ((5+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 64 5 904192 [13, 26, 38, 51, 63] [13, 26, 40, 53, 67]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 115126 64 904192 [13, 26, 38, 51, 63] [13, 26, 40, 53, 67] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_13_2 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^13 ≤ 4*m) (hmax : m ≤ 12*(13+3)^2+110*2^13)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 13) (hK : Level b (a-b) delta 2 27)
    (hcert : cell_13_2.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [13, 27, 40, 53, 66] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [13, 27, 41, 55, 69] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((64-1:ℕ):ℤ)+delta < ((5+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 64 5 904192 [13, 27, 40, 53, 66] [13, 27, 41, 55, 69]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 115133 64 904192 [13, 27, 40, 53, 66] [13, 27, 41, 55, 69] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_14_0 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^14 ≤ 4*m) (hmax : m ≤ 12*(14+3)^2+110*2^14)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 14) (hK : Level b (a-b) delta 2 27)
    (hcert : cell_14_0.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [14, 27, 40, 53, 66] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [14, 27, 41, 55, 69] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((67-1:ℕ):ℤ)+delta < ((5+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 67 5 1805708 [14, 27, 40, 53, 66] [14, 27, 41, 55, 69]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 229868 67 1805708 [14, 27, 40, 53, 66] [14, 27, 41, 55, 69] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_14_1 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^14 ≤ 4*m) (hmax : m ≤ 12*(14+3)^2+110*2^14)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 14) (hK : Level b (a-b) delta 2 28)
    (hcert : cell_14_1.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [14, 28, 41, 55, 68] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [14, 28, 43, 57, 72] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((67-1:ℕ):ℤ)+delta < ((5+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 67 5 1805708 [14, 28, 41, 55, 68] [14, 28, 43, 57, 72]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 229882 67 1805708 [14, 28, 41, 55, 68] [14, 28, 43, 57, 72] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_14_2 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^14 ≤ 4*m) (hmax : m ≤ 12*(14+3)^2+110*2^14)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 14) (hK : Level b (a-b) delta 2 29)
    (hcert : cell_14_2.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [14, 29, 43, 57, 71] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [14, 29, 44, 59, 74] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((67-1:ℕ):ℤ)+delta < ((5+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 67 5 1805708 [14, 29, 43, 57, 71] [14, 29, 44, 59, 74]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 229889 67 1805708 [14, 29, 43, 57, 71] [14, 29, 44, 59, 74] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_15_0 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^15 ≤ 4*m) (hmax : m ≤ 12*(15+3)^2+110*2^15)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 15) (hK : Level b (a-b) delta 2 29)
    (hcert : cell_15_0.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [15, 29, 43, 57] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [15, 29, 44, 59] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((70-1:ℕ):ℤ)+delta < ((4+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 70 4 3608368 [15, 29, 43, 57] [15, 29, 44, 59]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 459317 70 3608368 [15, 29, 43, 57] [15, 29, 44, 59] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_15_1 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^15 ≤ 4*m) (hmax : m ≤ 12*(15+3)^2+110*2^15)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 15) (hK : Level b (a-b) delta 2 30)
    (hcert : cell_15_1.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [15, 30, 44, 59] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [15, 30, 46, 61] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((70-1:ℕ):ℤ)+delta < ((4+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 70 4 3608368 [15, 30, 44, 59] [15, 30, 46, 61]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 459331 70 3608368 [15, 30, 44, 59] [15, 30, 46, 61] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_15_2 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^15 ≤ 4*m) (hmax : m ≤ 12*(15+3)^2+110*2^15)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 15) (hK : Level b (a-b) delta 2 31)
    (hcert : cell_15_2.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [15, 31, 46, 61] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [15, 31, 47, 63] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((70-1:ℕ):ℤ)+delta < ((4+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 70 4 3608368 [15, 31, 46, 61] [15, 31, 47, 63]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 459338 70 3608368 [15, 31, 46, 61] [15, 31, 47, 63] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_16_0 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^16 ≤ 4*m) (hmax : m ≤ 12*(16+3)^2+110*2^16)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 16) (hK : Level b (a-b) delta 2 31)
    (hcert : cell_16_0.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [16, 31, 46, 61] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [16, 31, 47, 63] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((73-1:ℕ):ℤ)+delta < ((4+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 73 4 7213292 [16, 31, 46, 61] [16, 31, 47, 63]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 918146 73 7213292 [16, 31, 46, 61] [16, 31, 47, 63] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_16_1 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^16 ≤ 4*m) (hmax : m ≤ 12*(16+3)^2+110*2^16)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 16) (hK : Level b (a-b) delta 2 32)
    (hcert : cell_16_1.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [16, 32, 47, 63] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [16, 32, 49, 65] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((73-1:ℕ):ℤ)+delta < ((4+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 73 4 7213292 [16, 32, 47, 63] [16, 32, 49, 65]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 918160 73 7213292 [16, 32, 47, 63] [16, 32, 49, 65] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_16_2 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^16 ≤ 4*m) (hmax : m ≤ 12*(16+3)^2+110*2^16)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 16) (hK : Level b (a-b) delta 2 33)
    (hcert : cell_16_2.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [16, 33, 49, 65] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [16, 33, 50, 67] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((73-1:ℕ):ℤ)+delta < ((4+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 73 4 7213292 [16, 33, 49, 65] [16, 33, 50, 67]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 918167 73 7213292 [16, 33, 49, 65] [16, 33, 50, 67] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_17_0 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^17 ≤ 4*m) (hmax : m ≤ 12*(17+3)^2+110*2^17)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 17) (hK : Level b (a-b) delta 2 33)
    (hcert : cell_17_0.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [17, 33, 49, 65] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [17, 33, 50, 67] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((76-1:ℕ):ℤ)+delta < ((4+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 76 4 14422720 [17, 33, 49, 65] [17, 33, 50, 67]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 1835732 76 14422720 [17, 33, 49, 65] [17, 33, 50, 67] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_17_1 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^17 ≤ 4*m) (hmax : m ≤ 12*(17+3)^2+110*2^17)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 17) (hK : Level b (a-b) delta 2 34)
    (hcert : cell_17_1.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [17, 34, 50, 67] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [17, 34, 52, 69] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((76-1:ℕ):ℤ)+delta < ((4+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 76 4 14422720 [17, 34, 50, 67] [17, 34, 52, 69]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 1835746 76 14422720 [17, 34, 50, 67] [17, 34, 52, 69] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_17_2 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^17 ≤ 4*m) (hmax : m ≤ 12*(17+3)^2+110*2^17)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 17) (hK : Level b (a-b) delta 2 35)
    (hcert : cell_17_2.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [17, 35, 52, 69] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [17, 35, 53, 71] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((76-1:ℕ):ℤ)+delta < ((4+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 76 4 14422720 [17, 35, 52, 69] [17, 35, 53, 71]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 1835753 76 14422720 [17, 35, 52, 69] [17, 35, 53, 71] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_18_0 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^18 ≤ 4*m) (hmax : m ≤ 12*(18+3)^2+110*2^18)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 18) (hK : Level b (a-b) delta 2 35)
    (hcert : cell_18_0.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [18, 35, 52, 69] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [18, 35, 53, 71] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((79-1:ℕ):ℤ)+delta < ((4+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 79 4 28841132 [18, 35, 52, 69] [18, 35, 53, 71]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 3670826 79 28841132 [18, 35, 52, 69] [18, 35, 53, 71] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_18_1 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^18 ≤ 4*m) (hmax : m ≤ 12*(18+3)^2+110*2^18)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 18) (hK : Level b (a-b) delta 2 36)
    (hcert : cell_18_1.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [18, 36, 53, 71] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [18, 36, 55, 73] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((79-1:ℕ):ℤ)+delta < ((4+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 79 4 28841132 [18, 36, 53, 71] [18, 36, 55, 73]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 3670840 79 28841132 [18, 36, 53, 71] [18, 36, 55, 73] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_18_2 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^18 ≤ 4*m) (hmax : m ≤ 12*(18+3)^2+110*2^18)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 18) (hK : Level b (a-b) delta 2 37)
    (hcert : cell_18_2.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [18, 37, 55, 73] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [18, 37, 56, 75] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((79-1:ℕ):ℤ)+delta < ((4+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 79 4 28841132 [18, 37, 55, 73] [18, 37, 56, 75]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 3670847 79 28841132 [18, 37, 55, 73] [18, 37, 56, 75] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_19_0 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^19 ≤ 4*m) (hmax : m ≤ 12*(19+3)^2+110*2^19)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 19) (hK : Level b (a-b) delta 2 37)
    (hcert : cell_19_0.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [19, 37, 55, 73] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [19, 37, 56, 75] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((82-1:ℕ):ℤ)+delta < ((4+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 82 4 57677488 [19, 37, 55, 73] [19, 37, 56, 75]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 7340932 82 57677488 [19, 37, 55, 73] [19, 37, 56, 75] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_19_1 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^19 ≤ 4*m) (hmax : m ≤ 12*(19+3)^2+110*2^19)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 19) (hK : Level b (a-b) delta 2 38)
    (hcert : cell_19_1.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [19, 38, 56, 75] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [19, 38, 58, 77] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((82-1:ℕ):ℤ)+delta < ((4+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 82 4 57677488 [19, 38, 56, 75] [19, 38, 58, 77]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 7340946 82 57677488 [19, 38, 56, 75] [19, 38, 58, 77] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

set_option maxHeartbeats 1000000 in
abbrev excludes_19_2 (m : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^19 ≤ 4*m) (hmax : m ≤ 12*(19+3)^2+110*2^19)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b)
    (hJ : Level b (a-b) delta 1 19) (hK : Level b (a-b) delta 2 39)
    (hcert : cell_19_2.Certified) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have hJlo := hJ.2.1
  have hJhi := hJ.2.2
  have hKlo := hK.2.1
  have hKhi := hK.2.2
  have hbl : BelowLevels b (a-b) delta 0 [19, 39, 58, 77] := by
    clear hcert
    simp only [BelowLevels]
    repeat' constructor
    all_goals omega
  have habv : AboveLevels b (a-b) delta 0 [19, 39, 59, 79] := by
    clear hcert
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hend : (a-b)*((82-1:ℕ):ℤ)+delta < ((4+1:ℕ):ℤ)*b := by
    clear hcert
    omega
  have hbr := profile_cut_brackets m 82 4 57677488 [19, 39, 58, 77] [19, 39, 59, 79]
    hm (by omega) (by omega) (by decide) (by decide) a b delta hb hab ha hd hdu hend hbl habv
  apply finite_certificate_dyadic m 7340953 82 57677488 [19, 39, 58, 77] [19, 39, 59, 79] hm
    (by decide) (by decide) (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    (by decide) (by decide) hcert.1 hcert.2 _ hbr.1 hbr.2

end PascalFinite


namespace PascalFinite
open PascalTaylor DeepPascal PascalLevels OddCut

set_option maxHeartbeats 2000000 in
abbrev finite_cover (hcert : AllCertified) (m J : ℕ) (hm : 150 ≤ m)
    (hJlo : 4 ≤ J) (hJhi : J ≤ 19)
    (hmin : 3*2^J ≤ 4*m) (hmax : m ≤ 12*(J+3)^2+110*2^J)
    (a b delta : ℤ) (hb : 0 < b) (hab : b < a) (ha : a < 2*b)
    (hd : 0 ≤ delta) (hdu : delta < a-b) (hB : 2*(a-b) < b)
    (hJ : Level b (a-b) delta 1 J) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  obtain ⟨K,hK⟩ := exists_level b (a-b) delta (by omega) hd hdu hB 2 (by decide)
  have hKr := second_level b (a-b) delta (by omega) hd hdu hB J K hJ hK
  have hJl := hJ.2.1
  have hJu := hJ.2.2
  have hKl := hK.2.1
  have hKu := hK.2.2
  have hJs : J=4 ∨ J=5 ∨ J=6 ∨ J=7 ∨ J=8 ∨ J=9 ∨ J=10 ∨ J=11 ∨ J=12 ∨ J=13 ∨ J=14 ∨ J=15 ∨ J=16 ∨ J=17 ∨ J=18 ∨ J=19 := by
    clear hcert
    omega
  rcases hJs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hKs : K=7 ∨ K=8 ∨ K=9 := by omega
    rcases hKs with rfl|rfl|rfl
    · exact excludes_4_0 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_4_0 (List.Mem.head _))
    · norm_num only [Nat.cast_ofNat, Int.cast_ofNat, one_mul, zero_mul, mul_zero, neg_zero] at hJl hJu hKl hKu
      by_cases ht : 3*b ≤ (a-b)*11+delta
      · have htl : (a-b)*10+delta < 3*b := by linarith only [hJl,hJu,hKl,hKu,hd,hdu]
        exact excludes_4_1 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK htl ht (hcert cell_4_1 (List.Mem.tail _ (List.Mem.head _)))
      · by_cases ht2 : 3*b ≤ (a-b)*12+delta
        · have htl : (a-b)*11+delta < 3*b := by omega
          exact excludes_4_2 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK htl ht2 (hcert cell_4_2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
        · have htl : (a-b)*12+delta < 3*b := by omega
          have htu : 3*b ≤ (a-b)*13+delta := by linarith only [hJl,hJu,hKl,hKu,hd,hdu]
          exact excludes_4_3 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK htl htu (hcert cell_4_3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    · exact excludes_4_4 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_4_4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  · have hKs : K=9 ∨ K=10 ∨ K=11 := by omega
    rcases hKs with rfl|rfl|rfl
    · exact excludes_5_0 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_5_0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
    · exact excludes_5_1 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_5_1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
    · exact excludes_5_2 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_5_2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
  · have hKs : K=11 ∨ K=12 ∨ K=13 := by omega
    rcases hKs with rfl|rfl|rfl
    · exact excludes_6_0 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_6_0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))
    · exact excludes_6_1 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_6_1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))
    · exact excludes_6_2 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_6_2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))
  · have hKs : K=13 ∨ K=14 ∨ K=15 := by omega
    rcases hKs with rfl|rfl|rfl
    · exact excludes_7_0 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_7_0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))
    · exact excludes_7_1 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_7_1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))
    · exact excludes_7_2 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_7_2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))
  · have hKs : K=15 ∨ K=16 ∨ K=17 := by omega
    rcases hKs with rfl|rfl|rfl
    · exact excludes_8_0 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_8_0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))
    · exact excludes_8_1 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_8_1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))
    · exact excludes_8_2 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_8_2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))
  · have hKs : K=17 ∨ K=18 ∨ K=19 := by omega
    rcases hKs with rfl|rfl|rfl
    · exact excludes_9_0 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_9_0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))
    · exact excludes_9_1 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_9_1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))
    · exact excludes_9_2 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_9_2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))
  · have hKs : K=19 ∨ K=20 ∨ K=21 := by omega
    rcases hKs with rfl|rfl|rfl
    · exact excludes_10_0 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_10_0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))
    · exact excludes_10_1 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_10_1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))
    · exact excludes_10_2 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_10_2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))
  · have hKs : K=21 ∨ K=22 ∨ K=23 := by omega
    rcases hKs with rfl|rfl|rfl
    · exact excludes_11_0 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_11_0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))
    · exact excludes_11_1 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_11_1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))
    · exact excludes_11_2 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_11_2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))
  · have hKs : K=23 ∨ K=24 ∨ K=25 := by omega
    rcases hKs with rfl|rfl|rfl
    · exact excludes_12_0 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_12_0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))
    · exact excludes_12_1 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_12_1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))
    · exact excludes_12_2 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_12_2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))
  · have hKs : K=25 ∨ K=26 ∨ K=27 := by omega
    rcases hKs with rfl|rfl|rfl
    · exact excludes_13_0 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_13_0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))
    · exact excludes_13_1 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_13_1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))
    · exact excludes_13_2 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_13_2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))
  · have hKs : K=27 ∨ K=28 ∨ K=29 := by omega
    rcases hKs with rfl|rfl|rfl
    · exact excludes_14_0 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_14_0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))))
    · exact excludes_14_1 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_14_1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))))
    · exact excludes_14_2 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_14_2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))))))
  · have hKs : K=29 ∨ K=30 ∨ K=31 := by omega
    rcases hKs with rfl|rfl|rfl
    · exact excludes_15_0 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_15_0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))))))
    · exact excludes_15_1 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_15_1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))))))))
    · exact excludes_15_2 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_15_2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))))))))
  · have hKs : K=31 ∨ K=32 ∨ K=33 := by omega
    rcases hKs with rfl|rfl|rfl
    · exact excludes_16_0 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_16_0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))))))))))
    · exact excludes_16_1 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_16_1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))))))))))
    · exact excludes_16_2 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_16_2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))))))))))))
  · have hKs : K=33 ∨ K=34 ∨ K=35 := by omega
    rcases hKs with rfl|rfl|rfl
    · exact excludes_17_0 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_17_0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))))))))))))
    · exact excludes_17_1 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_17_1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))))))))))))))
    · exact excludes_17_2 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_17_2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))))))))))))))
  · have hKs : K=35 ∨ K=36 ∨ K=37 := by omega
    rcases hKs with rfl|rfl|rfl
    · exact excludes_18_0 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_18_0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))))))))))))))))
    · exact excludes_18_1 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_18_1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))))))))))))))))
    · exact excludes_18_2 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_18_2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))))))))))))))))))
  · have hKs : K=37 ∨ K=38 ∨ K=39 := by omega
    rcases hKs with rfl|rfl|rfl
    · exact excludes_19_0 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_19_0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))))))))))))))))))
    · exact excludes_19_1 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_19_1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))))))))))))))))))))
    · exact excludes_19_2 m hm hmin hmax a b delta hb hab ha hd hdu hJ hK (hcert cell_19_2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))))))))))))))))))))

end PascalFinite




namespace OddCut
open DeepPascal OddLow OddBaseline PascalTaylor PascalLevels PascalFinite Finset

set_option maxHeartbeats 1000000 in
abbrev cut_ne_zero (hcert : AllCertified) (hsmall : 0 < PascalDyadic.lowerBare 150 37 [3]-6*37*(1/2:ℚ)^37)
    (m : ℕ) (hm : 150 ≤ m) (a b d : ℤ) (hb : 0 < b) (hab : b < a) (hband : 2*a < 3*b) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ d) ≠ 0 := by
  intro hz
  have ha : a < 2*b := by omega
  by_cases hlo : d < a*(2*(m:ℤ))+b*m
  · exact (ne_of_lt (base_below m hm a b d hb hab ha hlo)) hz
  by_cases hhi : a*(2*(m:ℤ)+1)+b*((m:ℤ)-1) ≤ d
  · exact (ne_of_gt (last_above m hm a b d hb hab hhi)) hz
  let delta := d-(a*(2*(m:ℤ))+b*m)
  have hd : 0 ≤ delta := by dsimp [delta]; omega
  have hdu : delta < a-b := by
    have hlt : d < a*(2*(m:ℤ)+1)+b*((m:ℤ)-1) := lt_of_not_ge hhi
    dsimp [delta]
    nlinarith only [hlt]
  have hB : 2*(a-b) < b := by omega
  have he : d=a*(2*(m:ℤ))+b*m+delta := by dsimp [delta]; ring
  have hz' : gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta)=0 := by
    simpa only [←he] using hz
  obtain ⟨J,hJ⟩ := exists_level b (a-b) delta (by omega) hd hdu hB 1 (by decide)
  have hbalance : excess m+∑ j ∈ range (2*m+1),actualExtra m b (a-b) delta j=0 := by
    rw [←gap_decomposition m (by omega) a b delta hb hab ha hd hdu]
    exact hz'
  have hmin := balance_size_lower m J hm b (a-b) delta (by omega) hd hdu hB hJ hbalance
  have hmax := balance_size_upper m J hm b (a-b) delta hJ hbalance
  by_cases hJs : J ≤ 3
  · exact (ne_of_gt (small_level_dyadic hsmall m J hm hJs a b delta hb hab ha hd hdu hJ)) hz'
  by_cases hJf : J ≤ 19
  · exact finite_cover hcert m J hm (by omega) hJf hmin hmax a b delta hb hab ha hd hdu hB hJ hz'
  obtain ⟨K,hK⟩ := exists_level b (a-b) delta (by omega) hd hdu hB 2 (by decide)
  exact large_level m J K hm (by omega) hmin hmax a b delta hb hab ha hd hdu hB hJ hK hz'

set_option maxHeartbeats 300000 in
abbrev no_bisect (hcert : AllCertified) (hsmall : 0 < PascalDyadic.lowerBare 150 37 [3]-6*37*(1/2:ℚ)^37)
    (m : ℕ) (hm : 150 ≤ m) (a b d : ℤ) (hb : 0 < b) (hab : b < a) (hband : 2*a < 3*b) :
    (∑ p ∈ (triangle (2*m+1)).filter (fun p => d < a*(p.1:ℤ)+b*p.2),p.1.choose p.2) ≠
      ∑ p ∈ (triangle (2*m+1)).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d),p.1.choose p.2 := by
  intro h
  exact cut_ne_zero hcert hsmall m hm a b d hb hab hband
    (balanced_gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2) d h)

end OddCut


namespace PascalFinite
open PascalDyadic

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev small_positive : 0 < lowerBare 150 37 [3]-6*37*(1/2:ℚ)^37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_4_0 : cell_4_0.Certified := by
  unfold Cell.Certified cell_4_0
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_4_1 : cell_4_1.Certified := by
  unfold Cell.Certified cell_4_1
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_4_2 : cell_4_2.Certified := by
  unfold Cell.Certified cell_4_2
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_4_3 : cell_4_3.Certified := by
  unfold Cell.Certified cell_4_3
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_4_4 : cell_4_4.Certified := by
  unfold Cell.Certified cell_4_4
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_5_0 : cell_5_0.Certified := by
  unfold Cell.Certified cell_5_0
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_5_1 : cell_5_1.Certified := by
  unfold Cell.Certified cell_5_1
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_5_2 : cell_5_2.Certified := by
  unfold Cell.Certified cell_5_2
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_6_0 : cell_6_0.Certified := by
  unfold Cell.Certified cell_6_0
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_6_1 : cell_6_1.Certified := by
  unfold Cell.Certified cell_6_1
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_6_2 : cell_6_2.Certified := by
  unfold Cell.Certified cell_6_2
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_7_0 : cell_7_0.Certified := by
  unfold Cell.Certified cell_7_0
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_7_1 : cell_7_1.Certified := by
  unfold Cell.Certified cell_7_1
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_7_2 : cell_7_2.Certified := by
  unfold Cell.Certified cell_7_2
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_8_0 : cell_8_0.Certified := by
  unfold Cell.Certified cell_8_0
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_8_1 : cell_8_1.Certified := by
  unfold Cell.Certified cell_8_1
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_8_2 : cell_8_2.Certified := by
  unfold Cell.Certified cell_8_2
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_9_0 : cell_9_0.Certified := by
  unfold Cell.Certified cell_9_0
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_9_1 : cell_9_1.Certified := by
  unfold Cell.Certified cell_9_1
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_9_2 : cell_9_2.Certified := by
  unfold Cell.Certified cell_9_2
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_10_0 : cell_10_0.Certified := by
  unfold Cell.Certified cell_10_0
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_10_1 : cell_10_1.Certified := by
  unfold Cell.Certified cell_10_1
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_10_2 : cell_10_2.Certified := by
  unfold Cell.Certified cell_10_2
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_11_0 : cell_11_0.Certified := by
  unfold Cell.Certified cell_11_0
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_11_1 : cell_11_1.Certified := by
  unfold Cell.Certified cell_11_1
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_11_2 : cell_11_2.Certified := by
  unfold Cell.Certified cell_11_2
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_12_0 : cell_12_0.Certified := by
  unfold Cell.Certified cell_12_0
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_12_1 : cell_12_1.Certified := by
  unfold Cell.Certified cell_12_1
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_12_2 : cell_12_2.Certified := by
  unfold Cell.Certified cell_12_2
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_13_0 : cell_13_0.Certified := by
  unfold Cell.Certified cell_13_0
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_13_1 : cell_13_1.Certified := by
  unfold Cell.Certified cell_13_1
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_13_2 : cell_13_2.Certified := by
  unfold Cell.Certified cell_13_2
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_14_0 : cell_14_0.Certified := by
  unfold Cell.Certified cell_14_0
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_14_1 : cell_14_1.Certified := by
  unfold Cell.Certified cell_14_1
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_14_2 : cell_14_2.Certified := by
  unfold Cell.Certified cell_14_2
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_15_0 : cell_15_0.Certified := by
  unfold Cell.Certified cell_15_0
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_15_1 : cell_15_1.Certified := by
  unfold Cell.Certified cell_15_1
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_15_2 : cell_15_2.Certified := by
  unfold Cell.Certified cell_15_2
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_16_0 : cell_16_0.Certified := by
  unfold Cell.Certified cell_16_0
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_16_1 : cell_16_1.Certified := by
  unfold Cell.Certified cell_16_1
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_16_2 : cell_16_2.Certified := by
  unfold Cell.Certified cell_16_2
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_17_0 : cell_17_0.Certified := by
  unfold Cell.Certified cell_17_0
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_17_1 : cell_17_1.Certified := by
  unfold Cell.Certified cell_17_1
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_17_2 : cell_17_2.Certified := by
  unfold Cell.Certified cell_17_2
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_18_0 : cell_18_0.Certified := by
  unfold Cell.Certified cell_18_0
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_18_1 : cell_18_1.Certified := by
  unfold Cell.Certified cell_18_1
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_18_2 : cell_18_2.Certified := by
  unfold Cell.Certified cell_18_2
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_19_0 : cell_19_0.Certified := by
  unfold Cell.Certified cell_19_0
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_19_1 : cell_19_1.Certified := by
  unfold Cell.Certified cell_19_1
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev cert_19_2 : cell_19_2.Certified := by
  unfold Cell.Certified cell_19_2
  decide +kernel

end PascalFinite


namespace PascalFinite
abbrev all_certified : AllCertified := by
  intro c hc
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_4_0
  · exact cert_4_1
  · exact cert_4_2
  · exact cert_4_3
  · exact cert_4_4
  · exact cert_5_0
  · exact cert_5_1
  · exact cert_5_2
  · exact cert_6_0
  · exact cert_6_1
  · exact cert_6_2
  · exact cert_7_0
  · exact cert_7_1
  · exact cert_7_2
  · exact cert_8_0
  · exact cert_8_1
  · exact cert_8_2
  · exact cert_9_0
  · exact cert_9_1
  · exact cert_9_2
  · exact cert_10_0
  · exact cert_10_1
  · exact cert_10_2
  · exact cert_11_0
  · exact cert_11_1
  · exact cert_11_2
  · exact cert_12_0
  · exact cert_12_1
  · exact cert_12_2
  · exact cert_13_0
  · exact cert_13_1
  · exact cert_13_2
  · exact cert_14_0
  · exact cert_14_1
  · exact cert_14_2
  · exact cert_15_0
  · exact cert_15_1
  · exact cert_15_2
  · exact cert_16_0
  · exact cert_16_1
  · exact cert_16_2
  · exact cert_17_0
  · exact cert_17_1
  · exact cert_17_2
  · exact cert_18_0
  · exact cert_18_1
  · exact cert_18_2
  · exact cert_19_0
  · exact cert_19_1
  · exact cert_19_2

end PascalFinite

set_option maxHeartbeats 300000 in
abbrev OddCut.checked_no_bisect (m : ℕ) (hm : 150 ≤ m) (a b d : ℤ)
    (hb : 0 < b) (hab : b < a) (hband : 2*a < 3*b) :
    (∑ p ∈ (DeepPascal.triangle (2*m+1)).filter (fun p => d < a*(p.1:ℤ)+b*p.2),p.1.choose p.2) ≠
      ∑ p ∈ (DeepPascal.triangle (2*m+1)).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d),p.1.choose p.2 :=
  OddCut.no_bisect PascalFinite.all_certified PascalFinite.small_positive m hm a b d hb hab hband

theorem OMA.solution : OMA.R_mse_4815847_R1_H2_R2_H2_R1.H1 := by
  intro n hn hp a b d ha hb h_a h_b h_d h_neq h_gt h_quad h_z hband
  clear ha h_a h_b h_d h_neq h_quad h_z
  obtain ⟨m,he⟩ : ∃ m : ℕ, n=2*m+1 := ⟨n/2,by omega⟩
  subst n
  have hm : 150 ≤ m := by omega
  simpa only [DeepPascal.triangle,OMA.S_mse_4815847.entries] using
    OddCut.checked_no_bisect m hm a b d hb h_gt hband
