import OMAReductions.R_oeis_a394957_R1
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset

/-!
# Short collisions in rows of Pascal's triangle

Source: https://oeis.org/A394957
Credit: @parton69 (Codex, gpt-6).
The parent reduction and the pair-count identity are by @PieLord757 (PR #45738).
The normalization and the use of span are in @SubLebOw's note #464829.
The three quadratic families were recorded by Felix Huber.

Products of successive binomial-coefficient ratios give small integer
polynomials. For balanced collisions of span at most six, sign comparisons
between adjacent integers leave exactly the three square families.
For short collisions whose inner indices lie closer to the left endpoint,
translated polynomials have a fixed sign or a small congruence obstruction.
The other short collisions satisfy thirteen equations. A common linear upper
bound and a checked sign certificate restrict the solutions of those equations.
-/

namespace PascalCollision

private def rising (x : ℤ) (d : ℕ) : ℤ := ∏ k ∈ range d, (x+k)

private def falling (x : ℤ) (d : ℕ) : ℤ := ∏ k ∈ range d, (x-k)

private theorem rising_add (x : ℤ) (a b : ℕ) :
    rising x (a+b) = rising x a * rising (x+a) b := by
  simp [rising, Finset.prod_range_add, add_assoc]

private theorem choose_scaled (n i r : ℕ) (h : i+r ≤ n) :
    (n.choose (i+r) : ℤ) * rising (i+1) r = (n.choose i : ℤ) * falling ((n:ℤ)-i) r := by
  induction r with
  | zero => simp [rising,falling]
  | succ r ih =>
    have hr : i+r ≤ n := by omega
    have he := Nat.choose_succ_right_eq n (i+r)
    have he' : (n.choose (i+(r+1)) : ℤ) * ((i:ℤ)+r+1) =
        (n.choose (i+r) : ℤ) * ((n:ℤ)-i-r) := by
      have hh : ((n-(i+r):ℕ):ℤ) = (n:ℤ)-i-r := by
        rw [Int.ofNat_sub hr, Nat.cast_add]; ring
      have hcast : ((n.choose (i+r+1)* (i+r+1) : ℕ):ℤ) = ((n.choose (i+r)*(n-(i+r)):ℕ):ℤ) := by exact_mod_cast he
      simpa only [Nat.cast_mul,Nat.cast_succ,Nat.cast_add,hh,add_assoc] using hcast
    unfold rising falling
    rw [prod_range_succ, prod_range_succ]
    calc
      _ = ((n.choose (i+(r+1)):ℤ)*((i:ℤ)+r+1))*rising (i+1) r := by
        simp only [rising]
        ring
      _ = ((n.choose (i+r):ℤ)*rising (i+1) r)*((n:ℤ)-i-r) := by rw [he']; ring
      _ = _ := by rw [ih hr]; simp only [falling]; ring

private def weight (n i d r : ℕ) : ℤ :=
  falling ((n:ℤ)-i) r * rising ((i:ℤ)+r+1) (d-r)

private theorem choose_weight {n i d r : ℕ} (h : i+d ≤ n) (hr : r ≤ d) :
    (n.choose (i+r):ℤ)*rising (i+1) d = (n.choose i : ℤ)*weight n i d r := by
  have hd : rising ((i:ℤ)+1) d = rising ((i:ℤ)+1) r * rising ((i:ℤ)+r+1) (d-r) := by
    conv_lhs => rw [← Nat.add_sub_of_le hr, rising_add]
    rw [add_right_comm (i:ℤ) 1 r]
  rw [hd, ← mul_assoc, choose_scaled n i r (by omega), weight, mul_assoc]

private theorem weight_collision {n i d a b : ℕ} (h : i+d ≤ n) (ha : a ≤ d) (hb : b ≤ d)
    (eq : n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+b)) :
    weight n i d 0 + weight n i d d - weight n i d a - weight n i d b = 0 := by
  have he : (n.choose i:ℤ) + (n.choose (i+d):ℤ) = (n.choose (i+a):ℤ) + (n.choose (i+b):ℤ) := by exact_mod_cast eq
  have hs := congrArg (fun z : ℤ => z*rising ((i:ℤ)+1) d) he
  have h0 := choose_weight h (Nat.zero_le d)
  simp only [Nat.add_zero] at h0
  simp only [add_mul] at hs
  rw [h0,choose_weight h le_rfl,choose_weight h ha,choose_weight h hb,← mul_add,← mul_add] at hs
  have hpos : (n.choose i : ℤ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show i ≤ n by omega)).ne'
  have he' := mul_left_cancel₀ hpos hs
  omega

private theorem cubic_order {A B C D x y : ℤ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    x^2 * (-A*y^3+B*y^2+C*y+D) ≤ y^2 * (-A*x^3+B*x^2+C*x+D) := by
  have hdiff : y^2 * (-A*x^3+B*x^2+C*x+D) - x^2 * (-A*y^3+B*y^2+C*y+D) =
      A*x^2*y^2*(y-x) + C*x*y*(y-x) + D*(y^2-x^2) := by ring
  have hy : 0 ≤ y := hx.trans hxy
  have hy2 : 0 ≤ y^2-x^2 := sub_nonneg.mpr (pow_le_pow_left₀ hx hxy 2)
  exact sub_nonneg.mp (hdiff.symm ▸ add_nonneg (add_nonneg (by positivity) (by positivity)) (mul_nonneg hD hy2))


private theorem cubic_bracket {A B C D x l : ℤ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : 0 < x) (hl : 0 ≤ l)
    (hleft : 0 < -A*l^3+B*l^2+C*l+D)
    (hright : -A*(l+1)^3+B*(l+1)^2+C*(l+1)+D < 0) :
    -A*x^3+B*x^2+C*x+D ≠ 0 := by
  intro he
  by_cases h : x ≤ l
  · have hb := cubic_order (B := B) hA hC hD hx.le h
    rw [he,mul_zero] at hb
    have := mul_pos (pow_pos hx 2) hleft
    omega
  · have hh : l+1 ≤ x := by omega
    have hb := cubic_order (B := B) hA hC hD (by omega : 0 ≤ l+1) hh
    rw [he,mul_zero] at hb
    have := mul_neg_of_pos_of_neg (pow_pos hx 2) hright
    omega

private theorem cubic_exclude_right {A B C D x r : ℤ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : 0 < x) (hr : 0 ≤ r) (hxr : r ≤ x)
    (hright : -A*r^3+B*r^2+C*r+D < 0) : -A*x^3+B*x^2+C*x+D ≠ 0 := by
  intro he
  have hb := cubic_order (B := B) hA hC hD hr hxr
  rw [he,mul_zero] at hb
  have := mul_neg_of_pos_of_neg (pow_pos hx 2) hright
  omega

private def p41 (n z : ℤ) := -3*n^3+(3*z^2-18)*n^2+(3*z^2-24)*n+z^4-10*z^2
private def p51 (n z : ℤ) := -n^3+(z^2-7)*n^2-(z^2+7)*n+z^4-16*z^2+15
private def p52 (n z : ℤ) := -3*n^3+(3*z^2-27)*n^2+(9*z^2-69)*n+z^4-4*z^2-45
private def p62 (n z : ℤ) := -n^3+(z^2-10)*n^2+(z^2-24)*n+z^4-16*z^2

private theorem p41_ne_zero {n z : ℤ} (hn : 400 < n) (hz : 4 ≤ z) : p41 n z ≠ 0 := by
  have hn0 : 0 < n := by omega
  have h4 : 16 ≤ z^2 := by nlinarith [mul_nonneg (show 0 ≤ z-4 by omega) (show 0 ≤ z+4 by omega)]
  have hC : 0 ≤ 3*z^2-24 := by omega
  have hD : 0 ≤ z^4-10*z^2 := by nlinarith [mul_nonneg (show 0 ≤ z^2-10 by omega) (sq_nonneg z)]
  let l := z^2-5
  have hl : 0 ≤ l := by dsimp [l]; omega
  have hr : -3*(l+1)^3+(3*z^2-18)*(l+1)^2+(3*z^2-24)*(l+1)+(z^4-10*z^2) < 0 := by
    have he : -3*(l+1)^3+(3*z^2-18)*(l+1)^2+(3*z^2-24)*(l+1)+(z^4-10*z^2) =
        -(2*z^2*(z^2-1)) := by dsimp [l]; ring
    rw [he]
    exact neg_neg_of_pos (mul_pos (by omega) (by omega))
  have hp : p41 n z = -3*n^3+(3*z^2-18)*n^2+(3*z^2-24)*n+(z^4-10*z^2) := by unfold p41; ring
  rw [hp]
  by_cases h5 : 5 ≤ z
  · have h25 : 25 ≤ z^2 := by nlinarith [mul_nonneg (show 0 ≤ z-5 by omega) (show 0 ≤ z+5 by omega)]
    have he : -3*l^3+(3*z^2-18)*l^2+(3*z^2-24)*l+(z^4-10*z^2) = z^2*(z^2-19)+45 := by dsimp [l]; ring
    have hpos : 0 < -3*l^3+(3*z^2-18)*l^2+(3*z^2-24)*l+(z^4-10*z^2) := by
      rw [he]
      have := mul_nonneg (sq_nonneg z) (show 0 ≤ z^2-19 by omega)
      omega
    exact cubic_bracket (by decide : 0 ≤ (3:ℤ)) hC hD hn0 hl hpos hr
  · have he : z = 4 := by omega
    have hln : l+1 ≤ n := by dsimp [l]; rw [he]; norm_num; omega
    exact cubic_exclude_right (by decide : 0 ≤ (3:ℤ)) hC hD hn0 (by omega) hln hr

private theorem p51_ne_zero {n z : ℤ} (hn : 400 < n) (hz : 5 ≤ z) : p51 n z ≠ 0 := by
  let w := z^2
  have hw : 25 ≤ w := by dsimp [w]; nlinarith [mul_nonneg (show 0 ≤ z-5 by omega) (show 0 ≤ z+5 by omega)]
  have hp : p51 n z = n^2*(w-7-n)-(w+7)*n+w^2-16*w+15 := by unfold p51 w; ring
  rw [hp]
  by_cases he : w-7 ≤ n
  · have he1 : n^2*(w-7-n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by omega)
    have he2 := mul_le_mul_of_nonneg_left he (show 0 ≤ w+7 by omega)
    have hnegative : -(w+7)*(w-7)+w^2-16*w+15 < 0 := by nlinarith
    linarith
  · have hz6 : 6 ≤ z := by
      by_contra! h
      have hz5 : z = 5 := by omega
      simp [w,hz5] at he
      omega
    have hw36 : 36 ≤ w := by dsimp [w]; nlinarith [mul_nonneg (show 0 ≤ z-6 by omega) (show 0 ≤ z+6 by omega)]
    have h0 := mul_nonneg (sq_nonneg n) (show 0 ≤ w-8-n by omega)
    have h1 := mul_nonneg (show 0 ≤ w-36 by omega) (show 0 ≤ 3*w+30 by omega)
    have he : 4*(n^2-(w+7)*n+w^2-16*w+15) = (2*n-w-7)^2+3*w^2-78*w+11 := by ring
    have h2 : 0 < 3*w^2-78*w+11 := by nlinarith
    have h3 : 0 < n^2-(w+7)*n+w^2-16*w+15 := by nlinarith [sq_nonneg (2*n-w-7)]
    linarith

private theorem p52_ne_zero {n z : ℤ} (hn : 400 < n) (hz : 5 ≤ z) : p52 n z ≠ 0 := by
  have h25 : 25 ≤ z^2 := by nlinarith [mul_nonneg (show 0 ≤ z-5 by omega) (show 0 ≤ z+5 by omega)]
  have hC : 0 ≤ 9*z^2-69 := by omega
  have hD : 0 ≤ z^4-4*z^2-45 := by nlinarith [mul_nonneg (show 0 ≤ z^2-25 by omega) (sq_nonneg z)]
  let l := z^2-6
  have hl : 0 ≤ l := by dsimp [l]; omega
  have he : p52 n z = -3*n^3+(3*z^2-27)*n^2+(9*z^2-69)*n+(z^4-4*z^2-45) := by unfold p52; ring
  rw [he]
  apply cubic_bracket (by decide : 0 ≤ (3:ℤ)) hC hD (by omega) hl
  · have he' : -3*l^3+(3*z^2-27)*l^2+(9*z^2-69)*l+(z^4-4*z^2-45) = z^2*(z^2-19)+45 := by dsimp [l]; ring
    rw [he']
    have := mul_nonneg (sq_nonneg z) (show 0 ≤ z^2-19 by omega)
    omega
  · have he' : -3*(l+1)^3+(3*z^2-27)*(l+1)^2+(9*z^2-69)*(l+1)+(z^4-4*z^2-45) =
        -(2*z^2*(z^2-1)) := by dsimp [l]; ring
    rw [he']
    exact neg_neg_of_pos (mul_pos (by omega) (by omega))

private theorem p62_ne_zero {n z : ℤ} (hn : 400 < n) (hz : 6 ≤ z) : p62 n z ≠ 0 := by
  have h36 : 36 ≤ z^2 := by nlinarith [mul_nonneg (show 0 ≤ z-6 by omega) (show 0 ≤ z+6 by omega)]
  have hC : 0 ≤ z^2-24 := by omega
  have hD : 0 ≤ z^4-16*z^2 := by nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ z^2-16 by omega)]
  let l := z^2-9
  have he : p62 n z = -1*n^3+(z^2-10)*n^2+(z^2-24)*n+(z^4-16*z^2) := by unfold p62; ring
  rw [he]
  apply cubic_bracket (l := l) (by decide : 0 ≤ (1:ℤ)) hC hD (by omega) (by dsimp [l]; omega)
  · have he' : -1*l^3+(z^2-10)*l^2+(z^2-24)*l+(z^4-16*z^2) = z^2*(z^2-31)+135 := by dsimp [l]; ring
    rw [he']
    have := mul_nonneg (sq_nonneg z) (show 0 ≤ z^2-31 by omega)
    omega
  · have he' : -1*(l+1)^3+(z^2-10)*(l+1)^2+(z^2-24)*(l+1)+(z^4-16*z^2) = -16*(z^2-4) := by dsimp [l]; ring
    rw [he']
    omega

private def p61 (n z : ℤ) :=
  -5*n^5+(5*z^2-50)*n^4-(10*z^2+100)*n^3+(10*z^4-240*z^2+200)*n^2+
    (15*z^4-380*z^2+480)*n+z^6-30*z^4+104*z^2

private theorem p61_ne_zero {n z : ℤ} (hn : 400 < n) (hz : 6 ≤ z) : p61 n z ≠ 0 := by
  let w := z^2
  have hw : 36 ≤ w := by dsimp [w]; nlinarith [mul_nonneg (show 0 ≤ z-6 by omega) (show 0 ≤ z+6 by omega)]
  let C := 15*w^2-380*w+480
  let D := w*(w^2-30*w+104)
  have hC : 0 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (show 0 ≤ w by omega) (show 0 ≤ 15*w-380 by omega)]
  have hD : 0 ≤ D := by
    dsimp [D]
    apply mul_nonneg (by omega)
    nlinarith [mul_nonneg (show 0 ≤ w by omega) (show 0 ≤ w-30 by omega)]
  let l := w-10
  have hl : 0 ≤ l := by dsimp [l]; omega
  let R := fun x : ℤ => -(10*w+100)*x^3+(10*w^2-240*w+200)*x^2+C*x+D
  have he : p61 n z = 5*n^4*(l-n)+R n := by unfold p61 R C D l w; ring
  intro hzero
  rw [he] at hzero
  by_cases hn' : l ≤ n
  · have hR : R l < 0 := by
      have he' : R l = -(32*(w-9)*(7*w^2-107*w+400)) := by unfold R C D l; ring
      rw [he']
      apply neg_neg_of_pos
      have hB := mul_nonneg (show 0 ≤ w by omega) (show 0 ≤ 7*w-107 by omega)
      exact mul_pos (by omega) (by nlinarith)
    have hb : n^4*(l-n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    have hRn : 0 ≤ R n := by linarith
    have hb' : (l:ℤ)^2 * R n ≤ n^2 * R l :=
      cubic_order (B := 10*w^2-240*w+200) (by omega) hC hD hl hn'
    have hb0 := mul_nonneg (sq_nonneg l) hRn
    have hb1 := mul_neg_of_pos_of_neg (pow_pos (show 0 < n by omega) 2) hR
    linarith
  · have hnL : 0 ≤ l-n-1 := by omega
    have hw' : 69 ≤ w := by dsimp [l] at hnL; omega
    let Q := 5*n^2-(10*w+100)*n+10*w^2-240*w+200
    have hcomplete : 20*Q = (10*n-10*w-100)^2 + (100*w^2-6800*w-6000) := by unfold Q; ring
    have hpoly : 0 < 100*w^2-6800*w-6000 := by
      nlinarith [mul_nonneg (show 0 ≤ w-69 by omega) (show 0 ≤ 100*w+100 by omega)]
    have hQ : 0 < Q := by nlinarith [sq_nonneg (10*n-10*w-100)]
    have he' : 5*n^4*(l-n)+R n = 5*n^4*(l-n-1)+n^2*Q+C*n+D := by
      unfold R Q
      ring
    rw [he'] at hzero
    have hb0 := mul_nonneg (show 0 ≤ 5*n^4 by positivity) hnL
    have hb1 := mul_pos (pow_pos (show 0 < n by omega) 2) hQ
    have hb2 := mul_nonneg hC (show 0 ≤ n by omega)
    linarith

private theorem quintic_order {A B C D E F x y : ℤ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x^4*(-A*y^5+B*y^4+C*y^3+D*y^2+E*y+F) ≤ y^4*(-A*x^5+B*x^4+C*x^3+D*x^2+E*x+F) := by
  have hdiff : y^4*(-A*x^5+B*x^4+C*x^3+D*x^2+E*x+F) - x^4*(-A*y^5+B*y^4+C*y^3+D*y^2+E*y+F) =
      A*x^4*y^4*(y-x)+C*x^3*y^3*(y-x)+D*x^2*y^2*(y^2-x^2)+
        E*x*y*(y^3-x^3)+F*(y^4-x^4) := by ring
  have hy : 0 ≤ y := hx.trans hxy
  have hxy' : 0 ≤ y-x := sub_nonneg.mpr hxy
  have hy2 : 0 ≤ y^2-x^2 := sub_nonneg.mpr (pow_le_pow_left₀ hx hxy 2)
  have hy3 : 0 ≤ y^3-x^3 := sub_nonneg.mpr (pow_le_pow_left₀ hx hxy 3)
  have hy4 : 0 ≤ y^4-x^4 := sub_nonneg.mpr (pow_le_pow_left₀ hx hxy 4)
  apply sub_nonneg.mp
  rw [hdiff]
  positivity

private theorem quintic_bracket {A B C D E F x l : ℤ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hx : 0 < x) (hl : 0 ≤ l)
    (hleft : 0 < -A*l^5+B*l^4+C*l^3+D*l^2+E*l+F)
    (hright : -A*(l+1)^5+B*(l+1)^4+C*(l+1)^3+D*(l+1)^2+E*(l+1)+F < 0) :
    -A*x^5+B*x^4+C*x^3+D*x^2+E*x+F ≠ 0 := by
  intro he
  by_cases h : x ≤ l
  · have hb := quintic_order (B := B) hA hC hD hE hF hx.le h
    rw [he,mul_zero] at hb
    have := mul_pos (pow_pos hx 4) hleft
    omega
  · have hh : l+1 ≤ x := by omega
    have hb := quintic_order (B := B) hA hC hD hE hF (by omega : 0 ≤ l+1) hh
    rw [he,mul_zero] at hb
    have := mul_neg_of_pos_of_neg (pow_pos hx 4) hright
    omega

private def p63 (n z : ℤ) :=
  -9*n^5+(9*z^2-126)*n^4+(54*z^2-636)*n^3+(6*z^4+84*z^2-1512)*n^2+
    (3*z^4+204*z^2-1920)*n+z^6-38*z^4+424*z^2-1152

private theorem p63_ne_zero {n z : ℤ} (hn : 400 < n) (hz : 6 ≤ z) : p63 n z ≠ 0 := by
  let w := z^2
  have hw : 36 ≤ w := by dsimp [w]; nlinarith [mul_nonneg (show 0 ≤ z-6 by omega) (show 0 ≤ z+6 by omega)]
  let l := w-8
  have hC : 0 ≤ 54*w-636 := by omega
  have hD : 0 ≤ 6*w^2+84*w-1512 := by nlinarith [sq_nonneg w]
  have hE : 0 ≤ 3*w^2+204*w-1920 := by nlinarith [sq_nonneg w]
  have hF : 0 ≤ w^3-38*w^2+424*w-1152 := by
    rw [show w^3-38*w^2+424*w-1152=(w-16)*(w-18)*(w-4) by ring]
    exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have he : p63 n z = -9*n^5+(9*w-126)*n^4+(54*w-636)*n^3+(6*w^2+84*w-1512)*n^2+
      (3*w^2+204*w-1920)*n+(w^3-38*w^2+424*w-1152) := by unfold p63 w; ring
  rw [he]
  apply quintic_bracket (l := l) (by decide : 0 ≤ (9:ℤ)) hC hD hE hF (by omega) (by dsimp [l]; omega)
  · have he' : -9*l^5+(9*w-126)*l^4+(54*w-636)*l^3+(6*w^2+84*w-1512)*l^2+
        (3*w^2+204*w-1920)*l+(w^3-38*w^2+424*w-1152) =
        2*(w-16)*(w-9)*(w-4)*(3*w-19) := by dsimp [l]; ring
    rw [he']
    exact mul_pos (mul_pos (mul_pos (mul_pos (by decide) (by omega)) (by omega)) (by omega)) (by omega)
  · have he' : -9*(l+1)^5+(9*w-126)*(l+1)^4+(54*w-636)*(l+1)^3+(6*w^2+84*w-1512)*(l+1)^2+
        (3*w^2+204*w-1920)*(l+1)+(w^3-38*w^2+424*w-1152) =
        -3*w^4-2*w^3+523*w^2-3218*w+5085 := by dsimp [l]; ring
    rw [he']
    have hw2 : 36*36 ≤ w^2 := by
      nlinarith [mul_nonneg (show 0 ≤ w-36 by omega) (show 0 ≤ w+36 by omega)]
    have hb := mul_nonneg (sq_nonneg w) (show 0 ≤ 3*w^2-523 by omega)
    have hc : 0 ≤ w^3 := pow_nonneg (by omega) _
    nlinarith

private theorem balanced21 {n i : ℕ} (h : i+2 ≤ n/2)
    (he : n.choose i + n.choose (i+2) = n.choose (i+1) + n.choose (i+1)) : ∃ z : ℕ, 2 ≤ z ∧ n+2 = z^2 := by
  let z : ℤ := (n:ℤ)-2*(i:ℤ)-2
  have hz : (2:ℤ) ≤ z := by dsimp [z]; omega
  have hb := weight_collision (a := 1) (b := 1) (d := 2) (by omega : i+2 ≤ n) (by decide) (by decide) he
  have hid : 1*(weight n i 2 0 + weight n i 2 2 - weight n i 2 1 - weight n i 2 1) = (-(n:ℤ)+z^2-2) := by
    norm_num [weight, rising, falling, z, Finset.prod_range_succ] <;> ring
  rw [hb,mul_zero] at hid
  have hv : -(n:ℤ)+z^2-2 = 0 := hid.symm
  let w := n-2*i-2
  have hw : (w:ℤ) = z := by dsimp [w,z]; rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega)]; push_cast; ring
  refine ⟨w, by omega, ?_⟩
  have hh : (n:ℤ)+2 = (w:ℤ)^2 := by rw [hw]; linarith
  exact_mod_cast hh

private theorem balanced31 {n i : ℕ} (h : i+3 ≤ n/2)
    (he : n.choose i + n.choose (i+3) = n.choose (i+1) + n.choose (i+2)) : ∃ z : ℕ, 3 ≤ z ∧ n+3 = z^2 := by
  let z : ℤ := (n:ℤ)-2*(i:ℤ)-3
  have hz : (3:ℤ) ≤ z := by dsimp [z]; omega
  have hb := weight_collision (a := 1) (b := 2) (d := 3) (by omega : i+3 ≤ n) (by decide) (by decide) he
  have hid : 1*(weight n i 3 0 + weight n i 3 3 - weight n i 3 1 - weight n i 3 2) = ((n:ℤ)+1) * (-(n:ℤ)+z^2-3) := by
    norm_num [weight, rising, falling, z, Finset.prod_range_succ] <;> ring
  rw [hb,mul_zero] at hid
  have hx : ((n:ℤ)+1) ≠ 0 := by positivity
  have hv : -(n:ℤ)+z^2-3 = 0 := (mul_eq_zero.mp hid.symm).resolve_left hx
  let w := n-2*i-3
  have hw : (w:ℤ) = z := by dsimp [w,z]; rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega)]; push_cast; ring
  refine ⟨w, by omega, ?_⟩
  have hh : (n:ℤ)+3 = (w:ℤ)^2 := by rw [hw]; linarith
  exact_mod_cast hh

private theorem balanced41 {n i : ℕ} (hn : 400 < n) (h : i+4 ≤ n/2)
    (he : n.choose i + n.choose (i+4) = n.choose (i+1) + n.choose (i+3)) : False := by
  let z : ℤ := (n:ℤ)-2*(i:ℤ)-4
  have hz : (4:ℤ) ≤ z := by dsimp [z]; omega
  have hb := weight_collision (a := 1) (b := 3) (d := 4) (by omega : i+4 ≤ n) (by decide) (by decide) he
  have hid : 4*(weight n i 4 0 + weight n i 4 4 - weight n i 4 1 - weight n i 4 3) = (p41 n z) := by
    norm_num [weight, rising, falling, z, Finset.prod_range_succ, p41] <;> ring
  rw [hb,mul_zero] at hid
  have hv : p41 n z = 0 := hid.symm
  exact p41_ne_zero (by exact_mod_cast hn) hz hv

private theorem balanced42 {n i : ℕ} (h : i+4 ≤ n/2)
    (he : n.choose i + n.choose (i+4) = n.choose (i+2) + n.choose (i+2)) : ∃ z : ℕ, 4 ≤ z ∧ n+4 = z^2 := by
  let z : ℤ := (n:ℤ)-2*(i:ℤ)-4
  have hz : (4:ℤ) ≤ z := by dsimp [z]; omega
  have hb := weight_collision (a := 2) (b := 2) (d := 4) (by omega : i+4 ≤ n) (by decide) (by decide) he
  have hid : 1*(weight n i 4 0 + weight n i 4 4 - weight n i 4 2 - weight n i 4 2) = ((n:ℤ)+1) * ((n:ℤ)+2) * (-(n:ℤ)+z^2-4) := by
    norm_num [weight, rising, falling, z, Finset.prod_range_succ] <;> ring
  rw [hb,mul_zero] at hid
  have hx : ((n:ℤ)+1) * ((n:ℤ)+2) ≠ 0 := by positivity
  have hv : -(n:ℤ)+z^2-4 = 0 := (mul_eq_zero.mp hid.symm).resolve_left hx
  let w := n-2*i-4
  have hw : (w:ℤ) = z := by dsimp [w,z]; rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega)]; push_cast; ring
  refine ⟨w, by omega, ?_⟩
  have hh : (n:ℤ)+4 = (w:ℤ)^2 := by rw [hw]; linarith
  exact_mod_cast hh

private theorem balanced51 {n i : ℕ} (hn : 400 < n) (h : i+5 ≤ n/2)
    (he : n.choose i + n.choose (i+5) = n.choose (i+1) + n.choose (i+4)) : False := by
  let z : ℤ := (n:ℤ)-2*(i:ℤ)-5
  have hz : (5:ℤ) ≤ z := by dsimp [z]; omega
  have hb := weight_collision (a := 1) (b := 4) (d := 5) (by omega : i+5 ≤ n) (by decide) (by decide) he
  have hid : 2*(weight n i 5 0 + weight n i 5 5 - weight n i 5 1 - weight n i 5 4) = ((n:ℤ)+1) * (p51 n z) := by
    norm_num [weight, rising, falling, z, Finset.prod_range_succ, p51] <;> ring
  rw [hb,mul_zero] at hid
  have hx : ((n:ℤ)+1) ≠ 0 := by positivity
  have hv : p51 n z = 0 := (mul_eq_zero.mp hid.symm).resolve_left hx
  exact p51_ne_zero (by exact_mod_cast hn) hz hv

private theorem balanced52 {n i : ℕ} (hn : 400 < n) (h : i+5 ≤ n/2)
    (he : n.choose i + n.choose (i+5) = n.choose (i+2) + n.choose (i+3)) : False := by
  let z : ℤ := (n:ℤ)-2*(i:ℤ)-5
  have hz : (5:ℤ) ≤ z := by dsimp [z]; omega
  have hb := weight_collision (a := 2) (b := 3) (d := 5) (by omega : i+5 ≤ n) (by decide) (by decide) he
  have hid : 4*(weight n i 5 0 + weight n i 5 5 - weight n i 5 2 - weight n i 5 3) = ((n:ℤ)+1) * (p52 n z) := by
    norm_num [weight, rising, falling, z, Finset.prod_range_succ, p52] <;> ring
  rw [hb,mul_zero] at hid
  have hx : ((n:ℤ)+1) ≠ 0 := by positivity
  have hv : p52 n z = 0 := (mul_eq_zero.mp hid.symm).resolve_left hx
  exact p52_ne_zero (by exact_mod_cast hn) hz hv

private theorem balanced61 {n i : ℕ} (hn : 400 < n) (h : i+6 ≤ n/2)
    (he : n.choose i + n.choose (i+6) = n.choose (i+1) + n.choose (i+5)) : False := by
  let z : ℤ := (n:ℤ)-2*(i:ℤ)-6
  have hz : (6:ℤ) ≤ z := by dsimp [z]; omega
  have hb := weight_collision (a := 1) (b := 5) (d := 6) (by omega : i+6 ≤ n) (by decide) (by decide) he
  have hid : 16*(weight n i 6 0 + weight n i 6 6 - weight n i 6 1 - weight n i 6 5) = (p61 n z) := by
    norm_num [weight, rising, falling, z, Finset.prod_range_succ, p61] <;> ring
  rw [hb,mul_zero] at hid
  have hv : p61 n z = 0 := hid.symm
  exact p61_ne_zero (by exact_mod_cast hn) hz hv

private theorem balanced62 {n i : ℕ} (hn : 400 < n) (h : i+6 ≤ n/2)
    (he : n.choose i + n.choose (i+6) = n.choose (i+2) + n.choose (i+4)) : False := by
  let z : ℤ := (n:ℤ)-2*(i:ℤ)-6
  have hz : (6:ℤ) ≤ z := by dsimp [z]; omega
  have hb := weight_collision (a := 2) (b := 4) (d := 6) (by omega : i+6 ≤ n) (by decide) (by decide) he
  have hid : 2*(weight n i 6 0 + weight n i 6 6 - weight n i 6 2 - weight n i 6 4) = ((n:ℤ)+1) * ((n:ℤ)+2) * (p62 n z) := by
    norm_num [weight, rising, falling, z, Finset.prod_range_succ, p62] <;> ring
  rw [hb,mul_zero] at hid
  have hx : ((n:ℤ)+1) * ((n:ℤ)+2) ≠ 0 := by positivity
  have hv : p62 n z = 0 := (mul_eq_zero.mp hid.symm).resolve_left hx
  exact p62_ne_zero (by exact_mod_cast hn) hz hv

private theorem balanced63 {n i : ℕ} (hn : 400 < n) (h : i+6 ≤ n/2)
    (he : n.choose i + n.choose (i+6) = n.choose (i+3) + n.choose (i+3)) : False := by
  let z : ℤ := (n:ℤ)-2*(i:ℤ)-6
  have hz : (6:ℤ) ≤ z := by dsimp [z]; omega
  have hb := weight_collision (a := 3) (b := 3) (d := 6) (by omega : i+6 ≤ n) (by decide) (by decide) he
  have hid : 16*(weight n i 6 0 + weight n i 6 6 - weight n i 6 3 - weight n i 6 3) = (p63 n z) := by
    norm_num [weight, rising, falling, z, Finset.prod_range_succ, p63] <;> ring
  rw [hb,mul_zero] at hid
  have hv : p63 n z = 0 := hid.symm
  exact p63_ne_zero (by exact_mod_cast hn) hz hv

private theorem balanced_small {n i d a b : ℕ} (hn : 400 < n) (h : i+d ≤ n/2)
    (ha : 0 < a) (hab : a ≤ b) (hbd : b < d) (hs : a+b = d) (hd : d ≤ 6)
    (he : n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+b)) :
    ∃ z : ℕ, 4 ≤ z ∧ (n+4 = z^2 ∨ n+3 = z^2 ∨ n+2 = z^2) := by
  have hd2 : 2 ≤ d := by omega
  interval_cases d
  · have hh : a ≤ 1 := by omega
    interval_cases a
    · have hbe : b = 1 := by omega
      subst b
      obtain ⟨z,hz,hq⟩ := balanced21 h he
      exact ⟨z,by nlinarith, Or.inr (Or.inr hq)⟩
  · have hh : a ≤ 1 := by omega
    interval_cases a
    · have hbe : b = 2 := by omega
      subst b
      obtain ⟨z,hz,hq⟩ := balanced31 h he
      exact ⟨z,by nlinarith, Or.inr (Or.inl hq)⟩
  · have hh : a ≤ 2 := by omega
    interval_cases a
    · have hbe : b = 3 := by omega
      subst b
      exact (balanced41 hn h he).elim
    · have hbe : b = 2 := by omega
      subst b
      obtain ⟨z,hz,hq⟩ := balanced42 h he
      exact ⟨z,by nlinarith, Or.inl hq⟩
  · have hh : a ≤ 2 := by omega
    interval_cases a
    · have hbe : b = 4 := by omega
      subst b
      exact (balanced51 hn h he).elim
    · have hbe : b = 3 := by omega
      subst b
      exact (balanced52 hn h he).elim
  · have hh : a ≤ 3 := by omega
    interval_cases a
    · have hbe : b = 5 := by omega
      subst b
      exact (balanced61 hn h he).elim
    · have hbe : b = 4 := by omega
      subst b
      exact (balanced62 hn h he).elim
    · have hbe : b = 3 := by omega
      subst b
      exact (balanced63 hn h he).elim

private def horner (cs : List ℤ) (x : ℤ) : ℤ := cs.foldl (fun a c => a*x+c) 0

private theorem horner_cong {m x y : ℤ} (h : x ≡ y [ZMOD m]) (cs : List ℤ) :
    horner cs x ≡ horner cs y [ZMOD m] := by
  have go (l : List ℤ) {a b : ℤ} (h₀ : a ≡ b [ZMOD m]) :
      (l.foldl (fun v c => v*x+c) a) ≡ (l.foldl (fun v c => v*y+c) b) [ZMOD m] := by
    induction l generalizing a b with
    | nil => exact h₀
    | cons c cs ih => exact ih ((h₀.mul h).add_right c)
  exact go cs (Int.ModEq.refl 0)

private theorem no_root_modulo (m : ℕ) (hm : 0 < m) (cs : List ℤ)
    (checked : ∀ a : Fin m, ¬ Int.ModEq (m:ℤ) (horner cs a.val) 0) (n : ℤ) :
    horner cs n ≠ 0 := by
  intro he
  have hmZ : (0:ℤ) < m := by exact_mod_cast hm
  have hlo := Int.emod_nonneg n hmZ.ne'
  have hhi := Int.emod_lt_of_pos n hmZ
  let r : Fin m := ⟨(n%(m:ℤ)).toNat,by omega⟩
  have hr : (r.val:ℤ) ≡ n [ZMOD (m:ℤ)] := by
    change ((n%(m:ℤ)).toNat:ℤ) ≡ n [ZMOD (m:ℤ)]
    rw [Int.toNat_of_nonneg hlo]
    exact Int.mod_modEq _ _
  have h := horner_cong hr cs
  rw [he] at h
  exact checked r h

private def skew322 (n t : ℤ) := n^2*t - n^2 + 4*n*t^2 + 30*n*t + 38*n - t^3 - 5*t^2 + 6*t + 24

private theorem skew322_no_root {n t : ℤ} (hn : 400 < n) (ht : 0 ≤ t)
    (hw : t+6 ≤ n) : skew322 n t ≠ 0 := by
  by_cases hT : 1 ≤ t
  · let x := n-t-6
    let y := t-1
    have hx : 0 ≤ x := by dsimp [x]; omega
    have hy : 0 ≤ y := by dsimp [y]; omega
    have he : skew322 n t = x^2*y + 6*x*y^2 + 52*x*y + 72*x + 4*y^3 + 72*y^2 + 380*y + 528 := by
      dsimp [skew322,x,y]; ring
    rw [he]
    exact ne_of_gt (by positivity)
  · interval_cases t
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew322 n 0 = -(x^2 + 764*x + 145539) := by
        dsimp [skew322,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))

private theorem skew322_exclude {n i : ℕ} (hn : 400 < n) (h : i+3 ≤ n/2)
    (he : n.choose i + n.choose (i+3) = n.choose (i+1) + n.choose (i+1)) : False := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-6
  have hw := weight_collision (a := 1) (b := 1) (d := 3) (by omega : i+3 ≤ n) (by decide) (by decide) he
  have hid : 4*(weight n i 3 0 + weight n i 3 3 - weight n i 3 1 - weight n i 3 1) = (skew322 n t) := by
    norm_num [weight,rising,falling,t,skew322,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  have hv : skew322 n t = 0 := hid.symm
  apply skew322_no_root (by exact_mod_cast hn) (by dsimp [t]; omega) (by dsimp [t]; omega) hv

private def skew423 (n t : ℤ) := n^3*t - 3*n^3 + 7*n^2*t^2 + 65*n^2*t + 102*n^2 - n*t^3 + 3*n*t^2 + 96*n*t + 192*n + t^4 + 15*t^3 + 82*t^2 + 208*t + 192

private theorem skew423_no_root {n t : ℤ} (hn : 400 < n) (ht : 0 ≤ t)
    (hw : t+8 ≤ n) : skew423 n t ≠ 0 := by
  by_cases hT : 3 ≤ t
  · let x := n-t-8
    let y := t-3
    have hx : 0 ≤ x := by dsimp [x]; omega
    have hy : 0 ≤ y := by dsimp [y]; omega
    have he : skew423 n t = x^3*y + 10*x^2*y^2 + 140*x^2*y + 360*x^2 + 16*x*y^3 + 428*x*y^2 + 3524*x*y + 8400*x + 8*y^4 + 304*y^3 + 4216*y^2 + 24848*y + 50880 := by
      dsimp [skew423,x,y]; ring
    rw [he]
    exact ne_of_gt (by positivity)
  · interval_cases t
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew423 n 0 = -(3*x^3 + 3507*x^2 + 1365213*x + 176964717) := by
        dsimp [skew423,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew423 n 1 = -(2*x^3 + 2232*x^2 + 824968*x + 100866240) := by
        dsimp [skew423,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew423 n 2 = -(x^3 + 943*x^2 + 273495*x + 22516281) := by
        dsimp [skew423,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))

private theorem skew423_exclude {n i : ℕ} (hn : 400 < n) (h : i+4 ≤ n/2)
    (he : n.choose i + n.choose (i+4) = n.choose (i+1) + n.choose (i+2)) : False := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-8
  have hw := weight_collision (a := 1) (b := 2) (d := 4) (by omega : i+4 ≤ n) (by decide) (by decide) he
  have hid : 8*(weight n i 4 0 + weight n i 4 4 - weight n i 4 1 - weight n i 4 2) = (skew423 n t) := by
    norm_num [weight,rising,falling,t,skew423,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  have hv : skew423 n t = 0 := hid.symm
  apply skew423_no_root (by exact_mod_cast hn) (by dsimp [t]; omega) (by dsimp [t]; omega) hv

private def skew433 (n t : ℤ) := n^3*t + n^3 + 3*n^2*t^2 + 33*n^2*t + 66*n^2 - n*t^3 - 9*n*t^2 + 56*n + t^4 + 15*t^3 + 74*t^2 + 144*t + 96

private theorem skew433_no_root {n t : ℤ} (hn : 400 < n) (ht : 0 ≤ t)
    (hw : t+8 ≤ n) : skew433 n t ≠ 0 := by
  let x := n-t-8
  let y := t-0
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hy : 0 ≤ y := by dsimp [y]; omega
  have he : skew433 n t = x^3*y + x^3 + 6*x^2*y^2 + 60*x^2*y + 90*x^2 + 8*x*y^3 + 156*x*y^2 + 900*x*y + 1304*x + 4*y^4 + 104*y^3 + 1004*y^2 + 4072*y + 5280 := by
    dsimp [skew433,x,y]; ring
  rw [he]
  exact ne_of_gt (by positivity)

private theorem skew433_exclude {n i : ℕ} (hn : 400 < n) (h : i+4 ≤ n/2)
    (he : n.choose i + n.choose (i+4) = n.choose (i+1) + n.choose (i+1)) : False := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-8
  have hw := weight_collision (a := 1) (b := 1) (d := 4) (by omega : i+4 ≤ n) (by decide) (by decide) he
  have hid : 4*(weight n i 4 0 + weight n i 4 4 - weight n i 4 1 - weight n i 4 1) = (skew433 n t) := by
    norm_num [weight,rising,falling,t,skew433,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  have hv : skew433 n t = 0 := hid.symm
  apply skew433_no_root (by exact_mod_cast hn) (by dsimp [t]; omega) (by dsimp [t]; omega) hv

private def skew524 (n t : ℤ) := n^4*t - 5*n^4 + 10*n^3*t^2 + 110*n^3*t + 208*n^3 + 24*n^2*t^2 + 260*n^2*t + 452*n^2 + 6*n*t^4 + 130*n*t^3 + 992*n*t^2 + 3120*n*t + 3104*n - t^5 - 19*t^4 - 100*t^3 + 28*t^2 + 1280*t + 1920

private theorem skew524_no_root {n t : ℤ} (hn : 400 < n) (ht : 0 ≤ t)
    (hw : t+10 ≤ n) : skew524 n t ≠ 0 := by
  by_cases hT : 5 ≤ t
  · let x := n-t-10
    let y := t-5
    have hx : 0 ≤ x := by dsimp [x]; omega
    have hy : 0 ≤ y := by dsimp [y]; omega
    have he : skew524 n t = x^4*y + 14*x^3*y^2 + 270*x^3*y + 1008*x^3 + 36*x^2*y^3 + 1284*x^2*y^2 + 14324*x^2*y + 47712*x^2 + 40*x*y^4 + 2008*x*y^3 + 36936*x*y^2 + 291464*x*y + 814464*x + 16*y^5 + 1040*y^4 + 26640*y^3 + 334960*y^2 + 2054624*y + 4865280 := by
      dsimp [skew524,x,y]; ring
    rw [he]
    exact ne_of_gt (by positivity)
  · interval_cases t
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew524 n 0 = -(5*x^4 + 7812*x^3 + 4573354*x^2 + 1188918588*x + 115798789521) := by
        dsimp [skew524,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew524 n 1 = -(4*x^4 + 6088*x^3 + 3463904*x^2 + 872873408*x + 82156711680) := by
        dsimp [skew524,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew524 n 2 = -(3*x^4 + 4344*x^3 + 2330346*x^2 + 547138824*x + 47216150163) := by
        dsimp [skew524,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew524 n 3 = -(2*x^4 + 2580*x^3 + 1172680*x^2 + 211713840*x + 10976707008) := by
        dsimp [skew524,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · intro he
      have hpoly : skew524 n 4 = 1 * horner [-1, 808, 1876, 41312, -4800] n := by
        norm_num [skew524,horner,List.foldl] <;> ring
      have hcheck : ∀ r : Fin 17, ¬ Int.ModEq 17 (horner [-1, 808, 1876, 41312, -4800] r.val) 0 := by decide +kernel
      rw [hpoly] at he
      have hz := (mul_eq_zero.mp he).resolve_left (by decide : (1:ℤ) ≠ 0)
      exact no_root_modulo 17 (by decide) [-1, 808, 1876, 41312, -4800] hcheck n hz

private theorem skew524_exclude {n i : ℕ} (hn : 400 < n) (h : i+5 ≤ n/2)
    (he : n.choose i + n.choose (i+5) = n.choose (i+1) + n.choose (i+3)) : False := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-10
  have hw := weight_collision (a := 1) (b := 3) (d := 5) (by omega : i+5 ≤ n) (by decide) (by decide) he
  have hid : 16*(weight n i 5 0 + weight n i 5 5 - weight n i 5 1 - weight n i 5 3) = (skew524 n t) := by
    norm_num [weight,rising,falling,t,skew524,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  have hv : skew524 n t = 0 := hid.symm
  apply skew524_no_root (by exact_mod_cast hn) (by dsimp [t]; omega) (by dsimp [t]; omega) hv

private def skew533 (n t : ℤ) := n^4*t - 7*n^4 + 12*n^3*t^2 + 136*n^3*t + 260*n^3 - 2*n^2*t^3 + 18*n^2*t^2 + 424*n^2*t + 1036*n^2 + 4*n*t^4 + 64*n*t^3 + 380*n*t^2 + 1240*n*t + 1744*n + t^5 + 29*t^4 + 296*t^3 + 1324*t^2 + 2640*t + 1920

private theorem skew533_no_root {n t : ℤ} (hn : 400 < n) (ht : 0 ≤ t)
    (hw : t+10 ≤ n) : skew533 n t ≠ 0 := by
  by_cases hT : 8 ≤ t
  · let x := n-t-10
    let y := t-8
    have hx : 0 ≤ x := by dsimp [x]; omega
    have hy : 0 ≤ y := by dsimp [y]; omega
    have he : skew533 n t = x^4*y + x^4 + 16*x^3*y^2 + 404*x^3*y + 2188*x^3 + 40*x^2*y^3 + 1824*x^2*y^2 + 26548*x^2*y + 120764*x^2 + 40*x*y^4 + 2560*x*y^3 + 60568*x*y^2 + 623280*x*y + 2329232*x + 16*y^5 + 1280*y^4 + 40880*y^3 + 649600*y^2 + 5114304*y + 15864960 := by
      dsimp [skew533,x,y]; ring
    rw [he]
    exact ne_of_gt (by positivity)
  · interval_cases t
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew533 n 0 = -(7*x^4 + 10968*x^3 + 6439826*x^2 + 1679216232*x + 164066327847) := by
        dsimp [skew533,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew533 n 1 = -(6*x^4 + 9216*x^3 + 5296536*x^2 + 1349541216*x + 128594714880) := by
        dsimp [skew533,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew533 n 2 = -(5*x^4 + 7440*x^3 + 4124350*x^2 + 1008268080*x + 91571207805) := by
        dsimp [skew533,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew533 n 3 = -(4*x^4 + 5640*x^3 + 2923280*x^2 + 655405920*x + 52997521536) := by
        dsimp [skew533,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew533 n 4 = -(3*x^4 + 3816*x^3 + 1693338*x^2 + 290963736*x + 12875331555) := by
        dsimp [skew533,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · intro he
      have hpoly : skew533 n 5 = 2 * horner [-1, 620, 1678, 13972, 53235] n := by
        norm_num [skew533,horner,List.foldl] <;> ring
      have hcheck : ∀ r : Fin 17, ¬ Int.ModEq 17 (horner [-1, 620, 1678, 13972, 53235] r.val) 0 := by decide +kernel
      rw [hpoly] at he
      have hz := (mul_eq_zero.mp he).resolve_left (by decide : (2:ℤ) ≠ 0)
      exact no_root_modulo 17 (by decide) [-1, 620, 1678, 13972, 53235] hcheck n hz
    · intro he
      have hpoly : skew533 n 6 = 1 * horner [-1, 1508, 3796, 41872, 174720] n := by
        norm_num [skew533,horner,List.foldl] <;> ring
      have hcheck : ∀ r : Fin 17, ¬ Int.ModEq 17 (horner [-1, 1508, 3796, 41872, 174720] r.val) 0 := by decide +kernel
      rw [hpoly] at he
      have hz := (mul_eq_zero.mp he).resolve_left (by decide : (1:ℤ) ≠ 0)
      exact no_root_modulo 17 (by decide) [-1, 1508, 3796, 41872, 174720] hcheck n hz
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew533 n 7 = 1800*x^3 + 2169600*x^2 + 871754400*x + 116766099840 := by
        dsimp [skew533,x]; ring
      rw [he]
      exact ne_of_gt (by positivity)

private theorem skew533_exclude {n i : ℕ} (hn : 400 < n) (h : i+5 ≤ n/2)
    (he : n.choose i + n.choose (i+5) = n.choose (i+2) + n.choose (i+2)) : False := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-10
  have hw := weight_collision (a := 2) (b := 2) (d := 5) (by omega : i+5 ≤ n) (by decide) (by decide) he
  have hid : 16*(weight n i 5 0 + weight n i 5 5 - weight n i 5 2 - weight n i 5 2) = (skew533 n t) := by
    norm_num [weight,rising,falling,t,skew533,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  have hv : skew533 n t = 0 := hid.symm
  apply skew533_no_root (by exact_mod_cast hn) (by dsimp [t]; omega) (by dsimp [t]; omega) hv

private def skew534 (n t : ℤ) := n^3*t + 5*n^2*t^2 + 62*n^2*t + 144*n^2 - n*t^3 - 8*n*t^2 + 40*n*t + 192*n + 3*t^4 + 58*t^3 + 384*t^2 + 1040*t + 960

private theorem skew534_no_root {n t : ℤ} (hn : 400 < n) (ht : 0 ≤ t)
    (hw : t+10 ≤ n) : skew534 n t ≠ 0 := by
  let x := n-t-10
  let y := t-0
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hy : 0 ≤ y := by dsimp [y]; omega
  have he : skew534 n t = x^3*y + 8*x^2*y^2 + 92*x^2*y + 144*x^2 + 12*x*y^3 + 276*x*y^2 + 1868*x*y + 3072*x + 8*y^4 + 232*y^3 + 2528*y^2 + 11712*y + 17280 := by
    dsimp [skew534,x,y]; ring
  rw [he]
  exact ne_of_gt (by positivity)

private theorem skew534_exclude {n i : ℕ} (hn : 400 < n) (h : i+5 ≤ n/2)
    (he : n.choose i + n.choose (i+5) = n.choose (i+1) + n.choose (i+2)) : False := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-10
  have hw := weight_collision (a := 1) (b := 2) (d := 5) (by omega : i+5 ≤ n) (by decide) (by decide) he
  have hid : 8*(weight n i 5 0 + weight n i 5 5 - weight n i 5 1 - weight n i 5 2) = ((n:ℤ)+1) * (skew534 n t) := by
    norm_num [weight,rising,falling,t,skew534,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  have hf : ((n:ℤ)+1) ≠ 0 := by positivity
  have hv : skew534 n t = 0 := (mul_eq_zero.mp hid.symm).resolve_left hf
  apply skew534_no_root (by exact_mod_cast hn) (by dsimp [t]; omega) (by dsimp [t]; omega) hv

private def skew544 (n t : ℤ) := 3*n^4*t + 7*n^4 + 8*n^3*t^2 + 116*n^3*t + 316*n^3 - 2*n^2*t^3 - 30*n^2*t^2 - 16*n^2*t + 308*n^2 + 8*n*t^4 + 164*n*t^3 + 1124*n*t^2 + 3080*n*t + 2864*n - t^5 - 17*t^4 - 64*t^3 + 212*t^2 + 1520*t + 1920

private theorem skew544_no_root {n t : ℤ} (hn : 400 < n) (ht : 0 ≤ t)
    (hw : t+10 ≤ n) : skew544 n t ≠ 0 := by
  let x := n-t-10
  let y := t-0
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hy : 0 ≤ y := by dsimp [y]; omega
  have he : skew544 n t = 3*x^4*y + 7*x^4 + 20*x^3*y^2 + 264*x^3*y + 596*x^3 + 40*x^2*y^3 + 960*x^2*y^2 + 7052*x^2*y + 13988*x^2 + 40*x*y^4 + 1280*x*y^3 + 15240*x*y^2 + 77536*x*y + 131824*x + 16*y^5 + 640*y^4 + 10160*y^3 + 80000*y^2 + 308544*y + 447360 := by
    dsimp [skew544,x,y]; ring
  rw [he]
  exact ne_of_gt (by positivity)

private theorem skew544_exclude {n i : ℕ} (hn : 400 < n) (h : i+5 ≤ n/2)
    (he : n.choose i + n.choose (i+5) = n.choose (i+1) + n.choose (i+1)) : False := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-10
  have hw := weight_collision (a := 1) (b := 1) (d := 5) (by omega : i+5 ≤ n) (by decide) (by decide) he
  have hid : 16*(weight n i 5 0 + weight n i 5 5 - weight n i 5 1 - weight n i 5 1) = (skew544 n t) := by
    norm_num [weight,rising,falling,t,skew544,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  have hv : skew544 n t = 0 := hid.symm
  apply skew544_no_root (by exact_mod_cast hn) (by dsimp [t]; omega) (by dsimp [t]; omega) hv

private def skew625 (n t : ℤ) := n^5*t - 7*n^5 + 13*n^4*t^2 + 165*n^4*t + 368*n^4 + 2*n^3*t^3 + 58*n^3*t^2 + 452*n^3*t + 508*n^3 + 18*n^2*t^4 + 474*n^2*t^3 + 4316*n^2*t^2 + 15684*n^2*t + 17248*n^2 - 3*n*t^5 - 51*n*t^4 + 28*n*t^3 + 4292*n*t^2 + 22560*n*t + 29760*n + t^6 + 33*t^5 + 436*t^4 + 3036*t^3 + 12160*t^2 + 26688*t + 23040

private theorem skew625_no_root {n t : ℤ} (hn : 400 < n) (ht : 0 ≤ t)
    (hw : t+12 ≤ n) : skew625 n t ≠ 0 := by
  by_cases hT : 8 ≤ t
  · let x := n-t-12
    let y := t-8
    have hx : 0 ≤ x := by dsimp [x]; omega
    have hy : 0 ≤ y := by dsimp [y]; omega
    have he : skew625 n t = x^5*y + x^5 + 18*x^4*y^2 + 478*x^4*y + 2620*x^4 + 64*x^3*y^3 + 3048*x^3*y^2 + 46084*x^3*y + 214460*x^3 + 112*x^2*y^4 + 7456*x^2*y^3 + 182696*x^2*y^2 + 1937032*x^2*y + 7394960*x^2 + 96*x*y^5 + 8224*x*y^4 + 278496*x*y^3 + 4648064*x*y^2 + 38077920*x*y + 121678464*x + 32*y^6 + 3360*y^5 + 145760*y^4 + 3339360*y^3 + 42535808*y^2 + 284899200*y + 780963840 := by
      dsimp [skew625,x,y]; ring
    rw [he]
    exact ne_of_gt (by positivity)
  · interval_cases t
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew625 n 0 = -(7*x^5 + 13667*x^4 + 10665290*x^3 + 4158007090*x^2 + 809818404783*x + 63029587442283) := by
        dsimp [skew625,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew625 n 1 = -(6*x^5 + 11484*x^4 + 8771256*x^3 + 3340823184*x^2 + 634359529920*x + 48022086366720) := by
        dsimp [skew625,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew625 n 2 = -(5*x^5 + 9275*x^4 + 6835390*x^3 + 2498388610*x^2 + 452123448765*x + 32332161584835) := by
        dsimp [skew625,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew625 n 3 = -(4*x^5 + 7040*x^4 + 4857680*x^3 + 1630685440*x^2 + 263101574016*x + 15958478615040) := by
        dsimp [skew625,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · intro he
      have hpoly : skew625 n 4 = 3 * horner [-1, 412, 1124, 61328, 58112, 222720] n := by
        norm_num [skew625,horner,List.foldl] <;> ring
      have hcheck : ∀ r : Fin 17, ¬ Int.ModEq 17 (horner [-1, 412, 1124, 61328, 58112, 222720] r.val) 0 := by decide +kernel
      rw [hpoly] at he
      have hz := (mul_eq_zero.mp he).resolve_left (by decide : (3:ℤ) ≠ 0)
      exact no_root_modulo 17 (by decide) [-1, 412, 1124, 61328, 58112, 222720] hcheck n hz
    · intro he
      have hpoly : skew625 n 5 = 2 * horner [-1, 759, 2234, 137034, 106055, 615615] n := by
        norm_num [skew625,horner,List.foldl] <;> ring
      have hcheck : ∀ r : Fin 31, ¬ Int.ModEq 31 (horner [-1, 759, 2234, 137034, 106055, 615615] r.val) 0 := by decide +kernel
      rw [hpoly] at he
      have hz := (mul_eq_zero.mp he).resolve_left (by decide : (2:ℤ) ≠ 0)
      exact no_root_modulo 31 (by decide) [-1, 759, 2234, 137034, 106055, 615615] hcheck n hz
    · intro he
      have hpoly : skew625 n 6 = 1 * horner [-1, 1826, 5740, 392440, 236256, 2145024] n := by
        norm_num [skew625,horner,List.foldl] <;> ring
      have hcheck : ∀ r : Fin 23, ¬ Int.ModEq 23 (horner [-1, 1826, 5740, 392440, 236256, 2145024] r.val) 0 := by decide +kernel
      rw [hpoly] at he
      have hz := (mul_eq_zero.mp he).resolve_left (by decide : (1:ℤ) ≠ 0)
      exact no_root_modulo 23 (by decide) [-1, 1826, 5740, 392440, 236256, 2145024] hcheck n hz
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew625 n 7 = 2160*x^4 + 3471840*x^3 + 2093186880*x^2 + 561027657600*x + 56402926594560 := by
        dsimp [skew625,x]; ring
      rw [he]
      exact ne_of_gt (by positivity)

private theorem skew625_exclude {n i : ℕ} (hn : 400 < n) (h : i+6 ≤ n/2)
    (he : n.choose i + n.choose (i+6) = n.choose (i+1) + n.choose (i+4)) : False := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-12
  have hw := weight_collision (a := 1) (b := 4) (d := 6) (by omega : i+6 ≤ n) (by decide) (by decide) he
  have hid : 32*(weight n i 6 0 + weight n i 6 6 - weight n i 6 1 - weight n i 6 4) = (skew625 n t) := by
    norm_num [weight,rising,falling,t,skew625,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  have hv : skew625 n t = 0 := hid.symm
  apply skew625_no_root (by exact_mod_cast hn) (by dsimp [t]; omega) (by dsimp [t]; omega) hv

private def skew634 (n t : ℤ) := n^5*t - 11*n^5 + 17*n^4*t^2 + 225*n^4*t + 508*n^4 - 2*n^3*t^3 + 50*n^3*t^2 + 984*n^3*t + 2588*n^3 + 14*n^2*t^4 + 314*n^2*t^3 + 2624*n^2*t^2 + 10300*n^2*t + 14768*n^2 + n*t^5 + 57*n*t^4 + 936*n*t^3 + 6532*n*t^2 + 21120*n*t + 25344*n + t^6 + 37*t^5 + 548*t^4 + 4100*t^3 + 16080*t^2 + 31104*t + 23040

private theorem skew634_no_root {n t : ℤ} (hn : 400 < n) (ht : 0 ≤ t)
    (hw : t+12 ≤ n) : skew634 n t ≠ 0 := by
  by_cases hT : 12 ≤ t
  · let x := n-t-12
    let y := t-12
    have hx : 0 ≤ x := by dsimp [x]; omega
    have hy : 0 ≤ y := by dsimp [y]; omega
    have he : skew634 n t = x^5*y + x^5 + 22*x^4*y^2 + 758*x^4*y + 5776*x^4 + 76*x^3*y^3 + 4632*x^3*y^2 + 90952*x^3*y + 566876*x^3 + 120*x^2*y^4 + 10200*x^2*y^3 + 321392*x^2*y^2 + 4427248*x^2*y + 22340576*x^2 + 96*x*y^5 + 10320*x*y^4 + 442016*x*y^3 + 9411792*x*y^2 + 99376480*x*y + 414784320*x + 32*y^6 + 4128*y^5 + 221600*y^4 + 6332640*y^3 + 101511488*y^2 + 864310272*y + 3048122880 := by
      dsimp [skew634,x,y]; ring
    rw [he]
    exact ne_of_gt (by positivity)
  · interval_cases t
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew634 n 0 = -(11*x^5 + 21547*x^4 + 16870690*x^3 + 6599682530*x^2 + 1289846759379*x + 100750458885363) := by
        dsimp [skew634,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew634 n 1 = -(10*x^5 + 19300*x^4 + 14873480*x^3 + 5720132720*x^2 + 1097635652160*x + 84055745502720) := by
        dsimp [skew634,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew634 n 2 = -(9*x^5 + 17019*x^4 + 12821646*x^3 + 4807666314*x^2 + 896606753577*x + 66475034841915) := by
        dsimp [skew634,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew634 n 3 = -(8*x^5 + 14704*x^4 + 10715200*x^3 + 3862295360*x^2 + 686763929472*x + 48008713499136) := by
        dsimp [skew634,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew634 n 4 = -(7*x^5 + 12355*x^4 + 8554154*x^3 + 2884031570*x^2 + 468110774607*x + 28657113373035) := by
        dsimp [skew634,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew634 n 5 = -(6*x^5 + 9972*x^4 + 6338520*x^3 + 1872886320*x^2 + 240650612544*x + 8420511610368) := by
        dsimp [skew634,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · intro he
      have hpoly : skew634 n 6 = 5 * horner [-1, 494, 1972, 51400, 134208, 543744] n := by
        norm_num [skew634,horner,List.foldl] <;> ring
      have hcheck : ∀ r : Fin 5, ¬ Int.ModEq 5 (horner [-1, 494, 1972, 51400, 134208, 543744] r.val) 0 := by decide +kernel
      rw [hpoly] at he
      have hz := (mul_eq_zero.mp he).resolve_left (by decide : (5:ℤ) ≠ 0)
      exact no_root_modulo 5 (by decide) [-1, 494, 1972, 51400, 134208, 543744] hcheck n hz
    · intro he
      have hpoly : skew634 n 7 = 4 * horner [-1, 729, 2810, 89190, 241991, 1122561] n := by
        norm_num [skew634,horner,List.foldl] <;> ring
      have hcheck : ∀ r : Fin 37, ¬ Int.ModEq 37 (horner [-1, 729, 2810, 89190, 241991, 1122561] r.val) 0 := by decide +kernel
      rw [hpoly] at he
      have hz := (mul_eq_zero.mp he).resolve_left (by decide : (4:ℤ) ≠ 0)
      exact no_root_modulo 37 (by decide) [-1, 729, 2810, 89190, 241991, 1122561] hcheck n hz
    · intro he
      have hpoly : skew634 n 8 = 3 * horner [-1, 1132, 4212, 161072, 452608, 2373120] n := by
        norm_num [skew634,horner,List.foldl] <;> ring
      have hcheck : ∀ r : Fin 29, ¬ Int.ModEq 29 (horner [-1, 1132, 4212, 161072, 452608, 2373120] r.val) 0 := by decide +kernel
      rw [hpoly] at he
      have hz := (mul_eq_zero.mp he).resolve_left (by decide : (3:ℤ) ≠ 0)
      exact no_root_modulo 29 (by decide) [-1, 1132, 4212, 161072, 452608, 2373120] hcheck n hz
    · intro he
      have hpoly : skew634 n 9 = 2 * horner [-1, 1955, 7018, 320386, 929943, 5453019] n := by
        norm_num [skew634,horner,List.foldl] <;> ring
      have hcheck : ∀ r : Fin 29, ¬ Int.ModEq 29 (horner [-1, 1955, 7018, 320386, 929943, 5453019] r.val) 0 := by decide +kernel
      rw [hpoly] at he
      have hz := (mul_eq_zero.mp he).resolve_left (by decide : (2:ℤ) ≠ 0)
      exact no_root_modulo 29 (by decide) [-1, 1955, 7018, 320386, 929943, 5453019] hcheck n hz
    · intro he
      have hpoly : skew634 n 10 = 1 * horner [-1, 4458, 15428, 834168, 2495744, 16222080] n := by
        norm_num [skew634,horner,List.foldl] <;> ring
      have hcheck : ∀ r : Fin 23, ¬ Int.ModEq 23 (horner [-1, 4458, 15428, 834168, 2495744, 16222080] r.val) 0 := by decide +kernel
      rw [hpoly] at he
      have hz := (mul_eq_zero.mp he).resolve_left (by decide : (1:ℤ) ≠ 0)
      exact no_root_modulo 23 (by decide) [-1, 4458, 15428, 834168, 2495744, 16222080] hcheck n hz
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew634 n 11 = 5040*x^4 + 8100960*x^3 + 4883901120*x^2 + 1308905592960*x + 131575525885440 := by
        dsimp [skew634,x]; ring
      rw [he]
      exact ne_of_gt (by positivity)

private theorem skew634_exclude {n i : ℕ} (hn : 400 < n) (h : i+6 ≤ n/2)
    (he : n.choose i + n.choose (i+6) = n.choose (i+2) + n.choose (i+3)) : False := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-12
  have hw := weight_collision (a := 2) (b := 3) (d := 6) (by omega : i+6 ≤ n) (by decide) (by decide) he
  have hid : 32*(weight n i 6 0 + weight n i 6 6 - weight n i 6 2 - weight n i 6 3) = (skew634 n t) := by
    norm_num [weight,rising,falling,t,skew634,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  have hv : skew634 n t = 0 := hid.symm
  apply skew634_no_root (by exact_mod_cast hn) (by dsimp [t]; omega) (by dsimp [t]; omega) hv

private def skew635 (n t : ℤ) := n^5*t - n^5 + 7*n^4*t^2 + 99*n^4*t + 254*n^4 + 22*n^3*t^2 + 334*n^3*t + 844*n^3 + 8*n^2*t^4 + 202*n^2*t^3 + 1830*n^2*t^2 + 7136*n^2*t + 9544*n^2 - n*t^5 - 21*n*t^4 - 94*n*t^3 + 596*n*t^2 + 5520*n*t + 10080*n + t^6 + 35*t^5 + 476*t^4 + 3184*t^3 + 10920*t^2 + 18144*t + 11520

private theorem skew635_no_root {n t : ℤ} (hn : 400 < n) (ht : 0 ≤ t)
    (hw : t+12 ≤ n) : skew635 n t ≠ 0 := by
  by_cases hT : 1 ≤ t
  · let x := n-t-12
    let y := t-1
    have hx : 0 ≤ x := by dsimp [x]; omega
    have hy : 0 ≤ y := by dsimp [y]; omega
    have he : skew635 n t = x^5*y + 12*x^4*y^2 + 178*x^4*y + 360*x^4 + 38*x^3*y^3 + 1098*x^3*y^2 + 9384*x^3*y + 19920*x^3 + 60*x^2*y^4 + 2460*x^2*y^3 + 36432*x^2*y^2 + 222488*x^2*y + 430560*x^2 + 48*x*y^5 + 2520*x*y^4 + 52048*x*y^3 + 522648*x*y^2 + 2492240*x*y + 4274880*x + 16*y^6 + 1008*y^5 + 26320*y^4 + 362640*y^3 + 2755744*y^2 + 10770432*y + 16335360 := by
      dsimp [skew635,x,y]; ring
    rw [he]
    exact ne_of_gt (by positivity)
  · interval_cases t
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew635 n 0 = -(x^5 + 1751*x^4 + 1199750*x^3 + 398726410*x^2 + 63357095289*x + 3745012483359) := by
        dsimp [skew635,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))

private theorem skew635_exclude {n i : ℕ} (hn : 400 < n) (h : i+6 ≤ n/2)
    (he : n.choose i + n.choose (i+6) = n.choose (i+1) + n.choose (i+3)) : False := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-12
  have hw := weight_collision (a := 1) (b := 3) (d := 6) (by omega : i+6 ≤ n) (by decide) (by decide) he
  have hid : 16*(weight n i 6 0 + weight n i 6 6 - weight n i 6 1 - weight n i 6 3) = (skew635 n t) := by
    norm_num [weight,rising,falling,t,skew635,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  have hv : skew635 n t = 0 := hid.symm
  apply skew635_no_root (by exact_mod_cast hn) (by dsimp [t]; omega) (by dsimp [t]; omega) hv

private def skew644 (n t : ℤ) := n^4*t - 2*n^4 + 8*n^3*t^2 + 116*n^3*t + 312*n^3 - 2*n^2*t^3 - 12*n^2*t^2 + 220*n^2*t + 968*n^2 + 8*n*t^4 + 172*n*t^3 + 1256*n*t^2 + 3888*n*t + 4512*n + t^5 + 46*t^4 + 692*t^3 + 4424*t^2 + 12192*t + 11520

private theorem skew644_no_root {n t : ℤ} (hn : 400 < n) (ht : 0 ≤ t)
    (hw : t+12 ≤ n) : skew644 n t ≠ 0 := by
  by_cases hT : 2 ≤ t
  · let x := n-t-12
    let y := t-2
    have hx : 0 ≤ x := by dsimp [x]; omega
    have hy : 0 ≤ y := by dsimp [y]; omega
    have he : skew644 n t = x^4*y + 12*x^3*y^2 + 204*x^3*y + 576*x^3 + 28*x^2*y^3 + 924*x^2*y^2 + 9268*x^2*y + 25536*x^2 + 32*x*y^4 + 1416*x*y^3 + 23320*x*y^2 + 164448*x*y + 395136*x + 16*y^5 + 864*y^4 + 18640*y^3 + 200640*y^2 + 1065664*y + 2167296 := by
      dsimp [skew644,x,y]; ring
    rw [he]
    exact ne_of_gt (by positivity)
  · interval_cases t
    · let x := n-401
      have hx : 0 ≤ x := by dsimp [x]; omega
      have he : skew644 n 0 = -(2*x^4 + 2896*x^3 + 1553308*x^2 + 364559024*x + 31438312290) := by
        dsimp [skew644,x]; ring
      rw [he]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    · intro he
      have hpoly : skew644 n 1 = 1 * horner [-1, 436, 1174, 9836, 28875] n := by
        norm_num [skew644,horner,List.foldl] <;> ring
      have hcheck : ∀ r : Fin 13, ¬ Int.ModEq 13 (horner [-1, 436, 1174, 9836, 28875] r.val) 0 := by decide +kernel
      rw [hpoly] at he
      have hz := (mul_eq_zero.mp he).resolve_left (by decide : (1:ℤ) ≠ 0)
      exact no_root_modulo 13 (by decide) [-1, 436, 1174, 9836, 28875] hcheck n hz

private theorem skew644_exclude {n i : ℕ} (hn : 400 < n) (h : i+6 ≤ n/2)
    (he : n.choose i + n.choose (i+6) = n.choose (i+2) + n.choose (i+2)) : False := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-12
  have hw := weight_collision (a := 2) (b := 2) (d := 6) (by omega : i+6 ≤ n) (by decide) (by decide) he
  have hid : 16*(weight n i 6 0 + weight n i 6 6 - weight n i 6 2 - weight n i 6 2) = ((n:ℤ)+1) * (skew644 n t) := by
    norm_num [weight,rising,falling,t,skew644,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  have hf : ((n:ℤ)+1) ≠ 0 := by positivity
  have hv : skew644 n t = 0 := (mul_eq_zero.mp hid.symm).resolve_left hf
  apply skew644_no_root (by exact_mod_cast hn) (by dsimp [t]; omega) (by dsimp [t]; omega) hv

private def skew645 (n t : ℤ) := 3*n^5*t + 5*n^5 + 13*n^4*t^2 + 207*n^4*t + 620*n^4 - 2*n^3*t^3 - 14*n^3*t^2 + 356*n^3*t + 1660*n^3 + 18*n^2*t^4 + 430*n^2*t^3 + 3524*n^2*t^2 + 12188*n^2*t + 15280*n^2 - n*t^5 + 9*n*t^4 + 604*n*t^3 + 6020*n*t^2 + 22080*n*t + 26880*n + t^6 + 35*t^5 + 496*t^4 + 3652*t^3 + 14608*t^2 + 29568*t + 23040

private theorem skew645_no_root {n t : ℤ} (hn : 400 < n) (ht : 0 ≤ t)
    (hw : t+12 ≤ n) : skew645 n t ≠ 0 := by
  let x := n-t-12
  let y := t-0
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hy : 0 ≤ y := by dsimp [y]; omega
  have he : skew645 n t = 3*x^5*y + 5*x^5 + 28*x^4*y^2 + 412*x^4*y + 920*x^4 + 80*x^3*y^3 + 2208*x^3*y^2 + 18292*x^3*y + 38620*x^3 + 120*x^2*y^4 + 4560*x^2*y^3 + 63608*x^2*y^2 + 371552*x^2*y + 697120*x^2 + 96*x*y^5 + 4560*x*y^4 + 86080*x*y^3 + 801648*x*y^2 + 3604448*x*y + 5914560*x + 32*y^6 + 1824*y^5 + 43040*y^4 + 538080*y^3 + 3747008*y^2 + 13618176*y + 19514880 := by
    dsimp [skew645,x,y]; ring
  rw [he]
  exact ne_of_gt (by positivity)

private theorem skew645_exclude {n i : ℕ} (hn : 400 < n) (h : i+6 ≤ n/2)
    (he : n.choose i + n.choose (i+6) = n.choose (i+1) + n.choose (i+2)) : False := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-12
  have hw := weight_collision (a := 1) (b := 2) (d := 6) (by omega : i+6 ≤ n) (by decide) (by decide) he
  have hid : 32*(weight n i 6 0 + weight n i 6 6 - weight n i 6 1 - weight n i 6 2) = (skew645 n t) := by
    norm_num [weight,rising,falling,t,skew645,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  have hv : skew645 n t = 0 := hid.symm
  apply skew645_no_root (by exact_mod_cast hn) (by dsimp [t]; omega) (by dsimp [t]; omega) hv

private def skew655 (n t : ℤ) := 2*n^5*t + 7*n^5 + 5*n^4*t^2 + 90*n^4*t + 310*n^4 - 10*n^3*t^2 + 20*n^3*t + 380*n^3 + 10*n^2*t^4 + 260*n^2*t^3 + 2280*n^2*t^2 + 8080*n^2*t + 9800*n^2 - 2*n*t^5 - 45*n*t^4 - 260*n*t^3 + 340*n*t^2 + 6000*n*t + 10848*n + t^6 + 34*t^5 + 450*t^4 + 2960*t^3 + 10184*t^2 + 17376*t + 11520

private theorem skew655_no_root {n t : ℤ} (hn : 400 < n) (ht : 0 ≤ t)
    (hw : t+12 ≤ n) : skew655 n t ≠ 0 := by
  let x := n-t-12
  let y := t-0
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hy : 0 ≤ y := by dsimp [y]; omega
  have he : skew655 n t = 2*x^5*y + 7*x^5 + 15*x^4*y^2 + 245*x^4*y + 730*x^4 + 40*x^3*y^3 + 1140*x^3*y^2 + 10140*x^3*y + 25340*x^3 + 60*x^2*y^4 + 2280*x^2*y^3 + 32280*x^2*y^2 + 197140*x^2*y + 412280*x^2 + 48*x*y^5 + 2280*x*y^4 + 43040*x*y^3 + 403560*x*y^2 + 1862560*x*y + 3278688*x + 16*y^6 + 912*y^5 + 21520*y^4 + 269040*y^3 + 1879264*y^2 + 6930048*y + 10379520 := by
    dsimp [skew655,x,y]; ring
  rw [he]
  exact ne_of_gt (by positivity)

private theorem skew655_exclude {n i : ℕ} (hn : 400 < n) (h : i+6 ≤ n/2)
    (he : n.choose i + n.choose (i+6) = n.choose (i+1) + n.choose (i+1)) : False := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-12
  have hw := weight_collision (a := 1) (b := 1) (d := 6) (by omega : i+6 ≤ n) (by decide) (by decide) he
  have hid : 16*(weight n i 6 0 + weight n i 6 6 - weight n i 6 1 - weight n i 6 1) = (skew655 n t) := by
    norm_num [weight,rising,falling,t,skew655,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  have hv : skew655 n t = 0 := hid.symm
  apply skew655_no_root (by exact_mod_cast hn) (by dsimp [t]; omega) (by dsimp [t]; omega) hv

private theorem left_short_exclude {n i d a b : ℕ} (hn : 400 < n) (h : i+d ≤ n/2)
    (ha : 0 < a) (hab : a ≤ b) (hs : a+b < d) (hd : d ≤ 6)
    (he : n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+b)) : False := by
  have hd3 : 3 ≤ d := by omega
  interval_cases d
  · have hh : a ≤ 1 := by omega
    interval_cases a
    · have hb0 : 1 ≤ b := by omega
      have hb1 : b ≤ 1 := by omega
      interval_cases b
      · exact skew322_exclude hn h he
  · have hh : a ≤ 1 := by omega
    interval_cases a
    · have hb0 : 1 ≤ b := by omega
      have hb1 : b ≤ 2 := by omega
      interval_cases b
      · exact skew433_exclude hn h he
      · exact skew423_exclude hn h he
  · have hh : a ≤ 2 := by omega
    interval_cases a
    · have hb0 : 1 ≤ b := by omega
      have hb1 : b ≤ 3 := by omega
      interval_cases b
      · exact skew544_exclude hn h he
      · exact skew534_exclude hn h he
      · exact skew524_exclude hn h he
    · have hb0 : 2 ≤ b := by omega
      have hb1 : b ≤ 2 := by omega
      interval_cases b
      · exact skew533_exclude hn h he
  · have hh : a ≤ 2 := by omega
    interval_cases a
    · have hb0 : 1 ≤ b := by omega
      have hb1 : b ≤ 4 := by omega
      interval_cases b
      · exact skew655_exclude hn h he
      · exact skew645_exclude hn h he
      · exact skew635_exclude hn h he
      · exact skew625_exclude hn h he
    · have hb0 : 2 ≤ b := by omega
      have hb1 : b ≤ 3 := by omega
      interval_cases b
      · exact skew644_exclude hn h he
      · exact skew634_exclude hn h he

set_option maxHeartbeats 2000000 in
/-- The denominator-cleared equation for each remaining short shape. -/
private def residualPolynomial (n t : ℤ) : ℕ → ℕ → ℕ → ℤ
  | 3, 1, 1 => -n^2*t - 7*n^2 + 4*n*t^2 + 18*n*t + 2*n + t^3 + 13*t^2 + 42*t + 24
  | 4, 1, 1 => -n^3*t - 7*n^3 + 3*n^2*t^2 + 15*n^2*t - 6*n^2 + n*t^3 + 15*n*t^2 + 48*n*t - 8*n + t^4 + 17*t^3 + 98*t^2 + 208*t + 96
  | 4, 1, 2 => -n^3*t - 11*n^3 + 7*n^2*t^2 + 47*n^2*t + 30*n^2 + n*t^3 + 27*n*t^2 + 144*n*t + 128*n + t^4 + 17*t^3 + 106*t^2 + 272*t + 192
  | 5, 1, 1 => -3*n^4*t - 23*n^4 + 8*n^3*t^2 + 44*n^3*t - 44*n^3 + 2*n^2*t^3 + 30*n^2*t^2 + 16*n^2*t - 532*n^2 + 8*n*t^4 + 156*n*t^3 + 1004*n*t^2 + 2200*n*t + 464*n + t^5 + 33*t^4 + 384*t^3 + 1932*t^2 + 3920*t + 1920
  | 5, 1, 2 => -n^3*t - 10*n^3 + 5*n^2*t^2 + 38*n^2*t + 24*n^2 + n*t^3 + 22*n*t^2 + 100*n*t - 8*n + 3*t^4 + 62*t^3 + 444*t^2 + 1240*t + 960
  | 5, 1, 3 => -n^4*t - 15*n^4 + 10*n^3*t^2 + 90*n^3*t + 108*n^3 + 24*n^2*t^2 + 220*n^2*t + 252*n^2 + 6*n*t^4 + 110*n*t^3 + 692*n*t^2 + 1720*n*t + 1104*n + t^5 + 31*t^4 + 340*t^3 + 1628*t^2 + 3280*t + 1920
  | 5, 2, 2 => -n^4*t - 17*n^4 + 12*n^3*t^2 + 104*n^3*t + 100*n^3 + 2*n^2*t^3 + 78*n^2*t^2 + 536*n^2*t + 596*n^2 + 4*n*t^4 + 96*n*t^3 + 860*n*t^2 + 3160*n*t + 3344*n - t^5 - 21*t^4 - 136*t^3 - 156*t^2 + 1040*t + 1920
  | 6, 1, 1 => -2*n^5*t - 17*n^5 + 5*n^4*t^2 + 30*n^4*t - 50*n^4 - 10*n^3*t^2 - 260*n^3*t - 1300*n^3 + 10*n^2*t^4 + 220*n^2*t^3 + 1560*n^2*t^2 + 3440*n^2*t - 760*n^2 + 2*n*t^5 + 75*n*t^4 + 980*n*t^3 + 5380*n*t^2 + 10800*n*t + 1632*n + t^6 + 38*t^5 + 570*t^4 + 4240*t^3 + 15944*t^2 + 26592*t + 11520
  | 6, 1, 2 => -3*n^5*t - 31*n^5 + 13*n^4*t^2 + 105*n^4*t + 8*n^4 + 2*n^3*t^3 + 58*n^3*t^2 + 172*n^3*t - 1172*n^3 + 18*n^2*t^4 + 434*n^2*t^3 + 3596*n^2*t^2 + 11044*n^2*t + 6688*n^2 + n*t^5 + 69*n*t^4 + 1268*n*t^3 + 9332*n*t^2 + 27360*n*t + 20544*n + t^6 + 37*t^5 + 556*t^4 + 4316*t^3 + 17920*t^2 + 35904*t + 23040
  | 6, 1, 3 => -n^5*t - 13*n^5 + 7*n^4*t^2 + 69*n^4*t + 74*n^4 + 22*n^3*t^2 + 194*n^3*t + 4*n^3 + 8*n^2*t^4 + 182*n^2*t^3 + 1470*n^2*t^2 + 4816*n^2*t + 4264*n^2 + n*t^5 + 39*n*t^4 + 526*n*t^3 + 3116*n*t^2 + 7920*n*t + 5472*n + t^6 + 37*t^5 + 536*t^4 + 3824*t^3 + 13800*t^2 + 22752*t + 11520
  | 6, 1, 4 => -n^5*t - 19*n^5 + 13*n^4*t^2 + 147*n^4*t + 260*n^4 - 2*n^3*t^3 - 14*n^3*t^2 + 76*n^3*t - 20*n^3 + 18*n^2*t^4 + 390*n^2*t^3 + 2804*n^2*t^2 + 7548*n^2*t + 4720*n^2 + 3*n*t^5 + 129*n*t^4 + 1844*n*t^3 + 11060*n*t^2 + 26880*n*t + 17664*n + t^6 + 39*t^5 + 616*t^4 + 4932*t^3 + 20368*t^2 + 38784*t + 23040
  | 6, 2, 2 => -n^4*t - 14*n^4 + 8*n^3*t^2 + 76*n^3*t + 72*n^3 + 2*n^2*t^3 + 60*n^2*t^2 + 356*n^2*t + 56*n^2 + 8*n*t^4 + 212*n*t^3 + 1976*n*t^2 + 7248*n*t + 7392*n - t^5 - 14*t^4 + 76*t^3 + 1976*t^2 + 9312*t + 11520
  | 6, 2, 3 => -n^5*t - 23*n^5 + 17*n^4*t^2 + 183*n^4*t + 256*n^4 + 2*n^3*t^3 + 122*n^3*t^2 + 1080*n^3*t + 1436*n^3 + 14*n^2*t^4 + 358*n^2*t^3 + 3416*n^2*t^2 + 13796*n^2*t + 16736*n^2 - n*t^5 - 3*n*t^4 + 360*n*t^3 + 4804*n*t^2 + 21600*n*t + 28224*n + t^6 + 35*t^5 + 488*t^4 + 3484*t^3 + 13632*t^2 + 28224*t + 23040
  | _, _, _ => 1

private theorem polynomial311 {n i : ℕ} (h : i+3 ≤ n/2)
    (he : n.choose i + n.choose (i+3) = n.choose (i+2) + n.choose (i+2)) :
    residualPolynomial n ((n:ℤ)-2*(i:ℤ)-6) 3 1 1 = 0 := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-6
  have hw := weight_collision (a := 2) (b := 2) (d := 3) (by omega : i+3 ≤ n) (by decide) (by decide) he
  have hid : 4*(weight n i 3 0 + weight n i 3 3 - weight n i 3 2 - weight n i 3 2) = residualPolynomial n t 3 1 1 := by
    norm_num [weight,rising,falling,t,residualPolynomial,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  exact hid.symm

private theorem polynomial411 {n i : ℕ} (h : i+4 ≤ n/2)
    (he : n.choose i + n.choose (i+4) = n.choose (i+3) + n.choose (i+3)) :
    residualPolynomial n ((n:ℤ)-2*(i:ℤ)-8) 4 1 1 = 0 := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-8
  have hw := weight_collision (a := 3) (b := 3) (d := 4) (by omega : i+4 ≤ n) (by decide) (by decide) he
  have hid : 4*(weight n i 4 0 + weight n i 4 4 - weight n i 4 3 - weight n i 4 3) = residualPolynomial n t 4 1 1 := by
    norm_num [weight,rising,falling,t,residualPolynomial,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  exact hid.symm

private theorem polynomial412 {n i : ℕ} (h : i+4 ≤ n/2)
    (he : n.choose i + n.choose (i+4) = n.choose (i+2) + n.choose (i+3)) :
    residualPolynomial n ((n:ℤ)-2*(i:ℤ)-8) 4 1 2 = 0 := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-8
  have hw := weight_collision (a := 2) (b := 3) (d := 4) (by omega : i+4 ≤ n) (by decide) (by decide) he
  have hid : 8*(weight n i 4 0 + weight n i 4 4 - weight n i 4 2 - weight n i 4 3) = residualPolynomial n t 4 1 2 := by
    norm_num [weight,rising,falling,t,residualPolynomial,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  exact hid.symm

private theorem polynomial511 {n i : ℕ} (h : i+5 ≤ n/2)
    (he : n.choose i + n.choose (i+5) = n.choose (i+4) + n.choose (i+4)) :
    residualPolynomial n ((n:ℤ)-2*(i:ℤ)-10) 5 1 1 = 0 := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-10
  have hw := weight_collision (a := 4) (b := 4) (d := 5) (by omega : i+5 ≤ n) (by decide) (by decide) he
  have hid : 16*(weight n i 5 0 + weight n i 5 5 - weight n i 5 4 - weight n i 5 4) = residualPolynomial n t 5 1 1 := by
    norm_num [weight,rising,falling,t,residualPolynomial,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  exact hid.symm

private theorem polynomial512 {n i : ℕ} (h : i+5 ≤ n/2)
    (he : n.choose i + n.choose (i+5) = n.choose (i+3) + n.choose (i+4)) :
    residualPolynomial n ((n:ℤ)-2*(i:ℤ)-10) 5 1 2 = 0 := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-10
  have hw := weight_collision (a := 3) (b := 4) (d := 5) (by omega : i+5 ≤ n) (by decide) (by decide) he
  have hid : 8*(weight n i 5 0 + weight n i 5 5 - weight n i 5 3 - weight n i 5 4) = ((n:ℤ)+1) * residualPolynomial n t 5 1 2 := by
    norm_num [weight,rising,falling,t,residualPolynomial,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  have hf : ((n:ℤ)+1) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hid.symm).resolve_left hf

private theorem polynomial513 {n i : ℕ} (h : i+5 ≤ n/2)
    (he : n.choose i + n.choose (i+5) = n.choose (i+2) + n.choose (i+4)) :
    residualPolynomial n ((n:ℤ)-2*(i:ℤ)-10) 5 1 3 = 0 := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-10
  have hw := weight_collision (a := 2) (b := 4) (d := 5) (by omega : i+5 ≤ n) (by decide) (by decide) he
  have hid : 16*(weight n i 5 0 + weight n i 5 5 - weight n i 5 2 - weight n i 5 4) = residualPolynomial n t 5 1 3 := by
    norm_num [weight,rising,falling,t,residualPolynomial,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  exact hid.symm

private theorem polynomial522 {n i : ℕ} (h : i+5 ≤ n/2)
    (he : n.choose i + n.choose (i+5) = n.choose (i+3) + n.choose (i+3)) :
    residualPolynomial n ((n:ℤ)-2*(i:ℤ)-10) 5 2 2 = 0 := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-10
  have hw := weight_collision (a := 3) (b := 3) (d := 5) (by omega : i+5 ≤ n) (by decide) (by decide) he
  have hid : 16*(weight n i 5 0 + weight n i 5 5 - weight n i 5 3 - weight n i 5 3) = residualPolynomial n t 5 2 2 := by
    norm_num [weight,rising,falling,t,residualPolynomial,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  exact hid.symm

private theorem polynomial611 {n i : ℕ} (h : i+6 ≤ n/2)
    (he : n.choose i + n.choose (i+6) = n.choose (i+5) + n.choose (i+5)) :
    residualPolynomial n ((n:ℤ)-2*(i:ℤ)-12) 6 1 1 = 0 := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-12
  have hw := weight_collision (a := 5) (b := 5) (d := 6) (by omega : i+6 ≤ n) (by decide) (by decide) he
  have hid : 16*(weight n i 6 0 + weight n i 6 6 - weight n i 6 5 - weight n i 6 5) = residualPolynomial n t 6 1 1 := by
    norm_num [weight,rising,falling,t,residualPolynomial,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  exact hid.symm

private theorem polynomial612 {n i : ℕ} (h : i+6 ≤ n/2)
    (he : n.choose i + n.choose (i+6) = n.choose (i+4) + n.choose (i+5)) :
    residualPolynomial n ((n:ℤ)-2*(i:ℤ)-12) 6 1 2 = 0 := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-12
  have hw := weight_collision (a := 4) (b := 5) (d := 6) (by omega : i+6 ≤ n) (by decide) (by decide) he
  have hid : 32*(weight n i 6 0 + weight n i 6 6 - weight n i 6 4 - weight n i 6 5) = residualPolynomial n t 6 1 2 := by
    norm_num [weight,rising,falling,t,residualPolynomial,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  exact hid.symm

private theorem polynomial613 {n i : ℕ} (h : i+6 ≤ n/2)
    (he : n.choose i + n.choose (i+6) = n.choose (i+3) + n.choose (i+5)) :
    residualPolynomial n ((n:ℤ)-2*(i:ℤ)-12) 6 1 3 = 0 := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-12
  have hw := weight_collision (a := 3) (b := 5) (d := 6) (by omega : i+6 ≤ n) (by decide) (by decide) he
  have hid : 16*(weight n i 6 0 + weight n i 6 6 - weight n i 6 3 - weight n i 6 5) = residualPolynomial n t 6 1 3 := by
    norm_num [weight,rising,falling,t,residualPolynomial,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  exact hid.symm

private theorem polynomial614 {n i : ℕ} (h : i+6 ≤ n/2)
    (he : n.choose i + n.choose (i+6) = n.choose (i+2) + n.choose (i+5)) :
    residualPolynomial n ((n:ℤ)-2*(i:ℤ)-12) 6 1 4 = 0 := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-12
  have hw := weight_collision (a := 2) (b := 5) (d := 6) (by omega : i+6 ≤ n) (by decide) (by decide) he
  have hid : 32*(weight n i 6 0 + weight n i 6 6 - weight n i 6 2 - weight n i 6 5) = residualPolynomial n t 6 1 4 := by
    norm_num [weight,rising,falling,t,residualPolynomial,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  exact hid.symm

private theorem polynomial622 {n i : ℕ} (h : i+6 ≤ n/2)
    (he : n.choose i + n.choose (i+6) = n.choose (i+4) + n.choose (i+4)) :
    residualPolynomial n ((n:ℤ)-2*(i:ℤ)-12) 6 2 2 = 0 := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-12
  have hw := weight_collision (a := 4) (b := 4) (d := 6) (by omega : i+6 ≤ n) (by decide) (by decide) he
  have hid : 16*(weight n i 6 0 + weight n i 6 6 - weight n i 6 4 - weight n i 6 4) = ((n:ℤ)+1) * residualPolynomial n t 6 2 2 := by
    norm_num [weight,rising,falling,t,residualPolynomial,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  have hf : ((n:ℤ)+1) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hid.symm).resolve_left hf

private theorem polynomial623 {n i : ℕ} (h : i+6 ≤ n/2)
    (he : n.choose i + n.choose (i+6) = n.choose (i+3) + n.choose (i+4)) :
    residualPolynomial n ((n:ℤ)-2*(i:ℤ)-12) 6 2 3 = 0 := by
  let t : ℤ := (n:ℤ)-2*(i:ℤ)-12
  have hw := weight_collision (a := 3) (b := 4) (d := 6) (by omega : i+6 ≤ n) (by decide) (by decide) he
  have hid : 32*(weight n i 6 0 + weight n i 6 6 - weight n i 6 3 - weight n i 6 4) = residualPolynomial n t 6 2 3 := by
    norm_num [weight,rising,falling,t,residualPolynomial,Finset.prod_range_succ] <;> ring
  rw [hw,mul_zero] at hid
  exact hid.symm

private theorem residual_eq {n i d a b : ℕ} (h : i+d ≤ n/2)
    (ha : 0 < a) (hab : a ≤ b) (hs : a+b < d) (hd : d ≤ 6)
    (he : n.choose i + n.choose (i+d) = n.choose (i+(d-b)) + n.choose (i+(d-a))) :
    residualPolynomial n ((n:ℤ)-2*(i:ℤ)-2*(d:ℤ)) d a b = 0 := by
  have hd3 : 3 ≤ d := by omega
  interval_cases d
  · have hh : a ≤ 1 := by omega
    interval_cases a
    · have hb0 : 1 ≤ b := by omega
      have hb1 : b ≤ 1 := by omega
      interval_cases b
      · exact polynomial311 h he
  · have hh : a ≤ 1 := by omega
    interval_cases a
    · have hb0 : 1 ≤ b := by omega
      have hb1 : b ≤ 2 := by omega
      interval_cases b
      · exact polynomial411 h he
      · exact polynomial412 h he
  · have hh : a ≤ 2 := by omega
    interval_cases a
    · have hb0 : 1 ≤ b := by omega
      have hb1 : b ≤ 3 := by omega
      interval_cases b
      · exact polynomial511 h he
      · exact polynomial512 h he
      · exact polynomial513 h he
    · have hb0 : 2 ≤ b := by omega
      have hb1 : b ≤ 2 := by omega
      interval_cases b
      · exact polynomial522 h he
  · have hh : a ≤ 2 := by omega
    interval_cases a
    · have hb0 : 1 ≤ b := by omega
      have hb1 : b ≤ 4 := by omega
      interval_cases b
      · exact polynomial611 h he
      · exact polynomial612 h he
      · exact polynomial613 h he
      · exact polynomial614 h he
    · have hb0 : 2 ≤ b := by omega
      have hb1 : b ≤ 3 := by omega
      interval_cases b
      · exact polynomial622 h he
      · exact polynomial623 h he

private theorem choose_rises (n : ℕ) : StrictMonoOn (n.choose) (Set.Iic (n/2)) := by
  apply strictMonoOn_Iic_of_lt_succ
  intro i hi
  have h := Nat.choose_succ_right_eq n i
  have hc : 0 < n.choose i := Nat.choose_pos (by omega)
  have hlt : i+1 < n-i := by
    change i+1 ≤ n/2 at hi
    omega
  have hm : n.choose i * (i+1) < n.choose (i+1) * (i+1) := by
    rw [h]
    exact Nat.mul_lt_mul_of_pos_left hlt hc
  exact Nat.lt_of_mul_lt_mul_right hm

private theorem normalize_collision {n i j k l : ℕ} (hij : i ≤ j) (hkl : k ≤ l)
    (hj : j ≤ n/2) (hl : l ≤ n/2) (hne : (i,j) ≠ (k,l))
    (he : n.choose i + n.choose j = n.choose k + n.choose l) :
    ∃ i d a b : ℕ, 0 < a ∧ a ≤ b ∧ b < d ∧ i+d ≤ n/2 ∧
      n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+b) := by
  have hf := choose_rises n
  have hi : i ∈ Set.Iic (n/2) := hij.trans hj
  have hk : k ∈ Set.Iic (n/2) := hkl.trans hl
  have hfirst : i ≠ k := by
    intro h
    subst k
    have heq : n.choose j = n.choose l := by omega
    have hjl := hf.injOn hj hl heq
    subst l
    exact hne rfl
  have order (i j k l : ℕ) (hij : i ≤ j) (hkl : k ≤ l) (hj : j ≤ n/2) (hl : l ≤ n/2)
      (hik : i < k) (he : n.choose i+n.choose j = n.choose k+n.choose l) :
      ∃ i d a b : ℕ, 0 < a ∧ a ≤ b ∧ b < d ∧ i+d ≤ n/2 ∧
        n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+b) := by
    have ha := hf (show i ∈ Set.Iic (n/2) from hij.trans hj) (show k ∈ Set.Iic (n/2) from hkl.trans hl) hik
    have hl' : l < j := by
      by_contra! h
      have hb := hf.monotoneOn hj hl h
      omega
    refine ⟨i,j-i,k-i,l-i,by omega,by omega,by omega,by omega,?_⟩
    rw [Nat.add_sub_of_le hij,Nat.add_sub_of_le hik.le,Nat.add_sub_of_le (hik.le.trans hkl)]
    exact he
  rcases lt_or_gt_of_ne hfirst with h | h
  · exact order i j k l hij hkl hj hl h he
  · exact order k l i j hkl hij hl hj h he.symm

private theorem ordered_collision {n : ℕ} (h : (OMA.S_oeis_a394957.sumset n).card < (n/2+2).choose 2) :
    ∃ i d a b : ℕ, 0 < a ∧ a ≤ b ∧ b < d ∧ i+d ≤ n/2 ∧
      n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+b) := by
  let dom := (((range (n/2+1)) ×ˢ (range (n/2+1))).filter fun ij : ℕ × ℕ => ij.1 ≤ ij.2)
  let value := fun ij : ℕ × ℕ => n.choose ij.1+n.choose ij.2
  have hcard : (dom.image value).card < dom.card := by
    change (dom.image value).card < (n/2+2).choose 2 at h
    simpa [dom,OMA.R_oeis_a394957_R1.dom_card] using h
  have hno := Finset.not_injOn_of_card_image_lt hcard
  simp only [Set.InjOn, not_forall] at hno
  obtain ⟨⟨i,j⟩,hij,⟨k,l⟩,hkl,he,hne⟩ := hno
  simp only [dom, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij hkl
  exact normalize_collision hij.2 hkl.2 (by omega) (by omega) hne he

private theorem collision_ratio_bound {n i d a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbd : b < d)
    (hj : i+d ≤ n/2) (he : n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+b)) :
    n+1 < 3*(i+d) := by
  let j := i+d
  have hj0 : 0 < j := by dsimp [j]; omega
  have hprev : j-1+1 = j := Nat.sub_add_cancel hj0
  have hmono := (choose_rises n).monotoneOn
  have hprevle : j-1 ∈ Set.Iic (n/2) := by change j-1 ≤ n/2; dsimp [j]; omega
  have hja : n.choose (i+a) ≤ n.choose (j-1) := by
    exact hmono (show i+a ∈ Set.Iic (n/2) from by change i+a ≤ n/2; omega) hprevle (by dsimp [j]; omega)
  have hjb : n.choose (i+b) ≤ n.choose (j-1) := by
    exact hmono (show i+b ∈ Set.Iic (n/2) from by change i+b ≤ n/2; omega) hprevle (by dsimp [j]; omega)
  have hpos : 0 < n.choose i := Nat.choose_pos (by omega)
  have hjp : n.choose j < 2*n.choose (j-1) := by dsimp [j] at *; omega
  have mul := Nat.mul_lt_mul_of_pos_right hjp hj0
  have hrule := Nat.choose_succ_right_eq n (j-1)
  rw [hprev] at hrule
  rw [hrule, show 2*n.choose (j-1)*j = n.choose (j-1)*(2*j) by ring] at mul
  have := Nat.lt_of_mul_lt_mul_left mul
  dsimp [j] at *
  omega

private theorem upper_bound_311 {n t : ℤ} (ht : 0 ≤ t)
    (hn : 18*(t+6) ≤ n) : residualPolynomial n t 3 1 1 < 0 := by
  let x := n-18*(t+6)
  have hx : 0 ≤ x := sub_nonneg.mpr hn
  have hzero : 0 ≤ 251*t^3 + 32*t^2*x + 5387*t^2 + t*x^2 + 450*t*x + 36858*t + 7*x^2 + 1510*x := by positivity
  have he : -residualPolynomial n t 3 1 1 = 81408 + (251*t^3 + 32*t^2*x + 5387*t^2 + t*x^2 + 450*t*x + 36858*t + 7*x^2 + 1510*x) := by
    simp only [residualPolynomial]
    dsimp only [x]
    ring
  apply neg_pos.mp
  rw [he]
  positivity

private theorem upper_bound_411 {n t : ℤ} (ht : 0 ≤ t)
    (hn : 18*(t+6) ≤ n) : residualPolynomial n t 4 1 1 < 0 := by
  let x := n-18*(t+6)
  have hx : 0 ≤ x := sub_nonneg.mpr hn
  have hzero : 0 ≤ 4841*t^4 + 863*t^3*x + 128881*t^3 + 51*t^2*x^2 + 17265*t^2*x + 1270738*t^2 + t*x^3 + 687*t*x^2 + 113568*t*x + 5511824*t + 7*x^3 + 2274*x^2 + 246248*x := by positivity
  have he : -residualPolynomial n t 4 1 1 = 8888736 + (4841*t^4 + 863*t^3*x + 128881*t^3 + 51*t^2*x^2 + 17265*t^2*x + 1270738*t^2 + t*x^3 + 687*t*x^2 + 113568*t*x + 5511824*t + 7*x^3 + 2274*x^2 + 246248*x) := by
    simp only [residualPolynomial]
    dsimp only [x]
    ring
  apply neg_pos.mp
  rw [he]
  positivity

private theorem upper_bound_412 {n t : ℤ} (ht : 0 ≤ t)
    (hn : 18*(t+6) ≤ n) : residualPolynomial n t 4 1 2 < 0 := by
  let x := n-18*(t+6)
  have hx : 0 ≤ x := sub_nonneg.mpr hn
  have hzero : 0 ≤ 3545*t^4 + 719*t^3*x + 126073*t^3 + 47*t^2*x^2 + 19125*t^2*x + 1504874*t^2 + t*x^3 + 871*t*x^2 + 151920*t*x + 7505152*t + 11*x^3 + 3534*x^2 + 378304*x := by positivity
  have he : -residualPolynomial n t 4 1 2 = 13492896 + (3545*t^4 + 719*t^3*x + 126073*t^3 + 47*t^2*x^2 + 19125*t^2*x + 1504874*t^2 + t*x^3 + 871*t*x^2 + 151920*t*x + 7505152*t + 11*x^3 + 3534*x^2 + 378304*x) := by
    simp only [residualPolynomial]
    dsimp only [x]
    ring
  apply neg_pos.mp
  rw [he]
  positivity

private theorem upper_bound_511 {n t : ℤ} (ht : 0 ≤ t)
    (hn : 18*(t+6) ≤ n) : residualPolynomial n t 5 1 1 < 0 := by
  let x := n-18*(t+6)
  have hx : 0 ≤ x := sub_nonneg.mpr hn
  have hzero : 0 ≤ 267479*t^5 + 62128*t^4*x + 8855103*t^4 + 5398*t^3*x^2 + 1658508*t^3*x + 116389560*t^3 + 208*t^2*x^3 + 109698*t^2*x^2 + 16457620*t^2*x + 760056420*t^2 + 3*t*x^4 + 2908*t*x^3 + 734600*t*x^2 + 72050360*t*x + 2468148016*t + 23*x^4 + 9980*x^3 + 1624420*x^2 + 117547600*x := by positivity
  have he : -residualPolynomial n t 5 1 1 = 3190705152 + (267479*t^5 + 62128*t^4*x + 8855103*t^4 + 5398*t^3*x^2 + 1658508*t^3*x + 116389560*t^3 + 208*t^2*x^3 + 109698*t^2*x^2 + 16457620*t^2*x + 760056420*t^2 + 3*t*x^4 + 2908*t*x^3 + 734600*t*x^2 + 72050360*t*x + 2468148016*t + 23*x^4 + 9980*x^3 + 1624420*x^2 + 117547600*x) := by
    simp only [residualPolynomial]
    dsimp only [x]
    ring
  apply neg_pos.mp
  rw [he]
  positivity

private theorem upper_bound_512 {n t : ℤ} (ht : 0 ≤ t)
    (hn : 18*(t+6) ≤ n) : residualPolynomial n t 5 1 2 < 0 := by
  let x := n-18*(t+6)
  have hx : 0 ≤ x := sub_nonneg.mpr hn
  have hzero : 0 ≤ 4191*t^4 + 791*t^3*x + 130978*t^3 + 49*t^2*x^2 + 18914*t^2*x + 1461156*t^2 + t*x^3 + 826*t*x^2 + 142460*t*x + 7009832*t + 10*x^3 + 3216*x^2 + 344744*x := by positivity
  have he : -residualPolynomial n t 5 1 2 = 12317088 + (4191*t^4 + 791*t^3*x + 130978*t^3 + 49*t^2*x^2 + 18914*t^2*x + 1461156*t^2 + t*x^3 + 826*t*x^2 + 142460*t*x + 7009832*t + 10*x^3 + 3216*x^2 + 344744*x) := by
    simp only [residualPolynomial]
    dsimp only [x]
    ring
  apply neg_pos.mp
  rw [he]
  positivity

private theorem upper_bound_513 {n t : ℤ} (ht : 0 ≤ t)
    (hn : 18*(t+6) ≤ n) : residualPolynomial n t 5 1 3 < 0 := by
  let x := n-18*(t+6)
  have hx : 0 ≤ x := sub_nonneg.mpr hn
  have hzero : 0 ≤ 46547*t^5 + 13602*t^4*x + 2508989*t^4 + 1404*t^3*x^2 + 564730*t^3*x + 43900652*t^3 + 62*t^2*x^3 + 44364*t^2*x^2 + 7299532*t^2*x + 348875668*t^2 + t*x^4 + 1422*t*x^3 + 384692*t*x^2 + 38362904*t*x + 1311384560*t + 15*x^4 + 6372*x^3 + 1014516*x^2 + 71748048*x := by positivity
  have he : -residualPolynomial n t 5 1 3 = 1901624064 + (46547*t^5 + 13602*t^4*x + 2508989*t^4 + 1404*t^3*x^2 + 564730*t^3*x + 43900652*t^3 + 62*t^2*x^3 + 44364*t^2*x^2 + 7299532*t^2*x + 348875668*t^2 + t*x^4 + 1422*t*x^3 + 384692*t*x^2 + 38362904*t*x + 1311384560*t + 15*x^4 + 6372*x^3 + 1014516*x^2 + 71748048*x) := by
    simp only [residualPolynomial]
    dsimp only [x]
    ring
  apply neg_pos.mp
  rw [he]
  positivity

private theorem upper_bound_522 {n t : ℤ} (ht : 0 ≤ t)
    (hn : 18*(t+6) ≤ n) : residualPolynomial n t 5 2 2 < 0 := by
  let x := n-18*(t+6)
  have hx : 0 ≤ x := sub_nonneg.mpr hn
  have hzero : 0 ≤ 34273*t^5 + 11588*t^4*x + 2402589*t^4 + 1294*t^3*x^2 + 572088*t^3*x + 45920080*t^3 + 60*t^2*x^3 + 46794*t^2*x^2 + 7890628*t^2*x + 381715500*t^2 + t*x^4 + 1552*t*x^3 + 426928*t*x^2 + 42923096*t*x + 1474969072*t + 17*x^4 + 7244*x^3 + 1156732*x^2 + 82029136*x := by positivity
  have he : -residualPolynomial n t 5 2 2 = 2179545216 + (34273*t^5 + 11588*t^4*x + 2402589*t^4 + 1294*t^3*x^2 + 572088*t^3*x + 45920080*t^3 + 60*t^2*x^3 + 46794*t^2*x^2 + 7890628*t^2*x + 381715500*t^2 + t*x^4 + 1552*t*x^3 + 426928*t*x^2 + 42923096*t*x + 1474969072*t + 17*x^4 + 7244*x^3 + 1156732*x^2 + 82029136*x) := by
    simp only [residualPolynomial]
    dsimp only [x]
    ring
  apply neg_pos.mp
  rw [he]
  positivity

private theorem upper_bound_611 {n t : ℤ} (ht : 0 ≤ t)
    (hn : 18*(t+6) ≤ n) : residualPolynomial n t 6 1 1 < 0 := by
  let x := n-18*(t+6)
  have hx : 0 ≤ x := sub_nonneg.mpr hn
  have hzero : 0 ≤ 3250979*t^6 + 932758*t^5*x + 129696892*t^5 + 106910*t^4*x^2 + 31317405*t^4*x + 2141522970*t^4 + 6120*t^3*x^3 + 2916320*t^3*x^2 + 417136060*t^3*x + 18750541400*t^3 + 175*t^2*x^4 + 128530*t^2*x^3 + 29506200*t^2*x^2 + 2758750220*t^2*x + 91886969416*t^2 + 2*t*x^5 + 2580*t*x^4 + 885140*t*x^3 + 131487640*t*x^2 + 9068266800*t*x + 239102815008*t + 17*x^5 + 9230*x^4 + 2005780*x^3 + 218072200*x^2 + 11861750688*x := by positivity
  have he : -residualPolynomial n t 6 1 1 = 258234520320 + (3250979*t^6 + 932758*t^5*x + 129696892*t^5 + 106910*t^4*x^2 + 31317405*t^4*x + 2141522970*t^4 + 6120*t^3*x^3 + 2916320*t^3*x^2 + 417136060*t^3*x + 18750541400*t^3 + 175*t^2*x^4 + 128530*t^2*x^3 + 29506200*t^2*x^2 + 2758750220*t^2*x + 91886969416*t^2 + 2*t*x^5 + 2580*t*x^4 + 885140*t*x^3 + 131487640*t*x^2 + 9068266800*t*x + 239102815008*t + 17*x^5 + 9230*x^4 + 2005780*x^3 + 218072200*x^2 + 11861750688*x) := by
    simp only [residualPolynomial]
    dsimp only [x]
    ring
  apply neg_pos.mp
  rw [he]
  positivity

private theorem upper_bound_612 {n t : ℤ} (ht : 0 ≤ t)
    (hn : 18*(t+6) ≤ n) : residualPolynomial n t 6 1 2 < 0 := by
  let x := n-18*(t+6)
  have hx : 0 ≤ x := sub_nonneg.mpr hn
  have hzero : 0 ≤ 4286501*t^6 + 1268783*t^5*x + 184102541*t^5 + 149562*t^4*x^2 + 46055163*t^4*x + 3226435040*t^4 + 8782*t^3*x^3 + 4445602*t^3*x^2 + 652465756*t^3*x + 29678675260*t^3 + 257*t^2*x^4 + 203846*t^2*x^3 + 48031780*t^2*x^2 + 4537601452*t^2*x + 151638283664*t^2 + 3*t*x^5 + 4305*t*x^4 + 1509092*t*x^3 + 225508292*t*x^2 + 15554882880*t*x + 409008873984*t + 31*x^5 + 16732*x^4 + 3613556*x^3 + 390323888*x^2 + 21086813568*x := by positivity
  have he : -residualPolynomial n t 6 1 2 = 455799444480 + (4286501*t^6 + 1268783*t^5*x + 184102541*t^5 + 149562*t^4*x^2 + 46055163*t^4*x + 3226435040*t^4 + 8782*t^3*x^3 + 4445602*t^3*x^2 + 652465756*t^3*x + 29678675260*t^3 + 257*t^2*x^4 + 203846*t^2*x^3 + 48031780*t^2*x^2 + 4537601452*t^2*x + 151638283664*t^2 + 3*t*x^5 + 4305*t*x^4 + 1509092*t*x^3 + 225508292*t*x^2 + 15554882880*t*x + 409008873984*t + 31*x^5 + 16732*x^4 + 3613556*x^3 + 390323888*x^2 + 21086813568*x) := by
    simp only [residualPolynomial]
    dsimp only [x]
    ring
  apply neg_pos.mp
  rw [he]
  positivity

private theorem upper_bound_613 {n t : ℤ} (ht : 0 ≤ t)
    (hn : 18*(t+6) ≤ n) : residualPolynomial n t 6 1 3 < 0 := by
  let x := n-18*(t+6)
  have hx : 0 ≤ x := sub_nonneg.mpr hn
  have hzero : 0 ≤ 1152125*t^6 + 361295*t^5*x + 56152889*t^5 + 44704*t^4*x^2 + 14841897*t^4*x + 1072111504*t^4 + 2736*t^3*x^3 + 1509118*t^3*x^2 + 228263090*t^3*x + 10494989776*t^3 + 83*t^2*x^4 + 72986*t^2*x^3 + 17682990*t^2*x^2 + 1683643732*t^2*x + 56226871464*t^2 + t*x^5 + 1641*t*x^4 + 586750*t*x^3 + 87855344*t*x^2 + 6033541968*t*x + 157450737312*t + 13*x^5 + 6946*x^4 + 1484348*x^3 + 158578184*x^2 + 8469237024*x := by positivity
  have he : -residualPolynomial n t 6 1 3 = 180889655040 + (1152125*t^6 + 361295*t^5*x + 56152889*t^5 + 44704*t^4*x^2 + 14841897*t^4*x + 1072111504*t^4 + 2736*t^3*x^3 + 1509118*t^3*x^2 + 228263090*t^3*x + 10494989776*t^3 + 83*t^2*x^4 + 72986*t^2*x^3 + 17682990*t^2*x^2 + 1683643732*t^2*x + 56226871464*t^2 + t*x^5 + 1641*t*x^4 + 586750*t*x^3 + 87855344*t*x^2 + 6033541968*t*x + 157450737312*t + 13*x^5 + 6946*x^4 + 1484348*x^3 + 158578184*x^2 + 8469237024*x) := by
    simp only [residualPolynomial]
    dsimp only [x]
    ring
  apply neg_pos.mp
  rw [he]
  positivity

private theorem upper_bound_614 {n t : ℤ} (ht : 0 ≤ t)
    (hn : 18*(t+6) ≤ n) : residualPolynomial n t 6 1 4 < 0 := by
  let x := n-18*(t+6)
  have hx : 0 ≤ x := sub_nonneg.mpr hn
  have hzero : 0 ≤ 530657*t^6 + 222909*t^5*x + 44497419*t^5 + 33138*t^4*x^2 + 13700751*t^4*x + 1064480180*t^4 + 2306*t^3*x^3 + 1569822*t^3*x^2 + 252148060*t^3*x + 11823949620*t^3 + 77*t^2*x^4 + 84254*t^2*x^3 + 21397180*t^2*x^2 + 2061302860*t^2*x + 68701977728*t^2 + t*x^5 + 2103*t*x^4 + 773060*t*x^3 + 115885740*t*x^2 + 7896660384*t*x + 203563104576*t + 19*x^5 + 10000*x^4 + 2103860*x^3 + 221151200*x^2 + 11614207296*x := by positivity
  have he : -residualPolynomial n t 6 1 4 = 243767831040 + (530657*t^6 + 222909*t^5*x + 44497419*t^5 + 33138*t^4*x^2 + 13700751*t^4*x + 1064480180*t^4 + 2306*t^3*x^3 + 1569822*t^3*x^2 + 252148060*t^3*x + 11823949620*t^3 + 77*t^2*x^4 + 84254*t^2*x^3 + 21397180*t^2*x^2 + 2061302860*t^2*x + 68701977728*t^2 + t*x^5 + 2103*t*x^4 + 773060*t*x^3 + 115885740*t*x^2 + 7896660384*t*x + 203563104576*t + 19*x^5 + 10000*x^4 + 2103860*x^3 + 221151200*x^2 + 11614207296*x) := by
    simp only [residualPolynomial]
    dsimp only [x]
    ring
  apply neg_pos.mp
  rw [he]
  positivity

private theorem upper_bound_622 {n t : ℤ} (ht : 0 ≤ t)
    (hn : 18*(t+6) ≤ n) : residualPolynomial n t 6 2 2 < 0 := by
  let x := n-18*(t+6)
  have hx : 0 ≤ x := sub_nonneg.mpr hn
  have hzero : 0 ≤ 57529*t^5 + 15472*t^4*x + 2674166*t^4 + 1510*t^3*x^2 + 576508*t^3*x + 44079332*t^3 + 64*t^2*x^3 + 43788*t^2*x^2 + 7133944*t^2*x + 340193704*t^2 + t*x^4 + 1364*t*x^3 + 367708*t*x^2 + 36725424*t*x + 1259455584*t + 14*x^4 + 5976*x^3 + 956392*x^2 + 68004960*x := by positivity
  have he : -residualPolynomial n t 6 2 2 = 1812522240 + (57529*t^5 + 15472*t^4*x + 2674166*t^4 + 1510*t^3*x^2 + 576508*t^3*x + 44079332*t^3 + 64*t^2*x^3 + 43788*t^2*x^2 + 7133944*t^2*x + 340193704*t^2 + t*x^4 + 1364*t*x^3 + 367708*t*x^2 + 36725424*t*x + 1259455584*t + 14*x^4 + 5976*x^3 + 956392*x^2 + 68004960*x) := by
    simp only [residualPolynomial]
    dsimp only [x]
    ring
  apply neg_pos.mp
  rw [he]
  positivity

private theorem upper_bound_623 {n t : ℤ} (ht : 0 ≤ t)
    (hn : 18*(t+6) ≤ n) : residualPolynomial n t 6 2 3 < 0 := by
  let x := n-18*(t+6)
  have hx : 0 ≤ x := sub_nonneg.mpr hn
  have hzero : 0 ≤ 88793*t^6 + 125857*t^5*x + 37014535*t^5 + 25150*t^4*x^2 + 13104147*t^4*x + 1087612108*t^4 + 2014*t^3*x^3 + 1631198*t^3*x^2 + 274719816*t^3*x + 13167572012*t^3 + 73*t^2*x^4 + 92758*t^2*x^3 + 24385360*t^2*x^2 + 2387388476*t^2*x + 80318087760*t^2 + t*x^5 + 2427*t*x^4 + 912312*t*x^3 + 138243700*t*x^2 + 9485433216*t*x + 245704718592*t + 23*x^5 + 12164*x^4 + 2570692*x^3 + 271335856*x^2 + 14301786240*x := by positivity
  have he : -residualPolynomial n t 6 2 3 = 301109713920 + (88793*t^6 + 125857*t^5*x + 37014535*t^5 + 25150*t^4*x^2 + 13104147*t^4*x + 1087612108*t^4 + 2014*t^3*x^3 + 1631198*t^3*x^2 + 274719816*t^3*x + 13167572012*t^3 + 73*t^2*x^4 + 92758*t^2*x^3 + 24385360*t^2*x^2 + 2387388476*t^2*x + 80318087760*t^2 + t*x^5 + 2427*t*x^4 + 912312*t*x^3 + 138243700*t*x^2 + 9485433216*t*x + 245704718592*t + 23*x^5 + 12164*x^4 + 2570692*x^3 + 271335856*x^2 + 14301786240*x) := by
    simp only [residualPolynomial]
    dsimp only [x]
    ring
  apply neg_pos.mp
  rw [he]
  positivity

private theorem residual_upper_bound {n t d a b : ℕ} (hd : d ≤ 6) (ha : 0 < a)
    (hab : a ≤ b) (hs : a+b < d) (he : residualPolynomial n t d a b = 0) :
    n < 18*(t+6) := by
  by_contra! h
  have ht : (0 : ℤ) ≤ t := by positivity
  have hn : (18 : ℤ)*((t : ℤ)+6) ≤ n := by exact_mod_cast h
  have hd3 : 3 ≤ d := by omega
  have hnz : residualPolynomial n t d a b < 0 := by
    interval_cases d
    · have ha1 : a ≤ 1 := by omega
      interval_cases a
      · have hb0 : 1 ≤ b := by omega
        have hb1 : b ≤ 1 := by omega
        interval_cases b
        · exact upper_bound_311 ht hn
    · have ha1 : a ≤ 1 := by omega
      interval_cases a
      · have hb0 : 1 ≤ b := by omega
        have hb1 : b ≤ 2 := by omega
        interval_cases b
        · exact upper_bound_411 ht hn
        · exact upper_bound_412 ht hn
    · have ha1 : a ≤ 2 := by omega
      interval_cases a
      · have hb0 : 1 ≤ b := by omega
        have hb1 : b ≤ 3 := by omega
        interval_cases b
        · exact upper_bound_511 ht hn
        · exact upper_bound_512 ht hn
        · exact upper_bound_513 ht hn
      · have hb0 : 2 ≤ b := by omega
        have hb1 : b ≤ 2 := by omega
        interval_cases b
        · exact upper_bound_522 ht hn
    · have ha1 : a ≤ 2 := by omega
      interval_cases a
      · have hb0 : 1 ≤ b := by omega
        have hb1 : b ≤ 4 := by omega
        interval_cases b
        · exact upper_bound_611 ht hn
        · exact upper_bound_612 ht hn
        · exact upper_bound_613 ht hn
        · exact upper_bound_614 ht hn
      · have hb0 : 2 ≤ b := by omega
        have hb1 : b ≤ 3 := by omega
        interval_cases b
        · exact upper_bound_622 ht hn
        · exact upper_bound_623 ht hn
  omega

private def evaluate (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c+x*evaluate x cs

private theorem evaluate_append (x : ℤ) (as bs : List ℤ) :
    evaluate x (as++bs) = evaluate x as + x^as.length*evaluate x bs := by
  induction as with
  | nil => simp [evaluate]
  | cons a as ih =>
    simp only [List.cons_append, List.length_cons, evaluate, ih, pow_succ]
    ring

private theorem evaluate_nonpositive {x : ℤ} (hx : 0 ≤ x) {cs : List ℤ}
    (hc : ∀ c ∈ cs, c ≤ 0) : evaluate x cs ≤ 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    exact add_nonpos (hc c (by simp))
      (mul_nonpos_of_nonneg_of_nonpos hx (ih fun b hb => hc b (by simp [hb])))

private theorem evaluate_decreasing {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) {cs : List ℤ}
    (hc : ∀ c ∈ cs, c ≤ 0) : evaluate y cs ≤ evaluate x cs := by
  have hy : 0 ≤ y := hx.trans hxy
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have ht : ∀ b ∈ cs, b ≤ 0 := fun b hb => hc b (by simp [hb])
    have hm := mul_le_mul_of_nonneg_left (ih ht) hy
    have hn := mul_le_mul_of_nonpos_right hxy (evaluate_nonpositive hx ht)
    exact add_le_add_right (hm.trans hn) c

private theorem scaled_evaluate {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) {cs : List ℤ}
    (hc : ∀ c ∈ cs, 0 ≤ c) : x^cs.length * evaluate y cs ≤ y^cs.length * evaluate x cs := by
  have hy : 0 ≤ y := hx.trans hxy
  induction cs with
  | nil => simp [evaluate]
  | cons c cs ih =>
    have ht : ∀ b ∈ cs, 0 ≤ b := fun b hb => hc b (by simp [hb])
    have hc₀ : 0 ≤ c := hc c (by simp)
    have hp := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hx hxy (cs.length+1)) hc₀
    have hm := mul_le_mul_of_nonneg_left (ih ht) (mul_nonneg hx hy)
    simp only [List.length_cons, evaluate, pow_succ] at hp ⊢
    nlinarith only [hp, hm]

private theorem scaled_sign_order {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y)
    {as bs : List ℤ} (ha : ∀ a ∈ as, 0 ≤ a) (hb : ∀ b ∈ bs, b ≤ 0) :
    x^as.length * evaluate y (as++bs) ≤ y^as.length * evaluate x (as++bs) := by
  have hy : 0 ≤ y := hx.trans hxy
  have hm := mul_le_mul_of_nonneg_left (evaluate_decreasing hx hxy hb)
    (mul_nonneg (pow_nonneg hx as.length) (pow_nonneg hy as.length))
  rw [evaluate_append, evaluate_append]
  nlinarith only [scaled_evaluate hx hxy ha, hm]

private def splitSigns (cs : List ℤ) : Bool :=
  (List.range (cs.length+1)).any fun k =>
    (cs.take k).all (fun c => decide (0 ≤ c)) && (cs.drop k).all (fun c => decide (c ≤ 0))

private theorem sign_order_of_split {x y : ℤ} (hx : 0 < x) (hxy : x ≤ y) {cs : List ℤ}
    (split : splitSigns cs = true) : ∃ k : ℕ,
    x^k * evaluate y cs ≤ y^k * evaluate x cs := by
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp split
  rw [Bool.and_eq_true] at hk
  have ha : ∀ c ∈ cs.take k, 0 ≤ c := fun c h => of_decide_eq_true (List.all_eq_true.mp hk.1 _ h)
  have hb : ∀ c ∈ cs.drop k, c ≤ 0 := fun c h => of_decide_eq_true (List.all_eq_true.mp hk.2 _ h)
  refine ⟨(cs.take k).length,?_⟩
  simpa only [List.take_append_drop] using scaled_sign_order hx.le hxy ha hb

private theorem negative_tail {x y : ℤ} (hx : 0 < x) (hxy : x ≤ y) {cs : List ℤ}
    (split : splitSigns cs = true) (hneg : evaluate x cs < 0) : evaluate y cs < 0 := by
  obtain ⟨k,h⟩ := sign_order_of_split hx hxy split
  have hy : 0 < y := hx.trans_le hxy
  have hprod := h.trans_lt (mul_neg_of_pos_of_neg (pow_pos hy k) hneg)
  by_contra! hnonneg
  exact hprod.not_ge (mul_nonneg (pow_nonneg hx.le k) hnonneg)

private theorem positive_head {x y : ℤ} (hx : 0 < x) (hxy : x ≤ y) {cs : List ℤ}
    (split : splitSigns cs = true) (hpos : 0 < evaluate y cs) : 0 < evaluate x cs := by
  obtain ⟨k,h⟩ := sign_order_of_split hx hxy split
  have hy : 0 < y := hx.trans_le hxy
  have hprod := (mul_pos (pow_pos hx k) hpos).trans_le h
  exact (mul_pos_iff_of_pos_left (pow_pos hy k)).mp hprod

private def oddInput (u : ℕ) : ℤ := 2*(u:ℤ)+1

private def certifyRootFreeAt (cs : List ℤ) (lo pivot : ℕ) : Bool :=
  splitSigns cs && decide (evaluate (oddInput pivot) cs < 0) &&
    (decide (pivot ≤ lo) || decide (0 < evaluate (oddInput (pivot-1)) cs))

private theorem rootFree_of_certificateAt {cs : List ℤ} {lo pivot u : ℕ} (hlo : lo ≤ u)
    (certified : certifyRootFreeAt cs lo pivot = true) : evaluate (oddInput u) cs ≠ 0 := by
  change (splitSigns cs && decide (evaluate (oddInput pivot) cs < 0) &&
    (decide (pivot ≤ lo) || decide (0 < evaluate (oddInput (pivot-1)) cs))) = true at certified
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at certified
  obtain ⟨⟨hs,hn⟩,hp | hp⟩ := certified
  · have hxy : oddInput pivot ≤ oddInput u := by unfold oddInput; omega
    exact (negative_tail (by unfold oddInput; omega) hxy hs hn).ne
  · by_cases h : pivot ≤ u
    · have hxy : oddInput pivot ≤ oddInput u := by unfold oddInput; omega
      exact (negative_tail (by unfold oddInput; omega) hxy hs hn).ne
    · have hxy : oddInput u ≤ oddInput (pivot-1) := by unfold oddInput; omega
      exact (positive_head (by unfold oddInput; omega) hxy hs hp).ne'

private def residualShapes : List (ℕ × ℕ × ℕ) := [(3,1,1), (4,1,1), (4,1,2), (5,1,1), (5,1,2), (5,1,3), (5,2,2), (6,1,1), (6,1,2), (6,1,3), (6,1,4), (6,2,2), (6,2,3)]

private def shiftedCoefficients (t : ℤ) : ℕ → ℕ → ℕ → List ℤ
  | 3, 1, 1 => [4*t^3 - 2*t^2 - 33*t - 33, -2*t^2 - 30*t - 40, -t - 7]
  | 4, 1, 1 => [4*t^4 - 16*t^3 - 118*t^2 - 239*t - 171, -8*t^3 - 120*t^2 - 303*t - 233, -6*t^2 - 57*t - 69, -t - 7]
  | 4, 1, 2 => [40*t^4 + 272*t^3 + 826*t^2 + 1133*t + 549, 16*t^3 - 15*t + 11, -2*t^2 - 61*t - 69, -t - 11]
  | 5, 1, 1 => [16*t^5 - 168*t^4 - 1320*t^3 - 4620*t^2 - 7591*t - 4527, -88*t^4 - 1488*t^3 - 5740*t^2 - 9860*t - 6400, -88*t^3 - 1068*t^2 - 2630*t - 2170, -28*t^2 - 268*t - 320, -3*t - 23]
  | 5, 1, 2 => [24*t^4 + 212*t^3 + 864*t^2 + 1453*t + 882, 4*t^3 - 44*t^2 - 95*t - 134, -4*t^2 - 61*t - 66, -t - 10]
  | 5, 1, 3 => [208*t^5 + 2296*t^4 + 10828*t^3 + 24002*t^2 + 24505*t + 9201, 168*t^4 + 1280*t^3 + 5018*t^2 + 7846*t + 3912, 36*t^3 + 6*t^2 + 328*t + 414, -2*t^2 - 102*t - 72, -t - 15]
  | 5, 2, 2 => [272*t^5 + 3096*t^4 + 15080*t^3 + 35880*t^2 + 41423*t + 18639, 232*t^4 + 1872*t^3 + 7352*t^2 + 12544*t + 7784, 56*t^3 + 96*t^2 + 482*t + 578, -112*t - 104, -t - 17]
  | 6, 1, 1 => [16*t^6 - 352*t^5 - 3420*t^4 - 18800*t^3 - 50941*t^2 - 66063*t - 33705, -208*t^5 - 4080*t^4 - 22360*t^3 - 64520*t^2 - 91650*t - 50313, -260*t^4 - 3920*t^3 - 15450*t^2 - 28690*t - 19750, -120*t^3 - 1480*t^2 - 3740*t - 3430, -25*t^2 - 255*t - 305, -2*t - 17]
  | 6, 1, 2 => [544*t^6 + 7744*t^5 + 50440*t^4 + 166400*t^3 + 299896*t^2 + 281811*t + 106335, 352*t^5 + 2592*t^4 + 14864*t^3 + 34208*t^2 + 37605*t + 17337, -72*t^4 - 2752*t^3 - 9400*t^2 - 17342*t - 11798, -112*t^3 - 1856*t^2 - 4322*t - 3866, -32*t^2 - 405*t - 457, -3*t - 31]
  | 6, 1, 3 => [400*t^6 + 6016*t^5 + 39356*t^4 + 129554*t^3 + 227916*t^2 + 202113*t + 69255, 400*t^5 + 4608*t^4 + 25990*t^3 + 65888*t^2 + 77817*t + 33891, 116*t^4 + 542*t^3 + 3900*t^2 + 7516*t + 4786, -6*t^3 - 416*t^2 - 520*t - 278, -8*t^2 - 141*t - 121, -t - 13]
  | 6, 1, 4 => [928*t^6 + 14016*t^5 + 89200*t^4 + 281280*t^3 + 469582*t^2 + 398559*t + 134415, 1056*t^5 + 12864*t^4 + 68960*t^3 + 161840*t^2 + 170391*t + 65829, 432*t^4 + 3648*t^3 + 17780*t^2 + 28410*t + 13450, 64*t^3 + 16*t^2 + 1450*t + 1390, -2*t^2 - 153*t - 25, -t - 19]
  | 6, 2, 2 => [176*t^5 + 2464*t^4 + 14668*t^3 + 42176*t^2 + 60711*t + 35010, 128*t^4 + 1232*t^3 + 5876*t^2 + 11016*t + 8160, 20*t^3 - 48*t^2 + 122*t - 52, -4*t^2 - 104*t - 96, -t - 14]
  | 6, 2, 3 => [1312*t^6 + 20480*t^5 + 135992*t^4 + 463108*t^3 + 857610*t^2 + 818163*t + 312255, 1568*t^5 + 19968*t^4 + 111564*t^3 + 295024*t^2 + 376539*t + 185745, 680*t^4 + 6172*t^3 + 29300*t^2 + 55070*t + 37274, 116*t^3 + 272*t^2 + 2118*t + 2438, 2*t^2 - 177*t - 89, -t - 23]
  | _, _, _ => []

private theorem evaluate_shifted (x t : ℤ) {d a b : ℕ} (hm : (d,a,b) ∈ residualShapes) :
    evaluate x (shiftedCoefficients t d a b) = residualPolynomial (3*t+3+x) t d a b := by
  simp only [residualShapes, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with he | he | he | he | he | he | he | he | he | he | he | he | he
  all_goals
    obtain ⟨rfl,rfl,rfl⟩ : d = _ ∧ a = _ ∧ b = _ := by simpa only [Prod.mk.injEq] using he
    simp only [shiftedCoefficients, evaluate, residualPolynomial]
    ring

private theorem mem_residualShapes {d a b : ℕ} (hd : d ≤ 6) (ha : 0 < a)
    (hab : a ≤ b) (hs : a+b < d) : (d,a,b) ∈ residualShapes := by
  have hd3 : 3 ≤ d := by omega
  have ha3 : a ≤ 2 := by omega
  have hb5 : b ≤ 4 := by omega
  interval_cases d <;> interval_cases a <;> interval_cases b <;>
    first | decide | omega

private def lowerParameter (t d : ℕ) : ℕ := ((max 401 (t+2*d))-(3*t+4)+1)/2

private def rowCheck (t : ℕ) (pivots : List ℕ) : Bool :=
  decide (pivots.length = residualShapes.length) &&
    (residualShapes.zip pivots).all fun ((d,a,b),pivot) =>
      certifyRootFreeAt (shiftedCoefficients t d a b) (lowerParameter t d) pivot

private def checkRows : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | first, pivots :: rest => rowCheck first pivots && checkRows (first+1) rest

private theorem checked_row {first t : ℕ} {rows : List (List ℕ)}
    (hp : checkRows first rows = true) (hlo : first ≤ t) (hhi : t < first+rows.length) :
    ∃ pivots, rowCheck t pivots = true := by
  induction rows generalizing first with
  | nil => simp at hhi; omega
  | cons pivots rest ih =>
    simp only [checkRows, Bool.and_eq_true] at hp
    by_cases h : t = first
    · subst t
      exact ⟨pivots,hp.1⟩
    · exact ih hp.2 (by omega) (by simp only [List.length_cons] at hhi; omega)

private theorem row_certificate_rootFree {t n d a b : ℕ} {pivots : List ℕ}
    (passes : rowCheck t pivots = true) (hn : 400 < n) (hspan : t+2*d ≤ n)
    (ht : 3*t+2 < n) (hpar : n%2=t%2)
    (hd : d ≤ 6) (ha : 0 < a) (hab : a ≤ b) (hs : a+b < d) :
    residualPolynomial n t d a b ≠ 0 := by
  have hshape := mem_residualShapes hd ha hab hs
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at passes
  obtain ⟨j,hj,hget⟩ := List.mem_iff_getElem.mp hshape
  have hp : j < pivots.length := passes.1.symm ▸ hj
  have hz : j < (residualShapes.zip pivots).length := by simp [hj,hp]
  have hmem : ((d,a,b),pivots[j]) ∈ residualShapes.zip pivots := by
    have h := List.getElem_mem (l := residualShapes.zip pivots) hz
    simpa only [List.getElem_zip,hget] using h
  have hc := List.all_eq_true.mp passes.2 _ hmem
  let u := (n-(3*t+4))/2
  have hq : 3*t+4 ≤ n := by omega
  have he : n = 3*t+4+2*u := by dsimp [u]; omega
  have hlu : lowerParameter t d ≤ u := by
    have hm : max 401 (t+2*d) ≤ n := max_le (by omega) hspan
    dsimp [lowerParameter,u]
    omega
  have hnz := rootFree_of_certificateAt hlu hc
  rw [evaluate_shifted _ _ hshape] at hnz
  have hx : 3*(t:ℤ)+3+oddInput u = n := by rw [he]; push_cast; simp [oddInput]; ring
  rwa [hx] at hnz

private def rootPivots0 : List (List ℕ) := [
  [199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199],
  [197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197],
  [196, 196, 196, 196, 196, 196, 196, 196, 196, 196, 196, 196, 196],
  [194, 194, 194, 194, 194, 194, 194, 194, 194, 194, 194, 194, 194],
  [193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193],
  [191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191],
  [190, 190, 190, 190, 190, 190, 190, 190, 190, 190, 190, 190, 190],
  [188, 188, 188, 188, 188, 188, 188, 188, 188, 188, 188, 188, 188],
  [187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187],
  [185, 185, 185, 185, 185, 185, 185, 185, 185, 185, 185, 185, 185],
  [184, 184, 184, 184, 184, 184, 184, 184, 184, 184, 184, 184, 184],
  [182, 182, 182, 182, 182, 182, 182, 182, 182, 182, 182, 182, 182],
  [181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181],
  [179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179],
  [178, 178, 178, 178, 178, 178, 178, 178, 178, 178, 178, 178, 178],
  [176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176],
  [175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175],
  [173, 173, 173, 173, 173, 173, 173, 173, 173, 173, 173, 173, 173],
  [172, 172, 172, 172, 172, 172, 172, 172, 172, 172, 172, 172, 172],
  [170, 170, 170, 170, 170, 170, 170, 170, 170, 170, 170, 170, 170],
  [169, 169, 169, 169, 169, 169, 169, 169, 169, 169, 169, 169, 169],
  [167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167],
  [166, 166, 166, 166, 166, 166, 166, 166, 166, 166, 166, 166, 166],
  [164, 164, 164, 164, 164, 164, 164, 164, 164, 164, 164, 164, 164],
  [163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163],
  [161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161],
  [160, 160, 160, 160, 160, 160, 160, 160, 160, 160, 160, 160, 160],
  [158, 158, 158, 158, 158, 158, 158, 158, 158, 158, 158, 158, 158],
  [157, 157, 157, 157, 157, 157, 157, 157, 157, 157, 157, 157, 157],
  [155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155],
  [154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 158],
  [152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 164],
  [151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 170],
  [149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 177],
  [148, 148, 148, 148, 148, 148, 148, 148, 148, 148, 148, 148, 183],
  [146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 189],
  [145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 149, 145, 196],
  [143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 153, 143, 202],
  [142, 142, 142, 142, 142, 142, 142, 142, 142, 142, 158, 142, 208],
  [140, 140, 140, 140, 140, 140, 147, 140, 140, 140, 163, 140, 215],
  [139, 139, 139, 139, 139, 139, 151, 139, 139, 139, 167, 139, 221],
  [137, 137, 137, 137, 137, 137, 155, 137, 137, 137, 172, 137, 228],
  [136, 136, 136, 136, 136, 136, 159, 136, 136, 136, 177, 136, 234],
  [134, 134, 134, 134, 134, 134, 164, 134, 134, 134, 181, 134, 241],
  [133, 133, 133, 133, 133, 134, 168, 133, 133, 133, 186, 133, 247],
  [131, 131, 131, 131, 131, 137, 173, 131, 131, 131, 191, 131, 254],
  [130, 130, 130, 130, 130, 141, 177, 130, 130, 130, 195, 130, 260],
  [128, 128, 128, 128, 128, 144, 181, 128, 128, 128, 200, 128, 267],
  [127, 127, 127, 127, 127, 148, 186, 127, 127, 127, 205, 127, 273],
  [125, 125, 125, 125, 125, 151, 190, 125, 125, 125, 210, 125, 280],
  [124, 124, 124, 124, 124, 154, 194, 124, 124, 124, 214, 124, 287],
  [122, 122, 122, 122, 122, 158, 199, 122, 122, 122, 219, 125, 293],
  [121, 121, 121, 121, 121, 161, 203, 121, 121, 121, 224, 127, 300],
  [119, 119, 119, 119, 119, 165, 208, 119, 119, 119, 229, 130, 306],
  [118, 118, 118, 118, 118, 168, 212, 118, 118, 118, 233, 133, 313],
  [116, 116, 116, 116, 116, 171, 216, 116, 116, 116, 238, 135, 320],
  [115, 115, 115, 115, 115, 175, 221, 115, 115, 115, 243, 138, 326],
  [113, 113, 113, 113, 113, 178, 225, 113, 113, 113, 248, 141, 333],
  [112, 112, 112, 112, 112, 182, 230, 112, 112, 113, 253, 143, 340],
  [110, 110, 110, 110, 110, 185, 234, 110, 110, 115, 257, 146, 347],
  [109, 109, 112, 109, 109, 189, 239, 109, 109, 117, 262, 148, 353],
  [107, 107, 114, 107, 107, 192, 243, 107, 107, 119, 267, 151, 360],
  [106, 106, 116, 106, 106, 196, 248, 106, 106, 122, 272, 154, 367],
  [104, 104, 118, 104, 104, 199, 252, 104, 104, 124, 277, 156, 373],
  [103, 103, 121, 103, 103, 202, 256, 103, 103, 126, 281, 159, 380],
  [101, 101, 123, 101, 101, 206, 261, 101, 101, 128, 286, 162, 387],
  [100, 100, 125, 100, 100, 209, 265, 100, 100, 130, 291, 164, 394],
  [98, 98, 127, 98, 98, 213, 270, 98, 98, 132, 296, 167, 400],
  [97, 97, 129, 97, 97, 216, 274, 97, 97, 134, 301, 169, 407],
  [95, 95, 131, 95, 95, 220, 279, 95, 95, 136, 306, 172, 414],
  [94, 94, 133, 94, 94, 223, 283, 94, 94, 138, 310, 175, 421],
  [92, 92, 135, 92, 92, 227, 288, 92, 92, 140, 315, 177, 428],
  [91, 91, 137, 91, 91, 230, 292, 91, 91, 142, 320, 180, 434],
  [89, 89, 139, 89, 89, 234, 297, 89, 89, 144, 325, 183, 441],
  [88, 88, 141, 88, 88, 237, 301, 88, 88, 146, 330, 185, 448],
  [86, 86, 143, 86, 86, 240, 306, 86, 86, 148, 335, 188, 455],
  [85, 85, 145, 85, 85, 244, 310, 85, 85, 150, 339, 191, 462],
  [83, 83, 147, 83, 84, 247, 315, 83, 83, 152, 344, 193, 469],
  [82, 82, 149, 82, 85, 251, 319, 82, 82, 154, 349, 196, 475],
  [80, 80, 151, 80, 86, 254, 324, 80, 80, 156, 354, 198, 482],
  [79, 79, 153, 79, 87, 258, 328, 79, 79, 158, 359, 201, 489],
  [77, 77, 155, 77, 88, 261, 333, 77, 77, 161, 364, 204, 496],
  [76, 76, 157, 76, 89, 265, 337, 76, 76, 163, 369, 206, 503],
  [74, 74, 160, 74, 91, 268, 342, 74, 74, 165, 374, 209, 510],
  [73, 73, 162, 73, 92, 272, 346, 73, 73, 167, 378, 212, 516],
  [71, 71, 164, 71, 93, 275, 351, 71, 72, 169, 383, 214, 523],
  [70, 70, 166, 70, 94, 279, 355, 70, 73, 171, 388, 217, 530],
  [68, 68, 168, 68, 95, 282, 360, 68, 73, 173, 393, 220, 537],
  [67, 67, 170, 67, 96, 286, 364, 67, 74, 175, 398, 222, 544],
  [65, 65, 172, 65, 97, 289, 369, 65, 75, 177, 403, 225, 551],
  [64, 64, 174, 64, 99, 293, 373, 64, 76, 179, 408, 228, 558],
  [62, 62, 176, 62, 100, 296, 378, 62, 77, 181, 413, 230, 565],
  [61, 61, 178, 61, 101, 300, 382, 61, 78, 183, 417, 233, 571],
  [59, 59, 180, 59, 102, 303, 387, 59, 79, 185, 422, 235, 578],
  [58, 58, 182, 58, 103, 307, 391, 58, 80, 187, 427, 238, 585],
  [56, 56, 184, 56, 104, 310, 396, 56, 80, 189, 432, 241, 592],
  [55, 55, 186, 55, 105, 314, 400, 55, 81, 191, 437, 243, 599],
  [55, 53, 188, 53, 107, 317, 405, 53, 82, 194, 442, 246, 606],
  [55, 52, 190, 52, 108, 321, 409, 52, 83, 196, 447, 249, 613],
  [56, 50, 193, 50, 109, 324, 414, 50, 84, 198, 452, 251, 620]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem rootPivots0_checked : checkRows 0 rootPivots0 = true := by
  decide +kernel
private theorem rootPivots0_length : rootPivots0.length = 100 := rfl

private def rootPivots100 : List (List ℕ) := [
  [57, 49, 195, 49, 110, 328, 418, 49, 85, 200, 457, 254, 627],
  [57, 47, 197, 47, 111, 331, 423, 47, 86, 202, 462, 257, 634],
  [58, 46, 199, 46, 112, 335, 428, 46, 86, 204, 466, 259, 641],
  [58, 44, 201, 44, 113, 338, 432, 44, 87, 206, 471, 262, 647],
  [59, 43, 203, 43, 115, 342, 437, 43, 88, 208, 476, 265, 654],
  [60, 41, 205, 41, 116, 345, 441, 41, 89, 210, 481, 267, 661],
  [60, 40, 207, 40, 117, 348, 446, 40, 90, 212, 486, 270, 668],
  [61, 38, 209, 38, 118, 352, 450, 38, 91, 214, 491, 273, 675],
  [61, 37, 211, 37, 119, 355, 455, 37, 92, 216, 496, 275, 682],
  [62, 35, 213, 35, 120, 359, 459, 35, 93, 218, 501, 278, 689],
  [63, 34, 215, 34, 121, 362, 464, 34, 93, 220, 506, 281, 696],
  [63, 32, 217, 32, 123, 366, 468, 32, 94, 222, 511, 283, 703],
  [64, 31, 219, 31, 124, 369, 473, 31, 95, 225, 516, 286, 710],
  [65, 29, 221, 29, 125, 373, 477, 29, 96, 227, 520, 289, 717],
  [65, 28, 224, 28, 126, 376, 482, 28, 97, 229, 525, 291, 724],
  [66, 26, 226, 26, 127, 380, 486, 26, 98, 231, 530, 294, 731],
  [66, 25, 228, 25, 128, 383, 491, 25, 99, 233, 535, 297, 738],
  [67, 23, 230, 23, 129, 387, 496, 23, 99, 235, 540, 299, 745],
  [68, 22, 232, 22, 131, 390, 500, 22, 100, 237, 545, 302, 752],
  [68, 20, 234, 20, 132, 394, 505, 20, 101, 239, 550, 305, 759],
  [69, 20, 236, 19, 133, 397, 509, 19, 102, 241, 555, 307, 765],
  [69, 21, 238, 17, 134, 401, 514, 17, 103, 243, 560, 310, 772],
  [70, 21, 240, 16, 135, 404, 518, 16, 104, 245, 565, 313, 779],
  [71, 21, 242, 14, 136, 408, 523, 14, 105, 247, 570, 315, 786],
  [71, 21, 244, 13, 137, 412, 527, 13, 106, 249, 575, 318, 793],
  [72, 21, 246, 11, 139, 415, 532, 11, 106, 251, 579, 321, 800],
  [73, 22, 248, 10, 140, 419, 537, 10, 107, 254, 584, 323, 807],
  [73, 22, 250, 8, 141, 422, 541, 8, 108, 256, 589, 326, 814],
  [74, 22, 252, 8, 142, 426, 546, 7, 109, 258, 594, 329, 821],
  [74, 22, 255, 8, 143, 429, 550, 5, 110, 260, 599, 331, 828],
  [75, 22, 257, 8, 144, 433, 555, 4, 111, 262, 604, 334, 835],
  [76, 22, 259, 9, 145, 436, 559, 3, 112, 264, 609, 336, 842],
  [76, 23, 261, 9, 147, 440, 564, 3, 113, 266, 614, 339, 849],
  [77, 23, 263, 9, 148, 443, 568, 3, 113, 268, 619, 342, 856],
  [78, 23, 265, 9, 149, 447, 573, 3, 114, 270, 624, 344, 863],
  [78, 23, 267, 9, 150, 450, 578, 3, 115, 272, 629, 347, 870],
  [79, 23, 269, 9, 151, 454, 582, 4, 116, 274, 634, 350, 877],
  [79, 24, 271, 9, 152, 457, 587, 4, 117, 276, 639, 352, 884],
  [80, 24, 273, 9, 153, 461, 591, 4, 118, 278, 644, 355, 891],
  [81, 24, 275, 9, 155, 464, 596, 4, 119, 280, 648, 358, 898],
  [81, 24, 277, 9, 156, 468, 600, 4, 119, 283, 653, 360, 905],
  [82, 24, 279, 9, 157, 471, 605, 4, 120, 285, 658, 363, 912],
  [82, 25, 281, 9, 158, 475, 609, 4, 121, 287, 663, 366, 919],
  [83, 25, 284, 9, 159, 478, 614, 4, 122, 289, 668, 368, 926],
  [84, 25, 286, 10, 160, 482, 619, 4, 123, 291, 673, 371, 933],
  [84, 25, 288, 10, 161, 485, 623, 4, 124, 293, 678, 374, 940],
  [85, 25, 290, 10, 163, 489, 628, 4, 125, 295, 683, 376, 947],
  [86, 26, 292, 10, 164, 492, 632, 4, 126, 297, 688, 379, 954],
  [86, 26, 294, 10, 165, 496, 637, 4, 126, 299, 693, 382, 961],
  [87, 26, 296, 10, 166, 499, 641, 4, 127, 301, 698, 384, 968],
  [87, 26, 298, 10, 167, 503, 646, 4, 128, 303, 703, 387, 975],
  [88, 26, 300, 10, 168, 506, 650, 4, 129, 305, 708, 390, 982],
  [89, 27, 302, 10, 169, 510, 655, 4, 130, 307, 713, 392, 989],
  [89, 27, 304, 10, 171, 513, 660, 4, 131, 309, 718, 395, 996],
  [90, 27, 306, 10, 172, 517, 664, 4, 132, 312, 723, 398, 1003],
  [90, 27, 308, 10, 173, 520, 669, 4, 133, 314, 727, 400, 1010],
  [91, 27, 311, 10, 174, 524, 673, 4, 133, 316, 732, 403, 1017],
  [92, 27, 313, 11, 175, 527, 678, 4, 134, 318, 737, 406, 1024],
  [92, 28, 315, 11, 176, 531, 682, 4, 135, 320, 742, 408, 1031],
  [93, 28, 317, 11, 177, 534, 687, 4, 136, 322, 747, 411, 1038],
  [94, 28, 319, 11, 179, 538, 692, 4, 137, 324, 752, 414, 1045],
  [94, 28, 321, 11, 180, 541, 696, 4, 138, 326, 757, 416, 1052],
  [95, 28, 323, 11, 181, 545, 701, 4, 139, 328, 762, 419, 1059],
  [95, 29, 325, 11, 182, 548, 705, 4, 140, 330, 767, 422, 1066],
  [96, 29, 327, 11, 183, 552, 710, 5, 140, 332, 772, 424, 1073],
  [97, 29, 329, 11, 184, 555, 714, 5, 141, 334, 777, 427, 1080],
  [97, 29, 331, 11, 185, 559, 719, 5, 142, 336, 782, 430, 1087],
  [98, 29, 333, 11, 187, 562, 724, 5, 143, 338, 787, 432, 1094],
  [98, 30, 335, 11, 188, 566, 728, 5, 144, 341, 792, 435, 1101],
  [99, 30, 337, 11, 189, 569, 733, 5, 145, 343, 797, 438, 1108],
  [100, 30, 340, 12, 190, 573, 737, 5, 146, 345, 802, 440, 1115],
  [100, 30, 342, 12, 191, 577, 742, 5, 146, 347, 807, 443, 1122],
  [101, 30, 344, 12, 192, 580, 746, 5, 147, 349, 812, 446, 1129],
  [102, 31, 346, 12, 193, 584, 751, 5, 148, 351, 816, 448, 1136],
  [102, 31, 348, 12, 195, 587, 756, 5, 149, 353, 821, 451, 1143],
  [103, 31, 350, 12, 196, 591, 760, 5, 150, 355, 826, 454, 1150],
  [103, 31, 352, 12, 197, 594, 765, 5, 151, 357, 831, 456, 1157],
  [104, 31, 354, 12, 198, 598, 769, 5, 152, 359, 836, 459, 1164],
  [105, 31, 356, 12, 199, 601, 774, 5, 153, 361, 841, 462, 1171],
  [105, 32, 358, 12, 200, 605, 778, 5, 153, 363, 846, 464, 1178],
  [106, 32, 360, 12, 202, 608, 783, 5, 154, 365, 851, 467, 1185],
  [106, 32, 362, 12, 203, 612, 788, 5, 155, 368, 856, 470, 1192],
  [107, 32, 364, 12, 204, 615, 792, 5, 156, 370, 861, 472, 1199],
  [108, 32, 367, 13, 205, 619, 797, 5, 157, 372, 866, 475, 1206],
  [108, 33, 369, 13, 206, 622, 801, 5, 158, 374, 871, 478, 1213],
  [109, 33, 371, 13, 207, 626, 806, 5, 159, 376, 876, 480, 1220],
  [110, 33, 373, 13, 208, 629, 810, 5, 160, 378, 881, 483, 1227],
  [110, 33, 375, 13, 210, 633, 815, 5, 160, 380, 886, 486, 1234],
  [111, 33, 377, 13, 211, 636, 820, 5, 161, 382, 891, 488, 1241],
  [111, 34, 379, 13, 212, 640, 824, 5, 162, 384, 896, 491, 1248],
  [112, 34, 381, 13, 213, 643, 829, 5, 163, 386, 901, 494, 1255],
  [113, 34, 383, 13, 214, 647, 833, 5, 164, 388, 906, 496, 1262],
  [113, 34, 385, 13, 215, 650, 838, 5, 165, 390, 911, 499, 1269],
  [114, 34, 387, 13, 216, 654, 842, 6, 166, 392, 916, 502, 1276],
  [115, 35, 389, 13, 218, 657, 847, 6, 166, 395, 920, 504, 1284],
  [115, 35, 391, 13, 219, 661, 852, 6, 167, 397, 925, 507, 1291],
  [116, 35, 393, 14, 220, 664, 856, 6, 168, 399, 930, 510, 1298],
  [116, 35, 396, 14, 221, 668, 861, 6, 169, 401, 935, 513, 1305],
  [117, 35, 398, 14, 222, 671, 865, 6, 170, 403, 940, 515, 1312],
  [118, 35, 400, 14, 223, 675, 870, 6, 171, 405, 945, 518, 1319]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem rootPivots100_checked : checkRows 100 rootPivots100 = true := by
  decide +kernel
private theorem rootPivots100_length : rootPivots100.length = 100 := rfl

private def rootPivots200 : List (List ℕ) := [
  [118, 36, 402, 14, 224, 679, 874, 6, 172, 407, 950, 521, 1326],
  [119, 36, 404, 14, 226, 682, 879, 6, 173, 409, 955, 523, 1333],
  [119, 36, 406, 14, 227, 686, 884, 6, 173, 411, 960, 526, 1340],
  [120, 36, 408, 14, 228, 689, 888, 6, 174, 413, 965, 529, 1347],
  [121, 36, 410, 14, 229, 693, 893, 6, 175, 415, 970, 531, 1354],
  [121, 37, 412, 14, 230, 696, 897, 6, 176, 417, 975, 534, 1361],
  [122, 37, 414, 14, 231, 700, 902, 6, 177, 419, 980, 537, 1368],
  [123, 37, 416, 14, 232, 703, 906, 6, 178, 421, 985, 539, 1375],
  [123, 37, 418, 14, 234, 707, 911, 6, 179, 424, 990, 542, 1382],
  [124, 37, 420, 15, 235, 710, 916, 6, 180, 426, 995, 545, 1389],
  [124, 38, 423, 15, 236, 714, 920, 6, 180, 428, 1000, 547, 1396],
  [125, 38, 425, 15, 237, 717, 925, 6, 181, 430, 1005, 550, 1403],
  [126, 38, 427, 15, 238, 721, 929, 6, 182, 432, 1010, 553, 1410],
  [126, 38, 429, 15, 239, 724, 934, 6, 183, 434, 1015, 555, 1417],
  [127, 38, 431, 15, 240, 728, 939, 6, 184, 436, 1020, 558, 1424],
  [127, 39, 433, 15, 242, 731, 943, 6, 185, 438, 1025, 561, 1431],
  [128, 39, 435, 15, 243, 735, 948, 6, 186, 440, 1029, 563, 1438],
  [129, 39, 437, 15, 244, 738, 952, 6, 187, 442, 1034, 566, 1445],
  [129, 39, 439, 15, 245, 742, 957, 6, 187, 444, 1039, 569, 1452],
  [130, 39, 441, 15, 246, 745, 961, 6, 188, 446, 1044, 571, 1459],
  [131, 39, 443, 15, 247, 749, 966, 6, 189, 448, 1049, 574, 1466],
  [131, 40, 445, 15, 248, 752, 971, 6, 190, 451, 1054, 577, 1473],
  [132, 40, 447, 16, 250, 756, 975, 7, 191, 453, 1059, 579, 1480],
  [132, 40, 450, 16, 251, 759, 980, 7, 192, 455, 1064, 582, 1488],
  [133, 40, 452, 16, 252, 763, 984, 7, 193, 457, 1069, 585, 1495],
  [134, 40, 454, 16, 253, 767, 989, 7, 193, 459, 1074, 587, 1502],
  [134, 41, 456, 16, 254, 770, 993, 7, 194, 461, 1079, 590, 1509],
  [135, 41, 458, 16, 255, 774, 998, 7, 195, 463, 1084, 593, 1516],
  [135, 41, 460, 16, 257, 777, 1003, 7, 196, 465, 1089, 595, 1523],
  [136, 41, 462, 16, 258, 781, 1007, 7, 197, 467, 1094, 598, 1530],
  [137, 41, 464, 16, 259, 784, 1012, 7, 198, 469, 1099, 601, 1537],
  [137, 42, 466, 16, 260, 788, 1016, 7, 199, 471, 1104, 603, 1544],
  [138, 42, 468, 16, 261, 791, 1021, 7, 200, 473, 1109, 606, 1551],
  [139, 42, 470, 16, 262, 795, 1026, 7, 200, 475, 1114, 609, 1558],
  [139, 42, 472, 17, 263, 798, 1030, 7, 201, 478, 1119, 611, 1565],
  [140, 42, 474, 17, 265, 802, 1035, 7, 202, 480, 1124, 614, 1572],
  [140, 43, 477, 17, 266, 805, 1039, 7, 203, 482, 1129, 617, 1579],
  [141, 43, 479, 17, 267, 809, 1044, 7, 204, 484, 1134, 619, 1586],
  [142, 43, 481, 17, 268, 812, 1048, 7, 205, 486, 1139, 622, 1593],
  [142, 43, 483, 17, 269, 816, 1053, 7, 206, 488, 1144, 625, 1600],
  [143, 43, 485, 17, 270, 819, 1058, 7, 207, 490, 1149, 627, 1607],
  [144, 44, 487, 17, 271, 823, 1062, 7, 207, 492, 1153, 630, 1614],
  [144, 44, 489, 17, 273, 826, 1067, 7, 208, 494, 1158, 633, 1621],
  [145, 44, 491, 17, 274, 830, 1071, 7, 209, 496, 1163, 635, 1628],
  [145, 44, 493, 17, 275, 833, 1076, 7, 210, 498, 1168, 638, 1635],
  [146, 44, 495, 17, 276, 837, 1080, 7, 211, 500, 1173, 641, 1642],
  [147, 44, 497, 17, 277, 840, 1085, 7, 212, 502, 1178, 643, 1650],
  [147, 45, 499, 18, 278, 844, 1090, 7, 213, 505, 1183, 646, 1657],
  [148, 45, 501, 18, 279, 848, 1094, 7, 214, 507, 1188, 649, 1664],
  [148, 45, 504, 18, 281, 851, 1099, 7, 214, 509, 1193, 651, 1671],
  [149, 45, 506, 18, 282, 855, 1103, 8, 215, 511, 1198, 654, 1678],
  [150, 45, 508, 18, 283, 858, 1108, 8, 216, 513, 1203, 657, 1685],
  [150, 46, 510, 18, 284, 862, 1113, 8, 217, 515, 1208, 659, 1692],
  [151, 46, 512, 18, 285, 865, 1117, 8, 218, 517, 1213, 662, 1699],
  [152, 46, 514, 18, 286, 869, 1122, 8, 219, 519, 1218, 665, 1706],
  [152, 46, 516, 18, 287, 872, 1126, 8, 220, 521, 1223, 667, 1713],
  [153, 46, 518, 18, 289, 876, 1131, 8, 221, 523, 1228, 670, 1720],
  [153, 47, 520, 18, 290, 879, 1135, 8, 221, 525, 1233, 673, 1727],
  [154, 47, 522, 18, 291, 883, 1140, 8, 222, 527, 1238, 675, 1734],
  [155, 47, 524, 18, 292, 886, 1145, 8, 223, 529, 1243, 678, 1741],
  [155, 47, 526, 19, 293, 890, 1149, 8, 224, 532, 1248, 681, 1748],
  [156, 47, 528, 19, 294, 893, 1154, 8, 225, 534, 1253, 683, 1755],
  [156, 48, 531, 19, 296, 897, 1158, 8, 226, 536, 1258, 686, 1762],
  [157, 48, 533, 19, 297, 900, 1163, 8, 227, 538, 1263, 689, 1769],
  [158, 48, 535, 19, 298, 904, 1168, 8, 227, 540, 1268, 691, 1776],
  [158, 48, 537, 19, 299, 907, 1172, 8, 228, 542, 1273, 694, 1783],
  [159, 48, 539, 19, 300, 911, 1177, 8, 229, 544, 1278, 697, 1791],
  [160, 48, 541, 19, 301, 914, 1181, 8, 230, 546, 1283, 700, 1798],
  [160, 49, 543, 19, 302, 918, 1186, 8, 231, 548, 1287, 702, 1805],
  [161, 49, 545, 19, 304, 922, 1190, 8, 232, 550, 1292, 705, 1812],
  [161, 49, 547, 19, 305, 925, 1195, 8, 233, 552, 1297, 708, 1819],
  [162, 49, 549, 19, 306, 929, 1200, 8, 234, 554, 1302, 710, 1826],
  [163, 49, 551, 19, 307, 932, 1204, 8, 234, 556, 1307, 713, 1833],
  [163, 50, 553, 20, 308, 936, 1209, 8, 235, 559, 1312, 716, 1840],
  [164, 50, 555, 20, 309, 939, 1213, 8, 236, 561, 1317, 718, 1847],
  [165, 50, 558, 20, 310, 943, 1218, 8, 237, 563, 1322, 721, 1854],
  [165, 50, 560, 20, 312, 946, 1223, 8, 238, 565, 1327, 724, 1861],
  [166, 50, 562, 20, 313, 950, 1227, 8, 239, 567, 1332, 726, 1868],
  [166, 51, 564, 20, 314, 953, 1232, 8, 240, 569, 1337, 729, 1875],
  [167, 51, 566, 20, 315, 957, 1236, 9, 241, 571, 1342, 732, 1882],
  [168, 51, 568, 20, 316, 960, 1241, 9, 241, 573, 1347, 734, 1889],
  [168, 51, 570, 20, 317, 964, 1246, 9, 242, 575, 1352, 737, 1896],
  [169, 51, 572, 20, 318, 967, 1250, 9, 243, 577, 1357, 740, 1903],
  [169, 52, 574, 20, 320, 971, 1255, 9, 244, 579, 1362, 742, 1910],
  [170, 52, 576, 20, 321, 974, 1259, 9, 245, 581, 1367, 745, 1917],
  [171, 52, 578, 20, 322, 978, 1264, 9, 246, 583, 1372, 748, 1925],
  [171, 52, 580, 21, 323, 981, 1268, 9, 247, 586, 1377, 750, 1932],
  [172, 52, 582, 21, 324, 985, 1273, 9, 248, 588, 1382, 753, 1939],
  [173, 52, 585, 21, 325, 988, 1278, 9, 248, 590, 1387, 756, 1946],
  [173, 53, 587, 21, 326, 992, 1282, 9, 249, 592, 1392, 758, 1953],
  [174, 53, 589, 21, 328, 996, 1287, 9, 250, 594, 1397, 761, 1960],
  [174, 53, 591, 21, 329, 999, 1291, 9, 251, 596, 1402, 764, 1967],
  [175, 53, 593, 21, 330, 1003, 1296, 9, 252, 598, 1407, 766, 1974],
  [176, 53, 595, 21, 331, 1006, 1301, 9, 253, 600, 1412, 769, 1981],
  [176, 54, 597, 21, 332, 1010, 1305, 9, 254, 602, 1417, 772, 1988],
  [177, 54, 599, 21, 333, 1013, 1310, 9, 254, 604, 1422, 774, 1995],
  [177, 54, 601, 21, 335, 1017, 1314, 9, 255, 606, 1426, 777, 2002],
  [178, 54, 603, 21, 336, 1020, 1319, 9, 256, 608, 1431, 780, 2009],
  [179, 54, 605, 21, 337, 1024, 1323, 9, 257, 611, 1436, 782, 2016],
  [179, 55, 607, 22, 338, 1027, 1328, 9, 258, 613, 1441, 785, 2023]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem rootPivots200_checked : checkRows 200 rootPivots200 = true := by
  decide +kernel
private theorem rootPivots200_length : rootPivots200.length = 100 := rfl

private def rootPivots300 : List (List ℕ) := [
  [180, 55, 609, 22, 339, 1031, 1333, 9, 259, 615, 1446, 788, 2030],
  [181, 55, 612, 22, 340, 1034, 1337, 9, 260, 617, 1451, 790, 2037],
  [181, 55, 614, 22, 341, 1038, 1342, 9, 261, 619, 1456, 793, 2045],
  [182, 55, 616, 22, 343, 1041, 1346, 9, 261, 621, 1461, 796, 2052],
  [182, 56, 618, 22, 344, 1045, 1351, 9, 262, 623, 1466, 798, 2059],
  [183, 56, 620, 22, 345, 1048, 1356, 9, 263, 625, 1471, 801, 2066],
  [184, 56, 622, 22, 346, 1052, 1360, 9, 264, 627, 1476, 804, 2073],
  [184, 56, 624, 22, 347, 1055, 1365, 10, 265, 629, 1481, 806, 2080],
  [185, 56, 626, 22, 348, 1059, 1369, 10, 266, 631, 1486, 809, 2087],
  [186, 57, 628, 22, 349, 1063, 1374, 10, 267, 633, 1491, 812, 2094],
  [186, 57, 630, 22, 351, 1066, 1379, 10, 268, 635, 1496, 814, 2101],
  [187, 57, 632, 23, 352, 1070, 1383, 10, 268, 638, 1501, 817, 2108],
  [187, 57, 634, 23, 353, 1073, 1388, 10, 269, 640, 1506, 820, 2115],
  [188, 57, 636, 23, 354, 1077, 1392, 10, 270, 642, 1511, 822, 2122],
  [189, 57, 639, 23, 355, 1080, 1397, 10, 271, 644, 1516, 825, 2129],
  [189, 58, 641, 23, 356, 1084, 1401, 10, 272, 646, 1521, 828, 2136],
  [190, 58, 643, 23, 357, 1087, 1406, 10, 273, 648, 1526, 830, 2143],
  [190, 58, 645, 23, 359, 1091, 1411, 10, 274, 650, 1531, 833, 2150],
  [191, 58, 647, 23, 360, 1094, 1415, 10, 275, 652, 1536, 836, 2157],
  [192, 58, 649, 23, 361, 1098, 1420, 10, 275, 654, 1541, 839, 2165],
  [192, 59, 651, 23, 362, 1101, 1424, 10, 276, 656, 1546, 841, 2172],
  [193, 59, 653, 23, 363, 1105, 1429, 10, 277, 658, 1551, 844, 2179],
  [194, 59, 655, 23, 364, 1108, 1434, 10, 278, 660, 1556, 847, 2186],
  [194, 59, 657, 23, 365, 1112, 1438, 10, 279, 662, 1561, 849, 2193],
  [195, 59, 659, 24, 367, 1115, 1443, 10, 280, 665, 1566, 852, 2200],
  [195, 60, 661, 24, 368, 1119, 1447, 10, 281, 667, 1571, 855, 2207],
  [196, 60, 663, 24, 369, 1122, 1452, 10, 282, 669, 1576, 857, 2214],
  [197, 60, 666, 24, 370, 1126, 1456, 10, 282, 671, 1580, 860, 2221],
  [197, 60, 668, 24, 371, 1129, 1461, 10, 283, 673, 1585, 863, 2228],
  [198, 60, 670, 24, 372, 1133, 1466, 10, 284, 675, 1590, 865, 2235],
  [198, 61, 672, 24, 374, 1137, 1470, 10, 285, 677, 1595, 868, 2242],
  [199, 61, 674, 24, 375, 1140, 1475, 10, 286, 679, 1600, 871, 2249],
  [200, 61, 676, 24, 376, 1144, 1479, 10, 287, 681, 1605, 873, 2256],
  [200, 61, 678, 24, 377, 1147, 1484, 10, 288, 683, 1610, 876, 2263],
  [201, 61, 680, 24, 378, 1151, 1489, 10, 288, 685, 1615, 879, 2270],
  [202, 61, 682, 24, 379, 1154, 1493, 11, 289, 687, 1620, 881, 2277],
  [202, 62, 684, 24, 380, 1158, 1498, 11, 290, 689, 1625, 884, 2285],
  [203, 62, 686, 25, 382, 1161, 1502, 11, 291, 692, 1630, 887, 2292],
  [203, 62, 688, 25, 383, 1165, 1507, 11, 292, 694, 1635, 889, 2299],
  [204, 62, 691, 25, 384, 1168, 1512, 11, 293, 696, 1640, 892, 2306],
  [205, 62, 693, 25, 385, 1172, 1516, 11, 294, 698, 1645, 895, 2313],
  [205, 63, 695, 25, 386, 1175, 1521, 11, 295, 700, 1650, 897, 2320],
  [206, 63, 697, 25, 387, 1179, 1525, 11, 295, 702, 1655, 900, 2327],
  [207, 63, 699, 25, 388, 1182, 1530, 11, 296, 704, 1660, 903, 2334],
  [207, 63, 701, 25, 390, 1186, 1534, 11, 297, 706, 1665, 905, 2341],
  [208, 63, 703, 25, 391, 1189, 1539, 11, 298, 708, 1670, 908, 2348],
  [208, 64, 705, 25, 392, 1193, 1544, 11, 299, 710, 1675, 911, 2355],
  [209, 64, 707, 25, 393, 1196, 1548, 11, 300, 712, 1680, 913, 2362],
  [210, 64, 709, 25, 394, 1200, 1553, 11, 301, 714, 1685, 916, 2369],
  [210, 64, 711, 25, 395, 1204, 1557, 11, 302, 716, 1690, 919, 2376],
  [211, 64, 713, 26, 396, 1207, 1562, 11, 302, 719, 1695, 921, 2383],
  [211, 65, 715, 26, 398, 1211, 1567, 11, 303, 721, 1700, 924, 2391],
  [212, 65, 718, 26, 399, 1214, 1571, 11, 304, 723, 1705, 927, 2398],
  [213, 65, 720, 26, 400, 1218, 1576, 11, 305, 725, 1710, 929, 2405],
  [213, 65, 722, 26, 401, 1221, 1580, 11, 306, 727, 1715, 932, 2412],
  [214, 65, 724, 26, 402, 1225, 1585, 11, 307, 729, 1720, 935, 2419],
  [215, 66, 726, 26, 403, 1228, 1590, 11, 308, 731, 1725, 937, 2426],
  [215, 66, 728, 26, 405, 1232, 1594, 11, 309, 733, 1730, 940, 2433],
  [216, 66, 730, 26, 406, 1235, 1599, 11, 309, 735, 1735, 943, 2440],
  [216, 66, 732, 26, 407, 1239, 1603, 11, 310, 737, 1739, 945, 2447],
  [217, 66, 734, 26, 408, 1242, 1608, 11, 311, 739, 1744, 948, 2454],
  [218, 66, 736, 26, 409, 1246, 1612, 11, 312, 741, 1749, 951, 2461],
  [218, 67, 738, 26, 410, 1249, 1617, 11, 313, 744, 1754, 953, 2468],
  [219, 67, 740, 27, 411, 1253, 1622, 11, 314, 746, 1759, 956, 2475],
  [219, 67, 742, 27, 413, 1256, 1626, 12, 315, 748, 1764, 959, 2482],
  [220, 67, 745, 27, 414, 1260, 1631, 12, 316, 750, 1769, 962, 2489],
  [221, 67, 747, 27, 415, 1263, 1635, 12, 316, 752, 1774, 964, 2496],
  [221, 68, 749, 27, 416, 1267, 1640, 12, 317, 754, 1779, 967, 2504],
  [222, 68, 751, 27, 417, 1271, 1645, 12, 318, 756, 1784, 970, 2511],
  [223, 68, 753, 27, 418, 1274, 1649, 12, 319, 758, 1789, 972, 2518],
  [223, 68, 755, 27, 419, 1278, 1654, 12, 320, 760, 1794, 975, 2525],
  [224, 68, 757, 27, 421, 1281, 1658, 12, 321, 762, 1799, 978, 2532],
  [224, 69, 759, 27, 422, 1285, 1663, 12, 322, 764, 1804, 980, 2539],
  [225, 69, 761, 27, 423, 1288, 1668, 12, 322, 766, 1809, 983, 2546],
  [226, 69, 763, 27, 424, 1292, 1672, 12, 323, 768, 1814, 986, 2553],
  [226, 69, 765, 28, 425, 1295, 1677, 12, 324, 771, 1819, 988, 2560],
  [227, 69, 767, 28, 426, 1299, 1681, 12, 325, 773, 1824, 991, 2567],
  [228, 70, 769, 28, 427, 1302, 1686, 12, 326, 775, 1829, 994, 2574],
  [228, 70, 772, 28, 429, 1306, 1691, 12, 327, 777, 1834, 996, 2581],
  [229, 70, 774, 28, 430, 1309, 1695, 12, 328, 779, 1839, 999, 2588],
  [229, 70, 776, 28, 431, 1313, 1700, 12, 329, 781, 1844, 1002, 2595],
  [230, 70, 778, 28, 432, 1316, 1704, 12, 329, 783, 1849, 1004, 2602],
  [231, 70, 780, 28, 433, 1320, 1709, 12, 330, 785, 1854, 1007, 2610],
  [231, 71, 782, 28, 434, 1323, 1713, 12, 331, 787, 1859, 1010, 2617],
  [232, 71, 784, 28, 435, 1327, 1718, 12, 332, 789, 1864, 1012, 2624],
  [232, 71, 786, 28, 437, 1331, 1723, 12, 333, 791, 1869, 1015, 2631],
  [233, 71, 788, 28, 438, 1334, 1727, 12, 334, 793, 1874, 1018, 2638],
  [234, 71, 790, 28, 439, 1338, 1732, 12, 335, 795, 1879, 1020, 2645],
  [234, 72, 792, 29, 440, 1341, 1736, 12, 336, 798, 1884, 1023, 2652],
  [235, 72, 794, 29, 441, 1345, 1741, 12, 336, 800, 1889, 1026, 2659],
  [236, 72, 797, 29, 442, 1348, 1746, 12, 337, 802, 1894, 1028, 2666],
  [236, 72, 799, 29, 444, 1352, 1750, 12, 338, 804, 1899, 1031, 2673],
  [237, 72, 801, 29, 445, 1355, 1755, 13, 339, 806, 1903, 1034, 2680],
  [237, 73, 803, 29, 446, 1359, 1759, 13, 340, 808, 1908, 1036, 2687],
  [238, 73, 805, 29, 447, 1362, 1764, 13, 341, 810, 1913, 1039, 2694],
  [239, 73, 807, 29, 448, 1366, 1769, 13, 342, 812, 1918, 1042, 2701],
  [239, 73, 809, 29, 449, 1369, 1773, 13, 343, 814, 1923, 1044, 2708],
  [240, 73, 811, 29, 450, 1373, 1778, 13, 343, 816, 1928, 1047, 2716],
  [241, 74, 813, 29, 452, 1376, 1782, 13, 344, 818, 1933, 1050, 2723],
  [241, 74, 815, 29, 453, 1380, 1787, 13, 345, 820, 1938, 1052, 2730]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem rootPivots300_checked : checkRows 300 rootPivots300 = true := by
  decide +kernel
private theorem rootPivots300_length : rootPivots300.length = 100 := rfl

private def rootPivots400 : List (List ℕ) := [
  [242, 74, 817, 29, 454, 1383, 1791, 13, 346, 822, 1943, 1055, 2737],
  [242, 74, 819, 30, 455, 1387, 1796, 13, 347, 825, 1948, 1058, 2744],
  [243, 74, 821, 30, 456, 1390, 1801, 13, 348, 827, 1953, 1060, 2751],
  [244, 74, 824, 30, 457, 1394, 1805, 13, 349, 829, 1958, 1063, 2758],
  [244, 75, 826, 30, 458, 1398, 1810, 13, 350, 831, 1963, 1066, 2765],
  [245, 75, 828, 30, 460, 1401, 1814, 13, 350, 833, 1968, 1068, 2772],
  [245, 75, 830, 30, 461, 1405, 1819, 13, 351, 835, 1973, 1071, 2779],
  [246, 75, 832, 30, 462, 1408, 1824, 13, 352, 837, 1978, 1074, 2786],
  [247, 75, 834, 30, 463, 1412, 1828, 13, 353, 839, 1983, 1077, 2793],
  [247, 76, 836, 30, 464, 1415, 1833, 13, 354, 841, 1988, 1079, 2800],
  [248, 76, 838, 30, 465, 1419, 1837, 13, 355, 843, 1993, 1082, 2807],
  [249, 76, 840, 30, 466, 1422, 1842, 13, 356, 845, 1998, 1085, 2814],
  [249, 76, 842, 30, 468, 1426, 1847, 13, 356, 847, 2003, 1087, 2822],
  [250, 76, 844, 30, 469, 1429, 1851, 13, 357, 850, 2008, 1090, 2829],
  [250, 77, 846, 31, 470, 1433, 1856, 13, 358, 852, 2013, 1093, 2836],
  [251, 77, 848, 31, 471, 1436, 1860, 13, 359, 854, 2018, 1095, 2843],
  [252, 77, 851, 31, 472, 1440, 1865, 13, 360, 856, 2023, 1098, 2850],
  [252, 77, 853, 31, 473, 1443, 1870, 13, 361, 858, 2028, 1101, 2857],
  [253, 77, 855, 31, 474, 1447, 1874, 13, 362, 860, 2033, 1103, 2864],
  [253, 78, 857, 31, 476, 1450, 1879, 13, 363, 862, 2038, 1106, 2871],
  [254, 78, 859, 31, 477, 1454, 1883, 13, 363, 864, 2043, 1109, 2878],
  [255, 78, 861, 31, 478, 1457, 1888, 14, 364, 866, 2048, 1111, 2885],
  [255, 78, 863, 31, 479, 1461, 1892, 14, 365, 868, 2053, 1114, 2892],
  [256, 78, 865, 31, 480, 1465, 1897, 14, 366, 870, 2058, 1117, 2899],
  [257, 79, 867, 31, 481, 1468, 1902, 14, 367, 872, 2063, 1119, 2906],
  [257, 79, 869, 31, 483, 1472, 1906, 14, 368, 874, 2068, 1122, 2913],
  [258, 79, 871, 31, 484, 1475, 1911, 14, 369, 877, 2073, 1125, 2921],
  [258, 79, 873, 32, 485, 1479, 1915, 14, 370, 879, 2077, 1127, 2928],
  [259, 79, 875, 32, 486, 1482, 1920, 14, 370, 881, 2082, 1130, 2935],
  [260, 79, 878, 32, 487, 1486, 1925, 14, 371, 883, 2087, 1133, 2942],
  [260, 80, 880, 32, 488, 1489, 1929, 14, 372, 885, 2092, 1135, 2949],
  [261, 80, 882, 32, 489, 1493, 1934, 14, 373, 887, 2097, 1138, 2956],
  [262, 80, 884, 32, 491, 1496, 1938, 14, 374, 889, 2102, 1141, 2963],
  [262, 80, 886, 32, 492, 1500, 1943, 14, 375, 891, 2107, 1143, 2970],
  [263, 80, 888, 32, 493, 1503, 1948, 14, 376, 893, 2112, 1146, 2977],
  [263, 81, 890, 32, 494, 1507, 1952, 14, 377, 895, 2117, 1149, 2984],
  [264, 81, 892, 32, 495, 1510, 1957, 14, 377, 897, 2122, 1151, 2991],
  [265, 81, 894, 32, 496, 1514, 1961, 14, 378, 899, 2127, 1154, 2998],
  [265, 81, 896, 32, 497, 1517, 1966, 14, 379, 901, 2132, 1157, 3005],
  [266, 81, 898, 32, 499, 1521, 1971, 14, 380, 904, 2137, 1159, 3012],
  [266, 82, 900, 33, 500, 1525, 1975, 14, 381, 906, 2142, 1162, 3020],
  [267, 82, 903, 33, 501, 1528, 1980, 14, 382, 908, 2147, 1165, 3027],
  [268, 82, 905, 33, 502, 1532, 1984, 14, 383, 910, 2152, 1167, 3034],
  [268, 82, 907, 33, 503, 1535, 1989, 14, 384, 912, 2157, 1170, 3041],
  [269, 82, 909, 33, 504, 1539, 1993, 14, 384, 914, 2162, 1173, 3048],
  [270, 83, 911, 33, 505, 1542, 1998, 14, 385, 916, 2167, 1175, 3055],
  [270, 83, 913, 33, 507, 1546, 2003, 14, 386, 918, 2172, 1178, 3062],
  [271, 83, 915, 33, 508, 1549, 2007, 14, 387, 920, 2177, 1181, 3069],
  [271, 83, 917, 33, 509, 1553, 2012, 14, 388, 922, 2182, 1183, 3076],
  [272, 83, 919, 33, 510, 1556, 2016, 15, 389, 924, 2187, 1186, 3083],
  [273, 83, 921, 33, 511, 1560, 2021, 15, 390, 926, 2192, 1189, 3090],
  [273, 84, 923, 33, 512, 1563, 2026, 15, 390, 928, 2197, 1192, 3097],
  [274, 84, 925, 34, 514, 1567, 2030, 15, 391, 931, 2202, 1194, 3104],
  [274, 84, 927, 34, 515, 1570, 2035, 15, 392, 933, 2207, 1197, 3111],
  [275, 84, 930, 34, 516, 1574, 2039, 15, 393, 935, 2212, 1200, 3118],
  [276, 84, 932, 34, 517, 1577, 2044, 15, 394, 937, 2217, 1202, 3126],
  [276, 85, 934, 34, 518, 1581, 2049, 15, 395, 939, 2222, 1205, 3133],
  [277, 85, 936, 34, 519, 1584, 2053, 15, 396, 941, 2227, 1208, 3140],
  [278, 85, 938, 34, 520, 1588, 2058, 15, 397, 943, 2232, 1210, 3147],
  [278, 85, 940, 34, 522, 1592, 2062, 15, 397, 945, 2237, 1213, 3154],
  [279, 85, 942, 34, 523, 1595, 2067, 15, 398, 947, 2242, 1216, 3161],
  [279, 86, 944, 34, 524, 1599, 2072, 15, 399, 949, 2247, 1218, 3168],
  [280, 86, 946, 34, 525, 1602, 2076, 15, 400, 951, 2252, 1221, 3175],
  [281, 86, 948, 34, 526, 1606, 2081, 15, 401, 953, 2256, 1224, 3182],
  [281, 86, 950, 34, 527, 1609, 2085, 15, 402, 956, 2261, 1226, 3189],
  [282, 86, 952, 35, 528, 1613, 2090, 15, 403, 958, 2266, 1229, 3196],
  [283, 87, 954, 35, 530, 1616, 2094, 15, 404, 960, 2271, 1232, 3203],
  [283, 87, 957, 35, 531, 1620, 2099, 15, 404, 962, 2276, 1234, 3210],
  [284, 87, 959, 35, 532, 1623, 2104, 15, 405, 964, 2281, 1237, 3217],
  [284, 87, 961, 35, 533, 1627, 2108, 15, 406, 966, 2286, 1240, 3225],
  [285, 87, 963, 35, 534, 1630, 2113, 15, 407, 968, 2291, 1242, 3232],
  [286, 88, 965, 35, 535, 1634, 2117, 15, 408, 970, 2296, 1245, 3239],
  [286, 88, 967, 35, 536, 1637, 2122, 15, 409, 972, 2301, 1248, 3246],
  [287, 88, 969, 35, 538, 1641, 2127, 15, 410, 974, 2306, 1250, 3253],
  [287, 88, 971, 35, 539, 1644, 2131, 15, 411, 976, 2311, 1253, 3260],
  [288, 88, 973, 35, 540, 1648, 2136, 15, 411, 978, 2316, 1256, 3267],
  [289, 88, 975, 35, 541, 1652, 2140, 15, 412, 980, 2321, 1258, 3274],
  [289, 89, 977, 35, 542, 1655, 2145, 15, 413, 983, 2326, 1261, 3281],
  [290, 89, 979, 36, 543, 1659, 2150, 16, 414, 985, 2331, 1264, 3288],
  [291, 89, 982, 36, 544, 1662, 2154, 16, 415, 987, 2336, 1266, 3295],
  [291, 89, 984, 36, 546, 1666, 2159, 16, 416, 989, 2341, 1269, 3302],
  [292, 89, 986, 36, 547, 1669, 2163, 16, 417, 991, 2346, 1272, 3309],
  [292, 90, 988, 36, 548, 1673, 2168, 16, 418, 993, 2351, 1274, 3316],
  [293, 90, 990, 36, 549, 1676, 2173, 16, 418, 995, 2356, 1277, 3324],
  [294, 90, 992, 36, 550, 1680, 2177, 16, 419, 997, 2361, 1280, 3331],
  [294, 90, 994, 36, 551, 1683, 2182, 16, 420, 999, 2366, 1282, 3338],
  [295, 90, 996, 36, 553, 1687, 2186, 16, 421, 1001, 2371, 1285, 3345],
  [295, 91, 998, 36, 554, 1690, 2191, 16, 422, 1003, 2376, 1288, 3352],
  [296, 91, 1000, 36, 555, 1694, 2195, 16, 423, 1005, 2381, 1290, 3359],
  [297, 91, 1002, 36, 556, 1697, 2200, 16, 424, 1007, 2386, 1293, 3366],
  [297, 91, 1004, 36, 557, 1701, 2205, 16, 424, 1010, 2391, 1296, 3373],
  [298, 91, 1006, 37, 558, 1704, 2209, 16, 425, 1012, 2396, 1299, 3380],
  [299, 92, 1009, 37, 559, 1708, 2214, 16, 426, 1014, 2401, 1301, 3387],
  [299, 92, 1011, 37, 561, 1711, 2218, 16, 427, 1016, 2406, 1304, 3394],
  [300, 92, 1013, 37, 562, 1715, 2223, 16, 428, 1018, 2411, 1307, 3401],
  [300, 92, 1015, 37, 563, 1719, 2228, 16, 429, 1020, 2416, 1309, 3408],
  [301, 92, 1017, 37, 564, 1722, 2232, 16, 430, 1022, 2421, 1312, 3416],
  [302, 92, 1019, 37, 565, 1726, 2237, 16, 431, 1024, 2426, 1315, 3423],
  [302, 93, 1021, 37, 566, 1729, 2241, 16, 431, 1026, 2431, 1317, 3430],
  [303, 93, 1023, 37, 567, 1733, 2246, 16, 432, 1028, 2436, 1320, 3437]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem rootPivots400_checked : checkRows 400 rootPivots400 = true := by
  decide +kernel
private theorem rootPivots400_length : rootPivots400.length = 100 := rfl

private def rootPivots500 : List (List ℕ) := [
  [304, 93, 1025, 37, 569, 1736, 2251, 16, 433, 1030, 2440, 1323, 3444],
  [304, 93, 1027, 37, 570, 1740, 2255, 16, 434, 1032, 2445, 1325, 3451],
  [305, 93, 1029, 37, 571, 1743, 2260, 16, 435, 1035, 2450, 1328, 3458],
  [305, 94, 1031, 37, 572, 1747, 2264, 16, 436, 1037, 2455, 1331, 3465],
  [306, 94, 1033, 38, 573, 1750, 2269, 16, 437, 1039, 2460, 1333, 3472],
  [307, 94, 1036, 38, 574, 1754, 2274, 16, 438, 1041, 2465, 1336, 3479],
  [307, 94, 1038, 38, 575, 1757, 2278, 17, 438, 1043, 2470, 1339, 3486],
  [308, 94, 1040, 38, 577, 1761, 2283, 17, 439, 1045, 2475, 1341, 3493],
  [308, 95, 1042, 38, 578, 1764, 2287, 17, 440, 1047, 2480, 1344, 3500],
  [309, 95, 1044, 38, 579, 1768, 2292, 17, 441, 1049, 2485, 1347, 3507],
  [310, 95, 1046, 38, 580, 1771, 2297, 17, 442, 1051, 2490, 1349, 3515],
  [310, 95, 1048, 38, 581, 1775, 2301, 17, 443, 1053, 2495, 1352, 3522],
  [311, 95, 1050, 38, 582, 1779, 2306, 17, 444, 1055, 2500, 1355, 3529],
  [312, 96, 1052, 38, 584, 1782, 2310, 17, 445, 1057, 2505, 1357, 3536],
  [312, 96, 1054, 38, 585, 1786, 2315, 17, 445, 1059, 2510, 1360, 3543],
  [313, 96, 1056, 38, 586, 1789, 2319, 17, 446, 1062, 2515, 1363, 3550],
  [313, 96, 1058, 39, 587, 1793, 2324, 17, 447, 1064, 2520, 1365, 3557],
  [314, 96, 1061, 39, 588, 1796, 2329, 17, 448, 1066, 2525, 1368, 3564],
  [315, 97, 1063, 39, 589, 1800, 2333, 17, 449, 1068, 2530, 1371, 3571],
  [315, 97, 1065, 39, 590, 1803, 2338, 17, 450, 1070, 2535, 1373, 3578],
  [316, 97, 1067, 39, 592, 1807, 2342, 17, 451, 1072, 2540, 1376, 3585],
  [316, 97, 1069, 39, 593, 1810, 2347, 17, 452, 1074, 2545, 1379, 3592],
  [317, 97, 1071, 39, 594, 1814, 2352, 17, 452, 1076, 2550, 1381, 3599],
  [318, 97, 1073, 39, 595, 1817, 2356, 17, 453, 1078, 2555, 1384, 3606],
  [318, 98, 1075, 39, 596, 1821, 2361, 17, 454, 1080, 2560, 1387, 3614],
  [319, 98, 1077, 39, 597, 1824, 2365, 17, 455, 1082, 2565, 1389, 3621],
  [320, 98, 1079, 39, 598, 1828, 2370, 17, 456, 1084, 2570, 1392, 3628],
  [320, 98, 1081, 39, 600, 1831, 2375, 17, 457, 1086, 2575, 1395, 3635],
  [321, 98, 1083, 39, 601, 1835, 2379, 17, 458, 1089, 2580, 1398, 3642],
  [321, 99, 1085, 40, 602, 1839, 2384, 17, 459, 1091, 2585, 1400, 3649],
  [322, 99, 1088, 40, 603, 1842, 2388, 17, 459, 1093, 2590, 1403, 3656],
  [323, 99, 1090, 40, 604, 1846, 2393, 17, 460, 1095, 2595, 1406, 3663],
  [323, 99, 1092, 40, 605, 1849, 2398, 17, 461, 1097, 2600, 1408, 3670],
  [324, 99, 1094, 40, 606, 1853, 2402, 17, 462, 1099, 2605, 1411, 3677],
  [325, 100, 1096, 40, 608, 1856, 2407, 18, 463, 1101, 2610, 1414, 3684],
  [325, 100, 1098, 40, 609, 1860, 2411, 18, 464, 1103, 2615, 1416, 3691],
  [326, 100, 1100, 40, 610, 1863, 2416, 18, 465, 1105, 2620, 1419, 3698],
  [326, 100, 1102, 40, 611, 1867, 2420, 18, 465, 1107, 2624, 1422, 3706],
  [327, 100, 1104, 40, 612, 1870, 2425, 18, 466, 1109, 2629, 1424, 3713],
  [328, 101, 1106, 40, 613, 1874, 2430, 18, 467, 1111, 2634, 1427, 3720],
  [328, 101, 1108, 40, 615, 1877, 2434, 18, 468, 1114, 2639, 1430, 3727],
  [329, 101, 1110, 40, 616, 1881, 2439, 18, 469, 1116, 2644, 1432, 3734],
  [329, 101, 1112, 41, 617, 1884, 2443, 18, 470, 1118, 2649, 1435, 3741],
  [330, 101, 1115, 41, 618, 1888, 2448, 18, 471, 1120, 2654, 1438, 3748],
  [331, 101, 1117, 41, 619, 1891, 2453, 18, 472, 1122, 2659, 1440, 3755],
  [331, 102, 1119, 41, 620, 1895, 2457, 18, 472, 1124, 2664, 1443, 3762],
  [332, 102, 1121, 41, 621, 1898, 2462, 18, 473, 1126, 2669, 1446, 3769],
  [333, 102, 1123, 41, 623, 1902, 2466, 18, 474, 1128, 2674, 1448, 3776],
  [333, 102, 1125, 41, 624, 1906, 2471, 18, 475, 1130, 2679, 1451, 3783],
  [334, 102, 1127, 41, 625, 1909, 2476, 18, 476, 1132, 2684, 1454, 3790],
  [334, 103, 1129, 41, 626, 1913, 2480, 18, 477, 1134, 2689, 1456, 3797],
  [335, 103, 1131, 41, 627, 1916, 2485, 18, 478, 1136, 2694, 1459, 3805],
  [336, 103, 1133, 41, 628, 1920, 2489, 18, 479, 1138, 2699, 1462, 3812],
  [336, 103, 1135, 41, 629, 1923, 2494, 18, 479, 1141, 2704, 1464, 3819],
  [337, 103, 1137, 41, 631, 1927, 2499, 18, 480, 1143, 2709, 1467, 3826],
  [338, 104, 1140, 42, 632, 1930, 2503, 18, 481, 1145, 2714, 1470, 3833],
  [338, 104, 1142, 42, 633, 1934, 2508, 18, 482, 1147, 2719, 1472, 3840],
  [339, 104, 1144, 42, 634, 1937, 2512, 18, 483, 1149, 2724, 1475, 3847],
  [339, 104, 1146, 42, 635, 1941, 2517, 18, 484, 1151, 2729, 1478, 3854],
  [340, 104, 1148, 42, 636, 1944, 2522, 18, 485, 1153, 2734, 1480, 3861],
  [341, 105, 1150, 42, 637, 1948, 2526, 18, 486, 1155, 2739, 1483, 3868],
  [341, 105, 1152, 42, 639, 1951, 2531, 18, 486, 1157, 2744, 1486, 3875],
  [342, 105, 1154, 42, 640, 1955, 2535, 18, 487, 1159, 2749, 1488, 3882],
  [342, 105, 1156, 42, 641, 1958, 2540, 19, 488, 1161, 2754, 1491, 3889],
  [343, 105, 1158, 42, 642, 1962, 2544, 19, 489, 1163, 2759, 1494, 3897],
  [344, 106, 1160, 42, 643, 1966, 2549, 19, 490, 1165, 2764, 1496, 3904],
  [344, 106, 1162, 42, 644, 1969, 2554, 19, 491, 1168, 2769, 1499, 3911],
  [345, 106, 1164, 42, 645, 1973, 2558, 19, 492, 1170, 2774, 1502, 3918],
  [346, 106, 1167, 43, 647, 1976, 2563, 19, 493, 1172, 2779, 1505, 3925],
  [346, 106, 1169, 43, 648, 1980, 2567, 19, 493, 1174, 2784, 1507, 3932],
  [347, 106, 1171, 43, 649, 1983, 2572, 19, 494, 1176, 2789, 1510, 3939],
  [347, 107, 1173, 43, 650, 1987, 2577, 19, 495, 1178, 2794, 1513, 3946],
  [348, 107, 1175, 43, 651, 1990, 2581, 19, 496, 1180, 2799, 1515, 3953],
  [349, 107, 1177, 43, 652, 1994, 2586, 19, 497, 1182, 2804, 1518, 3960],
  [349, 107, 1179, 43, 654, 1997, 2590, 19, 498, 1184, 2809, 1521, 3967],
  [350, 107, 1181, 43, 655, 2001, 2595, 19, 499, 1186, 2814, 1523, 3974],
  [350, 108, 1183, 43, 656, 2004, 2600, 19, 499, 1188, 2818, 1526, 3981],
  [351, 108, 1185, 43, 657, 2008, 2604, 19, 500, 1190, 2823, 1529, 3988],
  [352, 108, 1187, 43, 658, 2011, 2609, 19, 501, 1193, 2828, 1531, 3996],
  [352, 108, 1189, 43, 659, 2015, 2613, 19, 502, 1195, 2833, 1534, 4003],
  [353, 108, 1191, 43, 660, 2018, 2618, 19, 503, 1197, 2838, 1537, 4010],
  [354, 109, 1194, 44, 662, 2022, 2623, 19, 504, 1199, 2843, 1539, 4017],
  [354, 109, 1196, 44, 663, 2026, 2627, 19, 505, 1201, 2848, 1542, 4024],
  [355, 109, 1198, 44, 664, 2029, 2632, 19, 506, 1203, 2853, 1545, 4031],
  [355, 109, 1200, 44, 665, 2033, 2636, 19, 506, 1205, 2858, 1547, 4038],
  [356, 109, 1202, 44, 666, 2036, 2641, 19, 507, 1207, 2863, 1550, 4045],
  [357, 110, 1204, 44, 667, 2040, 2646, 19, 508, 1209, 2868, 1553, 4052],
  [357, 110, 1206, 44, 668, 2043, 2650, 19, 509, 1211, 2873, 1555, 4059],
  [358, 110, 1208, 44, 670, 2047, 2655, 19, 510, 1213, 2878, 1558, 4066],
  [359, 110, 1210, 44, 671, 2050, 2659, 19, 511, 1215, 2883, 1561, 4073],
  [359, 110, 1212, 44, 672, 2054, 2664, 19, 512, 1217, 2888, 1563, 4080],
  [360, 110, 1214, 44, 673, 2057, 2668, 20, 513, 1220, 2893, 1566, 4088],
  [360, 111, 1216, 44, 674, 2061, 2673, 20, 513, 1222, 2898, 1569, 4095],
  [361, 111, 1219, 45, 675, 2064, 2678, 20, 514, 1224, 2903, 1571, 4102],
  [362, 111, 1221, 45, 676, 2068, 2682, 20, 515, 1226, 2908, 1574, 4109],
  [362, 111, 1223, 45, 678, 2071, 2687, 20, 516, 1228, 2913, 1577, 4116],
  [363, 111, 1225, 45, 679, 2075, 2691, 20, 517, 1230, 2918, 1579, 4123],
  [363, 112, 1227, 45, 680, 2078, 2696, 20, 518, 1232, 2923, 1582, 4130],
  [364, 112, 1229, 45, 681, 2082, 2701, 20, 519, 1234, 2928, 1585, 4137],
  [365, 112, 1231, 45, 682, 2086, 2705, 20, 520, 1236, 2933, 1587, 4144]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem rootPivots500_checked : checkRows 500 rootPivots500 = true := by
  decide +kernel
private theorem rootPivots500_length : rootPivots500.length = 100 := rfl

private def rootPivots600 : List (List ℕ) := [
  [365, 112, 1233, 45, 683, 2089, 2710, 20, 520, 1238, 2938, 1590, 4151],
  [366, 112, 1235, 45, 685, 2093, 2714, 20, 521, 1240, 2943, 1593, 4158],
  [367, 113, 1237, 45, 686, 2096, 2719, 20, 522, 1242, 2948, 1595, 4165],
  [367, 113, 1239, 45, 687, 2100, 2724, 20, 523, 1244, 2953, 1598, 4172],
  [368, 113, 1241, 45, 688, 2103, 2728, 20, 524, 1247, 2958, 1601, 4180],
  [368, 113, 1243, 45, 689, 2107, 2733, 20, 525, 1249, 2963, 1604, 4187],
  [369, 113, 1246, 46, 690, 2110, 2737, 20, 526, 1251, 2968, 1606, 4194],
  [370, 114, 1248, 46, 691, 2114, 2742, 20, 527, 1253, 2973, 1609, 4201],
  [370, 114, 1250, 46, 693, 2117, 2747, 20, 527, 1255, 2978, 1612, 4208],
  [371, 114, 1252, 46, 694, 2121, 2751, 20, 528, 1257, 2983, 1614, 4215],
  [371, 114, 1254, 46, 695, 2124, 2756, 20, 529, 1259, 2988, 1617, 4222],
  [372, 114, 1256, 46, 696, 2128, 2760, 20, 530, 1261, 2993, 1620, 4229],
  [373, 115, 1258, 46, 697, 2131, 2765, 20, 531, 1263, 2998, 1622, 4236],
  [373, 115, 1260, 46, 698, 2135, 2770, 20, 532, 1265, 3003, 1625, 4243],
  [374, 115, 1262, 46, 699, 2138, 2774, 20, 533, 1267, 3008, 1628, 4250],
  [375, 115, 1264, 46, 701, 2142, 2779, 20, 533, 1269, 3012, 1630, 4257],
  [375, 115, 1266, 46, 702, 2146, 2783, 20, 534, 1272, 3017, 1633, 4264],
  [376, 115, 1268, 46, 703, 2149, 2788, 20, 535, 1274, 3022, 1636, 4271],
  [376, 116, 1270, 46, 704, 2153, 2792, 20, 536, 1276, 3027, 1638, 4279],
  [377, 116, 1273, 47, 705, 2156, 2797, 21, 537, 1278, 3032, 1641, 4286],
  [378, 116, 1275, 47, 706, 2160, 2802, 21, 538, 1280, 3037, 1644, 4293],
  [378, 116, 1277, 47, 707, 2163, 2806, 21, 539, 1282, 3042, 1646, 4300],
  [379, 116, 1279, 47, 709, 2167, 2811, 21, 540, 1284, 3047, 1649, 4307],
  [380, 117, 1281, 47, 710, 2170, 2815, 21, 540, 1286, 3052, 1652, 4314],
  [380, 117, 1283, 47, 711, 2174, 2820, 21, 541, 1288, 3057, 1654, 4321],
  [381, 117, 1285, 47, 712, 2177, 2825, 21, 542, 1290, 3062, 1657, 4328],
  [381, 117, 1287, 47, 713, 2181, 2829, 21, 543, 1292, 3067, 1660, 4335],
  [382, 117, 1289, 47, 714, 2184, 2834, 21, 544, 1294, 3072, 1662, 4342],
  [383, 118, 1291, 47, 715, 2188, 2838, 21, 545, 1296, 3077, 1665, 4349],
  [383, 118, 1293, 47, 717, 2191, 2843, 21, 546, 1299, 3082, 1668, 4356],
  [384, 118, 1295, 47, 718, 2195, 2848, 21, 547, 1301, 3087, 1670, 4363],
  [384, 118, 1298, 47, 719, 2198, 2852, 21, 547, 1303, 3092, 1673, 4371],
  [385, 118, 1300, 48, 720, 2202, 2857, 21, 548, 1305, 3097, 1676, 4378],
  [386, 119, 1302, 48, 721, 2205, 2861, 21, 549, 1307, 3102, 1678, 4385],
  [386, 119, 1304, 48, 722, 2209, 2866, 21, 550, 1309, 3107, 1681, 4392],
  [387, 119, 1306, 48, 724, 2213, 2871, 21, 551, 1311, 3112, 1684, 4399],
  [388, 119, 1308, 48, 725, 2216, 2875, 21, 552, 1313, 3117, 1686, 4406],
  [388, 119, 1310, 48, 726, 2220, 2880, 21, 553, 1315, 3122, 1689, 4413],
  [389, 119, 1312, 48, 727, 2223, 2884, 21, 554, 1317, 3127, 1692, 4420],
  [389, 120, 1314, 48, 728, 2227, 2889, 21, 554, 1319, 3132, 1694, 4427],
  [390, 120, 1316, 48, 729, 2230, 2894, 21, 555, 1321, 3137, 1697, 4434],
  [391, 120, 1318, 48, 730, 2234, 2898, 21, 556, 1324, 3142, 1700, 4441],
  [391, 120, 1320, 48, 732, 2237, 2903, 21, 557, 1326, 3147, 1703, 4448],
  [392, 120, 1322, 48, 733, 2241, 2907, 21, 558, 1328, 3152, 1705, 4455],
  [393, 121, 1325, 48, 734, 2244, 2912, 21, 559, 1330, 3157, 1708, 4463],
  [393, 121, 1327, 49, 735, 2248, 2917, 21, 560, 1332, 3162, 1711, 4470],
  [394, 121, 1329, 49, 736, 2251, 2921, 21, 561, 1334, 3167, 1713, 4477],
  [394, 121, 1331, 49, 737, 2255, 2926, 21, 561, 1336, 3172, 1716, 4484],
  [395, 121, 1333, 49, 738, 2258, 2930, 22, 562, 1338, 3177, 1719, 4491],
  [396, 122, 1335, 49, 740, 2262, 2935, 22, 563, 1340, 3182, 1721, 4498],
  [396, 122, 1337, 49, 741, 2265, 2939, 22, 564, 1342, 3187, 1724, 4505],
  [397, 122, 1339, 49, 742, 2269, 2944, 22, 565, 1344, 3192, 1727, 4512],
  [397, 122, 1341, 49, 743, 2273, 2949, 22, 566, 1346, 3197, 1729, 4519],
  [398, 122, 1343, 49, 744, 2276, 2953, 22, 567, 1348, 3202, 1732, 4526],
  [399, 123, 1345, 49, 745, 2280, 2958, 22, 567, 1351, 3206, 1735, 4533],
  [399, 123, 1347, 49, 746, 2283, 2962, 22, 568, 1353, 3211, 1737, 4540],
  [400, 123, 1349, 49, 748, 2287, 2967, 22, 569, 1355, 3216, 1740, 4547],
  [401, 123, 1352, 50, 749, 2290, 2972, 22, 570, 1357, 3221, 1743, 4555],
  [401, 123, 1354, 50, 750, 2294, 2976, 22, 571, 1359, 3226, 1745, 4562],
  [402, 124, 1356, 50, 751, 2297, 2981, 22, 572, 1361, 3231, 1748, 4569],
  [402, 124, 1358, 50, 752, 2301, 2985, 22, 573, 1363, 3236, 1751, 4576],
  [403, 124, 1360, 50, 753, 2304, 2990, 22, 574, 1365, 3241, 1753, 4583],
  [404, 124, 1362, 50, 755, 2308, 2995, 22, 574, 1367, 3246, 1756, 4590],
  [404, 124, 1364, 50, 756, 2311, 2999, 22, 575, 1369, 3251, 1759, 4597],
  [405, 124, 1366, 50, 757, 2315, 3004, 22, 576, 1371, 3256, 1761, 4604],
  [405, 125, 1368, 50, 758, 2318, 3008, 22, 577, 1373, 3261, 1764, 4611],
  [406, 125, 1370, 50, 759, 2322, 3013, 22, 578, 1375, 3266, 1767, 4618],
  [407, 125, 1372, 50, 760, 2325, 3018, 22, 579, 1378, 3271, 1769, 4625],
  [407, 125, 1374, 50, 761, 2329, 3022, 22, 580, 1380, 3276, 1772, 4632],
  [408, 125, 1377, 50, 763, 2333, 3027, 22, 581, 1382, 3281, 1775, 4639],
  [409, 126, 1379, 51, 764, 2336, 3031, 22, 581, 1384, 3286, 1777, 4647],
  [409, 126, 1381, 51, 765, 2340, 3036, 22, 582, 1386, 3291, 1780, 4654],
  [410, 126, 1383, 51, 766, 2343, 3041, 22, 583, 1388, 3296, 1783, 4661],
  [410, 126, 1385, 51, 767, 2347, 3045, 22, 584, 1390, 3301, 1785, 4668],
  [411, 126, 1387, 51, 768, 2350, 3050, 22, 585, 1392, 3306, 1788, 4675],
  [412, 127, 1389, 51, 769, 2354, 3054, 22, 586, 1394, 3311, 1791, 4682],
  [412, 127, 1391, 51, 771, 2357, 3059, 23, 587, 1396, 3316, 1793, 4689],
  [413, 127, 1393, 51, 772, 2361, 3063, 23, 588, 1398, 3321, 1796, 4696],
  [414, 127, 1395, 51, 773, 2364, 3068, 23, 588, 1400, 3326, 1799, 4703],
  [414, 127, 1397, 51, 774, 2368, 3073, 23, 589, 1403, 3331, 1801, 4710],
  [415, 128, 1399, 51, 775, 2371, 3077, 23, 590, 1405, 3336, 1804, 4717],
  [415, 128, 1401, 51, 776, 2375, 3082, 23, 591, 1407, 3341, 1807, 4724],
  [416, 128, 1404, 51, 777, 2378, 3086, 23, 592, 1409, 3346, 1810, 4731],
  [417, 128, 1406, 52, 779, 2382, 3091, 23, 593, 1411, 3351, 1812, 4739],
  [417, 128, 1408, 52, 780, 2385, 3096, 23, 594, 1413, 3356, 1815, 4746],
  [418, 128, 1410, 52, 781, 2389, 3100, 23, 595, 1415, 3361, 1818, 4753],
  [418, 129, 1412, 52, 782, 2393, 3105, 23, 595, 1417, 3366, 1820, 4760],
  [419, 129, 1414, 52, 783, 2396, 3109, 23, 596, 1419, 3371, 1823, 4767],
  [420, 129, 1416, 52, 784, 2400, 3114, 23, 597, 1421, 3376, 1826, 4774],
  [420, 129, 1418, 52, 786, 2403, 3119, 23, 598, 1423, 3381, 1828, 4781],
  [421, 129, 1420, 52, 787, 2407, 3123, 23, 599, 1425, 3386, 1831, 4788],
  [422, 130, 1422, 52, 788, 2410, 3128, 23, 600, 1427, 3391, 1834, 4795],
  [422, 130, 1424, 52, 789, 2414, 3132, 23, 601, 1430, 3396, 1836, 4802],
  [423, 130, 1426, 52, 790, 2417, 3137, 23, 602, 1432, 3401, 1839, 4809],
  [423, 130, 1429, 52, 791, 2421, 3142, 23, 602, 1434, 3405, 1842, 4816],
  [424, 130, 1431, 52, 792, 2424, 3146, 23, 603, 1436, 3410, 1844, 4823],
  [425, 131, 1433, 53, 794, 2428, 3151, 23, 604, 1438, 3415, 1847, 4831],
  [425, 131, 1435, 53, 795, 2431, 3155, 23, 605, 1440, 3420, 1850, 4838],
  [426, 131, 1437, 53, 796, 2435, 3160, 23, 606, 1442, 3425, 1852, 4845],
  [426, 131, 1439, 53, 797, 2438, 3165, 23, 607, 1444, 3430, 1855, 4852]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem rootPivots600_checked : checkRows 600 rootPivots600 = true := by
  decide +kernel
private theorem rootPivots600_length : rootPivots600.length = 100 := rfl

private def rootPivots700 : List (List ℕ) := [
  [427, 131, 1441, 53, 798, 2442, 3169, 23, 608, 1446, 3435, 1858, 4859],
  [428, 132, 1443, 53, 799, 2445, 3174, 23, 608, 1448, 3440, 1860, 4866],
  [428, 132, 1445, 53, 800, 2449, 3178, 23, 609, 1450, 3445, 1863, 4873],
  [429, 132, 1447, 53, 802, 2453, 3183, 23, 610, 1452, 3450, 1866, 4880],
  [430, 132, 1449, 53, 803, 2456, 3188, 23, 611, 1454, 3455, 1868, 4887],
  [430, 132, 1451, 53, 804, 2460, 3192, 24, 612, 1457, 3460, 1871, 4894],
  [431, 133, 1453, 53, 805, 2463, 3197, 24, 613, 1459, 3465, 1874, 4901],
  [431, 133, 1456, 53, 806, 2467, 3201, 24, 614, 1461, 3470, 1876, 4908],
  [432, 133, 1458, 53, 807, 2470, 3206, 24, 615, 1463, 3475, 1879, 4915],
  [433, 133, 1460, 54, 808, 2474, 3210, 24, 615, 1465, 3480, 1882, 4923],
  [433, 133, 1462, 54, 810, 2477, 3215, 24, 616, 1467, 3485, 1884, 4930],
  [434, 133, 1464, 54, 811, 2481, 3220, 24, 617, 1469, 3490, 1887, 4937],
  [435, 134, 1466, 54, 812, 2484, 3224, 24, 618, 1471, 3495, 1890, 4944],
  [435, 134, 1468, 54, 813, 2488, 3229, 24, 619, 1473, 3500, 1892, 4951],
  [436, 134, 1470, 54, 814, 2491, 3233, 24, 620, 1475, 3505, 1895, 4958],
  [436, 134, 1472, 54, 815, 2495, 3238, 24, 621, 1477, 3510, 1898, 4965],
  [437, 134, 1474, 54, 817, 2498, 3243, 24, 622, 1479, 3515, 1900, 4972],
  [438, 135, 1476, 54, 818, 2502, 3247, 24, 622, 1482, 3520, 1903, 4979],
  [438, 135, 1478, 54, 819, 2505, 3252, 24, 623, 1484, 3525, 1906, 4986],
  [439, 135, 1480, 54, 820, 2509, 3256, 24, 624, 1486, 3530, 1909, 4993],
  [439, 135, 1483, 54, 821, 2513, 3261, 24, 625, 1488, 3535, 1911, 5000],
  [440, 135, 1485, 55, 822, 2516, 3266, 24, 626, 1490, 3540, 1914, 5007],
  [441, 136, 1487, 55, 823, 2520, 3270, 24, 627, 1492, 3545, 1917, 5015],
  [441, 136, 1489, 55, 825, 2523, 3275, 24, 628, 1494, 3550, 1919, 5022],
  [442, 136, 1491, 55, 826, 2527, 3279, 24, 629, 1496, 3555, 1922, 5029],
  [443, 136, 1493, 55, 827, 2530, 3284, 24, 629, 1498, 3560, 1925, 5036],
  [443, 136, 1495, 55, 828, 2534, 3289, 24, 630, 1500, 3565, 1927, 5043],
  [444, 137, 1497, 55, 829, 2537, 3293, 24, 631, 1502, 3570, 1930, 5050],
  [444, 137, 1499, 55, 830, 2541, 3298, 24, 632, 1504, 3575, 1933, 5057],
  [445, 137, 1501, 55, 831, 2544, 3302, 24, 633, 1506, 3580, 1935, 5064],
  [446, 137, 1503, 55, 833, 2548, 3307, 24, 634, 1509, 3585, 1938, 5071],
  [446, 137, 1505, 55, 834, 2551, 3312, 24, 635, 1511, 3590, 1941, 5078],
  [447, 137, 1508, 55, 835, 2555, 3316, 24, 636, 1513, 3595, 1943, 5085],
  [448, 138, 1510, 55, 836, 2558, 3321, 25, 636, 1515, 3600, 1946, 5092],
  [448, 138, 1512, 56, 837, 2562, 3325, 25, 637, 1517, 3604, 1949, 5099],
  [449, 138, 1514, 56, 838, 2565, 3330, 25, 638, 1519, 3609, 1951, 5107],
  [449, 138, 1516, 56, 839, 2569, 3335, 25, 639, 1521, 3614, 1954, 5114],
  [450, 138, 1518, 56, 841, 2573, 3339, 25, 640, 1523, 3619, 1957, 5121],
  [451, 139, 1520, 56, 842, 2576, 3344, 25, 641, 1525, 3624, 1959, 5128],
  [451, 139, 1522, 56, 843, 2580, 3348, 25, 642, 1527, 3629, 1962, 5135],
  [452, 139, 1524, 56, 844, 2583, 3353, 25, 642, 1529, 3634, 1965, 5142],
  [452, 139, 1526, 56, 845, 2587, 3357, 25, 643, 1531, 3639, 1967, 5149],
  [453, 139, 1528, 56, 846, 2590, 3362, 25, 644, 1534, 3644, 1970, 5156],
  [454, 140, 1530, 56, 847, 2594, 3367, 25, 645, 1536, 3649, 1973, 5163],
  [454, 140, 1532, 56, 849, 2597, 3371, 25, 646, 1538, 3654, 1975, 5170],
  [455, 140, 1535, 56, 850, 2601, 3376, 25, 647, 1540, 3659, 1978, 5177],
  [456, 140, 1537, 56, 851, 2604, 3380, 25, 648, 1542, 3664, 1981, 5184],
  [456, 140, 1539, 57, 852, 2608, 3385, 25, 649, 1544, 3669, 1983, 5191],
  [457, 141, 1541, 57, 853, 2611, 3390, 25, 649, 1546, 3674, 1986, 5199],
  [457, 141, 1543, 57, 854, 2615, 3394, 25, 650, 1548, 3679, 1989, 5206],
  [458, 141, 1545, 57, 856, 2618, 3399, 25, 651, 1550, 3684, 1991, 5213],
  [459, 141, 1547, 57, 857, 2622, 3403, 25, 652, 1552, 3689, 1994, 5220],
  [459, 141, 1549, 57, 858, 2625, 3408, 25, 653, 1554, 3694, 1997, 5227],
  [460, 142, 1551, 57, 859, 2629, 3413, 25, 654, 1556, 3699, 1999, 5234],
  [460, 142, 1553, 57, 860, 2633, 3417, 25, 655, 1558, 3704, 2002, 5241],
  [461, 142, 1555, 57, 861, 2636, 3422, 25, 656, 1561, 3709, 2005, 5248],
  [462, 142, 1557, 57, 862, 2640, 3426, 25, 656, 1563, 3714, 2008, 5255],
  [462, 142, 1560, 57, 864, 2643, 3431, 25, 657, 1565, 3719, 2010, 5262],
  [463, 142, 1562, 57, 865, 2647, 3436, 25, 658, 1567, 3724, 2013, 5269],
  [464, 143, 1564, 57, 866, 2650, 3440, 25, 659, 1569, 3729, 2016, 5276],
  [464, 143, 1566, 58, 867, 2654, 3445, 25, 660, 1571, 3734, 2018, 5283],
  [465, 143, 1568, 58, 868, 2657, 3449, 26, 661, 1573, 3739, 2021, 5291],
  [465, 143, 1570, 58, 869, 2661, 3454, 26, 662, 1575, 3744, 2024, 5298],
  [466, 143, 1572, 58, 870, 2664, 3459, 26, 663, 1577, 3749, 2026, 5305],
  [467, 144, 1574, 58, 872, 2668, 3463, 26, 663, 1579, 3754, 2029, 5312],
  [467, 144, 1576, 58, 873, 2671, 3468, 26, 664, 1581, 3759, 2032, 5319],
  [468, 144, 1578, 58, 874, 2675, 3472, 26, 665, 1583, 3764, 2034, 5326],
  [469, 144, 1580, 58, 875, 2678, 3477, 26, 666, 1585, 3769, 2037, 5333],
  [469, 144, 1582, 58, 876, 2682, 3482, 26, 667, 1588, 3774, 2040, 5340],
  [470, 145, 1584, 58, 877, 2685, 3486, 26, 668, 1590, 3779, 2042, 5347],
  [470, 145, 1587, 58, 878, 2689, 3491, 26, 669, 1592, 3784, 2045, 5354],
  [471, 145, 1589, 58, 880, 2693, 3495, 26, 670, 1594, 3789, 2048, 5361],
  [472, 145, 1591, 58, 881, 2696, 3500, 26, 670, 1596, 3794, 2050, 5368],
  [472, 145, 1593, 59, 882, 2700, 3504, 26, 671, 1598, 3799, 2053, 5376],
  [473, 146, 1595, 59, 883, 2703, 3509, 26, 672, 1600, 3804, 2056, 5383],
  [473, 146, 1597, 59, 884, 2707, 3514, 26, 673, 1602, 3808, 2058, 5390],
  [474, 146, 1599, 59, 885, 2710, 3518, 26, 674, 1604, 3813, 2061, 5397],
  [475, 146, 1601, 59, 887, 2714, 3523, 26, 675, 1606, 3818, 2064, 5404],
  [475, 146, 1603, 59, 888, 2717, 3527, 26, 676, 1608, 3823, 2066, 5411],
  [476, 146, 1605, 59, 889, 2721, 3532, 26, 676, 1610, 3828, 2069, 5418],
  [477, 147, 1607, 59, 890, 2724, 3537, 26, 677, 1613, 3833, 2072, 5425],
  [477, 147, 1609, 59, 891, 2728, 3541, 26, 678, 1615, 3838, 2074, 5432],
  [478, 147, 1611, 59, 892, 2731, 3546, 26, 679, 1617, 3843, 2077, 5439],
  [478, 147, 1614, 59, 893, 2735, 3550, 26, 680, 1619, 3848, 2080, 5446],
  [479, 147, 1616, 59, 895, 2738, 3555, 26, 681, 1621, 3853, 2082, 5453],
  [480, 148, 1618, 60, 896, 2742, 3560, 26, 682, 1623, 3858, 2085, 5460],
  [480, 148, 1620, 60, 897, 2745, 3564, 26, 683, 1625, 3863, 2088, 5468],
  [481, 148, 1622, 60, 898, 2749, 3569, 26, 683, 1627, 3868, 2090, 5475],
  [481, 148, 1624, 60, 899, 2753, 3573, 26, 684, 1629, 3873, 2093, 5482],
  [482, 148, 1626, 60, 900, 2756, 3578, 26, 685, 1631, 3878, 2096, 5489],
  [483, 149, 1628, 60, 901, 2760, 3583, 27, 686, 1633, 3883, 2098, 5496],
  [483, 149, 1630, 60, 903, 2763, 3587, 27, 687, 1635, 3888, 2101, 5503],
  [484, 149, 1632, 60, 904, 2767, 3592, 27, 688, 1637, 3893, 2104, 5510],
  [485, 149, 1634, 60, 905, 2770, 3596, 27, 689, 1640, 3898, 2107, 5517],
  [485, 149, 1636, 60, 906, 2774, 3601, 27, 690, 1642, 3903, 2109, 5524],
  [486, 150, 1639, 60, 907, 2777, 3606, 27, 690, 1644, 3908, 2112, 5531],
  [486, 150, 1641, 60, 908, 2781, 3610, 27, 691, 1646, 3913, 2115, 5538],
  [487, 150, 1643, 60, 909, 2784, 3615, 27, 692, 1648, 3918, 2117, 5545],
  [488, 150, 1645, 61, 911, 2788, 3619, 27, 693, 1650, 3923, 2120, 5552],
  [488, 150, 1647, 61, 912, 2791, 3624, 27, 694, 1652, 3928, 2123, 5560]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem rootPivots700_checked : checkRows 700 rootPivots700 = true := by
  decide +kernel
private theorem rootPivots700_length : rootPivots700.length = 100 := rfl

private def rootPivots800 : List (List ℕ) := [
  [489, 150, 1649, 61, 913, 2795, 3629, 27, 695, 1654, 3933, 2125, 5567],
  [490, 151, 1651, 61, 914, 2798, 3633, 27, 696, 1656, 3938, 2128, 5574],
  [490, 151, 1653, 61, 915, 2802, 3638, 27, 697, 1658, 3943, 2131, 5581],
  [491, 151, 1655, 61, 916, 2805, 3642, 27, 697, 1660, 3948, 2133, 5588],
  [491, 151, 1657, 61, 918, 2809, 3647, 27, 698, 1662, 3953, 2136, 5595],
  [492, 151, 1659, 61, 919, 2813, 3651, 27, 699, 1665, 3958, 2139, 5602],
  [493, 152, 1661, 61, 920, 2816, 3656, 27, 700, 1667, 3963, 2141, 5609],
  [493, 152, 1663, 61, 921, 2820, 3661, 27, 701, 1669, 3968, 2144, 5616],
  [494, 152, 1666, 61, 922, 2823, 3665, 27, 702, 1671, 3973, 2147, 5623],
  [494, 152, 1668, 61, 923, 2827, 3670, 27, 703, 1673, 3978, 2149, 5630],
  [495, 152, 1670, 61, 924, 2830, 3674, 27, 704, 1675, 3983, 2152, 5637],
  [496, 153, 1672, 62, 926, 2834, 3679, 27, 704, 1677, 3988, 2155, 5644],
  [496, 153, 1674, 62, 927, 2837, 3684, 27, 705, 1679, 3993, 2157, 5652],
  [497, 153, 1676, 62, 928, 2841, 3688, 27, 706, 1681, 3998, 2160, 5659],
  [498, 153, 1678, 62, 929, 2844, 3693, 27, 707, 1683, 4003, 2163, 5666],
  [498, 153, 1680, 62, 930, 2848, 3697, 27, 708, 1685, 4007, 2165, 5673],
  [499, 154, 1682, 62, 931, 2851, 3702, 27, 709, 1687, 4012, 2168, 5680],
  [499, 154, 1684, 62, 932, 2855, 3707, 27, 710, 1689, 4017, 2171, 5687],
  [500, 154, 1686, 62, 934, 2858, 3711, 28, 711, 1692, 4022, 2173, 5694],
  [501, 154, 1688, 62, 935, 2862, 3716, 28, 711, 1694, 4027, 2176, 5701],
  [501, 154, 1690, 62, 936, 2865, 3720, 28, 712, 1696, 4032, 2179, 5708],
  [502, 155, 1693, 62, 937, 2869, 3725, 28, 713, 1698, 4037, 2181, 5715],
  [503, 155, 1695, 62, 938, 2873, 3730, 28, 714, 1700, 4042, 2184, 5722],
  [503, 155, 1697, 62, 939, 2876, 3734, 28, 715, 1702, 4047, 2187, 5729],
  [504, 155, 1699, 63, 940, 2880, 3739, 28, 716, 1704, 4052, 2189, 5736],
  [504, 155, 1701, 63, 942, 2883, 3743, 28, 717, 1706, 4057, 2192, 5744],
  [505, 155, 1703, 63, 943, 2887, 3748, 28, 717, 1708, 4062, 2195, 5751],
  [506, 156, 1705, 63, 944, 2890, 3753, 28, 718, 1710, 4067, 2198, 5758],
  [506, 156, 1707, 63, 945, 2894, 3757, 28, 719, 1712, 4072, 2200, 5765],
  [507, 156, 1709, 63, 946, 2897, 3762, 28, 720, 1714, 4077, 2203, 5772],
  [507, 156, 1711, 63, 947, 2901, 3766, 28, 721, 1716, 4082, 2206, 5779],
  [508, 156, 1713, 63, 948, 2904, 3771, 28, 722, 1719, 4087, 2208, 5786],
  [509, 157, 1715, 63, 950, 2908, 3776, 28, 723, 1721, 4092, 2211, 5793],
  [509, 157, 1718, 63, 951, 2911, 3780, 28, 724, 1723, 4097, 2214, 5800],
  [510, 157, 1720, 63, 952, 2915, 3785, 28, 724, 1725, 4102, 2216, 5807],
  [511, 157, 1722, 63, 953, 2918, 3789, 28, 725, 1727, 4107, 2219, 5814],
  [511, 157, 1724, 63, 954, 2922, 3794, 28, 726, 1729, 4112, 2222, 5821],
  [512, 158, 1726, 64, 955, 2925, 3798, 28, 727, 1731, 4117, 2224, 5829],
  [512, 158, 1728, 64, 957, 2929, 3803, 28, 728, 1733, 4122, 2227, 5836],
  [513, 158, 1730, 64, 958, 2933, 3808, 28, 729, 1735, 4127, 2230, 5843],
  [514, 158, 1732, 64, 959, 2936, 3812, 28, 730, 1737, 4132, 2232, 5850],
  [514, 158, 1734, 64, 960, 2940, 3817, 28, 731, 1739, 4137, 2235, 5857],
  [515, 159, 1736, 64, 961, 2943, 3821, 28, 731, 1741, 4142, 2238, 5864],
  [515, 159, 1738, 64, 962, 2947, 3826, 28, 732, 1744, 4147, 2240, 5871],
  [516, 159, 1740, 64, 963, 2950, 3831, 28, 733, 1746, 4152, 2243, 5878],
  [517, 159, 1742, 64, 965, 2954, 3835, 28, 734, 1748, 4157, 2246, 5885],
  [517, 159, 1745, 64, 966, 2957, 3840, 28, 735, 1750, 4162, 2248, 5892],
  [518, 159, 1747, 64, 967, 2961, 3844, 29, 736, 1752, 4167, 2251, 5899],
  [519, 160, 1749, 64, 968, 2964, 3849, 29, 737, 1754, 4172, 2254, 5906],
  [519, 160, 1751, 65, 969, 2968, 3854, 29, 738, 1756, 4177, 2256, 5913],
  [520, 160, 1753, 65, 970, 2971, 3858, 29, 738, 1758, 4182, 2259, 5921],
  [520, 160, 1755, 65, 971, 2975, 3863, 29, 739, 1760, 4187, 2262, 5928],
  [521, 160, 1757, 65, 973, 2978, 3867, 29, 740, 1762, 4192, 2264, 5935],
  [522, 161, 1759, 65, 974, 2982, 3872, 29, 741, 1764, 4197, 2267, 5942],
  [522, 161, 1761, 65, 975, 2985, 3877, 29, 742, 1766, 4202, 2270, 5949],
  [523, 161, 1763, 65, 976, 2989, 3881, 29, 743, 1768, 4207, 2272, 5956],
  [524, 161, 1765, 65, 977, 2993, 3886, 29, 744, 1771, 4211, 2275, 5963],
  [524, 161, 1767, 65, 978, 2996, 3890, 29, 745, 1773, 4216, 2278, 5970],
  [525, 162, 1770, 65, 979, 3000, 3895, 29, 745, 1775, 4221, 2280, 5977],
  [525, 162, 1772, 65, 981, 3003, 3900, 29, 746, 1777, 4226, 2283, 5984],
  [526, 162, 1774, 65, 982, 3007, 3904, 29, 747, 1779, 4231, 2286, 5991],
  [527, 162, 1776, 65, 983, 3010, 3909, 29, 748, 1781, 4236, 2288, 5998],
  [527, 162, 1778, 66, 984, 3014, 3913, 29, 749, 1783, 4241, 2291, 6005],
  [528, 163, 1780, 66, 985, 3017, 3918, 29, 750, 1785, 4246, 2294, 6013],
  [528, 163, 1782, 66, 986, 3021, 3923, 29, 751, 1787, 4251, 2297, 6020],
  [529, 163, 1784, 66, 988, 3024, 3927, 29, 751, 1789, 4256, 2299, 6027],
  [530, 163, 1786, 66, 989, 3028, 3932, 29, 752, 1791, 4261, 2302, 6034],
  [530, 163, 1788, 66, 990, 3031, 3936, 29, 753, 1793, 4266, 2305, 6041],
  [531, 164, 1790, 66, 991, 3035, 3941, 29, 754, 1796, 4271, 2307, 6048],
  [532, 164, 1792, 66, 992, 3038, 3945, 29, 755, 1798, 4276, 2310, 6055],
  [532, 164, 1794, 66, 993, 3042, 3950, 29, 756, 1800, 4281, 2313, 6062],
  [533, 164, 1797, 66, 994, 3045, 3955, 29, 757, 1802, 4286, 2315, 6069],
  [533, 164, 1799, 66, 996, 3049, 3959, 29, 758, 1804, 4291, 2318, 6076],
  [534, 164, 1801, 66, 997, 3053, 3964, 29, 758, 1806, 4296, 2321, 6083],
  [535, 165, 1803, 66, 998, 3056, 3968, 29, 759, 1808, 4301, 2323, 6090],
  [535, 165, 1805, 67, 999, 3060, 3973, 30, 760, 1810, 4306, 2326, 6098],
  [536, 165, 1807, 67, 1000, 3063, 3978, 30, 761, 1812, 4311, 2329, 6105],
  [536, 165, 1809, 67, 1001, 3067, 3982, 30, 762, 1814, 4316, 2331, 6112],
  [537, 165, 1811, 67, 1002, 3070, 3987, 30, 763, 1816, 4321, 2334, 6119],
  [538, 166, 1813, 67, 1004, 3074, 3991, 30, 764, 1818, 4326, 2337, 6126],
  [538, 166, 1815, 67, 1005, 3077, 3996, 30, 765, 1820, 4331, 2339, 6133],
  [539, 166, 1817, 67, 1006, 3081, 4001, 30, 765, 1823, 4336, 2342, 6140],
  [540, 166, 1819, 67, 1007, 3084, 4005, 30, 766, 1825, 4341, 2345, 6147],
  [540, 166, 1821, 67, 1008, 3088, 4010, 30, 767, 1827, 4346, 2347, 6154],
  [541, 167, 1824, 67, 1009, 3091, 4014, 30, 768, 1829, 4351, 2350, 6161],
  [541, 167, 1826, 67, 1010, 3095, 4019, 30, 769, 1831, 4356, 2353, 6168],
  [542, 167, 1828, 67, 1012, 3098, 4024, 30, 770, 1833, 4361, 2355, 6175],
  [543, 167, 1830, 67, 1013, 3102, 4028, 30, 771, 1835, 4366, 2358, 6182],
  [543, 167, 1832, 68, 1014, 3105, 4033, 30, 772, 1837, 4371, 2361, 6190],
  [544, 168, 1834, 68, 1015, 3109, 4037, 30, 772, 1839, 4376, 2363, 6197],
  [545, 168, 1836, 68, 1016, 3113, 4042, 30, 773, 1841, 4381, 2366, 6204],
  [545, 168, 1838, 68, 1017, 3116, 4047, 30, 774, 1843, 4386, 2369, 6211],
  [546, 168, 1840, 68, 1019, 3120, 4051, 30, 775, 1845, 4391, 2371, 6218],
  [546, 168, 1842, 68, 1020, 3123, 4056, 30, 776, 1847, 4396, 2374, 6225],
  [547, 168, 1844, 68, 1021, 3127, 4060, 30, 777, 1850, 4401, 2377, 6232],
  [548, 169, 1846, 68, 1022, 3130, 4065, 30, 778, 1852, 4406, 2379, 6239],
  [548, 169, 1849, 68, 1023, 3134, 4070, 30, 779, 1854, 4411, 2382, 6246],
  [549, 169, 1851, 68, 1024, 3137, 4074, 30, 779, 1856, 4416, 2385, 6253],
  [549, 169, 1853, 68, 1025, 3141, 4079, 30, 780, 1858, 4420, 2387, 6260],
  [550, 169, 1855, 68, 1027, 3144, 4083, 30, 781, 1860, 4425, 2390, 6267]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem rootPivots800_checked : checkRows 800 rootPivots800 = true := by
  decide +kernel
private theorem rootPivots800_length : rootPivots800.length = 100 := rfl

private def rootPivots900 : List (List ℕ) := [
  [551, 170, 1857, 68, 1028, 3148, 4088, 30, 782, 1862, 4430, 2393, 6274],
  [551, 170, 1859, 69, 1029, 3151, 4093, 30, 783, 1864, 4435, 2396, 6282],
  [552, 170, 1861, 69, 1030, 3155, 4097, 30, 784, 1866, 4440, 2398, 6289],
  [553, 170, 1863, 69, 1031, 3158, 4102, 31, 785, 1868, 4445, 2401, 6296],
  [553, 170, 1865, 69, 1032, 3162, 4106, 31, 786, 1870, 4450, 2404, 6303],
  [554, 171, 1867, 69, 1033, 3165, 4111, 31, 786, 1872, 4455, 2406, 6310],
  [554, 171, 1869, 69, 1035, 3169, 4115, 31, 787, 1875, 4460, 2409, 6317],
  [555, 171, 1871, 69, 1036, 3173, 4120, 31, 788, 1877, 4465, 2412, 6324],
  [556, 171, 1873, 69, 1037, 3176, 4125, 31, 789, 1879, 4470, 2414, 6331],
  [556, 171, 1876, 69, 1038, 3180, 4129, 31, 790, 1881, 4475, 2417, 6338],
  [557, 172, 1878, 69, 1039, 3183, 4134, 31, 791, 1883, 4480, 2420, 6345],
  [558, 172, 1880, 69, 1040, 3187, 4138, 31, 792, 1885, 4485, 2422, 6352],
  [558, 172, 1882, 69, 1041, 3190, 4143, 31, 792, 1887, 4490, 2425, 6359],
  [559, 172, 1884, 69, 1043, 3194, 4148, 31, 793, 1889, 4495, 2428, 6367],
  [559, 172, 1886, 70, 1044, 3197, 4152, 31, 794, 1891, 4500, 2430, 6374],
  [560, 173, 1888, 70, 1045, 3201, 4157, 31, 795, 1893, 4505, 2433, 6381],
  [561, 173, 1890, 70, 1046, 3204, 4161, 31, 796, 1895, 4510, 2436, 6388],
  [561, 173, 1892, 70, 1047, 3208, 4166, 31, 797, 1897, 4515, 2438, 6395],
  [562, 173, 1894, 70, 1048, 3211, 4171, 31, 798, 1899, 4520, 2441, 6402],
  [562, 173, 1896, 70, 1050, 3215, 4175, 31, 799, 1902, 4525, 2444, 6409],
  [563, 173, 1898, 70, 1051, 3218, 4180, 31, 799, 1904, 4530, 2446, 6416],
  [564, 174, 1901, 70, 1052, 3222, 4184, 31, 800, 1906, 4535, 2449, 6423],
  [564, 174, 1903, 70, 1053, 3225, 4189, 31, 801, 1908, 4540, 2452, 6430],
  [565, 174, 1905, 70, 1054, 3229, 4194, 31, 802, 1910, 4545, 2454, 6437],
  [566, 174, 1907, 70, 1055, 3233, 4198, 31, 803, 1912, 4550, 2457, 6444],
  [566, 174, 1909, 70, 1056, 3236, 4203, 31, 804, 1914, 4555, 2460, 6451],
  [567, 175, 1911, 71, 1058, 3240, 4207, 31, 805, 1916, 4560, 2462, 6459],
  [567, 175, 1913, 71, 1059, 3243, 4212, 31, 806, 1918, 4565, 2465, 6466],
  [568, 175, 1915, 71, 1060, 3247, 4217, 31, 806, 1920, 4570, 2468, 6473],
  [569, 175, 1917, 71, 1061, 3250, 4221, 31, 807, 1922, 4575, 2470, 6480],
  [569, 175, 1919, 71, 1062, 3254, 4226, 31, 808, 1924, 4580, 2473, 6487],
  [570, 176, 1921, 71, 1063, 3257, 4230, 31, 809, 1927, 4585, 2476, 6494],
  [570, 176, 1923, 71, 1064, 3261, 4235, 32, 810, 1929, 4590, 2478, 6501],
  [571, 176, 1925, 71, 1066, 3264, 4240, 32, 811, 1931, 4595, 2481, 6508],
  [572, 176, 1928, 71, 1067, 3268, 4244, 32, 812, 1933, 4600, 2484, 6515],
  [572, 176, 1930, 71, 1068, 3271, 4249, 32, 813, 1935, 4605, 2486, 6522],
  [573, 177, 1932, 71, 1069, 3275, 4253, 32, 813, 1937, 4610, 2489, 6529],
  [574, 177, 1934, 71, 1070, 3278, 4258, 32, 814, 1939, 4615, 2492, 6536],
  [574, 177, 1936, 71, 1071, 3282, 4262, 32, 815, 1941, 4620, 2495, 6543],
  [575, 177, 1938, 72, 1072, 3285, 4267, 32, 816, 1943, 4624, 2497, 6551],
  [575, 177, 1940, 72, 1074, 3289, 4272, 32, 817, 1945, 4629, 2500, 6558],
  [576, 177, 1942, 72, 1075, 3293, 4276, 32, 818, 1947, 4634, 2503, 6565],
  [577, 178, 1944, 72, 1076, 3296, 4281, 32, 819, 1949, 4639, 2505, 6572],
  [577, 178, 1946, 72, 1077, 3300, 4285, 32, 820, 1951, 4644, 2508, 6579],
  [578, 178, 1948, 72, 1078, 3303, 4290, 32, 820, 1954, 4649, 2511, 6586],
  [579, 178, 1950, 72, 1079, 3307, 4295, 32, 821, 1956, 4654, 2513, 6593],
  [579, 178, 1952, 72, 1080, 3310, 4299, 32, 822, 1958, 4659, 2516, 6600],
  [580, 179, 1955, 72, 1082, 3314, 4304, 32, 823, 1960, 4664, 2519, 6607],
  [580, 179, 1957, 72, 1083, 3317, 4308, 32, 824, 1962, 4669, 2521, 6614],
  [581, 179, 1959, 72, 1084, 3321, 4313, 32, 825, 1964, 4674, 2524, 6621],
  [582, 179, 1961, 72, 1085, 3324, 4318, 32, 826, 1966, 4679, 2527, 6628],
  [582, 179, 1963, 72, 1086, 3328, 4322, 32, 826, 1968, 4684, 2529, 6636],
  [583, 180, 1965, 73, 1087, 3331, 4327, 32, 827, 1970, 4689, 2532, 6643],
  [583, 180, 1967, 73, 1089, 3335, 4331, 32, 828, 1972, 4694, 2535, 6650],
  [584, 180, 1969, 73, 1090, 3338, 4336, 32, 829, 1974, 4699, 2537, 6657],
  [585, 180, 1971, 73, 1091, 3342, 4341, 32, 830, 1976, 4704, 2540, 6664],
  [585, 180, 1973, 73, 1092, 3345, 4345, 32, 831, 1978, 4709, 2543, 6671],
  [586, 181, 1975, 73, 1093, 3349, 4350, 32, 832, 1981, 4714, 2545, 6678],
  [587, 181, 1977, 73, 1094, 3353, 4354, 32, 833, 1983, 4719, 2548, 6685],
  [587, 181, 1980, 73, 1095, 3356, 4359, 32, 833, 1985, 4724, 2551, 6692],
  [588, 181, 1982, 73, 1097, 3360, 4364, 33, 834, 1987, 4729, 2553, 6699],
  [588, 181, 1984, 73, 1098, 3363, 4368, 33, 835, 1989, 4734, 2556, 6706],
  [589, 182, 1986, 73, 1099, 3367, 4373, 33, 836, 1991, 4739, 2559, 6713],
  [590, 182, 1988, 73, 1100, 3370, 4377, 33, 837, 1993, 4744, 2561, 6720],
  [590, 182, 1990, 73, 1101, 3374, 4382, 33, 838, 1995, 4749, 2564, 6728],
  [591, 182, 1992, 74, 1102, 3377, 4387, 33, 839, 1997, 4754, 2567, 6735],
  [591, 182, 1994, 74, 1103, 3381, 4391, 33, 840, 1999, 4759, 2569, 6742],
  [592, 182, 1996, 74, 1105, 3384, 4396, 33, 840, 2001, 4764, 2572, 6749],
  [593, 183, 1998, 74, 1106, 3388, 4400, 33, 841, 2003, 4769, 2575, 6756],
  [593, 183, 2000, 74, 1107, 3391, 4405, 33, 842, 2006, 4774, 2577, 6763],
  [594, 183, 2002, 74, 1108, 3395, 4410, 33, 843, 2008, 4779, 2580, 6770],
  [595, 183, 2004, 74, 1109, 3398, 4414, 33, 844, 2010, 4784, 2583, 6777],
  [595, 183, 2007, 74, 1110, 3402, 4419, 33, 845, 2012, 4789, 2586, 6784],
  [596, 184, 2009, 74, 1111, 3405, 4423, 33, 846, 2014, 4794, 2588, 6791],
  [596, 184, 2011, 74, 1113, 3409, 4428, 33, 847, 2016, 4799, 2591, 6798],
  [597, 184, 2013, 74, 1114, 3413, 4432, 33, 847, 2018, 4804, 2594, 6805],
  [598, 184, 2015, 74, 1115, 3416, 4437, 33, 848, 2020, 4809, 2596, 6812],
  [598, 184, 2017, 74, 1116, 3420, 4442, 33, 849, 2022, 4814, 2599, 6820],
  [599, 185, 2019, 75, 1117, 3423, 4446, 33, 850, 2024, 4819, 2602, 6827],
  [600, 185, 2021, 75, 1118, 3427, 4451, 33, 851, 2026, 4824, 2604, 6834],
  [600, 185, 2023, 75, 1120, 3430, 4455, 33, 852, 2028, 4829, 2607, 6841],
  [601, 185, 2025, 75, 1121, 3434, 4460, 33, 853, 2030, 4833, 2610, 6848],
  [601, 185, 2027, 75, 1122, 3437, 4465, 33, 854, 2033, 4838, 2612, 6855],
  [602, 186, 2029, 75, 1123, 3441, 4469, 33, 854, 2035, 4843, 2615, 6862],
  [603, 186, 2032, 75, 1124, 3444, 4474, 33, 855, 2037, 4848, 2618, 6869],
  [603, 186, 2034, 75, 1125, 3448, 4478, 33, 856, 2039, 4853, 2620, 6876],
  [604, 186, 2036, 75, 1126, 3451, 4483, 33, 857, 2041, 4858, 2623, 6883],
  [604, 186, 2038, 75, 1128, 3455, 4488, 33, 858, 2043, 4863, 2626, 6890],
  [605, 186, 2040, 75, 1129, 3458, 4492, 34, 859, 2045, 4868, 2628, 6897],
  [606, 187, 2042, 75, 1130, 3462, 4497, 34, 860, 2047, 4873, 2631, 6905],
  [606, 187, 2044, 76, 1131, 3465, 4501, 34, 861, 2049, 4878, 2634, 6912],
  [607, 187, 2046, 76, 1132, 3469, 4506, 34, 861, 2051, 4883, 2636, 6919],
  [608, 187, 2048, 76, 1133, 3473, 4511, 34, 862, 2053, 4888, 2639, 6926],
  [608, 187, 2050, 76, 1134, 3476, 4515, 34, 863, 2055, 4893, 2642, 6933],
  [609, 188, 2052, 76, 1136, 3480, 4520, 34, 864, 2058, 4898, 2644, 6940],
  [609, 188, 2054, 76, 1137, 3483, 4524, 34, 865, 2060, 4903, 2647, 6947],
  [610, 188, 2056, 76, 1138, 3487, 4529, 34, 866, 2062, 4908, 2650, 6954],
  [611, 188, 2059, 76, 1139, 3490, 4534, 34, 867, 2064, 4913, 2652, 6961],
  [611, 188, 2061, 76, 1140, 3494, 4538, 34, 867, 2066, 4918, 2655, 6968],
  [612, 189, 2063, 76, 1141, 3497, 4543, 34, 868, 2068, 4923, 2658, 6975]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem rootPivots900_checked : checkRows 900 rootPivots900 = true := by
  decide +kernel
private theorem rootPivots900_length : rootPivots900.length = 100 := rfl

private def rootPivots1000 : List (List ℕ) := [
  [613, 189, 2065, 76, 1142, 3501, 4547, 34, 869, 2070, 4928, 2660, 6982]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem rootPivots1000_checked : checkRows 1000 rootPivots1000 = true := by
  decide +kernel
private theorem rootPivots1000_length : rootPivots1000.length = 1 := rfl

private theorem certified_small_offset {n t d a b : ℕ} (hsmall : t ≤ 1000)
    (hn : 400 < n) (hspan : t+2*d ≤ n) (ht : 3*t+2 < n) (hpar : n%2=t%2)
    (hd : d ≤ 6) (ha : 0 < a) (hab : a ≤ b) (hs : a+b < d) :
    residualPolynomial n t d a b ≠ 0 := by
  have existsChecked : ∃ pivots, rowCheck t pivots = true := by
    by_cases h0 : t < 100
    · apply checked_row rootPivots0_checked (by omega)
      rw [rootPivots0_length]
      omega
    by_cases h100 : t < 200
    · apply checked_row rootPivots100_checked (by omega)
      rw [rootPivots100_length]
      omega
    by_cases h200 : t < 300
    · apply checked_row rootPivots200_checked (by omega)
      rw [rootPivots200_length]
      omega
    by_cases h300 : t < 400
    · apply checked_row rootPivots300_checked (by omega)
      rw [rootPivots300_length]
      omega
    by_cases h400 : t < 500
    · apply checked_row rootPivots400_checked (by omega)
      rw [rootPivots400_length]
      omega
    by_cases h500 : t < 600
    · apply checked_row rootPivots500_checked (by omega)
      rw [rootPivots500_length]
      omega
    by_cases h600 : t < 700
    · apply checked_row rootPivots600_checked (by omega)
      rw [rootPivots600_length]
      omega
    by_cases h700 : t < 800
    · apply checked_row rootPivots700_checked (by omega)
      rw [rootPivots700_length]
      omega
    by_cases h800 : t < 900
    · apply checked_row rootPivots800_checked (by omega)
      rw [rootPivots800_length]
      omega
    by_cases h900 : t < 1000
    · apply checked_row rootPivots900_checked (by omega)
      rw [rootPivots900_length]
      omega
    apply checked_row rootPivots1000_checked (by omega)
    rw [rootPivots1000_length]
    omega
  obtain ⟨pivots,hcheck⟩ := existsChecked
  exact row_certificate_rootFree hcheck hn hspan ht hpar hd ha hab hs

end PascalCollision

namespace OMA.R_oeis_a394957_R1_H2_R2

open PascalCollision

private def squareFamily (n : ℕ) : Prop :=
  ∃ z : ℕ, 4 ≤ z ∧ (n+4 = z^2 ∨ n+3 = z^2 ∨ n+2 = z^2)

/-- The remaining short collisions satisfy one of thirteen integer polynomial equations. -/
def H1 : Prop := ∀ n t d a b : ℕ, 400 < n → t+2*d ≤ n → 3*t+2 < n → n % 2 = t % 2 →
  1000 < t → n < 18*(t+6) → d ≤ 6 → 0 < a → a ≤ b → a+b < d →
  residualPolynomial n t d a b = 0 → squareFamily n

/-- In a longer collision the largest index is beyond one third of the row. -/
def H2 : Prop := ∀ n i d a b : ℕ, 400 < n → 0 < a → a ≤ b → b < d →
  i+d ≤ n/2 → n+1 < 3*(i+d) → 7 ≤ d →
  n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+b) → squareFamily n

theorem main : H1 → H2 → OMA.R_oeis_a394957_R1.H2 := by
  intro h₁ h₂ n hn hcard
  obtain ⟨i,d,a,b,ha,hab,hbd,hj,he⟩ := ordered_collision hcard
  have hr := collision_ratio_bound ha hab hbd hj he
  right; right; right; right
  by_cases hd : d ≤ 6
  · rcases lt_trichotomy (a+b) d with hs | hs | hs
    · exact (left_short_exclude hn hj ha hab hs hd he).elim
    · exact balanced_small hn hj ha hab hbd hs hd he
    · let t := n-2*(i+d)
      have ht : (t:ℤ) = (n:ℤ)-2*(i:ℤ)-2*(d:ℤ) := by
        dsimp [t]
        rw [Int.ofNat_sub (by omega)]
        push_cast
        ring
      have he' : n.choose i + n.choose (i+d) = n.choose (i+(d-(d-a))) + n.choose (i+(d-(d-b))) := by
        rw [show d-(d-a) = a by omega, show d-(d-b) = b by omega]
        exact he
      have hpoly := residual_eq (a := d-b) (b := d-a) hj (by omega) (by omega) (by omega) hd he'
      rw [← ht] at hpoly
      have hspan : t+2*d ≤ n := by dsimp [t]; omega
      have hx : 3*t+2 < n := by dsimp [t]; omega
      have hpar : n%2 = t%2 := by dsimp [t]; omega
      have hlo : 1000 < t := by
        by_contra! hsmall
        exact certified_small_offset hsmall hn hspan hx hpar hd
          (by omega) (by omega) (by omega) hpoly
      have hhi := residual_upper_bound hd (by omega) (by omega) (by omega) hpoly
      exact h₁ n t d (d-b) (d-a) hn hspan hx hpar hlo hhi hd
        (by omega) (by omega) (by omega) hpoly
  · exact h₂ n i d a b hn ha hab hbd hj hr (by omega) he

end OMA.R_oeis_a394957_R1_H2_R2
