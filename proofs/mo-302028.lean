import OMAStatements.S_mo_302028

/-! Positivity of the rational function in MathOverflow question 302028.
The normalized type B q-Eulerian recurrence is due to Han, Jouhet and Zeng
(arXiv:1203.6736). Ding, Wang and Yan (arXiv:2609.12405) give the positive
tree interpretation. We connect the ballot-number formula directly to the
positive recurrence by a finite-difference argument. Catalogue by @max-otc. -/

/-! A finite-difference form of the type B q-Eulerian expansion of Han, Jouhet and
Zeng. The normalization removes each gamma coefficient's common factors. -/

namespace QSec

def poch (t s : ℚ) : ℕ → ℚ
  | 0 => 1
  | h+1 => (1-t) * poch (t*s) s h

theorem poch_last (t s : ℚ) (h : ℕ) :
    poch t s (h+1) = poch t s h * (1-t*s^h) := by
  induction h generalizing t with
  | zero => simp [poch]
  | succ h ih =>
    change (1-t) * poch (t*s) s (h+1) = (1-t) * poch (t*s) s h * _
    rw [ih, pow_succ]
    ring

theorem poch_neg_pos {x s : ℚ} (hx : 0 < x) (hs : 0 < s) (h : ℕ) :
    0 < poch (-x) s h := by
  induction h generalizing x with
  | zero => simp [poch]
  | succ h ih =>
    rw [poch, neg_mul]
    exact mul_pos (by linarith) (ih (mul_pos hx hs))

def sc (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => sc q k * q^(2*k+1) * (1+q) * (1+q^(2*k+1))

def kern (q : ℚ) (k h : ℕ) (t : ℚ) : ℚ :=
  sc q k * (-t)^k * poch (t*q^(2*k+1)) (q^2) h /
    poch (-t) (q^2) (2*k+h+1)

def geo (q : ℚ) (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, q^i

theorem geo_times (q : ℚ) (n : ℕ) : (1-q) * geo q n = 1-q^n := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    simp only [geo, Finset.sum_range_succ] at *
    rw [pow_succ]
    linear_combination ih

theorem difference_identity (t z b : ℚ) :
    (1+t*z^2*b)*(1-t*z) - z*(1+t)*(1-t*z*b) =
      (1-z)*(1-t*z)*(1-t*z*b) - t*z*(1+z)*(1-b) := by ring

end QSec

namespace QSec

theorem kern_step (q t : ℚ) (hq : 0 < q) (ht : 0 < t) (k h : ℕ) :
    kern q k h t - q * kern q k h (t*q^2) =
      (1-q) * (geo q (2*k+1)*kern q k (h+1) t +
        geo (q^2) h * kern q (k+1) (h-1) t) := by
  let s := q^2
  let z := q^(2*k+1)
  let m := 2*k+h
  have hden : 0 < poch (-t) s (m+2) := poch_neg_pos ht (sq_pos_of_pos hq) _
  have hd1 : 0 < poch (-t) s (m+1) := poch_neg_pos ht (sq_pos_of_pos hq) _
  have hd2 : 0 < poch (-(t*s)) s (m+1) :=
    poch_neg_pos (mul_pos ht (sq_pos_of_pos hq)) (sq_pos_of_pos hq) _
  have dlast : poch (-t) s (m+2) = poch (-t) s (m+1) * (1+t*s^(m+1)) := by
    rw [poch_last (-t) s (m+1)]; ring
  have dfirst : poch (-t) s (m+2) = (1+t)*poch (-(t*s)) s (m+1) := by
    change (1- -t)*poch (-t*s) s (m+1) = _
    rw [neg_mul]; ring
  have dz : s^(m+1) = z^2*s^h := by
    dsimp [s,m,z]; simp only [← pow_mul, ← pow_add]; congr 1 <;> omega
  have shifted : (-(t*s))^k*q = (-t)^k*z := by
    rw [← neg_mul, mul_pow]; dsimp [s,z]; rw [← pow_mul, pow_succ]; ring
  have g := geo_times q (2*k+1)
  change (1-q)*geo q (2*k+1) = 1-z at g
  have gz : (1-q)*(1+q)*geo s h = 1-s^h := by
    rw [show (1-q)*(1+q)=1-s by dsimp [s]; ring, geo_times]
  have zk : q^(2*(k+1)+1) = z*s := by
    dsimp [z,s]; rw [← pow_add]; congr 1 <;> omega
  have mul1 (a : ℚ) : a / poch (-t) s (m+1) * poch (-t) s (m+2) =
      a * (1+t*z^2*s^h) := by rw [dlast, dz]; field_simp
  have mul2 (a : ℚ) : a / poch (-(t*s)) s (m+1) * poch (-t) s (m+2) =
      a*(1+t) := by rw [dfirst]; field_simp
  apply (mul_left_inj' hden.ne').mp
  rw [sub_mul, mul_assoc q]
  simp only [kern]
  change sc q k * (-t)^k * poch (t*z) s h / poch (-t) s (m+1) * _ -
      q * (sc q k * (-(t*s))^k * poch (t*s*z) s h / poch (-(t*s)) s (m+1) * _) = _
  rw [mul1,mul2,show t*s*z=t*z*s by ring]
  cases h with
  | zero =>
    simp only [show geo (q^2) 0 = 0 by simp [geo], zero_mul, add_zero,
      pow_zero, poch.eq_1, mul_one]
    change _ = (1-q)*(geo q (2*k+1) *
      (sc q k*(-t)^k*((1-t*z)*1) / poch (-t) s (m+2))) * _
    rw [mul_assoc (1-q), mul_assoc (geo q _), div_mul_cancel₀ _ hden.ne']
    linear_combination -(sc q k*(-t)^k*(1-t*z))*g - (sc q k*(1+t))*shifted
  | succ h =>
    have deq : 2*(k+1)+h+1=m+2 := by dsimp [m]; omega
    have nexp : poch (t*z) s (h+1+1) =
        (1-t*z)*poch (t*z*s) s h*(1-t*z*s^(h+1)) := by
      rw [poch_last (t*z) s (h+1)]; rfl
    simp only [show 2*k+(h+1+1)+1=m+2 by dsimp [m]; omega, deq, zk, sc,
      show t*(z*s)=t*z*s by ring, pow_succ (-t) k, Nat.add_sub_cancel] 
    change _ = (1-q)*(_*(_* _ * poch (t*z) s (h+1+1)/poch (-t) s (m+2)) +
      _*(_* _ * poch (t*z*s) s h/poch (-t) s (m+2)))*_
    rw [nexp, poch_last (t*z*s) s h, show poch (t*z) s (h+1) =
      (1-t*z)*poch (t*z*s) s h by rfl]
    have zz : t*z*s*s^h = t*z*s^(h+1) := by rw [pow_succ]; ring
    rw [zz]
    rw [mul_assoc (1-q), add_mul, mul_assoc (geo q _),mul_assoc (geo s _),
      div_mul_cancel₀ _ hden.ne',div_mul_cancel₀ _ hden.ne']
    change (1-q)*geo q (2*k+1)=1-z at g
    change (1-q)*(1+q)*geo s (h+1)=1-s^(h+1) at gz
    linear_combination
      (sc q k*(-t)^k*poch (t*z*s) s h)*difference_identity t z (s^(h+1)) -
      (sc q k*poch (t*z*s) s h*(1+t)*(1-t*z*s^(h+1)))*shifted -
      (sc q k*(-t)^k*poch (t*z*s) s h*(1-t*z)*(1-t*z*s^(h+1)))*g +
      (sc q k*(-t)^k*poch (t*z*s) s h*t*z*(1+z))*gz

end QSec

namespace QSec

noncomputable section

def derivSum (q : ℚ) : ℕ → (ℕ → ℚ) → ℚ
  | 0, f => f 0
  | m+1, f => derivSum q m (fun j => f j-q*f (j+1))

theorem derivSum_lin (q a b : ℚ) (m : ℕ) (f g : ℕ → ℚ) :
    derivSum q m (fun i => a*f i+b*g i) = a*derivSum q m f+b*derivSum q m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [derivSum]
    rw [← ih]
    congr 1; funext i; ring

theorem derivSum_choose (q : ℚ) (m : ℕ) (f : ℕ → ℚ) :
    derivSum q m f = ∑ i ∈ Finset.range (m+1), (m.choose i : ℚ)*(-q)^i*f i := by
  induction m generalizing f with
  | zero => simp [derivSum]
  | succ m ih =>
    rw [derivSum, ih]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_range_succ' (fun i => (((m+1).choose i : ℚ)*(-q)^i*f i))]
    simp only [Nat.choose_zero_right,Nat.choose_succ_succ,Nat.cast_add,Nat.cast_one,
      pow_zero,one_mul,add_mul,Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun i => (m.choose i : ℚ)*(-q)^i*f i)]
    rw [Finset.sum_range_succ (fun i => (m.choose (i+1) : ℚ)*(-q)^(i+1)*f (i+1))]
    simp only [Nat.choose_zero_right,pow_zero,Nat.cast_one,one_mul,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m),Nat.cast_zero,zero_mul,add_zero]
    have cancel : (∑ i ∈ Finset.range (m+1), (m.choose i : ℚ)*(-q)^i*(q*f (i+1))) =
        -(∑ i ∈ Finset.range (m+1), (m.choose i : ℚ)*(-q)^(i+1)*f (i+1)) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; rw [pow_succ]; ring
    rw [cancel]; ring

open Polynomial

def geomP (v : ℕ[X]) (m : ℕ) : ℕ[X] := ∑ i ∈ Finset.range m, v^i

def walks : ℕ → ℕ → ℕ → ℕ[X]
  | 0, _, h => if h=0 then 1 else 0
  | m+1,k,h => geomP X (2*k+1)*walks m k (h+1) +
    geomP (X^2) h * walks m (k+1) (h-1)

def val (q : ℚ) (f : ℕ[X]) : ℚ := f.eval₂ (Nat.castRingHom ℚ) q

theorem val_geom (q : ℚ) (v : ℕ[X]) (n : ℕ) :
    val q (geomP v n) = ∑ i ∈ Finset.range n, (val q v)^i := by
  simp [val,geomP,Polynomial.eval₂_finsetSum,Polynomial.eval₂_pow]

theorem val_walk_succ (q : ℚ) (m k h : ℕ) :
    val q (walks (m+1) k h) =
      (∑ i ∈ Finset.range (2*k+1),q^i) * val q (walks m k (h+1)) +
      (∑ i ∈ Finset.range h,(q^2)^i)*val q (walks m (k+1) (h-1)) := by
  change (eval₂RingHom (Nat.castRingHom ℚ) q) (_+_) = _
  rw [map_add,map_mul,map_mul]
  change val q (geomP X (2*k+1)) * _ + val q (geomP (X^2) h) * _ = _
  rw [val_geom,val_geom]
  simp [val,Polynomial.eval₂_pow]

end
end QSec

namespace QSec

def center (q : ℚ) (n : ℕ) := q/(q^2)^n

theorem center_pos {q : ℚ} (hq : 0<q) (n : ℕ) : 0<center q n := by
  unfold center; positivity

theorem odd_power (q : ℚ) (n : ℕ) : q^(2*n+1) = q*(q^2)^n := by
  rw [pow_succ,pow_mul]; ring

theorem center_shift {q : ℚ} (hq : 0<q) (n : ℕ) :
    center q (n+1)*q^2=center q n := by
  unfold center; rw [pow_succ]; field_simp

theorem center_lo {q : ℚ} (hq : 0<q) (n : ℕ) :
    center q (n+1)*q^(2*n+1)=1 := by
  unfold center; rw [pow_succ,odd_power]; field_simp

theorem center_hi {q : ℚ} (hq : 0<q) (n : ℕ) :
    center q (n+1)*(q^2)^(2*n+2)=q^(2*(n+1)+1) := by
  unfold center; rw [odd_power,show 2*n+2=(n+1)+(n+1) by omega,pow_add (q^2)]
  field_simp
  rw [pow_add,pow_succ]; ring

theorem poch_vanish (t s : ℚ) {j h : ℕ} (hj : j<h) (hz : t*s^j=1) :
    poch t s h=0 := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [poch_last]; by_cases he : j=h
    · subst h; rw [hz]; ring
    · rw [ih (by omega)]; ring

theorem endpoint_zero (q : ℚ) (hq : 0<q) (n k h : ℕ) (hh : 0<h) (hi : 2*k+h=2*n) :
    kern q k h (center q n)=0 := by
  let j := n-k-1
  have he : k+j+1=n := by dsimp [j]; omega
  have hz : (center q n*q^(2*k+1)) * (q^2)^j=1 := by
    rw [center,odd_power,← he,pow_succ,pow_add]; field_simp
  rw [kern,poch_vanish _ _ (show j<h by dsimp [j]; omega) hz]
  simp

def oddProduct (q : ℚ) (n : ℕ) := ∏ j ∈ Finset.range (n+1), (1+q^(2*j+1))

theorem endpoint_step (q : ℚ) (hq : 0<q) (n : ℕ) :
    kern q (n+1) 0 (center q (n+1)) * (1+q^(2*(n+1)+1)) =
    (-q)*(1+q)*kern q n 0 (center q n) := by
  let t := center q (n+1)
  let s := q^2
  let z := q^(2*n+1)
  let d := poch (-(center q n)) s (2*n+1)
  have hd : 0<d := poch_neg_pos (center_pos hq n) (sq_pos_of_pos hq) _
  have ht : 0<t := center_pos hq _
  have tz : t*z=1 := center_lo hq n
  have zz : 0<z := pow_pos hq _
  have hh : 0<1+q^(2*(n+1)+1) := by positivity
  have dp : poch (-t) s (2*(n+1)+1) = (1+t)*d*(1+q^(2*(n+1)+1)) := by
    rw [show 2*(n+1)+1=(2*n+2)+1 by omega, poch_last]
    change ((1- -t)*poch (-t*s) s (2*n+1))*(1- -t*s^(2*n+2)) = _
    rw [neg_mul,show t*s=center q n from center_shift hq n,neg_mul,
      show t*s^(2*n+2)=q^(2*(n+1)+1) from center_hi hq n]
    dsimp [d]; ring
  have powshift : (-(center q n))^n = (-t)^n*s^n := by
    rw [← center_shift hq n,← neg_mul,mul_pow]
  have ts : q*s^n=z := (odd_power q n).symm
  change sc q (n+1)*(-t)^(n+1)*1 / poch (-t) s (2*(n+1)+1) * _ =
    (-q)*(1+q)*(sc q n*(-(center q n))^n*1/d)
  rw [dp,pow_succ,sc,powshift]
  change sc q n*z*(1+q)*(1+z)*((-t)^n*(-t))*1 / ((1+t)*d*_) * _ = _
  rw [← div_div,div_mul_cancel₀ _ hh.ne', ← mul_div_assoc,
    div_eq_div_iff (mul_ne_zero (by linarith) hd.ne') hd.ne']
  have A : z*(1+z)*(-t) = (-q)*s^n*(1+t) := by
    rw [neg_mul,ts]; linear_combination -z*tz
  linear_combination (sc q n*(-t)^n*(1+q)*d)*A

theorem endpoint_product (q : ℚ) (hq : 0<q) (n : ℕ) :
    kern q n 0 (center q n)*oddProduct q n = (-q)^n*(1+q)^n := by
  induction n with
  | zero =>
    simp [kern,center,oddProduct,sc,poch]
    field_simp
  | succ n ih =>
    rw [show oddProduct q (n+1)=oddProduct q n*(1+q^(2*(n+1)+1)) by
      unfold oddProduct; rw [Finset.prod_range_succ]]
    rw [mul_comm (oddProduct q n), ← mul_assoc,endpoint_step q hq n,mul_assoc,ih,
      pow_succ (-q),pow_succ (1+q)]
    ring

end QSec

/-! Folding an antisymmetric binomial sum into its Catalan-triangle coefficients. -/

namespace QSecantBallot
open Finset OMA.S_mo_302028

theorem cat_eq (n k : ℕ) (hk : k≤n) :
    cat n k = ((2*n).choose (n-k) : ℚ) -
      (if k<n then ((2*n).choose (n-k-1) : ℚ) else 0) := by
  by_cases h : k<n
  · rw [if_pos h]
    have e := Nat.choose_succ_right_eq (2*n) (n-k-1)
    rw [show n-k-1+1=n-k by omega,show 2*n-(n-k-1)=n+k+1 by omega] at e
    have rel : ((2*n).choose (n-k):ℚ) * ((n:ℚ)-k) =
        ((2*n).choose (n-k-1):ℚ) * ((n:ℚ)+k+1) := by
      simpa only [Nat.cast_mul,Nat.cast_sub hk,Nat.cast_add,Nat.cast_one] using
        congrArg (Nat.cast : ℕ → ℚ) e
    unfold cat
    field_simp
    linear_combination -rel
  · obtain rfl := Nat.le_antisymm hk (Nat.le_of_not_gt h)
    simp [cat]
    field_simp
    ring

def centered (n : ℕ) (f : ℕ → ℚ) (j : ℕ) : ℚ :=
  if n≤j then f (j-n) else -f (n-1-j)

theorem fold_sum (n : ℕ) (f : ℕ → ℚ) :
    (∑ j ∈ range (2*n+1), ((2*n).choose j : ℚ) * centered n f j) =
      ∑ k ∈ range (n+1), cat n k * f k := by
  have left : (∑ j ∈ range n, ((2*n).choose j : ℚ) * centered n f j) =
      -(∑ k ∈ range n, ((2*n).choose (n-k-1) : ℚ) * f k) := by
    rw [← sum_range_reflect (fun j => ((2*n).choose j : ℚ) * centered n f j) n,
      ← sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    have hi := mem_range.mp hk
    rw [show n-1-k=n-k-1 by omega]
    simp [centered,show ¬n≤n-k-1 by omega,show n-1-(n-k-1)=k by omega]
  have right : (∑ k ∈ range (n+1), ((2*n).choose (n+k) : ℚ) * centered n f (n+k)) =
      ∑ k ∈ range (n+1), ((2*n).choose (n-k) : ℚ) * f k := by
    apply sum_congr rfl
    intro k hk
    have kl := mem_range.mp hk
    have symm := Nat.choose_symm (show n+k≤2*n by omega)
    rw [show 2*n-(n+k)=n-k by omega] at symm
    simp [centered,symm]
  rw [show 2*n+1=n+(n+1) by omega,sum_range_add,left,right,sum_range_succ,sum_range_succ]
  have inner : (∑ k ∈ range n, cat n k * f k) =
      (∑ k ∈ range n, ((2*n).choose (n-k) : ℚ) * f k) -
        ∑ k ∈ range n, ((2*n).choose (n-k-1) : ℚ) * f k := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    have lt := mem_range.mp hk
    rw [cat_eq _ _ lt.le,if_pos lt,sub_mul]
  rw [inner,cat_eq n n le_rfl,if_neg (lt_irrefl n)]
  ring

def weight (q : ℚ) (d : ℤ) : ℚ := (-q)^d/(1+q^(2*d+1))

theorem weight_nat (q : ℚ) (k : ℕ) : weight q k = (-q)^k/(1+q^(2*k+1)) := by
  unfold weight
  norm_cast

theorem weight_reflect {q : ℚ} (hq : 1<q) (k : ℕ) :
    weight q (-(k:ℤ)-1) = -weight q k := by
  have hp : 0<q := by linarith
  have hn : q≠0 := hp.ne'
  rw [weight_nat]
  unfold weight
  rw [show -(k:ℤ)-1= -((k+1:ℕ):ℤ) by omega,
    show 2 * (-((k+1:ℕ):ℤ))+1 = -((2*k+1:ℕ):ℤ) by omega,
    zpow_neg,zpow_neg,zpow_natCast,zpow_natCast]
  have e : (-q)^k * (-q)^(k+1) = -(q^(2*k+1)) := calc
    _ = (-q)^(2*k+1) := by rw [← pow_add,show k+(k+1)=2*k+1 by omega]
    _ = _ := (show Odd (2*k+1) from ⟨k,by omega⟩).neg_pow q
  have ht : q^(2*k+1) ≠ 0 := pow_ne_zero _ hn
  have hc : 1+(q^(2*k+1))⁻¹=(1+q^(2*k+1))/(q^(2*k+1)) := by field_simp; ring
  rw [hc,div_div_eq_mul_div,← neg_div]
  apply congrArg (fun z : ℚ => z/(1+q^(2*k+1)))
  calc
    _ = q^(2*k+1)/(-q)^(k+1) := by rw [div_eq_mul_inv,mul_comm]
    _ = -((-q)^k) := (div_eq_iff (pow_ne_zero _ (neg_ne_zero.mpr hn))).2
      (by rw [neg_mul,e,neg_neg])

theorem fold_q {q : ℚ} (hq : 1<q) (n : ℕ) :
    (∑ j ∈ range (2*n+1), ((2*n).choose j : ℚ) * weight q ((j:ℤ)-n)) =
      ∑ k ∈ range (n+1), cat n k * ((-q)^k/(1+q^(2*k+1))) := by
  rw [← fold_sum]
  apply sum_congr rfl
  intro j _
  congr 1
  by_cases h : n≤j
  · rw [centered,if_pos h,← weight_nat]
    congr 1
    omega
  · rw [centered,if_neg h,← weight_nat,← weight_reflect hq]
    congr 1
    omega

theorem eval_num_fold {q : ℚ} (hq : 1<q) (n : ℕ) :
    (num n).eval q = (∏ k ∈ range (n+1), (1+q^(2*k+1))) *
      ∑ j ∈ range (2*n+1), ((2*n).choose j : ℚ) * weight q ((j:ℤ)-n) := by
  rw [fold_q hq]
  unfold num
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_prod,
    Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_neg,Polynomial.eval_C]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [← Finset.mul_prod_erase (range (n+1)) (fun i => 1+q^(2*i+1)) hk]
  have pos : 0<q := by linarith
  have denom : 1+q^(2*k+1)≠0 := by positivity
  field_simp

end QSecantBallot

namespace QSec

theorem walks_identity (q : ℚ) (hq : 0<q) (n m k h : ℕ)
    (total : m+2*k+h=2*n) :
    derivSum q m (fun i => kern q k h (center q n*(q^2)^i)) =
      (1-q)^m*kern q n 0 (center q n)*val q (walks m k h) := by
  induction m generalizing k h with
  | zero =>
    simp only [derivSum,pow_zero,mul_one,one_mul,walks]
    by_cases he : h=0
    · subst h
      have : k=n := by omega
      subst k; simp [val]
    · rw [if_neg he,endpoint_zero q hq n k h (by omega) (by omega)]; simp [val]
  | succ m ih =>
    let A := (1-q)*geo q (2*k+1)
    let B := (1-q)*geo (q^2) h
    let f := fun i : ℕ => kern q k (h+1) (center q n*(q^2)^i)
    let g := fun i : ℕ => kern q (k+1) (h-1) (center q n*(q^2)^i)
    have eqf : (fun i : ℕ => kern q k h (center q n*(q^2)^i) -
        q*kern q k h (center q n*(q^2)^(i+1))) = fun i => A*f i+B*g i := by
      funext i
      rw [pow_succ (q^2) i,← mul_assoc,kern_step q _ hq (mul_pos (center_pos hq _) (by positivity))]
      dsimp only [A,B,f,g]; ring
    rw [derivSum,eqf,derivSum_lin]
    dsimp only [f,g,A,B]
    rw [ih k (h+1) (by omega),val_walk_succ,pow_succ (1-q) m]
    by_cases he : h=0
    · subst h; simp only [geo,Finset.range_zero,Finset.sum_empty,mul_zero,zero_mul,add_zero]
      ring
    · rw [ih (k+1) (h-1) (by omega)]
      unfold geo
      ring

theorem center_zpow (q : ℚ) (hq : 0<q) (n i : ℕ) :
    center q n*(q^2)^i = q^(2*((i:ℤ)-n)+1) := by
  calc
    _ = q^(1:ℤ) / q^((2*n:ℕ):ℤ) * q^((2*i:ℕ):ℤ) := by
      simp only [center,zpow_one,zpow_natCast,pow_mul]
    _ = q^((1:ℤ)-((2*n:ℕ):ℤ)+((2*i:ℕ):ℤ)) := by rw [zpow_add₀ hq.ne',zpow_sub₀ hq.ne']
    _ = _ := by congr 1; push_cast; ring

theorem difference_ballot (q : ℚ) (hq : 0<q) (n : ℕ) :
    derivSum q (2*n) (fun i => kern q 0 0 (center q n*(q^2)^i)) =
      (-q)^n * ∑ i ∈ Finset.range (2*n+1), ((2*n).choose i : ℚ) *
        QSecantBallot.weight q ((i:ℤ)-n) := by
  rw [derivSum_choose,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  have hn : (-q)^n * (-q)^((i:ℤ)-n) = (-q)^i := by
    rw [← zpow_natCast (-q) n,← zpow_add₀ (neg_ne_zero.mpr hq.ne')]; simp
  simp only [kern,sc,poch,pow_zero,mul_one,sub_neg_eq_add,
    QSecantBallot.weight,center_zpow q hq n i]
  rw [← hn]; ring

open Polynomial OMA.S_mo_302028

theorem solution (n : ℕ) : ∃ P : ℚ[X],
    P * ((1-X)^(2*n)*(1+X)^n)=num n ∧ ∀ i : ℕ, 0≤P.coeff i := by
  let P := (walks (2*n) 0 0).map (Nat.castRingHom ℚ)
  refine ⟨P,?_,?_⟩
  · apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (1:ℚ)).mono
    intro q hq
    change 1<q at hq
    have hp : 0<q := by linarith
    have W := walks_identity q hp n (2*n) 0 0 (by omega)
    rw [difference_ballot q hp n] at W
    have E := endpoint_product q hp n
    have nq : (-q)^n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hp.ne')
    change (P * ((1-X)^(2*n)*(1+X)^n)).eval q = (num n).eval q
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,
      Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X]
    dsimp only [P]
    rw [Polynomial.eval_map]
    change val q (walks (2*n) 0 0) * _ = _
    rw [QSecantBallot.eval_num_fold hq]
    change _ = oddProduct q n * _
    apply (mul_left_inj' nq).mp
    linear_combination -(oddProduct q n)*W -
      ((1-q)^(2*n)*val q (walks (2*n) 0 0))*E
  · intro i; simp [P,Polynomial.coeff_map]

end QSec

theorem OMA.solution : type_of% @OMA.S_mo_302028.main := QSec.solution
