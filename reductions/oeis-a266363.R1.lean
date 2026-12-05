import OMAStatements.S_oeis_a266363

/-!
# Integral and dyadic representations by a cube plus a fourth power minus a square

Zhi-Wei Sun asks whether every integer is represented, with all three
variables positive. Two polynomial identities cover negative multiples of
eight, positive multiples of sixty-four, and additional odd progressions.
For instance, expanding the consecutive fourth powers gives
`(2u)^3 + (u-1)^4 - ((u+1)^2)^2 = -8u`. The positive progressions come
from choosing a linear cube argument and a quadratic square argument so
that the cubic and quadratic terms cancel.

Each integer has positive dyadic representations with unbounded third
coordinate and positive solutions modulo every positive integer. Reducing modulo two and differentiating also shows that any integer-coefficient
polynomial identity with linear output necessarily has even slope. The
remaining integral assertions only concern twelfth-power-free inputs.

Source: https://oeis.org/A266363
-/

namespace OMA.R_oeis_a266363_R1

/-- Positive twelfth-power-free integers outside the proved arithmetic progressions. -/
def H1 : Prop := ∀ m : ℤ, 0 < m → ¬ 64 ∣ m → m % 22 ≠ 1 → m % 22 ≠ 19 →
  (∀ d : ℤ, 2 ≤ d → ¬ d^12 ∣ m) →
  ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m+x^2 = y^3+z^4

/-- Negative twelfth-power-free integers outside the proved arithmetic progressions. -/
def H2 : Prop := ∀ m : ℤ, m < 0 → ¬ 8 ∣ m → m % 26 ≠ 5 →
  (∀ d : ℤ, 2 ≤ d → ¬ d^12 ∣ m) →
  ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m+x^2 = y^3+z^4

theorem zero_rep : ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0+x^2 = y^3+z^4 := ⟨3, 2, 1, by decide, by decide, by decide, by decide⟩

theorem negative_eight (m : ℤ) (hm : m < 0) (hd : 8 ∣ m) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m+x^2 = y^3+z^4 := by
  obtain ⟨k,rfl⟩ := hd
  by_cases hk : k = -1
  · subst k
    exact ⟨5, 1, 2, by decide, by decide, by decide, by decide⟩
  have hn : k ≤ -2 := by omega
  refine ⟨(1-k)^2,-2*k,-k-1, ?_, by omega, by omega, by ring⟩
  exact sq_pos_of_pos (by omega)

theorem positive_sixtyfour (m : ℤ) (hm : 0 ≤ m) (hd : 64 ∣ m) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m+x^2 = y^3+z^4 := by
  obtain ⟨s,rfl⟩ := hd
  have hs : 0 ≤ s := by omega
  refine ⟨(s+17)^2+4*(s+17)+40,2*s+42,s+17, ?_, by omega, by omega, by ring⟩
  positivity

theorem positive_twenty_two (m : ℤ) (hm : 0 < m) (hd : m % 22 = 1 ∨ m % 22 = 19) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m+x^2 = y^3+z^4 := by
  rcases hd with h|h
  · let t := m/22+37
    have ht : 0 < t := by dsimp [t]; omega
    have he : m = 22*t-813 := by dsimp [t]; omega
    refine ⟨t^2+4*t+34,2*t+7,t, by positivity, by omega, ht, ?_⟩
    rw [he]; ring
  · let t := m/22+1
    have ht : 1 ≤ t := by dsimp [t]; omega
    have he : m = 22*t-3 := by dsimp [t]; omega
    refine ⟨t^2+4*t-2,2*t+1,t, ?_, by omega, by omega, ?_⟩
    · nlinarith [sq_nonneg t]
    · rw [he]; ring

theorem negative_twenty_six (m : ℤ) (hm : m < 0) (hd : m % 26 = 5) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m+x^2 = y^3+z^4 := by
  by_cases h21 : m = -21
  · subst m; exact ⟨7,3,1,by decide,by decide,by decide,by decide⟩
  by_cases h47 : m = -47
  · subst m; exact ⟨7,1,1,by decide,by decide,by decide,by decide⟩
  by_cases h73 : m = -73
  · subst m; exact ⟨33,10,2,by decide,by decide,by decide,by decide⟩
  let t := -(m/26)-3
  have ht : 0 < t := by dsimp [t]; omega
  have he : m = -26*t-73 := by dsimp [t]; omega
  refine ⟨t^2+4*t+10,2*t+3,t,by positivity,by omega,ht,?_⟩
  rw [he]; ring

theorem all_sixtyfour (m : ℤ) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (64*m)+x^2 = y^3+z^4 := by
  by_cases hm : m < 0
  · exact negative_eight _ (by omega) ⟨8*m,by ring⟩
  · exact positive_sixtyfour _ (by omega) ⟨m,rfl⟩

theorem scale (m d : ℤ) (hd : 0 < d)
    (h : ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m+x^2 = y^3+z^4) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (d^12*m)+x^2 = y^3+z^4 := by
  obtain ⟨x,y,z,hx,hy,hz,h⟩ := h
  refine ⟨d^6*x,d^4*y,d^3*z,by positivity,by positivity,by positivity,?_⟩
  linear_combination d^12*h

theorem dyadic_point (m : ℤ) : ∃ X Y Z : ℤ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧
    (m:ℚ) + ((X:ℚ)/64)^2 = ((Y:ℚ)/16)^3 + ((Z:ℚ)/8)^4 := by
  obtain ⟨x,y,z,hx,hy,hz,h⟩ := all_sixtyfour (64*m)
  refine ⟨x,y,z,hx,hy,hz,?_⟩
  have hh : (64:ℚ)*(64*m)+x^2 = y^3+z^4 := by exact_mod_cast h
  linear_combination hh/4096


theorem odd_modulus (m q : ℤ) (hq : Odd q) :
    ∃ x y z : ℤ, Odd y ∧ q ∣ y^3 + z^4 - x^2 - m := by
  obtain ⟨k,rfl⟩ := hq
  let u := k^3*m
  refine ⟨(u+1)^2,2*u+(2*k+1),u-1,⟨u+k,by ring⟩,
    12*u^2+6*u*(2*k+1)+(2*k+1)^2-(4*k^2-2*k+1)*m,?_⟩
  dsimp [u]; ring

theorem double_modulus (m q : ℤ)
    (h : ∃ x y z : ℤ, Odd y ∧ q ∣ y^3 + z^4 - x^2 - m) :
    ∃ x y z : ℤ, Odd y ∧ (2*q) ∣ y^3 + z^4 - x^2 - m := by
  obtain ⟨x,y,z,hy,c,hc⟩ := h
  rcases Int.even_or_odd c with ⟨r,hr⟩|⟨r,hr⟩
  · exact ⟨x,y,z,hy,r,by rw [hc,hr]; ring⟩
  · rcases Int.even_or_odd q with ⟨a,ha⟩|⟨a,ha⟩
    · obtain ⟨s,hs⟩ := hy
      refine ⟨x,y+q,z,⟨s+a,by rw [hs,ha]; ring⟩,
        r+2+6*s^2+6*s+3*a*(2*s+1)+2*a^2,?_⟩
      rw [hr,hs,ha] at hc
      rw [hs,ha]
      linear_combination hc
    · refine ⟨x+q,y,z,hy,r-x-a,?_⟩
      rw [hr,ha] at hc; rw [ha]
      linear_combination hc

theorem every_modulus (m : ℤ) (q : ℕ) (hq : 0 < q) :
    ∃ x y z : ℤ, Odd y ∧ (q : ℤ) ∣ y^3 + z^4 - x^2 - m := by
  obtain ⟨k,b,hb,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : q ≠ 0)
  rw [he]
  clear he hq q
  push_cast
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    exact odd_modulus m b (by exact_mod_cast hb)
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact double_modulus m _ ih


theorem positive_modular_points (m : ℤ) (q : ℕ) (hq : 0 < q) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (q : ℤ) ∣ y^3+z^4-x^2-m := by
  obtain ⟨x,y,z,_,hd⟩ := every_modulus m q hq
  let f (v : ℤ) := v%(q:ℤ)+q
  have pos (v : ℤ) : 0 < f v := by
    have := Int.emod_nonneg v (by exact_mod_cast hq.ne' : (q:ℤ) ≠ 0)
    dsimp [f]; omega
  have cong (v : ℤ) : v ≡ f v [ZMOD (q:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨1-v/q,?_⟩
    dsimp [f]
    linear_combination Int.emod_add_mul_ediv v (q:ℤ)
  refine ⟨f x,f y,f z,pos x,pos y,pos z,Int.modEq_iff_dvd.mp ?_⟩
  exact (Int.modEq_iff_dvd.mpr hd).trans (((cong y).pow 3).add ((cong z).pow 4) |>.sub ((cong x).pow 2))

/-- The dyadic solutions have unbounded third coordinate after scaling. -/
theorem unbounded_dyadic (m : ℤ) (B : ℕ) :
    ∃ (e : ℕ) (x y z : ℤ), 0 < x ∧ 0 < y ∧
      (B:ℤ)*(2^e)^3 < z ∧ (2^e)^12*m+x^2 = y^3+z^4 := by
  by_cases hm : m = 0
  · subst m
    let d := (B:ℤ)+1
    have hd : 0 < d := by dsimp [d]; omega
    refine ⟨0,3*d^6,2*d^4,d^3,by positivity,by positivity,?_,by ring⟩
    simp only [pow_zero, one_pow, mul_one]
    dsimp [d]
    nlinarith [sq_nonneg (B:ℤ),show 0 ≤ (B:ℤ)^3 by positivity]
  let r : ℤ := 2^B
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2)
  have hB : (B:ℤ) < r := by
    dsimp [r]; exact_mod_cast Nat.lt_two_pow_self
  have hpow : r^4 ≤ r^12 := pow_le_pow_right₀ hr (by decide)
  have he : (2:ℤ)^(B+1) = 2*r := by simp [r,pow_add]; ring
  have low : (B:ℤ)*(2*r)^3 < 64*r^12 := by
    calc (B:ℤ)*(2*r)^3 < r*(2*r)^3 := by gcongr
         _ = 8*r^4 := by ring
         _ ≤ 8*r^12 := by gcongr
         _ < 64*r^12 := by nlinarith [show 0 < r^12 by positivity]
  by_cases hp : 0 < m
  · let t := 64*r^12*m+17
    have ht : 0 < t := by dsimp [t]; positivity
    refine ⟨B+1,t^2+4*t+40,2*t+8,t,by positivity,by omega,?_,?_⟩
    · rw [he]; dsimp [t]
      have hmul := mul_le_mul_of_nonneg_left (by omega : 1 ≤ m) (by positivity : 0 ≤ 64*r^12)
      linarith
    · rw [he]; dsimp [t]; ring
  · let u := 512*r^12*(-m)
    have hmul := mul_le_mul_of_nonneg_left (by omega : 1 ≤ -m) (by positivity : 0 ≤ 8*r^12)
    have hu : 1 < u := by dsimp [u]; nlinarith [show 0 < r^12 by positivity]
    refine ⟨B+1,(u+1)^2,2*u,u-1,by positivity,by omega,?_,?_⟩
    · rw [he]; dsimp [u]
      nlinarith [show 0 < r^12 by positivity]
    · rw [he]; dsimp [u]; ring

open Polynomial in
/-- Every linear output of this form in integer-coefficient polynomials has even slope. -/
theorem even_polynomial_slope (x y z : ℤ[X]) (a b : ℤ)
    (he : y^3+z^4-x^2 = C a * X + C b) : Even a := by
  by_contra ha
  obtain ⟨k,hk⟩ := Int.not_even_iff_odd.mp ha
  let f := Int.castRingHom (ZMod 2)
  have hc : f a = 1 := by rw [hk]; simp [f, show (2:ZMod 2) = 0 by decide]
  have hmap := congrArg (Polynomial.map f) he
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, hc, C_1, one_mul] at hmap
  have hd := congrArg derivative hmap
  simp only [derivative_sub, derivative_add, derivative_pow, Nat.cast_ofNat, Nat.reduceSub,
    show (4:ZMod 2) = 0 by decide, show (3:ZMod 2) = 1 by decide, show (2:ZMod 2) = 0 by decide,
    map_zero, map_one, zero_mul, one_mul, add_zero, sub_zero, derivative_X, derivative_C] at hd
  have hu : IsUnit ((Polynomial.map f y)^2) := isUnit_of_dvd_one ⟨_,hd.symm⟩
  obtain ⟨r,_,hr⟩ := Polynomial.isUnit_iff.mp ((isUnit_pow_iff (by decide : 2 ≠ 0)).mp hu)
  rw [← hr] at hd
  simp at hd

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266363.main := by
  intro hp hn m
  refine (measure Int.natAbs).wf.induction (C := fun m : ℤ =>
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m+x^2 = y^3+z^4) m ?_
  intro m ih
  by_cases hz : m = 0
  · subst m; exact zero_rep
  by_cases hfree : ∀ d : ℤ, 2 ≤ d → ¬ d^12 ∣ m
  · by_cases hpos : 0 < m
    · by_cases h64 : 64 ∣ m
      · exact positive_sixtyfour _ hpos.le h64
      by_cases h22 : m % 22 = 1 ∨ m % 22 = 19
      · exact positive_twenty_two _ hpos h22
      exact hp m hpos h64 (fun h => h22 (Or.inl h)) (fun h => h22 (Or.inr h)) hfree
    · have hneg : m < 0 := by omega
      by_cases h8 : 8 ∣ m
      · exact negative_eight _ hneg h8
      by_cases h26 : m % 26 = 5
      · exact negative_twenty_six _ hneg h26
      exact hn m hneg h8 h26 hfree
  · push Not at hfree
    obtain ⟨d,hd,k,hk⟩ := hfree
    have hk0 : k ≠ 0 := by rintro rfl; simp_all
    have hkpos := Int.natAbs_pos.mpr hk0
    have hdp : 1 < d^12 := one_lt_pow₀ (by omega) (by decide)
    have hnat : 1 < (d^12).natAbs := by
      have hh : (1:ℤ) < ((d^12).natAbs : ℤ) := by rw [Int.natCast_natAbs,abs_of_pos (by omega)]; exact hdp
      exact_mod_cast hh
    have hlt : k.natAbs < m.natAbs := by rw [hk,Int.natAbs_mul]; nlinarith
    rw [hk]
    exact scale _ _ (by omega) (ih k hlt)

end OMA.R_oeis_a266363_R1
