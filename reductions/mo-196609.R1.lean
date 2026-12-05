import OMAStatements.S_mo_196609
import Mathlib.Tactic

-- Credit: @LDJAI
-- Four genuine steps: the cubic gap, the least entry two, and square/nonsquare first coefficients.
namespace OMA.R_mo_196609_R1

def H1 : Prop :=
  ∀ a b c : ℤ, 2 ≤ a → a < b → b < c →
    IsSquare (a*b-1) → IsSquare (b*c-1) → IsSquare (c*a-1) →
    IsSquare (b*c-b-c+a) →
    (∃ r : ℤ, r^2 = a*b-1 ∧ c = a+b+2*r) ∨ 64*b^3 < c

def H2 : Prop :=
  ∀ b c : ℤ, 2 < b → b < c → 64*b^3 < c →
    (¬ IsSquare b ∧ ¬ IsSquare (b-1)) → (¬ (∃ (p m : ℤ) (k : ℕ), Prime p ∧ 3 ≤ p ∧ c = p^k*m ∧ 0 < m ∧ m ≤ 4*b)) →
    (IsSquare (2*b-1) ∧ IsSquare (b*c-1) ∧ IsSquare (c*2-1) ∧
    IsSquare (2*b-2-b+c) ∧ IsSquare (b*c-b-c+2) ∧ IsSquare (c*2-c-2+b)) → False

def H3 : Prop :=
  ∀ a b c : ℤ, 13 ≤ a → a < b → b < c → 64*b^3 < c →
    (IsSquare a ∨ IsSquare (a-1)) → 256*b < a^3 →
    a ≠ 17 → a ≠ 25 → a ≠ 26 →
    (17 < a ∨ (¬ IsSquare b ∧ ¬ IsSquare (b-1))) → (¬ (∃ (p m : ℤ) (k : ℕ), Prime p ∧ 3 ≤ p ∧ c = p^k*m ∧ 0 < m ∧ m ≤ 4*b)) →
    (IsSquare (a*b-1) ∧ IsSquare (b*c-1) ∧ IsSquare (c*a-1) ∧
    IsSquare (a*b-a-b+c) ∧ IsSquare (b*c-b-c+a) ∧ IsSquare (c*a-c-a+b)) → False

def H4 : Prop :=
  ∀ a b c : ℤ, 13 ≤ a → a < b → b < c → 64*b^3 < c →
    ¬ IsSquare a → ¬ IsSquare (a-1) →
    (17 < a ∨ (¬ IsSquare b ∧ ¬ IsSquare (b-1))) → (¬ (∃ (p m : ℤ) (k : ℕ), Prime p ∧ 3 ≤ p ∧ c = p^k*m ∧ 0 < m ∧ m ≤ 4*b)) →
    (IsSquare (a*b-1) ∧ IsSquare (b*c-1) ∧ IsSquare (c*a-1) ∧
    IsSquare (a*b-a-b+c) ∧ IsSquare (b*c-b-c+a) ∧ IsSquare (c*a-c-a+b)) → False

theorem root {n : ℤ} (h : IsSquare n) : ∃ r : ℤ, 0 ≤ r ∧ r^2 = n := by
  obtain ⟨r, hr⟩ := h
  exact ⟨|r|, abs_nonneg _, by rw [sq_abs, pow_two, ← hr]⟩

theorem regular {a b c r : ℤ} (hr : r^2 = a*b-1) (hc : c = a+b+2*r) :
    (IsSquare (a*b+a+b-c) ∧ IsSquare (b*c+b+c-a) ∧ IsSquare (c*a+c+a-b)) := by
  subst c
  refine ⟨⟨r-1, ?_⟩, ⟨b+r+1, ?_⟩, ⟨a+r+1, ?_⟩⟩ <;> nlinarith only [hr]

theorem conclusion_below_cubic_bound (G : H1) {a b c : ℤ} (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (H : (IsSquare (a*b-1) ∧ IsSquare (b*c-1) ∧ IsSquare (c*a-1) ∧ IsSquare (a*b-a-b+c) ∧ IsSquare (b*c-b-c+a) ∧ IsSquare (c*a-c-a+b))) (hc : c ≤ 64*b^3) : (IsSquare (a*b+a+b-c) ∧ IsSquare (b*c+b+c-a) ∧ IsSquare (c*a+c+a-b)) := by
  obtain ⟨h₁,h₂,h₃,_,h₄,_⟩ := H
  rcases G a b c ha hab hbc h₁ h₂ h₃ h₄ with ⟨r,hr,hreg⟩ | hlarge
  · exact regular hr hreg
  · omega

/-- Two distinct square roots whose squares differ by K satisfy 2u ≤ K+1. -/
private theorem gap_upper {u v K : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hK : 0 < K) (h : u^2-v^2 = K) : 2*u ≤ K+1 := by
  have hlt : v < u := by
    by_contra! hh
    nlinarith only [h, hK, mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hu hv)]
  nlinarith only [h, mul_nonneg (show 0 ≤ u-1-v by omega) (show 0 ≤ u-1+v by omega)]

/-- A square or a square successor as a coefficient yields an upper bound from
a difference of two integer squares. Both x and y may serve as the smaller member. -/
theorem upper_of_square_coefficient {x y c : ℤ} (hx : 3 ≤ x) (hy : 2 ≤ y)
    (hxy : IsSquare (x*y-x-y+c)) (hs : IsSquare (x*c-1))
    (hw : IsSquare ((x-1)*c+y-x)) (H : IsSquare x ∨ IsSquare (x-1)) :
    4*c < x^3*(y-1)^2 := by
  obtain ⟨u,hu,U⟩ := root hxy
  have hx0 : 0 < x := by omega
  have hx1 : 0 < x-1 := by omega
  have hy1 : 0 < y-1 := by omega
  have hU : c ≤ u^2 := by
    nlinarith only [U, mul_nonneg (show 0 ≤ x-2 by omega) (show 0 ≤ y-1 by omega), hy]
  have Hpos : 0 < x*(x-1)*(y-1) := mul_pos (mul_pos hx0 hx1) hy1
  rcases H with H | H
  · obtain ⟨k,hk,E⟩ := root H
    obtain ⟨s,hs0,S⟩ := root hs
    have D : (k*u)^2-s^2 = (x-1)*(x*(y-1)-1) := by rw [mul_pow,E,U,S]; ring
    have Dpos : 0 < (x-1)*(x*(y-1)-1) := by
      apply mul_pos hx1
      nlinarith only [mul_nonneg hx0.le (show 0 ≤ y-2 by omega), hx]
    have bound := gap_upper (mul_nonneg hk hu) hs0 Dpos D
    have L : 2*(k*u) ≤ x*(x-1)*(y-1) := by nlinarith only [bound,hx]
    have Q := mul_self_le_mul_self (by positivity : 0 ≤ 2*(k*u)) L
    have P : 2*(k*u)*(2*(k*u)) = 4*x*u^2 := by rw [← E]; ring
    have V : 4*c ≤ x*(x-1)^2*(y-1)^2 := by
      apply (mul_le_mul_iff_right₀ hx0).mp
      nlinarith only [mul_le_mul_of_nonneg_left hU hx0.le,P,Q]
    have gap := mul_pos (mul_pos hx0 (by omega : 0 < 2*x-1)) (sq_pos_of_pos hy1)
    nlinarith only [gap,V]
  · obtain ⟨k,hk,E⟩ := root H
    obtain ⟨w,hw0,W⟩ := root hw
    have D : (k*u)^2-w^2 = x*(x-2)*(y-1) := by rw [mul_pow,E,U,W]; ring
    have Dpos : 0 < x*(x-2)*(y-1) := mul_pos (mul_pos hx0 (by omega)) hy1
    have bound := gap_upper (mul_nonneg hk hu) hw0 Dpos D
    have L : 2*(k*u) ≤ x*(x-1)*(y-1) := by
      nlinarith only [bound, mul_pos hx0 hy1]
    have Q := mul_self_le_mul_self (by positivity : 0 ≤ 2*(k*u)) L
    have P : 2*(k*u)*(2*(k*u)) = 4*(x-1)*u^2 := by rw [← E]; ring
    have V : 4*c ≤ x^2*(x-1)*(y-1)^2 := by
      apply (mul_le_mul_iff_right₀ hx1).mp
      nlinarith only [mul_le_mul_of_nonneg_left hU hx1.le,P,Q]
    nlinarith only [V,mul_pos (sq_pos_of_pos hx0) (sq_pos_of_pos hy1)]

theorem conclusion_for_first_coefficient (G : H1) {a b c : ℤ} (ha : 3 ≤ a) (hab : a < b)
    (hbc : b < c) (H : (IsSquare (a*b-1) ∧ IsSquare (b*c-1) ∧ IsSquare (c*a-1) ∧ IsSquare (a*b-a-b+c) ∧ IsSquare (b*c-b-c+a) ∧ IsSquare (c*a-c-a+b))) (hclass : IsSquare a ∨ IsSquare (a-1))
    (hsep : a^3 ≤ 256*b) : (IsSquare (a*b+a+b-c) ∧ IsSquare (b*c+b+c-a) ∧ IsSquare (c*a+c+a-b)) := by
  obtain ⟨_,_,hs,hu,_,hw⟩ := (show (IsSquare (a*b-1) ∧ IsSquare (b*c-1) ∧ IsSquare (c*a-1) ∧ IsSquare (a*b-a-b+c) ∧ IsSquare (b*c-b-c+a) ∧ IsSquare (c*a-c-a+b)) from H)
  have Hall : (IsSquare (a*b-1) ∧ IsSquare (b*c-1) ∧ IsSquare (c*a-1) ∧ IsSquare (a*b-a-b+c) ∧ IsSquare (b*c-b-c+a) ∧ IsSquare (c*a-c-a+b)) := by assumption
  have B := upper_of_square_coefficient ha (by omega : 2 ≤ b) hu
    (by convert hs using 1; ring : IsSquare (a*c-1))
    (by convert hw using 1; ring : IsSquare ((a-1)*c+b-a)) hclass
  apply conclusion_below_cubic_bound G (by omega) hab hbc Hall
  have M := mul_le_mul_of_nonneg_right hsep (sq_nonneg (b-1))
  nlinarith only [B,M, mul_pos (show 0 < b by omega) (show 0 < 2*b-1 by omega)]

/-- In particular a = 5 and a = 10 work for every b and c. -/
theorem conclusion_for_five_or_ten (G : H1) {a b c : ℤ} (ha : a = 5 ∨ a = 10)
    (hab : a < b) (hbc : b < c) (H : (IsSquare (a*b-1) ∧ IsSquare (b*c-1) ∧ IsSquare (c*a-1) ∧ IsSquare (a*b-a-b+c) ∧ IsSquare (b*c-b-c+a) ∧ IsSquare (c*a-c-a+b))) : (IsSquare (a*b+a+b-c) ∧ IsSquare (b*c+b+c-a) ∧ IsSquare (c*a+c+a-b)) := by
  rcases ha with rfl | rfl
  · exact conclusion_for_first_coefficient G (by decide) hab hbc H (.inr ⟨2,by decide⟩) (by nlinarith)
  · exact conclusion_for_first_coefficient G (by decide) hab hbc H (.inr ⟨3,by decide⟩) (by nlinarith)

theorem conclusion_for_second_coefficient (G : H1) {a b c : ℤ} (ha : 2 ≤ a) (ha' : a ≤ 17)
    (hab : a < b) (hbc : b < c) (H : (IsSquare (a*b-1) ∧ IsSquare (b*c-1) ∧ IsSquare (c*a-1) ∧ IsSquare (a*b-a-b+c) ∧ IsSquare (b*c-b-c+a) ∧ IsSquare (c*a-c-a+b))) (hclass : IsSquare b ∨ IsSquare (b-1)) :
    (IsSquare (a*b+a+b-c) ∧ IsSquare (b*c+b+c-a) ∧ IsSquare (c*a+c+a-b)) := by
  obtain ⟨_,hs,_,hu,hw,_⟩ := (show (IsSquare (a*b-1) ∧ IsSquare (b*c-1) ∧ IsSquare (c*a-1) ∧ IsSquare (a*b-a-b+c) ∧ IsSquare (b*c-b-c+a) ∧ IsSquare (c*a-c-a+b)) from H)
  have Hall : (IsSquare (a*b-1) ∧ IsSquare (b*c-1) ∧ IsSquare (c*a-1) ∧ IsSquare (a*b-a-b+c) ∧ IsSquare (b*c-b-c+a) ∧ IsSquare (c*a-c-a+b)) := by assumption
  have B := upper_of_square_coefficient (by omega : 3 ≤ b) ha
    (by convert hu using 1; ring : IsSquare (b*a-b-a+c)) hs
    (by convert hw using 1; ring : IsSquare ((b-1)*c+a-b)) hclass
  apply conclusion_below_cubic_bound G ha hab hbc Hall
  have hb0 : 0 < b := by omega
  have M := mul_le_mul_of_nonneg_right (show (a-1)^2 ≤ 256 by
    nlinarith only [mul_nonneg (show 0 ≤ 17-a by omega) (show 0 ≤ a+15 by omega)]) (show 0 ≤ b^3 by positivity)
  nlinarith only [B,M]

/-- A prime power divisor of c, with odd base, divides one of the two
positive integers t-s and t+s, where s²=ac-1 and t²=bc-1. -/
theorem prime_power_size {a b c p : ℤ} (k : ℕ) (hp : Prime p) (hp3 : 3 ≤ p)
    (hdiv : p^k ∣ c) (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (h₂ : IsSquare (b*c-1)) (h₃ : IsSquare (c*a-1)) :
    (p^k)^2 < 4*b*c := by
  obtain ⟨s,hs0,hs⟩ := root h₃
  obtain ⟨t,ht0,ht⟩ := root h₂
  have hc : 0 < c := by omega
  have hb : 0 < b := by omega
  have hp0 : 0 < p := by omega
  have P : 0 < p^k := pow_pos hp0 k
  have hst : s < t := by
    have Q : s^2 < t^2 := by nlinarith only [hs,ht,mul_lt_mul_of_pos_right hab hc]
    simpa [abs_of_nonneg hs0] using abs_lt_of_sq_lt_sq Q ht0
  have DS : p^k ∣ (t-s)*(t+s) := by
    have E : (t-s)*(t+s) = c*(b-a) := by nlinarith only [ht,hs]
    rw [E]
    exact dvd_mul_of_dvd_left hdiv _
  have bound : p^k ≤ t+s := by
    by_cases K : k = 0
    · rw [K,pow_zero]; omega
    have pc : p ∣ c := (dvd_pow_self p K).trans hdiv
    have nt : ¬p ∣ t := by
      intro pt
      have a1 : p ∣ b*c-t*t := dvd_sub (dvd_mul_of_dvd_right pc b) (dvd_mul_of_dvd_left pt t)
      have a2 : b*c-t*t = 1 := by nlinarith only [ht]
      rw [a2] at a1
      exact (by have := Int.le_of_dvd (by decide : (0:ℤ) < 1) a1; omega : False)
    by_cases L : p ∣ t-s
    · have ns : ¬p ∣ t+s := by
        intro R
        have D := dvd_add L R
        have E : (t-s)+(t+s) = 2*t := by ring
        rw [E] at D
        rcases hp.dvd_or_dvd D with h | h
        · have := Int.le_of_dvd (by decide : (0:ℤ) < 2) h
          omega
        · exact nt h
      have hdiff := Int.le_of_dvd (sub_pos.mpr hst) (hp.pow_dvd_of_dvd_mul_right k ns DS)
      omega
    · exact Int.le_of_dvd (by omega) (hp.pow_dvd_of_dvd_mul_left k L DS)
  have Q := mul_self_le_mul_self P.le bound
  nlinarith only [Q, ht, mul_pos (by omega : 0 < t-s) (by omega : 0 < 3*t+s)]

/-- Covers, for example, every odd prime power c and twice any odd prime power.
The complementary factor m can be as large as 4b. -/
theorem conclusion_for_prime_power_factor (G : H1) {a b c p m : ℤ} (k : ℕ)
    (hp : Prime p) (hp3 : 3 ≤ p) (hc : c = p^k*m) (hm : 0 < m) (hm' : m ≤ 4*b)
    (ha : 2 ≤ a) (hab : a < b) (hbc : b < c) (H : (IsSquare (a*b-1) ∧ IsSquare (b*c-1) ∧ IsSquare (c*a-1) ∧ IsSquare (a*b-a-b+c) ∧ IsSquare (b*c-b-c+a) ∧ IsSquare (c*a-c-a+b))) : (IsSquare (a*b+a+b-c) ∧ IsSquare (b*c+b+c-a) ∧ IsSquare (c*a+c+a-b)) := by
  have hg := prime_power_size k hp hp3 (show p^k ∣ c from ⟨m,hc⟩) ha hab hbc H.2.1 H.2.2.1
  have hcp : 0 < c := by omega
  have hb : 0 < b := by omega
  have K := mul_lt_mul_of_pos_right hg (sq_pos_of_pos hm)
  have E : c*c = (p^k)^2*m^2 := by rw [← mul_pow, ← hc, pow_two]
  have B : c < 4*b*m^2 := by
    apply (mul_lt_mul_iff_right₀ hcp).mp
    nlinarith only [K,E]
  have M := mul_self_le_mul_self hm.le hm'
  apply conclusion_below_cubic_bound G ha hab hbc H
  nlinarith only [B,mul_le_mul_of_nonneg_left M hb.le]

private theorem even_gap_upper {m v K : ℤ} (hm : 2 ≤ m) (hv : 0 ≤ v)
    (hK : 0 < K) (hE : Even K) (h : m^2-v^2 = K) : 4*m ≤ K+4 := by
  have L : v < m := by
    by_contra! h'
    nlinarith only [h,hK,mul_nonneg (show 0 ≤ v-m by omega) (show 0 ≤ v+m by omega)]
  have M : v ≤ m-2 := by
    by_contra! h'
    have E : v = m-1 := by omega
    rw [E] at h
    obtain ⟨j,hj⟩ := hE
    have : 2*(m-j) = 1 := by nlinarith only [hj,h]
    omega
  nlinarith only [h,mul_nonneg (show 0 ≤ m-2-v by omega) (show 0 ≤ m-2+v by omega)]

private theorem first_25_41 (G : H1) {c : ℤ} (hbc : 41 < c) (H : (IsSquare ((25:ℤ)*41-1) ∧ IsSquare (41*c-1) ∧ IsSquare (c*25-1) ∧ IsSquare (25*41-25-41+c) ∧ IsSquare (41*c-41-c+25) ∧ IsSquare (c*25-c-25+41))) :
    (IsSquare (25*41+25+41-c) ∧ IsSquare (41*c+41+c-25) ∧ IsSquare (c*25+c+25-41)) := by
  obtain ⟨u,hu,U⟩ := root H.2.2.2.1
  obtain ⟨s,hs,S⟩ := root H.2.2.1
  have hu' : 1 ≤ u := by by_contra! h; have := (show u=0 by omega); subst u; norm_num at U; omega
  have K : (5*u)^2-s^2 = 23976 := by nlinarith only [U,S]
  have J := even_gap_upper (by omega : 2 ≤ 5*u) hs (by decide : (0:ℤ)<23976)
    (by exact ⟨11988,by decide⟩) K
  apply conclusion_below_cubic_bound G (by decide) (by decide) hbc H
  have L : u ≤ 1199 := by omega
  nlinarith only [U,mul_nonneg (show 0 ≤ 1199-u by omega) (show 0 ≤ 1199+u by omega)]

private theorem first_26_37 (G : H1) {c : ℤ} (hbc : 37 < c) (H : (IsSquare ((26:ℤ)*37-1) ∧ IsSquare (37*c-1) ∧ IsSquare (c*26-1) ∧ IsSquare (26*37-26-37+c) ∧ IsSquare (37*c-37-c+26) ∧ IsSquare (c*26-c-26+37))) :
    (IsSquare (26*37+26+37-c) ∧ IsSquare (37*c+37+c-26) ∧ IsSquare (c*26+c+26-37)) := by
  obtain ⟨u,hu,U⟩ := root H.2.2.2.1
  obtain ⟨w,hw,W⟩ := root H.2.2.2.2.2
  have hu' : 1 ≤ u := by by_contra! h; have := (show u=0 by omega); subst u; norm_num at U; omega
  have K : (5*u)^2-w^2 = 22464 := by nlinarith only [U,W]
  have J := even_gap_upper (by omega : 2 ≤ 5*u) hw (by decide : (0:ℤ)<22464)
    (by exact ⟨11232,by decide⟩) K
  apply conclusion_below_cubic_bound G (by decide) (by decide) hbc H
  have L : u ≤ 1123 := by omega
  nlinarith only [U,mul_nonneg (show 0 ≤ 1123-u by omega) (show 0 ≤ 1123+u by omega)]

theorem conclusion_for_five_first_entries (G : H1) {a b c : ℤ}
    (ha : a=5 ∨ a=10 ∨ a=17 ∨ a=25 ∨ a=26)
    (hab : a<b) (hbc : b<c) (H : (IsSquare (a*b-1) ∧ IsSquare (b*c-1) ∧ IsSquare (c*a-1) ∧ IsSquare (a*b-a-b+c) ∧ IsSquare (b*c-b-c+a) ∧ IsSquare (c*a-c-a+b))) : (IsSquare (a*b+a+b-c) ∧ IsSquare (b*c+b+c-a) ∧ IsSquare (c*a+c+a-b)) := by
  rcases ha with h | h | rfl | rfl | rfl
  · exact conclusion_for_five_or_ten G (.inl h) hab hbc H
  · exact conclusion_for_five_or_ten G (.inr h) hab hbc H
  · by_cases K : 17^3 ≤ 256*b
    · exact conclusion_for_first_coefficient G (by decide) hab hbc H (.inr ⟨4,by decide⟩) K
    obtain ⟨r,hr,R⟩ := root H.1
    have L : r ≤ 17 := by
      by_contra! h
      have B : b ≤ 19 := by omega
      nlinarith only [R, B, mul_self_le_mul_self (by decide : (0:ℤ)≤18) (show 18 ≤ r by omega)]
    have B : b ≤ 19 := by omega
    interval_cases b <;> norm_num at R <;> nlinarith only [R, mul_nonneg (show 0 ≤ 17-r by omega) (show 0 ≤ 17+r by omega)]
  · by_cases K : 25^3 ≤ 256*b
    · exact conclusion_for_first_coefficient G (by decide) hab hbc H (.inl ⟨5,by decide⟩) K
    obtain ⟨r,hr,R⟩ := root H.1
    have L : r ≤ 39 := by
      by_contra! h
      have B : b ≤ 61 := by omega
      nlinarith only [R,B,mul_self_le_mul_self (by decide : (0:ℤ)≤40) (show 40 ≤ r by omega)]
    have Lo : 25 ≤ r := by
      by_contra! h
      nlinarith only [R,hab,mul_self_le_mul_self hr (show r ≤ 24 by omega)]
    have B : b = 41 := by interval_cases r <;> norm_num at R <;> omega
    subst b
    exact first_25_41 G hbc H
  · by_cases K : 26^3 ≤ 256*b
    · exact conclusion_for_first_coefficient G (by decide) hab hbc H (.inr ⟨5,by decide⟩) K
    obtain ⟨r,hr,R⟩ := root H.1
    have L : r ≤ 42 := by
      by_contra! h
      have B : b ≤ 68 := by omega
      nlinarith only [R,B,mul_self_le_mul_self (by decide : (0:ℤ)≤43) (show 43 ≤ r by omega)]
    have Lo : 26 ≤ r := by
      by_contra! h
      nlinarith only [R,hab,mul_self_le_mul_self hr (show r ≤ 25 by omega)]
    have B : b = 37 := by interval_cases r <;> norm_num at R <;> omega
    subst b
    exact first_26_37 G hbc H


private theorem exclude_first (p : ℕ) [NeZero p] {a b : ℤ}
    (h : IsSquare (a*b-1)) (div : (a : ZMod p) = 0)
    (ob : ∀ k : ZMod p, k*k ≠ -1) : False := by
  obtain ⟨r,eq⟩ := h
  have e := congrArg (fun n : ℤ => (n : ZMod p)) eq
  push_cast at e
  rw [div] at e
  exact ob (r : ZMod p) (by simpa using e.symm)


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_196609.main := by
  intro G F S N a b c ha hab hbc h1 h2 h3 h4 h5 h6
  have H : IsSquare (a*b-1) ∧ IsSquare (b*c-1) ∧ IsSquare (c*a-1) ∧
    IsSquare (a*b-a-b+c) ∧ IsSquare (b*c-b-c+a) ∧ IsSquare (c*a-c-a+b) := ⟨h1,h2,h3,h4,h5,h6⟩
  by_cases cb : c ≤ 64*b^3
  · exact conclusion_below_cubic_bound G ha hab hbc H cb
  have large : 64*b^3<c := by omega
  by_cases fac : ∃ (p m : ℤ) (k : ℕ), Prime p ∧ 3 ≤ p ∧ c = p^k*m ∧ 0 < m ∧ m ≤ 4*b
  · obtain ⟨p,m,k,hp,hp3,eq,hm,hm'⟩ := fac
    exact conclusion_for_prime_power_factor G k hp hp3 eq hm hm' ha hab hbc H
  have second : 17 < a ∨ (¬ IsSquare b ∧ ¬ IsSquare (b-1)) := by
    by_cases big : 17<a
    · exact Or.inl big
    · by_cases bsq : IsSquare b ∨ IsSquare (b-1)
      · have T := conclusion_for_second_coefficient G ha (by omega) hab hbc H bsq
        obtain ⟨z,hz⟩ := T.1
        exfalso
        have a0 : 0≤a := by omega
        have b0 : 0≤b := by omega
        have bm : a+ b≤b+b := by omega
        have B2 : b≤b^2 := by nlinarith only [mul_nonneg b0 (show 0≤b-1 by omega)]
        have B3 : b^2≤b^3 := by nlinarith only [mul_nonneg (sq_nonneg b) (show 0≤b-1 by omega)]
        nlinarith only [hz,sq_nonneg z, mul_le_mul_of_nonneg_right hab.le b0,bm,B2,B3,large]
      · exact Or.inr (not_or.mp bsq)
  by_cases two : a=2
  · subst a
    exact False.elim (F b c hab hbc large (second.resolve_left (by omega)) fac H)
  by_cases fam : a=5 ∨ a=10 ∨ a=17 ∨ a=25 ∨ a=26
  · exact conclusion_for_five_first_entries G fam hab hbc H
  have thirteen : 13≤a := by
    by_contra! lo
    interval_cases a
    · omega
    · exact exclude_first 3 h1 (by decide) (by decide)
    · exact exclude_first 4 h1 (by decide) (by decide)
    · omega
    · exact exclude_first 3 h1 (by decide) (by decide)
    · exact exclude_first 7 h1 (by decide) (by decide)
    · exact exclude_first 4 h1 (by decide) (by decide)
    · exact exclude_first 3 h1 (by decide) (by decide)
    · omega
    · exact exclude_first 11 h1 (by decide) (by decide)
    · exact exclude_first 3 h1 (by decide) (by decide)
  by_cases sq : IsSquare a ∨ IsSquare (a-1)
  · by_cases small : a^3≤256*b
    · exact conclusion_for_first_coefficient G (by omega) hab hbc H sq small
    · exact False.elim (S a b c thirteen hab hbc large sq (by omega) (by tauto) (by tauto) (by tauto) second fac H)
  · exact False.elim (N a b c thirteen hab hbc large (not_or.mp sq).1 (not_or.mp sq).2 second fac H)

end OMA.R_mo_196609_R1
